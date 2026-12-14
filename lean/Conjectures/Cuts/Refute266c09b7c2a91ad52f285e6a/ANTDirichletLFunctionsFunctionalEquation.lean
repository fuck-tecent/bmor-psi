import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Conjectures.Cuts.Refute266c09b7c2a91ad52f285e6a.ANTAnalyticToolsComplexAnalysisPhragmenLindelof
import Conjectures.Cuts.Refute266c09b7c2a91ad52f285e6a.ANTAnalyticToolsGammaStirling
import Conjectures.Cuts.Refute266c09b7c2a91ad52f285e6a.ANTAnalyticToolsSummationAbel
import Conjectures.Cuts.Refute266c09b7c2a91ad52f285e6a.ANTAnalyticToolsSummationEulerMaclaurin
import Conjectures.Cuts.Refute266c09b7c2a91ad52f285e6a.ANTDirichletLFunctionsFunctionalEquationPart1

-- Adapted from the analytic number theory library maintained by lixiang90.
-- Apache-2.0: https://www.apache.org/licenses/LICENSE-2.0
-- Copyright (c) 2026, the original library contributors; see the accompanying source ledger.
-- Changes: local module layout and explicit expressions.

noncomputable section

open Complex MeasureTheory Filter
open AnalyticNumberTheory.AnalyticTools.Summation
open AnalyticNumberTheory.AnalyticTools.Gamma
open AnalyticNumberTheory.AnalyticTools.ComplexAnalysis
open scoped Topology BigOperators Classical

namespace AnalyticNumberTheory.DirichletLFunctions
section CompletedAndFunctionalEquation

def parityExp {q : ℕ} (χ : DirichletCharacter ℂ q) : ℕ :=
  if χ.Even then 0 else 1

theorem parityExp_of_even {q : ℕ} {χ : DirichletCharacter ℂ q} (hχ : χ.Even) :
    parityExp χ = 0 := by simp [parityExp, hχ]

theorem parityExp_of_odd {q : ℕ} {χ : DirichletCharacter ℂ q} (hχ : χ.Odd) :
    parityExp χ = 1 := by simp [parityExp, hχ.not_even]

@[simp]
theorem parityExp_star {q : ℕ} (χ : DirichletCharacter ℂ q) :
    parityExp (star χ) = parityExp χ := by
  have heven : (star χ).Even ↔ χ.Even := by
    rw [DirichletCharacter.Even, DirichletCharacter.Even]
    constructor
    · intro h
      have hsq : star (χ (-1)) = (1 : ℂ) := by simpa using h
      simpa using congrArg star hsq
    · intro h
      simp [h]
  simp [parityExp, heven]

theorem gammaFactor_eq_Gammaℝ {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ) :
    DirichletCharacter.gammaFactor χ s = Complex.Gammaℝ (s + (parityExp χ : ℂ)) := by
  rcases χ.even_or_odd with hχ | hχ
  · simp [hχ.gammaFactor_def, parityExp_of_even hχ]
  · simp [hχ.gammaFactor_def, parityExp_of_odd hχ]

theorem gammaFactor_eq_pi_mul_Gamma {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ) :
    DirichletCharacter.gammaFactor χ s =
      (Real.pi : ℂ) ^ (-(s + (parityExp χ : ℂ)) / 2) *
        Complex.Gamma ((s + (parityExp χ : ℂ)) / 2) := by
  rw [gammaFactor_eq_Gammaℝ, Complex.Gammaℝ_def]

theorem LFunction_eq_completed_div_gammaFactor {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (s : ℂ) (hs : s ≠ 0 ∨ q ≠ 1) :
    DirichletCharacter.LFunction χ s =
      DirichletCharacter.completedLFunction χ s / DirichletCharacter.gammaFactor χ s :=
  DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ s hs

theorem completedLFunction_eq_mul_gammaFactor {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : s ≠ 0 ∨ q ≠ 1)
    (hg : DirichletCharacter.gammaFactor χ s ≠ 0) :
    DirichletCharacter.completedLFunction χ s =
      DirichletCharacter.LFunction χ s * DirichletCharacter.gammaFactor χ s := by
  rw [LFunction_eq_completed_div_gammaFactor χ s hs, div_mul_cancel₀ _ hg]

theorem differentiableAt_completedLFunction {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (s : ℂ) (hs₀ : s ≠ 0 ∨ q ≠ 1) (hs₁ : s ≠ 1 ∨ χ ≠ 1) :
    DifferentiableAt ℂ (DirichletCharacter.completedLFunction χ) s :=
  DirichletCharacter.differentiableAt_completedLFunction χ s hs₀ hs₁

theorem differentiable_completedLFunction_of_ne_one {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) :
    Differentiable ℂ (DirichletCharacter.completedLFunction χ) :=
  DirichletCharacter.differentiable_completedLFunction hχ

theorem norm_rootNumber_primitive {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) :
    ‖DirichletCharacter.rootNumber χ‖ = 1 :=
  DirichletCharacter.norm_rootNumber hχ

theorem completedLFunction_one_sub_primitive {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) (s : ℂ) :
    DirichletCharacter.completedLFunction χ (1 - s) =
      (q : ℂ) ^ (s - 1 / 2) * DirichletCharacter.rootNumber χ *
        DirichletCharacter.completedLFunction (star χ) s := by
  rw [MulChar.star_eq_inv]
  exact hχ.completedLFunction_one_sub s

theorem LFunction_one_sub_primitive {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) {s : ℂ}
    (h1s : 1 - s ≠ 0 ∨ q ≠ 1) (hs : s ≠ 0 ∨ q ≠ 1)
    (hg2 : DirichletCharacter.gammaFactor (star χ) s ≠ 0) :
    DirichletCharacter.LFunction χ (1 - s) =
      (q : ℂ) ^ (s - 1 / 2) * DirichletCharacter.rootNumber χ *
        (DirichletCharacter.gammaFactor (star χ) s / DirichletCharacter.gammaFactor χ (1 - s)) *
        DirichletCharacter.LFunction (star χ) s := by
  rw [LFunction_eq_completed_div_gammaFactor χ (1 - s) h1s,
    completedLFunction_one_sub_primitive hχ s,
    completedLFunction_eq_mul_gammaFactor (star χ) hs hg2]
  ring

end CompletedAndFunctionalEquation

section ConvexityStripBounds

private noncomputable def rademacherWeight (δ : ℝ) (s : ℂ) : ℂ :=
  (Complex.Gamma ((s + 3) / 4) / Complex.Gamma ((3 + (δ : ℂ) - s) / 4)) *
    (s + 3) ^ (-((1 / 2 + δ / 4 : ℝ) : ℂ))

private lemma rademacherWeight_differentiableOn {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4) :
    DifferentiableOn ℂ (rademacherWeight δ) {s : ℂ | -1 < s.re ∧ s.re < 2} := by
  intro s hs
  have hgam1 : DifferentiableAt ℂ (fun w : ℂ ↦ Complex.Gamma ((w + 3) / 4)) s := by
    refine (Complex.differentiableAt_Gamma _ fun m hm ↦ ?_).comp s (by fun_prop)
    have hre := congrArg Complex.re hm
    simp at hre
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith [hs.1]
  have hgam2_ne : ∀ m : ℕ, (3 + (δ : ℂ) - s) / 4 ≠ -(m : ℂ) := by
    intro m hm
    have hre := congrArg Complex.re hm
    simp at hre
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith [hs.2, hδ0]
  have hgam2 : DifferentiableAt ℂ (fun w : ℂ ↦ Complex.Gamma ((3 + (δ : ℂ) - w) / 4)) s :=
    (Complex.differentiableAt_Gamma _ hgam2_ne).comp s (by fun_prop)
  have hcpow : DifferentiableAt ℂ (fun w : ℂ ↦ (w + 3) ^ (-((1 / 2 + δ / 4 : ℝ) : ℂ))) s := by
    refine (differentiableAt_id.add_const 3).cpow_const ?_
    exact Complex.mem_slitPlane_iff.mpr (Or.inl (by simp; linarith [hs.1]))
  exact ((hgam1.div hgam2 (Complex.Gamma_ne_zero hgam2_ne)).mul hcpow).differentiableWithinAt

private lemma rademacherWeight_ne_zero {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4) {σ t : ℝ}
    (hσ : σ ∈ Set.Icc (-δ) (1 + δ)) :
    rademacherWeight δ ((σ : ℂ) + (t : ℂ) * I) ≠ 0 := by
  let z : ℂ := (σ : ℂ) + (t : ℂ) * I
  have hz3 : z + 3 ≠ 0 := by
    intro h0
    have := congrArg Complex.re h0
    simp [z] at this
    linarith [hσ.1]
  have hne1 : ∀ m : ℕ, (z + 3) / 4 ≠ -(m : ℂ) := by
    intro m hm
    have hre := congrArg Complex.re hm
    simp [z] at hre
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith [hσ.1]
  have hne2 : ∀ m : ℕ, (3 + (δ : ℂ) - z) / 4 ≠ -(m : ℂ) := by
    intro m hm
    have hre := congrArg Complex.re hm
    simp [z] at hre
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith [hσ.2]
  dsimp only [rademacherWeight]
  refine mul_ne_zero (div_ne_zero (Complex.Gamma_ne_zero hne1) (Complex.Gamma_ne_zero hne2)) ?_
  rw [Complex.cpow_def_of_ne_zero hz3]
  exact Complex.exp_ne_zero _

private lemma norm_rademacherWeight_strip_bounds {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4) :
    ∃ m₁ M₁ : ℝ, 0 < m₁ ∧
      ∀ {σ t : ℝ}, σ ∈ Set.Icc (-δ) (1 + δ) →
        m₁ * (|t| + 2) ^ ((σ - 1 - δ) / 2) ≤ ‖rademacherWeight δ ((σ : ℂ) + (t : ℂ) * I)‖ ∧
        ‖rademacherWeight δ ((σ : ℂ) + (t : ℂ) * I)‖ ≤ M₁ * (|t| + 2) ^ ((σ - 1 - δ) / 2) := by
  obtain ⟨c_γ, C_γ, hc_pos, hc_le, hst⟩ := norm_complex_gamma_strip_bounds (1 / 2) 2
  have hC_pos : 0 < C_γ := lt_of_lt_of_le hc_pos hc_le
  have hcompact_dom : IsCompact (Set.Icc (-δ) (1 + δ) ×ˢ Set.Icc (-4 : ℝ) 4) :=
    isCompact_Icc.prod isCompact_Icc
  let fnorm : ℝ × ℝ → ℝ := fun p ↦ ‖rademacherWeight δ ((p.1 : ℂ) + (p.2 : ℂ) * I)‖
  have hcont : ContinuousOn fnorm (Set.Icc (-δ) (1 + δ) ×ˢ Set.Icc (-4 : ℝ) 4) := by
    have hdiff := rademacherWeight_differentiableOn hδ0 hδ1
    have hmap : Continuous (fun p : ℝ × ℝ ↦ (p.1 : ℂ) + (p.2 : ℂ) * I) :=
      (Complex.continuous_ofReal.comp continuous_fst).add
        ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)
    have hsub : Set.MapsTo (fun p : ℝ × ℝ ↦ (p.1 : ℂ) + (p.2 : ℂ) * I)
        (Set.Icc (-δ) (1 + δ) ×ˢ Set.Icc (-4 : ℝ) 4) {s : ℂ | -1 < s.re ∧ s.re < 2} := by
      intro p hp
      simp only [Set.mem_prod, Set.mem_Icc] at hp
      have hre : ((p.1 : ℂ) + (p.2 : ℂ) * I).re = p.1 := by simp
      rw [Set.mem_ofPred_eq, hre]
      constructor <;> linarith [hp.1.1, hp.1.2]
    exact (hdiff.continuousOn.comp hmap.continuousOn hsub).norm
  have hne : (Set.Icc (-δ) (1 + δ) ×ˢ Set.Icc (-4 : ℝ) 4).Nonempty :=
    ⟨(0, 0), ⟨by linarith, by linarith⟩, by norm_num⟩
  obtain ⟨p_min, hp_min_mem, hp_min⟩ := hcompact_dom.exists_isMinOn hne hcont
  obtain ⟨p_max, _, hp_max⟩ := hcompact_dom.exists_isMaxOn hne hcont
  have hm₀_pos : 0 < fnorm p_min := by
    rw [norm_pos_iff]
    exact rademacherWeight_ne_zero hδ0 hδ1 hp_min_mem.1
  let m_small := fnorm p_min / 6
  let M_small := 6 * fnorm p_max
  let m_large := (c_γ / C_γ) * (1 / 6) * (1 / 3)
  let M_large := (C_γ / c_γ) * 6 * 2
  refine ⟨min m_small m_large, max M_small M_large, lt_min (by positivity) (by positivity), ?_⟩
  intro σ t hσ
  have hexp_range : -1 ≤ (σ - 1 - δ) / 2 ∧ (σ - 1 - δ) / 2 ≤ 0 := by
    constructor <;> linarith [hσ.1, hσ.2]
  by_cases ht4 : |t| ≤ 4
  · have hmem : (σ, t) ∈ Set.Icc (-δ) (1 + δ) ×ˢ Set.Icc (-4 : ℝ) 4 :=
      ⟨hσ, abs_le.mp ht4⟩
    have ht2_hi : |t| + 2 ≤ 6 := by linarith
    have hrpow_lo : (1 / 6 : ℝ) ≤ (|t| + 2) ^ ((σ - 1 - δ) / 2) := by
      have h1 : (|t| + 2 : ℝ) ^ (-1 : ℝ) ≤ (|t| + 2) ^ ((σ - 1 - δ) / 2) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg t]) hexp_range.1
      have h2 : (6 : ℝ) ^ (-1 : ℝ) ≤ (|t| + 2 : ℝ) ^ (-1 : ℝ) :=
        Real.rpow_le_rpow_of_nonpos (by linarith [abs_nonneg t]) ht2_hi (by norm_num)
      have h3 : (6 : ℝ) ^ (-1 : ℝ) = 1 / 6 := by norm_num
      exact h3.symm.trans_le (h2.trans h1)
    have hrpow_hi : (|t| + 2) ^ ((σ - 1 - δ) / 2) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [abs_nonneg t]) hexp_range.2
    constructor
    · calc
        min m_small m_large * (|t| + 2) ^ ((σ - 1 - δ) / 2)
            ≤ m_small * 1 := mul_le_mul (min_le_left _ _) hrpow_hi (by positivity) (by positivity)
        _ ≤ fnorm p_min := by dsimp only [m_small]; linarith
        _ ≤ fnorm (σ, t) := hp_min hmem
    · calc
        fnorm (σ, t) ≤ fnorm p_max := hp_max hmem
        _ ≤ M_small * (1 / 6) := by dsimp only [M_small]; linarith
        _ ≤ max M_small M_large * (|t| + 2) ^ ((σ - 1 - δ) / 2) :=
            mul_le_mul (le_max_left _ _) hrpow_lo (by positivity) (by positivity)
  · have ht_gt : 4 < |t| := lt_of_not_ge ht4
    have ht4_ge1 : 1 ≤ |t / 4| := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      linarith
    have ht4_neg_ge1 : 1 ≤ |-t / 4| := by
      simpa [neg_div, abs_neg] using ht4_ge1
    have hσ1_mem : (σ + 3) / 4 ∈ Set.Icc (1 / 2 : ℝ) 2 := by
      constructor <;> linarith [hσ.1, hσ.2]
    have hσ2_mem : (3 + δ - σ) / 4 ∈ Set.Icc (1 / 2 : ℝ) 2 := by
      constructor <;> linarith [hσ.1, hσ.2]
    have hgam1 := hst hσ1_mem ht4_ge1
    have hgam2 := hst hσ2_mem ht4_neg_ge1
    have heq1 : (((σ : ℂ) + (t : ℂ) * I + 3) / 4) =
        (((σ + 3) / 4 : ℝ) : ℂ) + ((t / 4 : ℝ) : ℂ) * I := by
      push_cast; ring
    have heq2 : ((3 + (δ : ℂ) - ((σ : ℂ) + (t : ℂ) * I)) / 4) =
        (((3 + δ - σ) / 4 : ℝ) : ℂ) + ((-t / 4 : ℝ) : ℂ) * I := by
      push_cast; ring
    have habs_eq : |-t / 4| = |t / 4| := by rw [neg_div, abs_neg]
    rw [habs_eq] at hgam2
    have hz3 : ((σ : ℂ) + (t : ℂ) * I + 3) ≠ 0 := by
      intro h0
      have := congrArg Complex.re h0
      simp at this
      linarith [hσ.1]
    have hnorm_rad :
        ‖rademacherWeight δ ((σ : ℂ) + (t : ℂ) * I)‖ =
          (‖Complex.Gamma (((σ + 3) / 4 : ℝ) + ((t / 4 : ℝ) : ℂ) * I)‖ /
            ‖Complex.Gamma (((3 + δ - σ) / 4 : ℝ) + ((-t / 4 : ℝ) : ℂ) * I)‖) *
            ‖(σ : ℂ) + (t : ℂ) * I + 3‖ ^ (-(1 / 2 + δ / 4)) := by
      dsimp only [rademacherWeight]
      rw [norm_mul, norm_div, heq1, heq2, ← Complex.ofReal_neg, replayedFunctionalEquationNorm_cpow_ofReal_exponent hz3]
    have ht4_pos : 0 < |t / 4| := by linarith
    have hexp_diff :
        |t / 4| ^ ((σ + 3) / 4 - 1 / 2) / |t / 4| ^ ((3 + δ - σ) / 4 - 1 / 2) =
          |t / 4| ^ ((σ - δ / 2) / 2) := by
      rw [← Real.rpow_sub ht4_pos]
      congr 1; ring
    have hgam_ratio_lo : (c_γ / C_γ) * |t / 4| ^ ((σ - δ / 2) / 2) ≤
        ‖Complex.Gamma (((σ + 3) / 4 : ℝ) + ((t / 4 : ℝ) : ℂ) * I)‖ /
          ‖Complex.Gamma (((3 + δ - σ) / 4 : ℝ) + ((-t / 4 : ℝ) : ℂ) * I)‖ := by
      rw [← hexp_diff]
      have hden_pos : 0 < ‖Complex.Gamma (((3 + δ - σ) / 4 : ℝ) + ((-t / 4 : ℝ) : ℂ) * I)‖ := by
        refine norm_pos_iff.mpr (Complex.Gamma_ne_zero fun m hm ↦ ?_)
        have hre := congrArg Complex.re hm
        simp at hre
        have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        linarith [hσ.2]
      have hbd_pos : 0 < C_γ * Real.exp (-(Real.pi / 2) * |t / 4|) * |t / 4| ^ ((3 + δ - σ) / 4 - 1 / 2) := by
        positivity
      calc
        c_γ / C_γ * (|t / 4| ^ ((σ + 3) / 4 - 1 / 2) / |t / 4| ^ ((3 + δ - σ) / 4 - 1 / 2))
            = (c_γ * Real.exp (-(Real.pi / 2) * |t / 4|) * |t / 4| ^ ((σ + 3) / 4 - 1 / 2)) /
                (C_γ * Real.exp (-(Real.pi / 2) * |t / 4|) * |t / 4| ^ ((3 + δ - σ) / 4 - 1 / 2)) := by
              have hexp_ne : Real.exp (-(Real.pi / 2) * |t / 4|) ≠ 0 := Real.exp_ne_zero _
              field_simp [hexp_ne, hC_pos.ne']
        _ ≤ ‖Complex.Gamma (((σ + 3) / 4 : ℝ) + ((t / 4 : ℝ) : ℂ) * I)‖ /
              ‖Complex.Gamma (((3 + δ - σ) / 4 : ℝ) + ((-t / 4 : ℝ) : ℂ) * I)‖ :=
            div_le_div₀ (by positivity) hgam1.1 hden_pos hgam2.2
    have hgam_ratio_hi :
        ‖Complex.Gamma (((σ + 3) / 4 : ℝ) + ((t / 4 : ℝ) : ℂ) * I)‖ /
          ‖Complex.Gamma (((3 + δ - σ) / 4 : ℝ) + ((-t / 4 : ℝ) : ℂ) * I)‖ ≤
          (C_γ / c_γ) * |t / 4| ^ ((σ - δ / 2) / 2) := by
      rw [← hexp_diff]
      have hbd_pos : 0 < c_γ * Real.exp (-(Real.pi / 2) * |t / 4|) * |t / 4| ^ ((3 + δ - σ) / 4 - 1 / 2) := by
        positivity
      calc
        ‖Complex.Gamma (((σ + 3) / 4 : ℝ) + ((t / 4 : ℝ) : ℂ) * I)‖ /
            ‖Complex.Gamma (((3 + δ - σ) / 4 : ℝ) + ((-t / 4 : ℝ) : ℂ) * I)‖
            ≤ (C_γ * Real.exp (-(Real.pi / 2) * |t / 4|) * |t / 4| ^ ((σ + 3) / 4 - 1 / 2)) /
                (c_γ * Real.exp (-(Real.pi / 2) * |t / 4|) * |t / 4| ^ ((3 + δ - σ) / 4 - 1 / 2)) :=
              div_le_div₀ (by positivity) hgam1.2 hbd_pos hgam2.1
        _ = C_γ / c_γ * (|t / 4| ^ ((σ + 3) / 4 - 1 / 2) / |t / 4| ^ ((3 + δ - σ) / 4 - 1 / 2)) := by
              have hexp_ne : Real.exp (-(Real.pi / 2) * |t / 4|) ≠ 0 := Real.exp_ne_zero _
              field_simp [hexp_ne, hc_pos.ne']
    have ht4_cmp_lo : (|t| + 2) / 6 ≤ |t / 4| := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; linarith
    have ht4_cmp_hi : |t / 4| ≤ |t| + 2 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; linarith
    have hpow_z3_lo : (|t| + 2) / 2 ≤ ‖(σ : ℂ) + (t : ℂ) * I + 3‖ := by
      have hsq : ((|t| + 2) / 2) ^ 2 ≤ ‖(σ : ℂ) + (t : ℂ) * I + 3‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        have hre_eq : ((σ : ℂ) + (t : ℂ) * I + 3).re = σ + 3 := by simp
        have him_eq : ((σ : ℂ) + (t : ℂ) * I + 3).im = t := by simp
        rw [hre_eq, him_eq]
        have h1 : (11 / 4 : ℝ) ≤ σ + 3 := by linarith [hσ.1]
        nlinarith [sq_nonneg (|t| - 2 / 3), sq_abs t]
      exact le_of_sq_le_sq hsq (norm_nonneg _)
    have hpow_z3_hi : ‖(σ : ℂ) + (t : ℂ) * I + 3‖ ≤ 3 * (|t| + 2) := by
      have hre : ((σ : ℂ) + (t : ℂ) * I + 3).re = σ + 3 := by simp
      have him : ((σ : ℂ) + (t : ℂ) * I + 3).im = t := by simp
      calc
        ‖(σ : ℂ) + (t : ℂ) * I + 3‖
            ≤ |((σ : ℂ) + (t : ℂ) * I + 3).re| + |((σ : ℂ) + (t : ℂ) * I + 3).im| :=
              norm_le_abs_re_add_abs_im _
        _ = |σ + 3| + |t| := by rw [hre, him]
        _ ≤ 5 + |t| := add_le_add (abs_le.mpr ⟨by linarith [hσ.1], by linarith [hσ.2]⟩) le_rfl
        _ ≤ 3 * (|t| + 2) := by linarith [abs_nonneg t]
    have hα_range : -1 ≤ (σ - δ / 2) / 2 ∧ (σ - δ / 2) / 2 ≤ 1 := by
      constructor <;> linarith [hσ.1, hσ.2, hδ0, hδ1]
    have ht4_sandwich :
        (1 / 6 : ℝ) * (|t| + 2) ^ ((σ - δ / 2) / 2) ≤ |t / 4| ^ ((σ - δ / 2) / 2) ∧
          |t / 4| ^ ((σ - δ / 2) / 2) ≤ 6 * (|t| + 2) ^ ((σ - δ / 2) / 2) := by
      rcases le_or_gt 0 ((σ - δ / 2) / 2) with hα | hα
      · have h1 : ((|t| + 2) / 6) ^ ((σ - δ / 2) / 2) ≤ |t / 4| ^ ((σ - δ / 2) / 2) :=
          Real.rpow_le_rpow (by positivity) ht4_cmp_lo hα
        have h2 : |t / 4| ^ ((σ - δ / 2) / 2) ≤ (|t| + 2) ^ ((σ - δ / 2) / 2) :=
          Real.rpow_le_rpow ht4_pos.le ht4_cmp_hi hα
        have hdiv_eq : ((|t| + 2) / 6) ^ ((σ - δ / 2) / 2) =
            (1 / 6 : ℝ) ^ ((σ - δ / 2) / 2) * (|t| + 2) ^ ((σ - δ / 2) / 2) := by
          rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity), one_div, mul_comm]
        have h6_lo : (1 / 6 : ℝ) ≤ (1 / 6 : ℝ) ^ ((σ - δ / 2) / 2) := by
          have h := Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 1 / 6)
            (by norm_num : (1 / 6 : ℝ) ≤ 1) hα_range.2
          simpa using h
        constructor
        · calc
            (1 / 6 : ℝ) * (|t| + 2) ^ ((σ - δ / 2) / 2)
                ≤ (1 / 6 : ℝ) ^ ((σ - δ / 2) / 2) * (|t| + 2) ^ ((σ - δ / 2) / 2) :=
                  mul_le_mul_of_nonneg_right h6_lo (by positivity)
            _ = ((|t| + 2) / 6) ^ ((σ - δ / 2) / 2) := hdiv_eq.symm
            _ ≤ |t / 4| ^ ((σ - δ / 2) / 2) := h1
        · calc
            |t / 4| ^ ((σ - δ / 2) / 2) ≤ 1 * (|t| + 2) ^ ((σ - δ / 2) / 2) := by simpa using h2
            _ ≤ 6 * (|t| + 2) ^ ((σ - δ / 2) / 2) :=
                mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      · have h1 : (|t| + 2) ^ ((σ - δ / 2) / 2) ≤ |t / 4| ^ ((σ - δ / 2) / 2) :=
          Real.rpow_le_rpow_of_nonpos ht4_pos ht4_cmp_hi hα.le
        have h2 : |t / 4| ^ ((σ - δ / 2) / 2) ≤ ((|t| + 2) / 6) ^ ((σ - δ / 2) / 2) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) ht4_cmp_lo hα.le
        have hdiv_eq : ((|t| + 2) / 6) ^ ((σ - δ / 2) / 2) =
            (6 : ℝ) ^ (-((σ - δ / 2) / 2)) * (|t| + 2) ^ ((σ - δ / 2) / 2) := by
          rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity),
            ← Real.rpow_neg_one (6 : ℝ), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 6)]
          ring_nf
        have h6_hi : (6 : ℝ) ^ (-((σ - δ / 2) / 2)) ≤ 6 := by
          have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 6)
            (show -((σ - δ / 2) / 2) ≤ (1 : ℝ) by linarith [hα_range.1])
          simpa using h
        constructor
        · calc
            (1 / 6 : ℝ) * (|t| + 2) ^ ((σ - δ / 2) / 2)
                ≤ 1 * (|t| + 2) ^ ((σ - δ / 2) / 2) :=
                  mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
            _ ≤ |t / 4| ^ ((σ - δ / 2) / 2) := by simpa using h1
        · calc
            |t / 4| ^ ((σ - δ / 2) / 2)
                ≤ (6 : ℝ) ^ (-((σ - δ / 2) / 2)) * (|t| + 2) ^ ((σ - δ / 2) / 2) := by
                  rwa [← hdiv_eq]
            _ ≤ 6 * (|t| + 2) ^ ((σ - δ / 2) / 2) :=
                mul_le_mul_of_nonneg_right h6_hi (by positivity)
    have hc_neg : -(1 / 2 + δ / 4) ≤ 0 := by linarith
    have hc_lo_bound : -1 ≤ -(1 / 2 + δ / 4) := by linarith
    have hz3_rpow_lo :
        (1 / 3 : ℝ) * (|t| + 2) ^ (-(1 / 2 + δ / 4)) ≤
          ‖(σ : ℂ) + (t : ℂ) * I + 3‖ ^ (-(1 / 2 + δ / 4)) := by
      have h1 : (3 * (|t| + 2)) ^ (-(1 / 2 + δ / 4)) ≤
          ‖(σ : ℂ) + (t : ℂ) * I + 3‖ ^ (-(1 / 2 + δ / 4)) :=
        Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr hz3) hpow_z3_hi hc_neg
      rw [Real.mul_rpow (by norm_num) (by positivity)] at h1
      have h3_lo : (1 / 3 : ℝ) ≤ (3 : ℝ) ^ (-(1 / 2 + δ / 4)) := by
        have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) hc_lo_bound
        rwa [Real.rpow_neg_one, ← one_div] at h
      exact (mul_le_mul_of_nonneg_right h3_lo (by positivity)).trans h1
    have hz3_rpow_hi :
        ‖(σ : ℂ) + (t : ℂ) * I + 3‖ ^ (-(1 / 2 + δ / 4)) ≤
          2 * (|t| + 2) ^ (-(1 / 2 + δ / 4)) := by
      have h1 : ‖(σ : ℂ) + (t : ℂ) * I + 3‖ ^ (-(1 / 2 + δ / 4)) ≤
          ((|t| + 2) / 2) ^ (-(1 / 2 + δ / 4)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hpow_z3_lo hc_neg
      have hdiv_eq : ((|t| + 2) / 2) ^ (-(1 / 2 + δ / 4)) =
          (2 : ℝ) ^ (1 / 2 + δ / 4) * (|t| + 2) ^ (-(1 / 2 + δ / 4)) := by
        rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_neg_one (2 : ℝ), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        ring_nf
      have h2_hi : (2 : ℝ) ^ (1 / 2 + δ / 4) ≤ 2 := by
        have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
          (by linarith : 1 / 2 + δ / 4 ≤ 1)
        simpa using h
      exact h1.trans (hdiv_eq ▸ mul_le_mul_of_nonneg_right h2_hi (by positivity))
    have hexp_combine :
        (|t| + 2) ^ ((σ - δ / 2) / 2) * (|t| + 2) ^ (-(1 / 2 + δ / 4)) =
          (|t| + 2) ^ ((σ - 1 - δ) / 2) := by
      rw [← Real.rpow_add (by positivity)]
      congr 1; ring
    constructor
    · calc
        min m_small m_large * (|t| + 2) ^ ((σ - 1 - δ) / 2)
            ≤ m_large * (|t| + 2) ^ ((σ - 1 - δ) / 2) :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
        _ = ((c_γ / C_γ) * ((1 / 6 : ℝ) * (|t| + 2) ^ ((σ - δ / 2) / 2))) *
              ((1 / 3 : ℝ) * (|t| + 2) ^ (-(1 / 2 + δ / 4))) := by
              rw [← hexp_combine]
              dsimp only [m_large]; ring
        _ ≤ ((c_γ / C_γ) * |t / 4| ^ ((σ - δ / 2) / 2)) *
              ‖(σ : ℂ) + (t : ℂ) * I + 3‖ ^ (-(1 / 2 + δ / 4)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left ht4_sandwich.1 (by positivity))
                hz3_rpow_lo (by positivity) (by positivity)
        _ ≤ (‖Complex.Gamma (((σ + 3) / 4 : ℝ) + ((t / 4 : ℝ) : ℂ) * I)‖ /
              ‖Complex.Gamma (((3 + δ - σ) / 4 : ℝ) + ((-t / 4 : ℝ) : ℂ) * I)‖) *
              ‖(σ : ℂ) + (t : ℂ) * I + 3‖ ^ (-(1 / 2 + δ / 4)) :=
              mul_le_mul_of_nonneg_right hgam_ratio_lo (by positivity)
        _ = ‖rademacherWeight δ ((σ : ℂ) + (t : ℂ) * I)‖ := hnorm_rad.symm
    · calc
        ‖rademacherWeight δ ((σ : ℂ) + (t : ℂ) * I)‖
            = (‖Complex.Gamma (((σ + 3) / 4 : ℝ) + ((t / 4 : ℝ) : ℂ) * I)‖ /
                ‖Complex.Gamma (((3 + δ - σ) / 4 : ℝ) + ((-t / 4 : ℝ) : ℂ) * I)‖) *
                ‖(σ : ℂ) + (t : ℂ) * I + 3‖ ^ (-(1 / 2 + δ / 4)) := hnorm_rad
        _ ≤ ((C_γ / c_γ) * |t / 4| ^ ((σ - δ / 2) / 2)) *
              ‖(σ : ℂ) + (t : ℂ) * I + 3‖ ^ (-(1 / 2 + δ / 4)) :=
              mul_le_mul_of_nonneg_right hgam_ratio_hi (by positivity)
        _ ≤ ((C_γ / c_γ) * (6 * (|t| + 2) ^ ((σ - δ / 2) / 2))) *
              (2 * (|t| + 2) ^ (-(1 / 2 + δ / 4))) :=
              mul_le_mul (mul_le_mul_of_nonneg_left ht4_sandwich.2 (by positivity))
                hz3_rpow_hi (by positivity) (by positivity)
        _ = M_large * (|t| + 2) ^ ((σ - 1 - δ) / 2) := by
              rw [← hexp_combine]
              dsimp only [M_large]; ring
        _ ≤ max M_small M_large * (|t| + 2) ^ ((σ - 1 - δ) / 2) :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

private lemma continuous_norm_gamma_vertical {σ' c : ℝ} (hσ' : ∀ m : ℕ, σ' ≠ -(m : ℝ)) :
    Continuous fun t : ℝ ↦ ‖Complex.Gamma ((σ' : ℂ) + ((c * t : ℝ) : ℂ) * I)‖ := by
  rw [continuous_iff_continuousAt]
  intro t
  have hdiff : DifferentiableAt ℂ Complex.Gamma ((σ' : ℂ) + ((c * t : ℝ) : ℂ) * I) := by
    refine Complex.differentiableAt_Gamma _ fun m hm ↦ ?_
    have hre := congrArg Complex.re hm
    simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, mul_zero, I_im, mul_one,
      sub_zero, add_zero, neg_re, natCast_re] at hre
    exact hσ' m hre
  have hmap : Continuous fun x : ℝ ↦ (σ' : ℂ) + ((c * x : ℝ) : ℂ) * I :=
    continuous_const.add ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul
      continuous_const)
  exact ContinuousAt.comp (g := fun z : ℂ ↦ ‖Complex.Gamma z‖)
    (f := fun x : ℝ ↦ (σ' : ℂ) + ((c * x : ℝ) : ℂ) * I)
    hdiff.continuousAt.norm hmap.continuousAt

private lemma gammaFactor_funcEq_ratio_bound {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4) :
    ∃ M_Γ : ℝ, 0 < M_Γ ∧
      ∀ (κ : ℕ), κ ≤ 1 → ∀ t : ℝ,
        ‖Complex.Gammaℝ ((1 + (δ : ℂ)) - (t : ℂ) * I + (κ : ℂ))‖ /
          ‖Complex.Gammaℝ ((-(δ : ℂ)) + (t : ℂ) * I + (κ : ℂ))‖ ≤
          M_Γ * (|t| + 2) ^ (1 / 2 + δ) := by
  obtain ⟨c_γ, C_γ, hc_pos, hc_le, hst⟩ := norm_complex_gamma_strip_bounds (-1 / 2) 2
  have hC_pos : 0 < C_γ := lt_of_lt_of_le hc_pos hc_le
  have hcompact_κ : ∀ κ : ℕ, κ ≤ 1 → ∃ Mκ : ℝ, 0 < Mκ ∧
      ∀ t ∈ Set.Icc (-2 : ℝ) 2,
        ‖Complex.Gamma (((1 + δ + (κ : ℝ)) / 2 : ℝ) + ((-1 / 2 * t : ℝ) : ℂ) * I)‖ /
          ‖Complex.Gamma (((-δ + (κ : ℝ)) / 2 : ℝ) + ((1 / 2 * t : ℝ) : ℂ) * I)‖ ≤ Mκ := by
    intro κ hκ
    let g : ℝ → ℝ := fun t ↦
      ‖Complex.Gamma (((1 + δ + (κ : ℝ)) / 2 : ℝ) + ((-1 / 2 * t : ℝ) : ℂ) * I)‖ /
        ‖Complex.Gamma (((-δ + (κ : ℝ)) / 2 : ℝ) + ((1 / 2 * t : ℝ) : ℂ) * I)‖
    have hσ_den : ∀ m : ℕ, (-δ + (κ : ℝ)) / 2 ≠ -(m : ℝ) := by
      intro m hm
      rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · simp only [Nat.cast_zero, neg_zero] at hm
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hκ with rfl | rfl
        · simp at hm; linarith
        · simp at hm; linarith
      · have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm_pos
        have hκ1 : (κ : ℝ) ≤ 1 := Nat.cast_le.mpr hκ
        linarith
    have hg_cont : Continuous g := by
      refine Continuous.div ?_ ?_ fun t ↦ norm_ne_zero_iff.mpr (Complex.Gamma_ne_zero fun m hm ↦ ?_)
      · refine continuous_norm_gamma_vertical fun m hm ↦ ?_
        have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        have hκ0 : (0 : ℝ) ≤ κ := Nat.cast_nonneg κ
        linarith
      · exact continuous_norm_gamma_vertical hσ_den
      · have hre := congrArg Complex.re hm
        simp at hre
        exact hσ_den m hre
    have hne : (Set.Icc (-2 : ℝ) 2).Nonempty := ⟨0, by norm_num⟩
    obtain ⟨t_max, _, ht_max⟩ := isCompact_Icc.exists_isMaxOn hne hg_cont.continuousOn
    refine ⟨max (g t_max) 1, by positivity, fun t ht ↦ ?_⟩
    exact (ht_max ht).trans (le_max_left _ _)
  obtain ⟨M₀, hM₀_pos, hM₀⟩ := hcompact_κ 0 (by omega)
  obtain ⟨M₁, hM₁_pos, hM₁⟩ := hcompact_κ 1 (by omega)
  let M_Γ := max (max M₀ M₁) (C_γ / c_γ)
  refine ⟨M_Γ, by positivity, fun κ hκ t ↦ ?_⟩
  have heq_num : Complex.Gammaℝ ((1 + (δ : ℂ)) - (t : ℂ) * I + (κ : ℂ)) =
      (Real.pi : ℂ) ^ (-((1 + (δ : ℂ)) - (t : ℂ) * I + (κ : ℂ)) / 2) *
        Complex.Gamma (((1 + δ + (κ : ℝ)) / 2 : ℝ) + ((-1 / 2 * t : ℝ) : ℂ) * I) := by
    rw [Complex.Gammaℝ_def]; congr 2; push_cast; ring
  have heq_den : Complex.Gammaℝ ((-(δ : ℂ)) + (t : ℂ) * I + (κ : ℂ)) =
      (Real.pi : ℂ) ^ (-((-(δ : ℂ)) + (t : ℂ) * I + (κ : ℂ)) / 2) *
        Complex.Gamma (((-δ + (κ : ℝ)) / 2 : ℝ) + ((1 / 2 * t : ℝ) : ℂ) * I) := by
    rw [Complex.Gammaℝ_def]; congr 2; push_cast; ring
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hpi_num : ‖(Real.pi : ℂ) ^ (-((1 + (δ : ℂ)) - (t : ℂ) * I + (κ : ℂ)) / 2)‖ =
      Real.pi ^ (-(1 + δ + (κ : ℝ)) / 2) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hpi_pos]
    congr 1; simp
  have hpi_den : ‖(Real.pi : ℂ) ^ (-((-(δ : ℂ)) + (t : ℂ) * I + (κ : ℂ)) / 2)‖ =
      Real.pi ^ (-(-δ + (κ : ℝ)) / 2) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hpi_pos]
    congr 1; simp
  have hpi_ratio : Real.pi ^ (-(1 + δ + (κ : ℝ)) / 2) / Real.pi ^ (-(-δ + (κ : ℝ)) / 2) ≤ 1 := by
    rw [← Real.rpow_sub hpi_pos]
    have hexp : -(1 + δ + (κ : ℝ)) / 2 - (-(-δ + (κ : ℝ)) / 2) = -(1 / 2 + δ) := by ring
    rw [hexp]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.two_le_pi]) (by linarith)
  rw [heq_num, heq_den, norm_mul, norm_mul, hpi_num, hpi_den]
  have hdiv_split :
      (Real.pi ^ (-(1 + δ + (κ : ℝ)) / 2) *
          ‖Complex.Gamma (((1 + δ + (κ : ℝ)) / 2 : ℝ) + ((-1 / 2 * t : ℝ) : ℂ) * I)‖) /
        (Real.pi ^ (-(-δ + (κ : ℝ)) / 2) *
          ‖Complex.Gamma (((-δ + (κ : ℝ)) / 2 : ℝ) + ((1 / 2 * t : ℝ) : ℂ) * I)‖) =
        (Real.pi ^ (-(1 + δ + (κ : ℝ)) / 2) / Real.pi ^ (-(-δ + (κ : ℝ)) / 2)) *
          (‖Complex.Gamma (((1 + δ + (κ : ℝ)) / 2 : ℝ) + ((-1 / 2 * t : ℝ) : ℂ) * I)‖ /
            ‖Complex.Gamma (((-δ + (κ : ℝ)) / 2 : ℝ) + ((1 / 2 * t : ℝ) : ℂ) * I)‖) := by
    ring
  rw [hdiv_split]
  have hgam_le :
      ‖Complex.Gamma (((1 + δ + (κ : ℝ)) / 2 : ℝ) + ((-1 / 2 * t : ℝ) : ℂ) * I)‖ /
        ‖Complex.Gamma (((-δ + (κ : ℝ)) / 2 : ℝ) + ((1 / 2 * t : ℝ) : ℂ) * I)‖ ≤
        M_Γ * (|t| + 2) ^ (1 / 2 + δ) := by
    have ht2_ge1 : (1 : ℝ) ≤ |t| + 2 := by linarith [abs_nonneg t]
    have hrpow_ge1 : (1 : ℝ) ≤ (|t| + 2) ^ (1 / 2 + δ) :=
      Real.one_le_rpow ht2_ge1 (by linarith)
    by_cases ht2 : |t| ≤ 2
    · have ht_mem : t ∈ Set.Icc (-2 : ℝ) 2 := abs_le.mp ht2
      have hM_le :
          ‖Complex.Gamma (((1 + δ + (κ : ℝ)) / 2 : ℝ) + ((-1 / 2 * t : ℝ) : ℂ) * I)‖ /
            ‖Complex.Gamma (((-δ + (κ : ℝ)) / 2 : ℝ) + ((1 / 2 * t : ℝ) : ℂ) * I)‖ ≤
            max M₀ M₁ := by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hκ with rfl | rfl
        · exact (hM₀ t ht_mem).trans (le_max_left _ _)
        · exact (hM₁ t ht_mem).trans (le_max_right _ _)
      calc
        ‖Complex.Gamma (((1 + δ + (κ : ℝ)) / 2 : ℝ) + ((-1 / 2 * t : ℝ) : ℂ) * I)‖ /
            ‖Complex.Gamma (((-δ + (κ : ℝ)) / 2 : ℝ) + ((1 / 2 * t : ℝ) : ℂ) * I)‖
            ≤ max M₀ M₁ * 1 := by simpa using hM_le
        _ ≤ M_Γ * (|t| + 2) ^ (1 / 2 + δ) :=
            mul_le_mul (le_max_left _ _) hrpow_ge1 zero_le_one (by positivity)
    · have ht_gt : 2 < |t| := lt_of_not_ge ht2
      have ht2_ge1' : 1 ≤ |1 / 2 * t| := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        linarith
      have hneg_ge1 : 1 ≤ |-1 / 2 * t| := by
        simpa [neg_div, abs_neg] using ht2_ge1'
      have hσ1_mem : (1 + δ + (κ : ℝ)) / 2 ∈ Set.Icc (-1 / 2 : ℝ) 2 := by
        have hκ0 : (0 : ℝ) ≤ κ := Nat.cast_nonneg κ
        have hκ1 : (κ : ℝ) ≤ 1 := Nat.cast_le.mpr hκ
        constructor <;> linarith
      have hσ2_mem : (-δ + (κ : ℝ)) / 2 ∈ Set.Icc (-1 / 2 : ℝ) 2 := by
        have hκ0 : (0 : ℝ) ≤ κ := Nat.cast_nonneg κ
        have hκ1 : (κ : ℝ) ≤ 1 := Nat.cast_le.mpr hκ
        constructor <;> linarith
      have hgam1 := hst hσ1_mem hneg_ge1
      have hgam2 := hst hσ2_mem ht2_ge1'
      have habs_eq : |-1 / 2 * t| = |1 / 2 * t| := by
        rw [← abs_neg (1 / 2 * t)]
        congr 1; ring
      rw [habs_eq] at hgam1
      have hden_pos : 0 < c_γ * Real.exp (-(Real.pi / 2) * |1 / 2 * t|) *
          |1 / 2 * t| ^ ((-δ + (κ : ℝ)) / 2 - 1 / 2) := by positivity
      have hgam_div :
          ‖Complex.Gamma (((1 + δ + (κ : ℝ)) / 2 : ℝ) + ((-1 / 2 * t : ℝ) : ℂ) * I)‖ /
            ‖Complex.Gamma (((-δ + (κ : ℝ)) / 2 : ℝ) + ((1 / 2 * t : ℝ) : ℂ) * I)‖ ≤
            (C_γ / c_γ) * |1 / 2 * t| ^ (1 / 2 + δ) := by
        have hexp_diff :
            |1 / 2 * t| ^ ((1 + δ + (κ : ℝ)) / 2 - 1 / 2) /
              |1 / 2 * t| ^ ((-δ + (κ : ℝ)) / 2 - 1 / 2) =
              |1 / 2 * t| ^ (1 / 2 + δ) := by
          rw [← Real.rpow_sub (by linarith)]
          congr 1; ring
        calc
          ‖Complex.Gamma (((1 + δ + (κ : ℝ)) / 2 : ℝ) + ((-1 / 2 * t : ℝ) : ℂ) * I)‖ /
              ‖Complex.Gamma (((-δ + (κ : ℝ)) / 2 : ℝ) + ((1 / 2 * t : ℝ) : ℂ) * I)‖
              ≤ (C_γ * Real.exp (-(Real.pi / 2) * |1 / 2 * t|) *
                    |1 / 2 * t| ^ ((1 + δ + (κ : ℝ)) / 2 - 1 / 2)) /
                  (c_γ * Real.exp (-(Real.pi / 2) * |1 / 2 * t|) *
                    |1 / 2 * t| ^ ((-δ + (κ : ℝ)) / 2 - 1 / 2)) :=
                div_le_div₀ (by positivity) hgam1.2 hden_pos hgam2.1
          _ = (C_γ / c_γ) *
                (|1 / 2 * t| ^ ((1 + δ + (κ : ℝ)) / 2 - 1 / 2) /
                  |1 / 2 * t| ^ ((-δ + (κ : ℝ)) / 2 - 1 / 2)) := by
                have hexp_ne : Real.exp (-(Real.pi / 2) * |1 / 2 * t|) ≠ 0 := Real.exp_ne_zero _
                field_simp [hexp_ne, hc_pos.ne']
          _ = (C_γ / c_γ) * |1 / 2 * t| ^ (1 / 2 + δ) := by rw [hexp_diff]
      have hcmp : |1 / 2 * t| ^ (1 / 2 + δ) ≤ (|t| + 2) ^ (1 / 2 + δ) := by
        refine Real.rpow_le_rpow (abs_nonneg _) ?_ (by linarith)
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        linarith [abs_nonneg t]
      calc
        ‖Complex.Gamma (((1 + δ + (κ : ℝ)) / 2 : ℝ) + ((-1 / 2 * t : ℝ) : ℂ) * I)‖ /
            ‖Complex.Gamma (((-δ + (κ : ℝ)) / 2 : ℝ) + ((1 / 2 * t : ℝ) : ℂ) * I)‖
            ≤ (C_γ / c_γ) * |1 / 2 * t| ^ (1 / 2 + δ) := hgam_div
        _ ≤ M_Γ * (|t| + 2) ^ (1 / 2 + δ) :=
            mul_le_mul (le_max_right _ _) hcmp (by positivity) (by positivity)
  calc
    (Real.pi ^ (-(1 + δ + (κ : ℝ)) / 2) / Real.pi ^ (-(-δ + (κ : ℝ)) / 2)) *
        (‖Complex.Gamma (((1 + δ + (κ : ℝ)) / 2 : ℝ) + ((-1 / 2 * t : ℝ) : ℂ) * I)‖ /
          ‖Complex.Gamma (((-δ + (κ : ℝ)) / 2 : ℝ) + ((1 / 2 * t : ℝ) : ℂ) * I)‖)
        ≤ 1 * (M_Γ * (|t| + 2) ^ (1 / 2 + δ)) :=
          mul_le_mul hpi_ratio hgam_le (by positivity) zero_le_one
    _ = M_Γ * (|t| + 2) ^ (1 / 2 + δ) := one_mul _

theorem norm_LFunction_primitive_convexity_bound {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {q : ℕ} [NeZero q], 2 ≤ q → ∀ {χ : DirichletCharacter ℂ q}, χ.IsPrimitive →
        ∀ {σ t : ℝ}, σ ∈ Set.Icc (-δ) (1 + δ) →
          ‖DirichletCharacter.LFunction χ ((σ : ℂ) + (t : ℂ) * I)‖ ≤
            C * ((q : ℝ) * (|t| + 2)) ^ ((1 - σ) / 2 + δ / 2) := by
  obtain ⟨m₁, M₁, hm₁_pos, hrad⟩ := norm_rademacherWeight_strip_bounds hδ0 hδ1
  obtain ⟨M_Γ, hM_Γ_pos, hgam_rat⟩ := gammaFactor_funcEq_ratio_bound hδ0 hδ1
  have hM₁_pos : 0 < M₁ := by
    have h := (hrad (σ := 0) (t := 0) ⟨by linarith, by linarith⟩)
    have h0 : 0 < m₁ * (|(0 : ℝ)| + 2) ^ ((0 - 1 - δ) / 2) := by positivity
    exact pos_of_mul_pos_left (h0.trans_le (h.1.trans h.2)) (by positivity)
  let C_H : ℝ := max ((1 + 1 / δ) * M₁) (M_Γ * (1 + 1 / δ) * M₁)
  have hC_H_pos : 0 < C_H := by positivity
  refine ⟨C_H / m₁, by positivity, ?_⟩
  intro q _ hq χ hprim σ t hσ
  have hχ_ne1 : χ ≠ 1 := by
    intro h1
    have hc : χ.conductor = 1 := h1 ▸ DirichletCharacter.conductor_one
    rw [DirichletCharacter.IsPrimitive, hc] at hprim
    omega
  let H : ℂ → ℂ := fun s ↦
    DirichletCharacter.LFunction χ s * (q : ℂ) ^ ((s - (1 + (δ : ℂ))) / 2) * rademacherWeight δ s
  have hH_diff_open : DifferentiableOn ℂ H {s : ℂ | -1 < s.re ∧ s.re < 2} := by
    have hL : DifferentiableOn ℂ (DirichletCharacter.LFunction χ) {s : ℂ | -1 < s.re ∧ s.re < 2} :=
      (differentiable_LFunction_of_ne_one hχ_ne1).differentiableOn
    have hq_diff : DifferentiableOn ℂ (fun s : ℂ ↦ (q : ℂ) ^ ((s - (1 + (δ : ℂ))) / 2))
        {s : ℂ | -1 < s.re ∧ s.re < 2} := by
      have hq_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      exact (Differentiable.const_cpow (by fun_prop) (Or.inl hq_ne)).differentiableOn
    exact (hL.mul hq_diff).mul (rademacherWeight_differentiableOn hδ0 hδ1)
  have hsub_open : verticalStripOpen (-δ) (1 + δ) ⊆ {s : ℂ | -1 < s.re ∧ s.re < 2} := by
    intro z hz
    constructor <;> linarith [hz.1, hz.2]
  have hsub_closed : verticalStripClosed (-δ) (1 + δ) ⊆ {s : ℂ | -1 < s.re ∧ s.re < 2} := by
    intro z hz
    constructor <;> linarith [hz.1, hz.2]
  have hclosed : IsClosed (verticalStripClosed (-δ) (1 + δ)) :=
    isClosed_Icc.preimage Complex.continuous_re
  have hclos_sub : closure (verticalStripOpen (-δ) (1 + δ)) ⊆ {s : ℂ | -1 < s.re ∧ s.re < 2} :=
    (hclosed.closure_subset_iff.mpr fun _ hz ↦ Set.Ioo_subset_Icc_self hz).trans hsub_closed
  have hH_diffCont : DiffContOnCl ℂ H (verticalStripOpen (-δ) (1 + δ)) :=
    ⟨hH_diff_open.mono hsub_open, hH_diff_open.continuousOn.mono hclos_sub⟩
  have hA : 0 ≤ (q + 48 * (q : ℝ) ^ 2) * M₁ := by positivity
  have hbound : ∀ z ∈ verticalStripOpen (-δ) (1 + δ),
      ‖H z‖ ≤ (q + 48 * (q : ℝ) ^ 2) * M₁ * Real.exp (2 * (|z.im| + 2) ^ (1 : ℝ)) := by
    intro z hz
    have hL_poly := norm_LFunction_strip_poly_le hχ_ne1
      (by linarith [hz.1] : -(1 / 2 : ℝ) ≤ z.re) (by linarith [hz.2] : z.re ≤ 2)
    have hq_posR : (0 : ℝ) < q := by positivity
    have hq_norm : ‖(q : ℂ) ^ ((z - (1 + (δ : ℂ))) / 2)‖ ≤ 1 := by
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hq_posR]
      have hre : ((z - (1 + (δ : ℂ))) / 2).re = (z.re - 1 - δ) / 2 := by simp; ring
      rw [hre]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (by omega : 1 ≤ q))
        (by linarith [hz.2])
    have hz_mem : z.re ∈ Set.Icc (-δ) (1 + δ) := ⟨hz.1.le, hz.2.le⟩
    have hrad_hi : ‖rademacherWeight δ z‖ ≤ M₁ := by
      have hz_split : z = (z.re : ℂ) + (z.im : ℂ) * I := (Complex.re_add_im z).symm
      rw [hz_split]
      have h := (hrad (σ := z.re) (t := z.im) hz_mem).2
      have hrpow1 : (|z.im| + 2) ^ ((z.re - 1 - δ) / 2) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by linarith [abs_nonneg z.im]) (by linarith [hz.2])
      calc
        ‖rademacherWeight δ ((z.re : ℂ) + (z.im : ℂ) * I)‖
            ≤ M₁ * (|z.im| + 2) ^ ((z.re - 1 - δ) / 2) := h
        _ ≤ M₁ * 1 := mul_le_mul_of_nonneg_left hrpow1 hM₁_pos.le
        _ = M₁ := mul_one _
    have hexp2 : (|z.im| + 2) ^ (2 : ℕ) ≤ Real.exp (2 * (|z.im| + 2) ^ (1 : ℝ)) := by
      simpa using replayedFunctionalEquationRpow_le_exp_of_nonneg (x := |z.im| + 2) (B := 2)
        (by linarith [abs_nonneg z.im]) (by norm_num)
    calc
      ‖H z‖ = ‖DirichletCharacter.LFunction χ z‖ *
          ‖(q : ℂ) ^ ((z - (1 + (δ : ℂ))) / 2)‖ * ‖rademacherWeight δ z‖ := by
            simp only [H, norm_mul]
      _ ≤ ((q + 48 * (q : ℝ) ^ 2) * (|z.im| + 2) ^ 2) * 1 * M₁ := by
            refine mul_le_mul (mul_le_mul hL_poly hq_norm (norm_nonneg _) (by positivity))
              hrad_hi (norm_nonneg _) (by positivity)
      _ ≤ (q + 48 * (q : ℝ) ^ 2) * M₁ * Real.exp (2 * (|z.im| + 2) ^ (1 : ℝ)) := by
            nlinarith [hexp2, show 0 ≤ (q + 48 * (q : ℝ) ^ 2) * M₁ by positivity]
  have hle_right : ∀ u : ℝ, ‖H (((1 + δ : ℝ) : ℂ) + (u : ℂ) * I)‖ ≤ C_H := by
    intro u
    have hre_gt : 1 < (((1 + δ : ℝ) : ℂ) + (u : ℂ) * I).re := by simp; linarith
    have hL_le := replayedFunctionalEquationNorm_LSeries_le_one_add_inv χ hre_gt
    have hre_eq : (((1 + δ : ℝ) : ℂ) + (u : ℂ) * I).re - 1 = δ := by simp
    rw [hre_eq] at hL_le
    have hq_norm : ‖(q : ℂ) ^ (((((1 + δ : ℝ) : ℂ) + (u : ℂ) * I) - (1 + (δ : ℂ))) / 2)‖ = 1 := by
      have hq_posR : (0 : ℝ) < q := by positivity
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hq_posR]
      have h0 : (((((1 + δ : ℝ) : ℂ) + (u : ℂ) * I) - (1 + (δ : ℂ))) / 2).re = 0 := by simp
      rw [h0, Real.rpow_zero]
    have hrad_le : ‖rademacherWeight δ (((1 + δ : ℝ) : ℂ) + (u : ℂ) * I)‖ ≤ M₁ := by
      have h := (hrad (σ := 1 + δ) (t := u) ⟨by linarith, le_rfl⟩).2
      simpa using h
    calc
      ‖H (((1 + δ : ℝ) : ℂ) + (u : ℂ) * I)‖
          = ‖DirichletCharacter.LFunction χ (((1 + δ : ℝ) : ℂ) + (u : ℂ) * I)‖ *
              ‖(q : ℂ) ^ (((((1 + δ : ℝ) : ℂ) + (u : ℂ) * I) - (1 + (δ : ℂ))) / 2)‖ *
              ‖rademacherWeight δ (((1 + δ : ℝ) : ℂ) + (u : ℂ) * I)‖ := by
            simp only [H, norm_mul]
      _ ≤ (1 + 1 / δ) * 1 * M₁ :=
            mul_le_mul (mul_le_mul hL_le hq_norm.le (norm_nonneg _) (by positivity))
              hrad_le (norm_nonneg _) (by positivity)
      _ = (1 + 1 / δ) * M₁ := by ring
      _ ≤ C_H := le_max_left _ _
  have hle_left : ∀ u : ℝ, ‖H (((-δ : ℝ) : ℂ) + (u : ℂ) * I)‖ ≤ C_H := by
    intro u
    let w : ℂ := ((1 + δ : ℝ) : ℂ) - (u : ℂ) * I
    have h1w : 1 - w = ((-δ : ℝ) : ℂ) + (u : ℂ) * I := by
      dsimp only [w]; push_cast; ring
    have hw_re : w.re = 1 + δ := by simp [w]
    have h1w_re : (1 - w).re = -δ := by rw [h1w]; simp
    have hgam2_ne : DirichletCharacter.gammaFactor (star χ) w ≠ 0 := by
      rw [gammaFactor_eq_Gammaℝ]
      refine Complex.Gammaℝ_ne_zero_of_re_pos ?_
      rw [add_re, hw_re, natCast_re]
      positivity
    have hfe := LFunction_one_sub_primitive hprim (Or.inr (by omega)) (Or.inr (by omega)) hgam2_ne
    rw [h1w] at hfe
    have hgam_ratio :
        ‖DirichletCharacter.gammaFactor (star χ) w‖ /
          ‖DirichletCharacter.gammaFactor χ (((-δ : ℝ) : ℂ) + (u : ℂ) * I)‖ ≤
          M_Γ * (|u| + 2) ^ (1 / 2 + δ) := by
      rw [gammaFactor_eq_Gammaℝ, gammaFactor_eq_Gammaℝ, parityExp_star]
      have hpar_le : parityExp χ ≤ 1 := by
        rcases χ.even_or_odd with hev | hodd
        · rw [parityExp_of_even hev]; omega
        · rw [parityExp_of_odd hodd]
      have heq1 : w + (parityExp χ : ℂ) =
          1 + (δ : ℂ) - (u : ℂ) * I + ((parityExp χ : ℕ) : ℂ) := by
        dsimp only [w]; push_cast; ring
      have heq2 : ((-δ : ℝ) : ℂ) + (u : ℂ) * I + (parityExp χ : ℂ) =
          -(δ : ℂ) + (u : ℂ) * I + ((parityExp χ : ℕ) : ℂ) := by
        push_cast; ring
      rw [heq1, heq2]
      exact hgam_rat (parityExp χ) hpar_le u
    have hL_w : ‖DirichletCharacter.LFunction (star χ) w‖ ≤ 1 + 1 / δ := by
      have h := replayedFunctionalEquationNorm_LSeries_le_one_add_inv (star χ) (by rw [hw_re]; linarith)
      rwa [hw_re, add_sub_cancel_left] at h
    have hq_posR : (0 : ℝ) < q := by positivity
    have hq_fe : ‖(q : ℂ) ^ (w - 1 / 2)‖ = (q : ℝ) ^ (1 / 2 + δ) := by
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hq_posR]
      have hre : (w - 1 / 2).re = 1 / 2 + δ := by rw [sub_re, hw_re]; norm_num; ring
      rw [hre]
    have hL_left :
        ‖DirichletCharacter.LFunction χ (((-δ : ℝ) : ℂ) + (u : ℂ) * I)‖ ≤
          M_Γ * (1 + 1 / δ) * (q : ℝ) ^ (1 / 2 + δ) * (|u| + 2) ^ (1 / 2 + δ) := by
      rw [hfe, norm_mul, norm_mul, norm_mul, norm_div, hq_fe, norm_rootNumber_primitive hprim, mul_one]
      calc
        (q : ℝ) ^ (1 / 2 + δ) *
            (‖DirichletCharacter.gammaFactor (star χ) w‖ /
              ‖DirichletCharacter.gammaFactor χ (((-δ : ℝ) : ℂ) + (u : ℂ) * I)‖) *
            ‖DirichletCharacter.LFunction (star χ) w‖
            ≤ (q : ℝ) ^ (1 / 2 + δ) * (M_Γ * (|u| + 2) ^ (1 / 2 + δ)) * (1 + 1 / δ) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hgam_ratio (by positivity))
                hL_w (norm_nonneg _) (by positivity)
        _ = M_Γ * (1 + 1 / δ) * (q : ℝ) ^ (1 / 2 + δ) * (|u| + 2) ^ (1 / 2 + δ) := by ring
    have hq_weight :
        ‖(q : ℂ) ^ (((((-δ : ℝ) : ℂ) + (u : ℂ) * I) - (1 + (δ : ℂ))) / 2)‖ =
          (q : ℝ) ^ (-(1 / 2 + δ)) := by
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hq_posR]
      congr 1; simp; ring
    have hrad_left :
        ‖rademacherWeight δ (((-δ : ℝ) : ℂ) + (u : ℂ) * I)‖ ≤
          M₁ * (|u| + 2) ^ (-(1 / 2 + δ)) := by
      have h := (hrad (σ := -δ) (t := u) ⟨le_rfl, by linarith⟩).2
      convert h using 2
      ring
    have hq_cancel : (q : ℝ) ^ (1 / 2 + δ) * (q : ℝ) ^ (-(1 / 2 + δ)) = 1 := by
      rw [← Real.rpow_add hq_posR, add_neg_cancel, Real.rpow_zero]
    have hu_cancel : (|u| + 2) ^ (1 / 2 + δ) * (|u| + 2) ^ (-(1 / 2 + δ)) = 1 := by
      rw [← Real.rpow_add (by positivity : 0 < |u| + 2), add_neg_cancel, Real.rpow_zero]
    calc
      ‖H (((-δ : ℝ) : ℂ) + (u : ℂ) * I)‖
          = ‖DirichletCharacter.LFunction χ (((-δ : ℝ) : ℂ) + (u : ℂ) * I)‖ *
              ‖(q : ℂ) ^ (((((-δ : ℝ) : ℂ) + (u : ℂ) * I) - (1 + (δ : ℂ))) / 2)‖ *
              ‖rademacherWeight δ (((-δ : ℝ) : ℂ) + (u : ℂ) * I)‖ := by
            simp only [H, norm_mul]
      _ ≤ (M_Γ * (1 + 1 / δ) * (q : ℝ) ^ (1 / 2 + δ) * (|u| + 2) ^ (1 / 2 + δ)) *
              (q : ℝ) ^ (-(1 / 2 + δ)) * (M₁ * (|u| + 2) ^ (-(1 / 2 + δ))) := by
            rw [hq_weight]
            refine mul_le_mul (mul_le_mul_of_nonneg_right hL_left (by positivity))
              hrad_left (norm_nonneg _) (by positivity)
      _ = M_Γ * (1 + 1 / δ) * M₁ *
            ((q : ℝ) ^ (1 / 2 + δ) * (q : ℝ) ^ (-(1 / 2 + δ))) *
            ((|u| + 2) ^ (1 / 2 + δ) * (|u| + 2) ^ (-(1 / 2 + δ))) := by ring
      _ = M_Γ * (1 + 1 / δ) * M₁ := by rw [hq_cancel, hu_cancel]; ring
      _ ≤ C_H := le_max_right _ _
  have hPL := phragmen_lindelof_vertical_strip_of_exp_rpow_le (σ₁ := -δ) (σ₂ := 1 + δ)
    (by linarith) hH_diffCont hA hbound hle_left hle_right
    (z := (σ : ℂ) + (t : ℂ) * I) ⟨by simpa using hσ.1, by simpa using hσ.2⟩
  have hq_posR : (0 : ℝ) < q := by positivity
  have hq_mid :
      ‖(q : ℂ) ^ ((((σ : ℂ) + (t : ℂ) * I) - (1 + (δ : ℂ))) / 2)‖ =
        (q : ℝ) ^ (-((1 - σ) / 2 + δ / 2)) := by
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hq_posR]
    congr 1; simp; ring
  have hrad_mid := (hrad (σ := σ) (t := t) hσ).1
  have hexp_eq : -((1 - σ) / 2 + δ / 2) = (σ - 1 - δ) / 2 := by ring
  rw [← hexp_eq] at hrad_mid
  have hwt_pos : 0 < m₁ * (q : ℝ) ^ (-((1 - σ) / 2 + δ / 2)) *
      (|t| + 2) ^ (-((1 - σ) / 2 + δ / 2)) := by positivity
  have hL_mul :
      ‖DirichletCharacter.LFunction χ ((σ : ℂ) + (t : ℂ) * I)‖ *
          (m₁ * (q : ℝ) ^ (-((1 - σ) / 2 + δ / 2)) * (|t| + 2) ^ (-((1 - σ) / 2 + δ / 2))) ≤
        C_H := by
    calc
      ‖DirichletCharacter.LFunction χ ((σ : ℂ) + (t : ℂ) * I)‖ *
          (m₁ * (q : ℝ) ^ (-((1 - σ) / 2 + δ / 2)) * (|t| + 2) ^ (-((1 - σ) / 2 + δ / 2)))
          = ‖DirichletCharacter.LFunction χ ((σ : ℂ) + (t : ℂ) * I)‖ *
              ((q : ℝ) ^ (-((1 - σ) / 2 + δ / 2)) *
                (m₁ * (|t| + 2) ^ (-((1 - σ) / 2 + δ / 2)))) := by ring
      _ ≤ ‖DirichletCharacter.LFunction χ ((σ : ℂ) + (t : ℂ) * I)‖ *
            ((q : ℝ) ^ (-((1 - σ) / 2 + δ / 2)) *
              ‖rademacherWeight δ ((σ : ℂ) + (t : ℂ) * I)‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrad_mid (by positivity))
            (norm_nonneg _)
      _ = ‖DirichletCharacter.LFunction χ ((σ : ℂ) + (t : ℂ) * I)‖ *
            ‖(q : ℂ) ^ ((((σ : ℂ) + (t : ℂ) * I) - (1 + (δ : ℂ))) / 2)‖ *
            ‖rademacherWeight δ ((σ : ℂ) + (t : ℂ) * I)‖ := by rw [hq_mid]; ring
      _ = ‖H ((σ : ℂ) + (t : ℂ) * I)‖ := by simp only [H, norm_mul]
      _ ≤ C_H := hPL
  have hinv_eq :
      (m₁ * (q : ℝ) ^ (-((1 - σ) / 2 + δ / 2)) * (|t| + 2) ^ (-((1 - σ) / 2 + δ / 2)))⁻¹ =
        (1 / m₁) * ((q : ℝ) * (|t| + 2)) ^ ((1 - σ) / 2 + δ / 2) := by
    rw [Real.mul_rpow hq_posR.le (by positivity), Real.rpow_neg hq_posR.le,
      Real.rpow_neg (by positivity : (0 : ℝ) ≤ |t| + 2)]
    field_simp [hm₁_pos.ne']
  calc
    ‖DirichletCharacter.LFunction χ ((σ : ℂ) + (t : ℂ) * I)‖
        ≤ C_H / (m₁ * (q : ℝ) ^ (-((1 - σ) / 2 + δ / 2)) * (|t| + 2) ^ (-((1 - σ) / 2 + δ / 2))) :=
          (le_div_iff₀ hwt_pos).mpr hL_mul
    _ = C_H * (m₁ * (q : ℝ) ^ (-((1 - σ) / 2 + δ / 2)) * (|t| + 2) ^ (-((1 - σ) / 2 + δ / 2)))⁻¹ :=
          div_eq_mul_inv _ _
    _ = (C_H / m₁) * ((q : ℝ) * (|t| + 2)) ^ ((1 - σ) / 2 + δ / 2) := by
          rw [hinv_eq]; ring

theorem norm_LFunction_ne_one_convexity_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {q : ℕ} [NeZero q], 2 ≤ q → ∀ {χ : DirichletCharacter ℂ q}, χ ≠ 1 →
        ∀ {σ t : ℝ}, σ ∈ Set.Icc (0 : ℝ) 1 →
          ‖DirichletCharacter.LFunction χ ((σ : ℂ) + (t : ℂ) * I)‖ ≤
            C * ((q : ℝ) * (|t| + 2)) ^ ((1 - σ) / 2 + ε) := by
  let δ := min (ε / 2) (1 / 4)
  have hδ0 : 0 < δ := lt_min (half_pos hε) (by norm_num)
  have hδ1 : δ ≤ 1 / 4 := min_le_right _ _
  have hδ_le_ε : δ ≤ ε / 2 := min_le_left _ _
  let η := δ / 2
  have hη : 0 < η := half_pos hδ0
  obtain ⟨C₀, hC₀_pos, hprim⟩ := norm_LFunction_primitive_convexity_bound hδ0 hδ1
  let K : ℝ := (2 : ℝ) ^ (Nat.ceil ((2 : ℝ) ^ (1 / η)))
  refine ⟨C₀ * K, by positivity, ?_⟩
  intro q _ hq χ hχ σ t hσ
  let d := χ.conductor
  have hd_pos : 0 < d := Nat.pos_of_ne_zero χ.conductor_ne_zero
  have : NeZero d := ⟨hd_pos.ne'⟩
  have hd_dvd : d ∣ q := χ.conductor_dvd_level
  have hd_le_q : d ≤ q := Nat.le_of_dvd (by omega) hd_dvd
  have hd2 : 2 ≤ d := by
    by_contra hlt
    have hd1 : d = 1 := by omega
    exact hχ (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr hd1)
  let χs := χ.primitiveCharacter
  have hχs_prim : χs.IsPrimitive := χ.primitiveCharacter_isPrimitive
  have hχs_ne1 : χs ≠ 1 := by
    intro h1
    have hc : χs.conductor = 1 := h1 ▸ DirichletCharacter.conductor_one
    have hp : χs.conductor = d := hχs_prim
    omega
  have hchg := DirichletCharacter.LFunction_changeLevel hd_dvd χs
    (s := (σ : ℂ) + (t : ℂ) * I) (Or.inl hχs_ne1)
  rw [χ.changeLevel_primitiveCharacter] at hchg
  have hprod_le : ‖∏ p ∈ q.primeFactors, (1 - χs p * (p : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I)))‖ ≤
      (2 : ℝ) ^ q.primeFactors.card :=
    replayedFunctionalEquationProd_euler_factor_norm_le q (fun p ↦ χs p) (fun p ↦ χs.norm_le_one _) hσ.1
  have htwo_le := replayedFunctionalEquationProd_two_le_rpow hη q (by omega)
  have hprim_bd := hprim hd2 hχs_prim (σ := σ) (t := t) ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
  have hd_rpow : ((d : ℝ) * (|t| + 2)) ^ ((1 - σ) / 2 + δ / 2) ≤
      ((q : ℝ) * (|t| + 2)) ^ ((1 - σ) / 2 + δ / 2) :=
    Real.rpow_le_rpow (by positivity)
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd_le_q) (by positivity))
      (by linarith [hσ.2])
  have hq_η : (q : ℝ) ^ η ≤ ((q : ℝ) * (|t| + 2)) ^ η :=
    Real.rpow_le_rpow (by positivity)
      (le_mul_of_one_le_right (by positivity) (by linarith [abs_nonneg t])) hη.le
  have hexp_sum : ((q : ℝ) * (|t| + 2)) ^ ((1 - σ) / 2 + δ / 2) * ((q : ℝ) * (|t| + 2)) ^ η =
      ((q : ℝ) * (|t| + 2)) ^ ((1 - σ) / 2 + δ) := by
    rw [← Real.rpow_add (by positivity)]
    congr 1; dsimp only [η]; ring
  have hexp_le : ((q : ℝ) * (|t| + 2)) ^ ((1 - σ) / 2 + δ) ≤
      ((q : ℝ) * (|t| + 2)) ^ ((1 - σ) / 2 + ε) := by
    refine Real.rpow_le_rpow_of_exponent_le ?_ (by linarith)
    have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
    nlinarith [abs_nonneg t]
  rw [hchg, norm_mul]
  calc
    ‖DirichletCharacter.LFunction χs ((σ : ℂ) + (t : ℂ) * I)‖ *
        ‖∏ p ∈ q.primeFactors, (1 - χs p * (p : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I)))‖
        ≤ (C₀ * ((d : ℝ) * (|t| + 2)) ^ ((1 - σ) / 2 + δ / 2)) * (K * (q : ℝ) ^ η) :=
          mul_le_mul hprim_bd (hprod_le.trans htwo_le) (norm_nonneg _) (by positivity)
    _ ≤ (C₀ * ((q : ℝ) * (|t| + 2)) ^ ((1 - σ) / 2 + δ / 2)) * (K * ((q : ℝ) * (|t| + 2)) ^ η) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hd_rpow hC₀_pos.le)
            (mul_le_mul_of_nonneg_left hq_η (by positivity)) (by positivity) (by positivity)
    _ = C₀ * K * (((q : ℝ) * (|t| + 2)) ^ ((1 - σ) / 2 + δ / 2) * ((q : ℝ) * (|t| + 2)) ^ η) := by
          ring
    _ = C₀ * K * ((q : ℝ) * (|t| + 2)) ^ ((1 - σ) / 2 + δ) := by rw [hexp_sum]
    _ ≤ C₀ * K * ((q : ℝ) * (|t| + 2)) ^ ((1 - σ) / 2 + ε) :=
          mul_le_mul_of_nonneg_left hexp_le (by positivity)

theorem norm_riemannZeta_convexity_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {σ t : ℝ}, σ ∈ Set.Icc (0 : ℝ) 1 → 1 ≤ |t| →
        ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖ ≤ C * (|t| + 2) ^ ((1 - σ) / 2 + ε) := by
  let δ := min ε (1 / 4)
  have hδ0 : 0 < δ := lt_min hε (by norm_num)
  have hδ1 : δ ≤ 1 / 4 := min_le_right _ _
  have hδ_le : δ ≤ ε := min_le_left _ _
  obtain ⟨m₁, M₁, hm₁_pos, hrad⟩ := norm_rademacherWeight_strip_bounds hδ0 hδ1
  obtain ⟨M_Γ, hM_Γ_pos, hgam_rat⟩ := gammaFactor_funcEq_ratio_bound hδ0 hδ1
  have hM₁_pos : 0 < M₁ := by
    have h := hrad (σ := 0) (t := 0) ⟨by linarith, by linarith⟩
    have h0 : 0 < m₁ * (|(0 : ℝ)| + 2) ^ ((0 - 1 - δ) / 2) := by positivity
    exact pos_of_mul_pos_left (h0.trans_le (h.1.trans h.2)) (by positivity)
  let H : ℂ → ℂ := fun s ↦ (riemannZeta₁ s / (s + 3)) * rademacherWeight δ s
  have hH_diff_open : DifferentiableOn ℂ H {s : ℂ | -1 < s.re ∧ s.re < 2} := by
    have hz1 : DifferentiableOn ℂ riemannZeta₁ {s : ℂ | -1 < s.re ∧ s.re < 2} :=
      differentiable_riemannZeta₁.differentiableOn
    have hden : ∀ s ∈ ({s : ℂ | -1 < s.re ∧ s.re < 2} : Set ℂ), s + 3 ≠ 0 := by
      intro s hs h0
      have := congrArg Complex.re h0
      simp at this
      linarith [hs.1]
    have hdiv : DifferentiableOn ℂ (fun s ↦ riemannZeta₁ s / (s + 3))
        {s : ℂ | -1 < s.re ∧ s.re < 2} :=
      hz1.div (differentiable_id.add_const 3).differentiableOn hden
    exact hdiv.mul (rademacherWeight_differentiableOn hδ0 hδ1)
  have hsub_open : verticalStripOpen (-δ) (1 + δ) ⊆ {s : ℂ | -1 < s.re ∧ s.re < 2} := by
    intro z hz; constructor <;> linarith [hz.1, hz.2]
  have hsub_closed : verticalStripClosed (-δ) (1 + δ) ⊆ {s : ℂ | -1 < s.re ∧ s.re < 2} := by
    intro z hz; constructor <;> linarith [hz.1, hz.2]
  have hclosed : IsClosed (verticalStripClosed (-δ) (1 + δ)) :=
    isClosed_Icc.preimage Complex.continuous_re
  have hclos_sub : closure (verticalStripOpen (-δ) (1 + δ)) ⊆ {s : ℂ | -1 < s.re ∧ s.re < 2} :=
    (hclosed.closure_subset_iff.mpr fun _ hz ↦ Set.Ioo_subset_Icc_self hz).trans hsub_closed
  have hH_diffCont : DiffContOnCl ℂ H (verticalStripOpen (-δ) (1 + δ)) :=
    ⟨hH_diff_open.mono hsub_open, hH_diff_open.continuousOn.mono hclos_sub⟩
  have hbound : ∀ z ∈ verticalStripOpen (-δ) (1 + δ),
      ‖H z‖ ≤ (10 * M₁) * Real.exp (3 * (|z.im| + 2) ^ (1 : ℝ)) := by
    intro z hz
    have hpoly := norm_riemannZeta₁_strip_poly_le
      (by linarith [hz.1] : -(1 / 2 : ℝ) ≤ z.re) (by linarith [hz.2] : z.re ≤ 2)
    have hz3_ge1 : 1 ≤ ‖z + 3‖ := by
      have hre : 1 ≤ (z + 3).re := by simp; linarith [hz.1]
      exact hre.trans (Complex.re_le_norm _)
    have hdiv_le : ‖riemannZeta₁ z / (z + 3)‖ ≤ ‖riemannZeta₁ z‖ := by
      rw [norm_div]
      exact div_le_self (norm_nonneg _) hz3_ge1
    have hz_mem : z.re ∈ Set.Icc (-δ) (1 + δ) := ⟨hz.1.le, hz.2.le⟩
    have hrad_hi : ‖rademacherWeight δ z‖ ≤ M₁ := by
      have hz_split : z = (z.re : ℂ) + (z.im : ℂ) * I := (Complex.re_add_im z).symm
      rw [hz_split]
      have h := (hrad (σ := z.re) (t := z.im) hz_mem).2
      have hrpow1 : (|z.im| + 2) ^ ((z.re - 1 - δ) / 2) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by linarith [abs_nonneg z.im]) (by linarith [hz.2])
      calc
        ‖rademacherWeight δ ((z.re : ℂ) + (z.im : ℂ) * I)‖
            ≤ M₁ * (|z.im| + 2) ^ ((z.re - 1 - δ) / 2) := h
        _ ≤ M₁ * 1 := mul_le_mul_of_nonneg_left hrpow1 hM₁_pos.le
        _ = M₁ := mul_one _
    have hexp3 : (|z.im| + 2) ^ (3 : ℕ) ≤ Real.exp (3 * (|z.im| + 2) ^ (1 : ℝ)) := by
      simpa using replayedFunctionalEquationRpow_le_exp_of_nonneg (x := |z.im| + 2) (B := 3)
        (by linarith [abs_nonneg z.im]) (by norm_num)
    calc
      ‖H z‖ = ‖riemannZeta₁ z / (z + 3)‖ * ‖rademacherWeight δ z‖ := by simp only [H, norm_mul]
      _ ≤ (10 * (|z.im| + 2) ^ 3) * M₁ := mul_le_mul (hdiv_le.trans hpoly) hrad_hi (norm_nonneg _) (by positivity)
      _ ≤ (10 * M₁) * Real.exp (3 * (|z.im| + 2) ^ (1 : ℝ)) := by
          nlinarith [hexp3, show 0 ≤ 10 * M₁ by positivity]
  let C_H : ℝ := max ((1 + 1 / δ) * M₁) (M_Γ * (1 + 1 / δ) * M₁)
  have hC_H_pos : 0 < C_H := by positivity
  have hratio_edge : ∀ {s : ℂ}, -δ ≤ s.re → s.re ≤ 1 + δ → ‖(s - 1) / (s + 3)‖ ≤ 1 := by
    intro s hs_lo hs_hi
    rw [norm_div, div_le_one (norm_pos_iff.mpr (by
      intro h0; have := congrArg Complex.re h0; simp at this; linarith))]
    have hsq : ‖s - 1‖ ^ 2 ≤ ‖s + 3‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
        Complex.normSq_apply, Complex.normSq_apply]
      have hre1 : (s - 1).re = s.re - 1 := by simp
      have him1 : (s - 1).im = s.im := by simp
      have hre2 : (s + 3).re = s.re + 3 := by simp
      have him2 : (s + 3).im = s.im := by simp
      rw [hre1, him1, hre2, him2]
      nlinarith
    exact le_of_sq_le_sq hsq (norm_nonneg _)
  have hle_right : ∀ u : ℝ, ‖H (((1 + δ : ℝ) : ℂ) + (u : ℂ) * I)‖ ≤ C_H := by
    intro u
    let s : ℂ := ((1 + δ : ℝ) : ℂ) + (u : ℂ) * I
    have hs_ne1 : s ≠ 1 := by
      intro h0; have := congrArg Complex.re h0; simp [s] at this; linarith
    have hs_eq : riemannZeta₁ s / (s + 3) = ((s - 1) / (s + 3)) * riemannZeta s := by
      rw [riemannZeta_eq_inv_sub_mul hs_ne1]
      field_simp [sub_ne_zero.mpr hs_ne1]
    have hZ_le := replayedFunctionalEquationNorm_riemannZeta_le_one_add_inv (s := s) (by simp [s]; linarith)
    have hre_eq : s.re - 1 = δ := by simp [s]
    rw [hre_eq] at hZ_le
    have hrad_le : ‖rademacherWeight δ s‖ ≤ M₁ := by
      have h := (hrad (σ := 1 + δ) (t := u) ⟨by linarith, le_rfl⟩).2
      simpa [s] using h
    calc
      ‖H s‖ = ‖(s - 1) / (s + 3)‖ * ‖riemannZeta s‖ * ‖rademacherWeight δ s‖ := by
            simp only [H, hs_eq, norm_mul]
      _ ≤ 1 * (1 + 1 / δ) * M₁ :=
            mul_le_mul (mul_le_mul (hratio_edge (by simp [s]; linarith) (by simp [s]))
              hZ_le (norm_nonneg _) zero_le_one) hrad_le (norm_nonneg _) (by positivity)
      _ = (1 + 1 / δ) * M₁ := by ring
      _ ≤ C_H := le_max_left _ _
  have hle_left : ∀ u : ℝ, ‖H (((-δ : ℝ) : ℂ) + (u : ℂ) * I)‖ ≤ C_H := by
    intro u
    let s : ℂ := ((-δ : ℝ) : ℂ) + (u : ℂ) * I
    have hs_ne1 : s ≠ 1 := by
      intro h0; have := congrArg Complex.re h0; simp [s] at this; linarith
    have hs_ne0 : s ≠ 0 := by
      intro h0; have := congrArg Complex.re h0; simp [s] at this; linarith
    have h1s_ne0 : 1 - s ≠ 0 := by
      intro h0; have := congrArg Complex.re h0; simp [s] at this; linarith
    have hs_eq : riemannZeta₁ s / (s + 3) = ((s - 1) / (s + 3)) * riemannZeta s := by
      rw [riemannZeta_eq_inv_sub_mul hs_ne1]
      field_simp [sub_ne_zero.mpr hs_ne1]
    have hgam_ne : Complex.Gammaℝ s ≠ 0 := by
      intro h0
      rw [Complex.Gammaℝ_eq_zero_iff] at h0
      rcases h0 with ⟨n, hn⟩
      have hre := congrArg Complex.re hn
      simp [s] at hre
      rcases Nat.eq_zero_or_pos n with rfl | hn_pos
      · simp at hre; linarith
      · have : (1 : ℝ) ≤ n := by exact_mod_cast hn_pos
        linarith
    have hfe_zeta : riemannZeta s =
        (Complex.Gammaℝ (1 - s) / Complex.Gammaℝ s) * riemannZeta (1 - s) := by
      have h1 : completedRiemannZeta s = riemannZeta s * Complex.Gammaℝ s := by
        have h := DirichletCharacter.LFunction_eq_completed_div_gammaFactor
          (1 : DirichletCharacter ℂ 1) s (Or.inl hs_ne0)
        rw [DirichletCharacter.LFunction_modOne_eq, DirichletCharacter.completedLFunction_modOne_eq,
          DirichletCharacter.even_one.gammaFactor_def] at h
        rw [h, div_mul_cancel₀ _ hgam_ne]
      have h2 : completedRiemannZeta (1 - s) = riemannZeta (1 - s) * Complex.Gammaℝ (1 - s) := by
        have h := DirichletCharacter.LFunction_eq_completed_div_gammaFactor
          (1 : DirichletCharacter ℂ 1) (1 - s) (Or.inl h1s_ne0)
        rw [DirichletCharacter.LFunction_modOne_eq, DirichletCharacter.completedLFunction_modOne_eq,
          DirichletCharacter.even_one.gammaFactor_def] at h
        have hg1s : Complex.Gammaℝ (1 - s) ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos (by simp [s]; linarith)
        rw [h, div_mul_cancel₀ _ hg1s]
      have hcomp : completedRiemannZeta s = completedRiemannZeta (1 - s) :=
        (completedRiemannZeta_one_sub s).symm
      rw [h1, h2] at hcomp
      rw [div_mul_eq_mul_div, eq_div_iff hgam_ne]
      exact hcomp.trans (mul_comm _ _)
    have hgam_ratio : ‖Complex.Gammaℝ (1 - s)‖ / ‖Complex.Gammaℝ s‖ ≤
        M_Γ * (|u| + 2) ^ (1 / 2 + δ) := by
      have heq1 : 1 - s = 1 + (δ : ℂ) - (u : ℂ) * I + ((0 : ℕ) : ℂ) := by
        dsimp only [s]; push_cast; ring
      have heq2 : s = -(δ : ℂ) + (u : ℂ) * I + ((0 : ℕ) : ℂ) := by
        dsimp only [s]; push_cast; ring
      rw [heq1, heq2]
      exact hgam_rat 0 (by omega) u
    have hZ_1s : ‖riemannZeta (1 - s)‖ ≤ 1 + 1 / δ := by
      have h := replayedFunctionalEquationNorm_riemannZeta_le_one_add_inv (s := 1 - s) (by simp [s]; linarith)
      have hre_eq : (1 - s).re - 1 = δ := by simp [s]
      rwa [hre_eq] at h
    have hrad_le : ‖rademacherWeight δ s‖ ≤ M₁ * (|u| + 2) ^ (-(1 / 2 + δ)) := by
      have h := (hrad (σ := -δ) (t := u) ⟨le_rfl, by linarith⟩).2
      convert h using 2
      ring
    have hu_cancel : (|u| + 2) ^ (1 / 2 + δ) * (|u| + 2) ^ (-(1 / 2 + δ)) = 1 := by
      rw [← Real.rpow_add (by positivity : 0 < |u| + 2), add_neg_cancel, Real.rpow_zero]
    calc
      ‖H s‖ = ‖(s - 1) / (s + 3)‖ * (‖Complex.Gammaℝ (1 - s)‖ / ‖Complex.Gammaℝ s‖ *
            ‖riemannZeta (1 - s)‖) * ‖rademacherWeight δ s‖ := by
            simp only [H, hs_eq, hfe_zeta, norm_mul, norm_div]
      _ ≤ 1 * (M_Γ * (|u| + 2) ^ (1 / 2 + δ) * (1 + 1 / δ)) *
            (M₁ * (|u| + 2) ^ (-(1 / 2 + δ))) :=
          mul_le_mul (mul_le_mul (hratio_edge (by simp [s]) (by simp [s]; linarith))
            (mul_le_mul hgam_ratio hZ_1s (norm_nonneg _) (by positivity))
            (by positivity) zero_le_one) hrad_le (norm_nonneg _) (by positivity)
      _ = M_Γ * (1 + 1 / δ) * M₁ * ((|u| + 2) ^ (1 / 2 + δ) * (|u| + 2) ^ (-(1 / 2 + δ))) := by
          ring
      _ = M_Γ * (1 + 1 / δ) * M₁ := by rw [hu_cancel, mul_one]
      _ ≤ C_H := le_max_right _ _
  refine ⟨5 * C_H / m₁, by positivity, ?_⟩
  intro σ t hσ ht
  let s : ℂ := (σ : ℂ) + (t : ℂ) * I
  have hPL := phragmen_lindelof_vertical_strip_of_exp_rpow_le (σ₁ := -δ) (σ₂ := 1 + δ)
    (by linarith) hH_diffCont (by positivity) hbound hle_left hle_right
    (z := s) ⟨by simpa [s] using by linarith [hσ.1], by simpa [s] using by linarith [hσ.2]⟩
  have hs_ne1 : s ≠ 1 := by
    intro h0
    have him := congrArg Complex.im h0
    simp [s] at him
    norm_num [him] at ht
  have hs3_ne0 : s + 3 ≠ 0 := by
    intro h0; have := congrArg Complex.re h0; simp [s] at this; linarith [hσ.1]
  have hs_inv : ‖(s + 3) / (s - 1)‖ ≤ 5 := by
    have hsm1_ge : 1 ≤ ‖s - 1‖ := by
      have him : |(s - 1).im| = |t| := by simp [s]
      exact ht.trans (him ▸ Complex.abs_im_le_norm (s - 1))
    have hdiv_eq : (s + 3) / (s - 1) = 1 + 4 / (s - 1) := by
      have hne := sub_ne_zero.mpr hs_ne1
      field_simp [hne]
      ring
    rw [hdiv_eq]
    calc
      ‖1 + 4 / (s - 1)‖ ≤ ‖(1 : ℂ)‖ + ‖(4 : ℂ) / (s - 1)‖ := norm_add_le _ _
      _ = 1 + 4 / ‖s - 1‖ := by rw [norm_one, norm_div, Complex.norm_ofNat]
      _ ≤ 1 + 4 / 1 := add_le_add le_rfl (div_le_div_of_nonneg_left (by norm_num) zero_lt_one hsm1_ge)
      _ = 5 := by norm_num
  have hzeta_eq : riemannZeta s = ((s + 3) / (s - 1)) * (riemannZeta₁ s / (s + 3)) := by
    rw [riemannZeta_eq_inv_sub_mul hs_ne1]
    field_simp [sub_ne_zero.mpr hs_ne1, hs3_ne0]
  have hrad_mid := (hrad (σ := σ) (t := t) ⟨by linarith [hσ.1, hδ0], by linarith [hσ.2, hδ0]⟩).1
  have hexp_eq : -((1 - σ) / 2 + δ / 2) = (σ - 1 - δ) / 2 := by ring
  rw [← hexp_eq] at hrad_mid
  have hdiv_mid : ‖riemannZeta₁ s / (s + 3)‖ ≤ (C_H / m₁) * (|t| + 2) ^ ((1 - σ) / 2 + δ / 2) := by
    have hden_pos : 0 < m₁ * (|t| + 2) ^ (-((1 - σ) / 2 + δ / 2)) := by positivity
    have hprod : ‖riemannZeta₁ s / (s + 3)‖ * (m₁ * (|t| + 2) ^ (-((1 - σ) / 2 + δ / 2))) ≤ C_H := by
      calc
        ‖riemannZeta₁ s / (s + 3)‖ * (m₁ * (|t| + 2) ^ (-((1 - σ) / 2 + δ / 2)))
            ≤ ‖riemannZeta₁ s / (s + 3)‖ * ‖rademacherWeight δ s‖ :=
              mul_le_mul_of_nonneg_left hrad_mid (norm_nonneg _)
        _ = ‖H s‖ := (norm_mul _ _).symm
        _ ≤ C_H := hPL
    have hdiv := (le_div_iff₀ hden_pos).mpr hprod
    have hinv_eq : (m₁ * (|t| + 2) ^ (-((1 - σ) / 2 + δ / 2)))⁻¹ =
        (1 / m₁) * (|t| + 2) ^ ((1 - σ) / 2 + δ / 2) := by
      rw [Real.rpow_neg (by positivity : (0 : ℝ) ≤ |t| + 2)]
      field_simp [hm₁_pos.ne']
    rw [div_eq_mul_inv C_H, hinv_eq] at hdiv
    exact hdiv.trans_eq (by ring)
  have hexp_le : (|t| + 2) ^ ((1 - σ) / 2 + δ / 2) ≤ (|t| + 2) ^ ((1 - σ) / 2 + ε) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg t]) (by linarith)
  calc
    ‖riemannZeta s‖ = ‖(s + 3) / (s - 1)‖ * ‖riemannZeta₁ s / (s + 3)‖ := by
          rw [hzeta_eq, norm_mul]
    _ ≤ 5 * ((C_H / m₁) * (|t| + 2) ^ ((1 - σ) / 2 + δ / 2)) :=
          mul_le_mul hs_inv hdiv_mid (norm_nonneg _) (by positivity)
    _ ≤ (5 * C_H / m₁) * (|t| + 2) ^ ((1 - σ) / 2 + ε) := by
          have := mul_le_mul_of_nonneg_left hexp_le (by positivity : 0 ≤ 5 * C_H / m₁)
          linarith [show 5 * ((C_H / m₁) * (|t| + 2) ^ ((1 - σ) / 2 + δ / 2)) =
            (5 * C_H / m₁) * (|t| + 2) ^ ((1 - σ) / 2 + δ / 2) by ring]

theorem norm_LFunction_convexity_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {σ t : ℝ},
        σ ∈ Set.Icc (0 : ℝ) 1 → (χ ≠ 1 ∨ 1 ≤ |t|) →
          ‖DirichletCharacter.LFunction χ ((σ : ℂ) + (t : ℂ) * I)‖ ≤
            C * ((q : ℝ) * (|t| + 2)) ^ ((1 - σ) / 2 + ε) := by
  obtain ⟨C₁, hC₁_pos, hne1⟩ := norm_LFunction_ne_one_convexity_bound hε
  obtain ⟨C₂, hC₂_pos, hzeta⟩ := norm_riemannZeta_convexity_bound (half_pos hε)
  let K : ℝ := (2 : ℝ) ^ (Nat.ceil ((2 : ℝ) ^ (1 / (ε / 2))))
  refine ⟨max C₁ (C₂ * K), by positivity, ?_⟩
  intro q _ χ σ t hσ hχt
  by_cases hχ : χ = 1
  · subst hχ
    have ht : 1 ≤ |t| := hχt.resolve_left (not_not.mpr rfl)
    have hs_ne1 : ((σ : ℂ) + (t : ℂ) * I) ≠ 1 := by
      intro h0
      have him := congrArg Complex.im h0
      simp at him
      norm_num [him] at ht
    rw [LFunction_one_eq_mul_riemannZeta hs_ne1, norm_mul]
    have hprod_le :
        ‖∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I)))‖ ≤
          (2 : ℝ) ^ q.primeFactors.card := by
      simpa using replayedFunctionalEquationProd_euler_factor_norm_le q (fun _ ↦ (1 : ℂ)) (fun _ ↦ by rw [norm_one]) hσ.1
    have htwo_le := replayedFunctionalEquationProd_two_le_rpow (half_pos hε) q (NeZero.pos q)
    have hzeta_bd := hzeta hσ ht
    have hq_posR : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
    have hq_rpow : (q : ℝ) ^ (ε / 2) ≤ (q : ℝ) ^ ((1 - σ) / 2 + ε) :=
      Real.rpow_le_rpow_of_exponent_le hq1 (by linarith [hσ.2])
    have ht_rpow : (|t| + 2) ^ ((1 - σ) / 2 + ε / 2) ≤ (|t| + 2) ^ ((1 - σ) / 2 + ε) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg t]) (by linarith)
    calc
      ‖∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I)))‖ *
          ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖
          ≤ (K * (q : ℝ) ^ (ε / 2)) * (C₂ * (|t| + 2) ^ ((1 - σ) / 2 + ε / 2)) :=
            mul_le_mul (hprod_le.trans htwo_le) hzeta_bd (norm_nonneg _) (by positivity)
      _ ≤ (K * (q : ℝ) ^ ((1 - σ) / 2 + ε)) * (C₂ * (|t| + 2) ^ ((1 - σ) / 2 + ε)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hq_rpow (by positivity))
              (mul_le_mul_of_nonneg_left ht_rpow hC₂_pos.le) (by positivity) (by positivity)
      _ = (C₂ * K) * ((q : ℝ) * (|t| + 2)) ^ ((1 - σ) / 2 + ε) := by
            rw [Real.mul_rpow hq_posR.le (by positivity)]
            ring
      _ ≤ max C₁ (C₂ * K) * ((q : ℝ) * (|t| + 2)) ^ ((1 - σ) / 2 + ε) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  · have hq2 : 2 ≤ q := by
      rcases Nat.lt_trichotomy q 2 with hq1 | hq2 | hq2
      · have hq_eq : q = 1 := by have := NeZero.pos q; omega
        subst hq_eq
        exact absurd (DirichletCharacter.level_one χ) hχ
      · omega
      · omega
    exact (hne1 hq2 hχ hσ).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))

end ConvexityStripBounds

section ValueAtOneBound

theorem norm_LFunction_one_le_log_add_one {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) :
    ‖DirichletCharacter.LFunction χ 1‖ ≤ Real.log (q : ℝ) + 1 := by
  have h1 := LFunction_eq_mul_integral_of_zero_lt_re hχ (s := (1 : ℂ)) (by simp)
  rw [h1, one_mul]
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hq_pos : (0 : ℝ) < q := by positivity
  let g : ℝ → ℂ := fun t ↦ replayedFunctionalEquationPartialCharSum χ ⌊t⌋₊ * (t : ℂ) ^ (-(1 : ℂ) - 1)
  have hg_meas : Measurable g :=
    ((measurable_from_top (f := fun n : ℕ ↦ replayedFunctionalEquationPartialCharSum χ n)).comp Nat.measurable_floor).mul
      (Complex.continuous_ofReal.measurable.pow_const (-(1 : ℂ) - 1))
  have hg_int_Ioi1 : IntegrableOn g (Set.Ioi (1 : ℝ)) := by
    refine (integrableOn_Ioi_rpow_of_lt (a := -2) (by norm_num) zero_lt_one).const_mul (q : ℝ)
      |>.mono' hg_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := lt_trans zero_lt_one ht
    dsimp only [g]
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
    simp only [sub_re, neg_re, one_re]
    have hre : (-(1 : ℝ) - 1) = (-2 : ℝ) := by norm_num
    rw [hre]
    exact mul_le_mul_of_nonneg_right (replayedFunctionalEquationNorm_partialCharSum_le hχ _) (Real.rpow_nonneg ht0.le _)
  have hsplit_set : Set.Ioi (1 : ℝ) = Set.Ioc (1 : ℝ) (q : ℝ) ∪ Set.Ioi (q : ℝ) := by
    ext t
    simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
    constructor
    · intro ht
      rcases le_or_gt t q with htq | hqt
      · exact Or.inl ⟨ht, htq⟩
      · exact Or.inr hqt
    · rintro (⟨ht, _⟩ | hqt)
      · exact ht
      · exact lt_of_le_of_lt hq1 hqt
  have hint_left : IntegrableOn g (Set.Ioc (1 : ℝ) (q : ℝ)) :=
    hg_int_Ioi1.mono_set Set.Ioc_subset_Ioi_self
  have hint_right : IntegrableOn g (Set.Ioi (q : ℝ)) :=
    hg_int_Ioi1.mono_set (Set.Ioi_subset_Ioi hq1)
  have hsplit_int :
      ∫ t in Set.Ioi (1 : ℝ), g t =
        (∫ t in Set.Ioc (1 : ℝ) (q : ℝ), g t) + ∫ t in Set.Ioi (q : ℝ), g t := by
    rw [hsplit_set]
    exact MeasureTheory.setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      hint_left hint_right
  have hnorm_left : ‖∫ t in Set.Ioc (1 : ℝ) (q : ℝ), g t‖ ≤ Real.log (q : ℝ) := by
    have hinv_int : IntegrableOn (fun t : ℝ ↦ t⁻¹) (Set.Ioc (1 : ℝ) (q : ℝ)) := by
      have hc : ContinuousOn (fun t : ℝ ↦ t⁻¹) (Set.Icc (1 : ℝ) (q : ℝ)) :=
        continuousOn_inv₀.mono fun t ht ↦ (lt_of_lt_of_le zero_lt_one ht.1).ne'
      exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hq1).mp (hc.intervalIntegrable_of_Icc hq1))
    calc
      ‖∫ t in Set.Ioc (1 : ℝ) (q : ℝ), g t‖
          ≤ ∫ t in Set.Ioc (1 : ℝ) (q : ℝ), ‖g t‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ t in Set.Ioc (1 : ℝ) (q : ℝ), t⁻¹ := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
            hinv_int ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          have ht0 : 0 < t := lt_trans zero_lt_one ht.1
          dsimp only [g]
          rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
          simp only [sub_re, neg_re, one_re]
          have hre : (-(1 : ℝ) - 1) = (-2 : ℝ) := by norm_num
          rw [hre]
          calc
            ‖replayedFunctionalEquationPartialCharSum χ ⌊t⌋₊‖ * t ^ (-2 : ℝ)
                ≤ t * t ^ (-2 : ℝ) :=
                  mul_le_mul_of_nonneg_right (replayedFunctionalEquationNorm_partialCharSum_le_real χ ht0.le)
                    (Real.rpow_nonneg ht0.le _)
            _ = t⁻¹ := by
                  rw [show (-2 : ℝ) = (-1 : ℝ) + (-1 : ℝ) by norm_num, Real.rpow_add ht0,
                    Real.rpow_neg_one]
                  field_simp [ht0.ne']
      _ = ∫ t in (1 : ℝ)..(q : ℝ), t⁻¹ := (intervalIntegral.integral_of_le hq1).symm
      _ = Real.log ((q : ℝ) / 1) := integral_inv_of_pos zero_lt_one hq_pos
      _ = Real.log (q : ℝ) := by simp
  have hnorm_right : ‖∫ t in Set.Ioi (q : ℝ), g t‖ ≤ 1 := by
    have hrpow_int : IntegrableOn (fun t : ℝ ↦ (q : ℝ) * t ^ (-2 : ℝ)) (Set.Ioi (q : ℝ)) :=
      (integrableOn_Ioi_rpow_of_lt (a := -2) (by norm_num) hq_pos).const_mul (q : ℝ)
    calc
      ‖∫ t in Set.Ioi (q : ℝ), g t‖
          ≤ ∫ t in Set.Ioi (q : ℝ), ‖g t‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ t in Set.Ioi (q : ℝ), (q : ℝ) * t ^ (-2 : ℝ) := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
            hrpow_int ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          have ht0 : 0 < t := lt_trans hq_pos ht
          dsimp only [g]
          rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
          simp only [sub_re, neg_re, one_re]
          have hre : (-(1 : ℝ) - 1) = (-2 : ℝ) := by norm_num
          rw [hre]
          exact mul_le_mul_of_nonneg_right (replayedFunctionalEquationNorm_partialCharSum_le hχ _) (Real.rpow_nonneg ht0.le _)
      _ = (q : ℝ) * ∫ t in Set.Ioi (q : ℝ), t ^ (-2 : ℝ) := integral_const_mul _ _
      _ = (q : ℝ) * (-(q : ℝ) ^ (-2 + 1 : ℝ) / (-2 + 1 : ℝ)) := by
          rw [integral_Ioi_rpow_of_lt (by norm_num) hq_pos]
      _ = 1 := by
          rw [show (-2 + 1 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
          field_simp [hq_pos.ne']
  rw [hsplit_int]
  exact (norm_add_le _ _).trans (add_le_add hnorm_left hnorm_right)

theorem norm_LFunction_one_le {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) :
    ‖DirichletCharacter.LFunction χ 1‖ ≤ 2 * Real.log ((q : ℝ) + 2) := by
  have hq2 : 2 ≤ q := by
    rcases Nat.lt_trichotomy q 2 with hq1 | hq2 | hq2
    · have hq_eq : q = 1 := by have := NeZero.pos q; omega
      subst hq_eq
      exact absurd (DirichletCharacter.level_one χ) hχ
    · omega
    · omega
  have hlog_q : Real.log (q : ℝ) ≤ Real.log ((q : ℝ) + 2) :=
    Real.log_le_log (Nat.cast_pos.mpr (NeZero.pos q)) (by linarith)
  have h1_le_log : 1 ≤ Real.log ((q : ℝ) + 2) := by
    have hexp : Real.exp 1 < (q : ℝ) + 2 := by
      have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq2
      linarith [Real.exp_one_lt_d9]
    have hlog := Real.log_lt_log (Real.exp_pos 1) hexp
    rw [Real.log_exp] at hlog
    exact hlog.le
  linarith [norm_LFunction_one_le_log_add_one hχ]

end ValueAtOneBound

theorem norm_LFunction_changeLevel_le {d q : ℕ} [NeZero d] [NeZero q] (hdq : d∣q)
    (χ : DirichletCharacter ℂ d) {s : ℂ} (hs : 0≤s.re) (hne : χ≠1 ∨ s≠1)
    {η : ℝ} (hη : 0<η) :
    ‖(χ.changeLevel hdq).LFunction s‖ ≤
      ‖χ.LFunction s‖*((2:ℝ)^⌈(2:ℝ)^(1/η)⌉₊*((q:ℝ)/d)^η) := by
  obtain ⟨k,rfl⟩ := hdq
  have hd := NeZero.ne d
  have hk : k≠0 := (mul_ne_zero_iff.mp (NeZero.ne (d*k))).2
  let F (p : ℕ) := 1-χ p*(p:ℂ)^(-s)
  have hprod : ∏ p∈(d*k).primeFactors,F p = ∏ p∈k.primeFactors,F p := by
    rw [Nat.primeFactors_mul hd hk]
    symm
    apply Finset.prod_subset Finset.subset_union_right
    intro p hp hpk
    have hpd := (Finset.mem_union.mp hp).resolve_right hpk
    have hχ : χ p=0 := by
      rw [MulChar.apply_eq_zero_iff,ZMod.isUnit_iff_coprime]
      exact (Nat.prime_of_mem_primeFactors hpd).coprime_iff_not_dvd.not.mpr (not_not.mpr (Nat.dvd_of_mem_primeFactors hpd))
    simp [F,hχ]
  have hs' : s=(s.re:ℂ)+(s.im:ℂ)*I := s.re_add_im.symm
  have hF := replayedFunctionalEquationProd_euler_factor_norm_le k (fun p => χ p) (fun p => χ.norm_le_one _) (t:=s.im) hs
  rw [←hs'] at hF
  have hmul : ((d*k:ℕ):ℝ)/d=k := by push_cast;field_simp
  rw [LFunction_changeLevel_eq _ χ hne,norm_mul,hmul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  change ‖∏ p∈(d*k).primeFactors,F p‖≤_
  rw [hprod]
  exact hF.trans (replayedFunctionalEquationProd_two_le_rpow hη k (Nat.pos_of_ne_zero hk))

theorem norm_LFunction_le_conductor_quarter {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ) :
    letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
    ‖χ.LFunction ((1/2:ℂ)+(t:ℂ)*I)‖ ≤
      ‖χ.primitiveCharacter.LFunction ((1/2:ℂ)+(t:ℂ)*I)‖*(65536*((q:ℝ)/χ.conductor)^(1/4:ℝ)) := by
  letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have H := norm_LFunction_changeLevel_le χ.conductor_dvd_level χ.primitiveCharacter
    (s:=(1/2:ℂ)+(t:ℂ)*I) (by norm_num) (Or.inr (by intro he;have := congrArg Complex.re he;norm_num at this))
    (by norm_num : 0<(1/4:ℝ))
  rw [χ.changeLevel_primitiveCharacter] at H
  norm_num at H
  exact H

end AnalyticNumberTheory.DirichletLFunctions
