import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.LSeries.Convolution
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.ZetaValues
import Conjectures.Cuts.Refute266c09b7c2a91ad52f285e6a.ANTAnalyticToolsComplexAnalysisBorelCaratheodory
import Conjectures.Cuts.Refute266c09b7c2a91ad52f285e6a.ANTAnalyticToolsComplexAnalysisJensen
import Conjectures.Cuts.Refute266c09b7c2a91ad52f285e6a.ANTAnalyticToolsEntireFunctionsHadamardFactorization
import Conjectures.Cuts.Refute266c09b7c2a91ad52f285e6a.ANTAnalyticToolsEntireFunctionsOrder
import Conjectures.Cuts.Refute266c09b7c2a91ad52f285e6a.ANTAnalyticToolsGammaBasic
import Conjectures.Cuts.Refute266c09b7c2a91ad52f285e6a.ANTAnalyticToolsGammaStirling
import Conjectures.Cuts.Refute266c09b7c2a91ad52f285e6a.ANTDirichletLFunctionsCharacterSums
import Conjectures.Cuts.Refute266c09b7c2a91ad52f285e6a.ANTDirichletLFunctionsCharacters
import Conjectures.Cuts.Refute266c09b7c2a91ad52f285e6a.ANTDirichletLFunctionsFunctionalEquation
import Conjectures.Cuts.Refute266c09b7c2a91ad52f285e6a.ANTDirichletLFunctionsGaussSums
import Conjectures.Cuts.Refute266c09b7c2a91ad52f285e6a.ANTRiemannZetaFunctionalEquation
import Conjectures.Cuts.Refute266c09b7c2a91ad52f285e6a.ANTRiemannZetaPoleAndBounds

-- Adapted from the analytic number theory library maintained by lixiang90.
-- Apache-2.0: https://www.apache.org/licenses/LICENSE-2.0
-- Copyright (c) 2026, the original library contributors; see the accompanying source ledger.
-- Changes: local module layout and explicit expressions.

open scoped BigOperators ComplexConjugate Topology
open Complex Filter MeasureTheory Metric Set

namespace AnalyticNumberTheory.DirichletLFunctions

open AnalyticNumberTheory.AnalyticTools.ComplexAnalysis
open AnalyticNumberTheory.AnalyticTools.EntireFunctions
open AnalyticNumberTheory.AnalyticTools.Gamma

section CriticalStripAndSymmetry

def CriticalStripZerosL {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) : Set ℂ :=
  {ρ : ℂ | 0 < ρ.re ∧ ρ.re < 1 ∧ DirichletCharacter.LFunction χ ρ = 0}

private lemma star_ne_one_of_ne_one {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) : star χ ≠ 1 := by
  intro h
  apply hχ
  simpa using congrArg star h

private lemma cpow_natCast_conj (n : ℕ) (s : ℂ) :
    (n : ℂ) ^ conj s = conj ((n : ℂ) ^ s) := by
  have hn_cast : (n : ℂ) = ((n : ℝ) : ℂ) := by simp
  have harg : (n : ℂ).arg ≠ Real.pi := by
    rw [hn_cast, Complex.arg_ofReal_of_nonneg (Nat.cast_nonneg n)]
    exact Real.pi_ne_zero.symm
  rw [Complex.cpow_conj _ _ harg, Complex.conj_natCast]

private lemma star_char_apply_nat {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) :
    (star χ) n = conj (χ n) := by
  rw [star_char_eq_inv]
  exact (star_char_apply χ n).symm

lemma isPrimitive_ne_one {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) (hq : 2 ≤ q) : χ ≠ 1 := by
  intro h1
  have hcond : χ.conductor = 1 := by
    rw [h1]
    exact DirichletCharacter.conductor_one
  have hprim : χ.conductor = q := hχ
  omega

lemma isPrimitive_star {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) : (star χ).IsPrimitive := by
  rw [star_char_eq_inv]
  exact hχ.inv

lemma gammaFactor_ne_zero_of_re_pos {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 0 < s.re) : DirichletCharacter.gammaFactor χ s ≠ 0 := by
  rw [gammaFactor_eq_pi_mul_Gamma]
  refine mul_ne_zero ?_ ?_
  · exact Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  · refine Complex.Gamma_ne_zero_of_re_pos ?_
    have hre : 0 < (s + (parityExp χ : ℂ)).re := by
      rw [Complex.add_re, Complex.natCast_re]
      positivity
    linarith [show ((s + (parityExp χ : ℂ)) / 2).re = (s + (parityExp χ : ℂ)).re / 2 by simp]

lemma gammaFactor_eq_zero_iff {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ) :
    DirichletCharacter.gammaFactor χ s = 0 ↔
      ∃ m : ℕ, s = -((2 * (m : ℂ) + parityExp χ)) := by
  rw [gammaFactor_eq_pi_mul_Gamma, mul_eq_zero]
  have hpi : (Real.pi : ℂ) ^ (-(s + (parityExp χ : ℂ)) / 2) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  simp only [hpi, false_or]
  constructor
  · intro hG
    by_contra hnone
    exact absurd hG (Complex.Gamma_ne_zero fun m hm ↦ hnone ⟨m, by linear_combination 2 * hm⟩)
  · rintro ⟨m, rfl⟩
    have hz : (-((2 * (m : ℂ) + parityExp χ)) + parityExp χ) / 2 = -(m : ℂ) := by ring
    rw [hz]
    exact Complex.Gamma_neg_nat_eq_zero m

lemma gammaFactor_star_conj {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ) :
    DirichletCharacter.gammaFactor (star χ) (conj s) =
      conj (DirichletCharacter.gammaFactor χ s) := by
  rw [gammaFactor_eq_Gammaℝ, gammaFactor_eq_Gammaℝ, parityExp_star]
  have hconj : conj s + (parityExp χ : ℂ) = conj (s + (parityExp χ : ℂ)) := by
    simp
  rw [hconj, Complex.Gammaℝ_conj]

private lemma LFunction_star_conj_of_one_lt_re {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
    DirichletCharacter.LFunction (star χ) (conj s) =
      conj (DirichletCharacter.LFunction χ s) := by
  have hs' : 1 < (conj s).re := by simpa using hs
  rw [DirichletCharacter.LFunction_eq_LSeries (star χ) hs',
    DirichletCharacter.LFunction_eq_LSeries χ hs]
  have hsum : LSeriesSummable (fun n ↦ χ n) s :=
    DirichletCharacter.LSeriesSummable_of_one_lt_re χ hs
  have hhas : HasSum (fun n ↦ conj (LSeries.term (fun n ↦ χ n) s n))
      (conj (∑' n : ℕ, LSeries.term (fun n ↦ χ n) s n)) :=
    hsum.hasSum.map Complex.conjCLE.toContinuousLinearMap Complex.continuous_conj
  have hhas' : HasSum (LSeries.term (fun n ↦ (star χ) n) (conj s))
      (conj (∑' n : ℕ, LSeries.term (fun n ↦ χ n) s n)) := by
    refine hhas.congr_fun fun n ↦ ?_
    cases n with
    | zero => simp [LSeries.term]
    | succ k =>
      rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero k),
        LSeries.term_of_ne_zero (Nat.succ_ne_zero k), map_div₀,
        cpow_natCast_conj (k + 1) s, star_char_apply_nat]
  exact hhas'.tsum_eq

theorem LFunction_star_conj {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (s : ℂ) :
    DirichletCharacter.LFunction (star χ) (conj s) =
      conj (DirichletCharacter.LFunction χ s) := by
  have hf : Differentiable ℂ (fun z ↦ conj (DirichletCharacter.LFunction (star χ) (conj z))) :=
    fun z ↦ differentiableAt_conj_conj_iff.mpr
      ((differentiable_LFunction_of_ne_one (star_ne_one_of_ne_one hχ)) (conj z))
  have hg : Differentiable ℂ (DirichletCharacter.LFunction χ) :=
    differentiable_LFunction_of_ne_one hχ
  have heqOn : Set.EqOn
      (fun z ↦ conj (DirichletCharacter.LFunction (star χ) (conj z)))
      (DirichletCharacter.LFunction χ) Set.univ := by
    refine (hf.differentiableOn.analyticOnNhd isOpen_univ).eqOn_of_preconnected_of_eventuallyEq
      (hg.differentiableOn.analyticOnNhd isOpen_univ) isPreconnected_univ (z₀ := (2 : ℂ))
      (Set.mem_univ _) ?_
    have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have hmem : (2 : ℂ) ∈ {z : ℂ | 1 < z.re} := by norm_num
    filter_upwards [hopen.mem_nhds hmem] with z hz
    rw [LFunction_star_conj_of_one_lt_re χ hz, Complex.conj_conj]
  simpa using congrArg conj (heqOn (Set.mem_univ s))

private lemma conj_prod_eulerFactors (q : ℕ) (s : ℂ) :
    (∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-conj s))) =
      conj (∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-s))) := by
  have h1 : conj (∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-s))) =
      ∏ p ∈ q.primeFactors, conj (1 - (p : ℂ) ^ (-s)) := map_prod conj _ _
  rw [h1]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  rw [map_sub, map_one, show -conj s = conj (-s) from (map_neg conj s).symm, cpow_natCast_conj p (-s)]

theorem LFunction_star_conj_of_ne_one {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hχs : χ ≠ 1 ∨ s ≠ 1) :
    DirichletCharacter.LFunction (star χ) (conj s) =
      conj (DirichletCharacter.LFunction χ s) := by
  rcases hχs with hχ | hs
  · exact LFunction_star_conj hχ s
  · by_cases hχ : χ = 1
    · have hstar1 : star χ = 1 := by simp [hχ]
      have hconj_ne : conj s ≠ 1 := fun h ↦ hs (by simpa using congrArg conj h)
      have hL1 : DirichletCharacter.LFunction χ = DirichletCharacter.LFunctionTrivChar q := by
        rw [hχ]
      have hLs : DirichletCharacter.LFunction (star χ) =
          DirichletCharacter.LFunctionTrivChar q := by
        rw [hstar1]
      rw [hLs, hL1,
        DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta (N := q) hconj_ne,
        DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta (N := q) hs,
        map_mul, riemannZeta_conj, conj_prod_eulerFactors]
    · exact LFunction_star_conj hχ s

lemma completedLFunction_star_conj_of_zero_lt_re {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {s : ℂ} (hs_re : 0 < s.re) (hχs : χ ≠ 1 ∨ s ≠ 1) :
    DirichletCharacter.completedLFunction (star χ) (conj s) =
      conj (DirichletCharacter.completedLFunction χ s) := by
  have hs0 : s ≠ 0 := fun h ↦ by simp [h] at hs_re
  have hconj_re : 0 < (conj s).re := by simpa using hs_re
  have hconj0 : conj s ≠ 0 := fun h ↦ by simp [h] at hconj_re
  rw [completedLFunction_eq_mul_gammaFactor (star χ) (Or.inl hconj0)
        (gammaFactor_ne_zero_of_re_pos (star χ) hconj_re),
    completedLFunction_eq_mul_gammaFactor χ (Or.inl hs0)
        (gammaFactor_ne_zero_of_re_pos χ hs_re),
    map_mul, LFunction_star_conj_of_ne_one χ hχs, gammaFactor_star_conj]

theorem completedLFunction_star_conj {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (s : ℂ) :
    DirichletCharacter.completedLFunction (star χ) (conj s) =
      conj (DirichletCharacter.completedLFunction χ s) := by
  have hf : Differentiable ℂ
      (fun z ↦ conj (DirichletCharacter.completedLFunction (star χ) (conj z))) :=
    fun z ↦ differentiableAt_conj_conj_iff.mpr
      ((differentiable_completedLFunction_of_ne_one (star_ne_one_of_ne_one hχ)) (conj z))
  have hg : Differentiable ℂ (DirichletCharacter.completedLFunction χ) :=
    differentiable_completedLFunction_of_ne_one hχ
  have heqOn : Set.EqOn
      (fun z ↦ conj (DirichletCharacter.completedLFunction (star χ) (conj z)))
      (DirichletCharacter.completedLFunction χ) Set.univ := by
    refine (hf.differentiableOn.analyticOnNhd isOpen_univ).eqOn_of_preconnected_of_eventuallyEq
      (hg.differentiableOn.analyticOnNhd isOpen_univ) isPreconnected_univ (z₀ := (2 : ℂ))
      (Set.mem_univ _) ?_
    have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have hmem : (2 : ℂ) ∈ {z : ℂ | 0 < z.re} := by norm_num
    filter_upwards [hopen.mem_nhds hmem] with z hz
    rw [completedLFunction_star_conj_of_zero_lt_re χ hz (Or.inl hχ), Complex.conj_conj]
  simpa using congrArg conj (heqOn (Set.mem_univ s))

lemma LFunction_eq_zero_iff_completedLFunction_eq_zero {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 0 < s.re) :
    DirichletCharacter.LFunction χ s = 0 ↔ DirichletCharacter.completedLFunction χ s = 0 := by
  have hs0 : s ≠ 0 := fun h ↦ by simp [h] at hs
  rw [LFunction_eq_completed_div_gammaFactor χ s (Or.inl hs0)]
  exact div_eq_zero_iff.trans (or_iff_left (gammaFactor_ne_zero_of_re_pos χ hs))

lemma completedLFunction_ne_zero_of_re_nonpos_of_isPrimitive {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) (hq : 2 ≤ q) {s : ℂ} (hs : s.re ≤ 0) :
    DirichletCharacter.completedLFunction χ s ≠ 0 := by
  have hfeq := completedLFunction_one_sub_primitive hχ (1 - s)
  have h1s : 1 - (1 - s) = s := by ring
  rw [h1s] at hfeq
  rw [hfeq]
  have hre : 1 ≤ (1 - s).re := by simp; linarith
  have hstar_ne : star χ ≠ 1 := star_ne_one_of_ne_one (isPrimitive_ne_one hχ hq)
  refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
  · exact Complex.cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr (NeZero.ne q)))
  · exact DirichletCharacter.rootNumber_ne_zero hχ
  · exact DirichletCharacter.completedLFunction_ne_zero_of_one_le_re (star χ)
      (Or.inl hstar_ne) hre

theorem completedLFunction_eq_zero_iff_criticalStrip {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) (hq : 2 ≤ q) (ρ : ℂ) :
    DirichletCharacter.completedLFunction χ ρ = 0 ↔ ρ ∈ CriticalStripZerosL χ := by
  constructor
  · intro h0
    have hχ_ne : χ ≠ 1 := isPrimitive_ne_one hχ hq
    have hre_pos : 0 < ρ.re := by
      by_contra hle
      exact completedLFunction_ne_zero_of_re_nonpos_of_isPrimitive hχ hq (not_lt.mp hle) h0
    have hre_lt : ρ.re < 1 := by
      by_contra hge
      exact DirichletCharacter.completedLFunction_ne_zero_of_one_le_re χ
        (Or.inl hχ_ne) (not_lt.mp hge) h0
    exact ⟨hre_pos, hre_lt, (LFunction_eq_zero_iff_completedLFunction_eq_zero χ hre_pos).mpr h0⟩
  · rintro ⟨hpos, _, hL⟩
    exact (LFunction_eq_zero_iff_completedLFunction_eq_zero χ hpos).mp hL

lemma analyticOrderNatAt_conj_conj {f : ℂ → ℂ} {z₀ : ℂ}
    (hf : AnalyticAt ℂ f (conj z₀)) :
    analyticOrderNatAt (fun w ↦ conj (f (conj w))) z₀ = analyticOrderNatAt f (conj z₀) := by
  have hF_analytic : AnalyticAt ℂ (fun w ↦ conj (f (conj w))) z₀ := by
    rw [analyticAt_iff_eventually_differentiableAt]
    have hf_ev := analyticAt_iff_eventually_differentiableAt.mp hf
    have hten : Tendsto (conj : ℂ → ℂ) (𝓝 z₀) (𝓝 (conj z₀)) :=
      Complex.continuous_conj.continuousAt.tendsto
    filter_upwards [hten hf_ev] with w hw
    exact differentiableAt_conj_conj_iff.mpr hw
  by_cases htop : analyticOrderAt f (conj z₀) = ⊤
  · have hzero : f =ᶠ[𝓝 (conj z₀)] 0 := analyticOrderAt_eq_top.mp htop
    have hF_zero : (fun w ↦ conj (f (conj w))) =ᶠ[𝓝 z₀] 0 := by
      have hten : Tendsto (conj : ℂ → ℂ) (𝓝 z₀) (𝓝 (conj z₀)) :=
        Complex.continuous_conj.continuousAt.tendsto
      filter_upwards [hten hzero] with w hw
      have hw0 : f (conj w) = 0 := hw
      simp [hw0]
    have hF_top : analyticOrderAt (fun w ↦ conj (f (conj w))) z₀ = ⊤ :=
      analyticOrderAt_eq_top.mpr hF_zero
    simp [analyticOrderNatAt, htop, hF_top]
  · obtain ⟨g, hg_ana, hg0, hfg⟩ := hf.analyticOrderAt_ne_top.mp htop
    let h : ℂ → ℂ := fun w ↦ conj (g (conj w))
    have hh_ana : AnalyticAt ℂ h z₀ := by
      rw [analyticAt_iff_eventually_differentiableAt]
      have hg_ev := analyticAt_iff_eventually_differentiableAt.mp hg_ana
      have hten : Tendsto (conj : ℂ → ℂ) (𝓝 z₀) (𝓝 (conj z₀)) :=
        Complex.continuous_conj.continuousAt.tendsto
      filter_upwards [hten hg_ev] with w hw
      exact differentiableAt_conj_conj_iff.mpr hw
    have hh0 : h z₀ ≠ 0 := by simp [h, hg0]
    have hF_eq : (fun w ↦ conj (f (conj w))) =ᶠ[𝓝 z₀]
        fun w ↦ (w - z₀) ^ analyticOrderNatAt f (conj z₀) • h w := by
      have hten : Tendsto (conj : ℂ → ℂ) (𝓝 z₀) (𝓝 (conj z₀)) :=
        Complex.continuous_conj.continuousAt.tendsto
      filter_upwards [hten hfg] with w hw
      have hconj := congrArg conj hw
      simpa [h, smul_eq_mul, map_mul, map_pow, map_sub] using hconj
    have hF_top : analyticOrderAt (fun w ↦ conj (f (conj w))) z₀ ≠ ⊤ := by
      intro hF_top'
      have hF_zero : (fun w ↦ conj (f (conj w))) =ᶠ[𝓝 z₀] 0 := analyticOrderAt_eq_top.mp hF_top'
      have hten : Tendsto (conj : ℂ → ℂ) (𝓝 (conj z₀)) (𝓝 z₀) := by
        simpa using (Complex.continuous_conj.continuousAt (x := conj z₀)).tendsto
      have hf_zero : f =ᶠ[𝓝 (conj z₀)] 0 := by
        filter_upwards [hten hF_zero] with z hz
        have hz0 : conj (f (conj (conj z))) = 0 := hz
        simpa using congrArg conj hz0
      exact htop (analyticOrderAt_eq_top.mpr hf_zero)
    exact (hF_analytic.analyticOrderNatAt_eq_iff hF_top).mpr ⟨h, hh_ana, hh0, hF_eq⟩

theorem analyticOrderNatAt_LFunction_star_conj {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {ρ : ℂ} (hχρ : χ ≠ 1 ∨ ρ ≠ 1) :
    analyticOrderNatAt (DirichletCharacter.LFunction (star χ)) (conj ρ) =
      analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ := by
  have hana : AnalyticAt ℂ (DirichletCharacter.LFunction (star χ)) (conj ρ) := by
    have hne : star χ ≠ 1 ∨ conj ρ ≠ 1 := by
      rcases hχρ with h | h
      · exact Or.inl (star_ne_one_of_ne_one h)
      · exact Or.inr fun hc ↦ h (by simpa using congrArg conj hc)
    have hopen : IsOpen {z : ℂ | star χ ≠ 1 ∨ z ≠ 1} := by
      by_cases hs : star χ = 1
      · simp [hs, isOpen_ne]
      · simp [hs]
    have hd : DifferentiableOn ℂ (DirichletCharacter.LFunction (star χ))
        {z : ℂ | star χ ≠ 1 ∨ z ≠ 1} :=
      fun z hz ↦ (DirichletCharacter.differentiableAt_LFunction (star χ) z hz.symm).differentiableWithinAt
    exact hd.analyticAt (hopen.mem_nhds hne)
  have hev : DirichletCharacter.LFunction χ =ᶠ[𝓝 ρ]
      fun w ↦ conj (DirichletCharacter.LFunction (star χ) (conj w)) := by
    have hopen : IsOpen {z : ℂ | χ ≠ 1 ∨ z ≠ 1} := by
      by_cases h : χ = 1
      · simp [h, isOpen_ne]
      · simp [h]
    filter_upwards [hopen.mem_nhds hχρ] with w hw
    rw [LFunction_star_conj_of_ne_one χ hw, Complex.conj_conj]
  rw [show analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ =
      analyticOrderNatAt (fun w ↦ conj (DirichletCharacter.LFunction (star χ) (conj w))) ρ from
    congrArg ENat.toNat (analyticOrderAt_congr hev)]
  exact (analyticOrderNatAt_conj_conj hana).symm

theorem analyticOrderNatAt_completedLFunction_star_conj {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (ρ : ℂ) :
    analyticOrderNatAt (DirichletCharacter.completedLFunction (star χ)) (conj ρ) =
      analyticOrderNatAt (DirichletCharacter.completedLFunction χ) ρ := by
  have hana : AnalyticAt ℂ (DirichletCharacter.completedLFunction (star χ)) (conj ρ) :=
    (differentiable_completedLFunction_of_ne_one (star_ne_one_of_ne_one hχ)).analyticAt (conj ρ)
  have hev : DirichletCharacter.completedLFunction χ =ᶠ[𝓝 ρ]
      fun w ↦ conj (DirichletCharacter.completedLFunction (star χ) (conj w)) :=
    Eventually.of_forall fun w ↦ by
      dsimp only
      rw [completedLFunction_star_conj hχ w, Complex.conj_conj]
  rw [show analyticOrderNatAt (DirichletCharacter.completedLFunction χ) ρ =
      analyticOrderNatAt
        (fun w ↦ conj (DirichletCharacter.completedLFunction (star χ) (conj w))) ρ from
    congrArg ENat.toNat (analyticOrderAt_congr hev)]
  exact (analyticOrderNatAt_conj_conj hana).symm

private lemma analyticOrderAt_completedLFunction_ne_top {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (ρ : ℂ) :
    analyticOrderAt (DirichletCharacter.completedLFunction χ) ρ ≠ ⊤ := by
  intro htop
  have hzero : DirichletCharacter.completedLFunction χ =ᶠ[𝓝 ρ] 0 :=
    analyticOrderAt_eq_top.mp htop
  have hd : Differentiable ℂ (DirichletCharacter.completedLFunction χ) :=
    differentiable_completedLFunction_of_ne_one hχ
  have heq : Set.EqOn (DirichletCharacter.completedLFunction χ) 0 Set.univ :=
    (hd.differentiableOn.analyticOnNhd isOpen_univ).eqOn_of_preconnected_of_eventuallyEq
      analyticOnNhd_const isPreconnected_univ (z₀ := ρ) (Set.mem_univ ρ) hzero
  have h2 : DirichletCharacter.completedLFunction χ 2 = 0 := heq (Set.mem_univ 2)
  exact DirichletCharacter.completedLFunction_ne_zero_of_one_le_re χ (Or.inl hχ)
    (by norm_num : (1 : ℝ) ≤ (2 : ℂ).re) h2

theorem analyticOrderNatAt_completedLFunction_one_sub {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) (hq : 2 ≤ q) (ρ : ℂ) :
    analyticOrderNatAt (DirichletCharacter.completedLFunction χ) (1 - ρ) =
      analyticOrderNatAt (DirichletCharacter.completedLFunction (star χ)) ρ := by
  have hχ_ne : χ ≠ 1 := isPrimitive_ne_one hχ hq
  have hstar_ne : star χ ≠ 1 := star_ne_one_of_ne_one hχ_ne
  have hg : AnalyticAt ℂ (fun s : ℂ ↦ 1 - s) ρ :=
    (differentiable_const (1 : ℂ) |>.sub differentiable_id).analyticAt ρ
  have hg' : deriv (fun s : ℂ ↦ 1 - s) ρ ≠ 0 := by
    have hd : HasDerivAt (fun s : ℂ ↦ 1 - s) (-1) ρ := (hasDerivAt_id ρ).const_sub (1 : ℂ)
    rw [hd.deriv]
    norm_num
  have hcomp := congrArg ENat.toNat
    (analyticOrderAt_comp_of_deriv_ne_zero (f := DirichletCharacter.completedLFunction χ) hg hg')
  change analyticOrderNatAt (fun s ↦ DirichletCharacter.completedLFunction χ (1 - s)) ρ =
    analyticOrderNatAt (DirichletCharacter.completedLFunction χ) (1 - ρ) at hcomp
  rw [← hcomp]
  have hfeq : (fun s : ℂ ↦ DirichletCharacter.completedLFunction χ (1 - s)) =
      (fun s : ℂ ↦ (q : ℂ) ^ (s - (2 : ℂ)⁻¹) * DirichletCharacter.rootNumber χ) *
        DirichletCharacter.completedLFunction (star χ) := by
    ext s
    simpa [one_div] using completedLFunction_one_sub_primitive hχ s
  rw [hfeq]
  have hpref_diff : Differentiable ℂ
      (fun s : ℂ ↦ (q : ℂ) ^ (s - (2 : ℂ)⁻¹) * DirichletCharacter.rootNumber χ) := by
    intro s
    have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
    exact ((differentiableAt_id.sub (differentiableAt_const _)).const_cpow
      (Or.inl hq0)).mul (differentiableAt_const _)
  have hpref_ne : (q : ℂ) ^ (ρ - (2 : ℂ)⁻¹) * DirichletCharacter.rootNumber χ ≠ 0 :=
    mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr (NeZero.ne q))))
      (DirichletCharacter.rootNumber_ne_zero hχ)
  have hpref_ana : AnalyticAt ℂ
      (fun s : ℂ ↦ (q : ℂ) ^ (s - (2 : ℂ)⁻¹) * DirichletCharacter.rootNumber χ) ρ :=
    hpref_diff.analyticAt ρ
  have hpref_ord0 : analyticOrderAt
      (fun s : ℂ ↦ (q : ℂ) ^ (s - (2 : ℂ)⁻¹) * DirichletCharacter.rootNumber χ) ρ = 0 :=
    analyticOrderAt_eq_zero.mpr (Or.inr hpref_ne)
  have hpref_top : analyticOrderAt
      (fun s : ℂ ↦ (q : ℂ) ^ (s - (2 : ℂ)⁻¹) * DirichletCharacter.rootNumber χ) ρ ≠ ⊤ := by
    rw [hpref_ord0]
    exact WithTop.zero_ne_top
  have hstar_ana : AnalyticAt ℂ (DirichletCharacter.completedLFunction (star χ)) ρ :=
    (differentiable_completedLFunction_of_ne_one hstar_ne).analyticAt ρ
  have hstar_top : analyticOrderAt (DirichletCharacter.completedLFunction (star χ)) ρ ≠ ⊤ :=
    analyticOrderAt_completedLFunction_ne_top hstar_ne ρ
  rw [analyticOrderNatAt_mul hpref_ana hstar_ana hpref_top hstar_top]
  have hord0 : analyticOrderNatAt
      (fun s : ℂ ↦ (q : ℂ) ^ (s - (2 : ℂ)⁻¹) * DirichletCharacter.rootNumber χ) ρ = 0 := by
    simp [analyticOrderNatAt, hpref_ord0]
  rw [hord0, zero_add]

theorem analyticOrderNatAt_completedLFunction_one_sub_conj {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) (hq : 2 ≤ q) (ρ : ℂ) :
    analyticOrderNatAt (DirichletCharacter.completedLFunction χ) (1 - conj ρ) =
      analyticOrderNatAt (DirichletCharacter.completedLFunction χ) ρ := by
  have hχ_ne : χ ≠ 1 := isPrimitive_ne_one hχ hq
  rw [analyticOrderNatAt_completedLFunction_one_sub hχ hq (conj ρ)]
  exact analyticOrderNatAt_completedLFunction_star_conj hχ_ne ρ

lemma analyticOrderNatAt_LFunction_eq_completedLFunction {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {ρ : ℂ} (hre : 0 < ρ.re) (hχρ : χ ≠ 1 ∨ ρ ≠ 1) :
    analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ =
      analyticOrderNatAt (DirichletCharacter.completedLFunction χ) ρ := by
  have hopen_re : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hopen_ne : IsOpen {z : ℂ | χ ≠ 1 ∨ z ≠ 1} := by
    by_cases h : χ = 1 <;> simp [h, isOpen_ne]
  have hL_ana : AnalyticAt ℂ (DirichletCharacter.LFunction χ) ρ := by
    have hd : DifferentiableOn ℂ (DirichletCharacter.LFunction χ) {z : ℂ | χ ≠ 1 ∨ z ≠ 1} :=
      fun z hz ↦ (DirichletCharacter.differentiableAt_LFunction χ z hz.symm).differentiableWithinAt
    exact hd.analyticAt (hopen_ne.mem_nhds hχρ)
  have hG_ana : AnalyticAt ℂ (DirichletCharacter.gammaFactor χ) ρ := by
    have hd : DifferentiableOn ℂ (DirichletCharacter.gammaFactor χ) {z : ℂ | 0 < z.re} := by
      intro z hz
      have hre2 : 0 < ((z + (parityExp χ : ℂ)) / 2).re := by
        have : ((z + (parityExp χ : ℂ)) / 2).re = (z.re + (parityExp χ : ℝ)) / 2 := by
          simp [Complex.add_re, Complex.natCast_re]
        rw [this]
        have hzre : 0 < z.re := hz
        positivity
      have hdiff1 : DifferentiableAt ℂ
          (fun w : ℂ ↦ (Real.pi : ℂ) ^ (-(w + (parityExp χ : ℂ)) / 2)) z := by
        have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        exact (((differentiableAt_id.add (differentiableAt_const _)).neg.div_const 2).const_cpow
          (Or.inl hpi))
      have hdiff2 : DifferentiableAt ℂ
          (fun w : ℂ ↦ Complex.Gamma ((w + (parityExp χ : ℂ)) / 2)) z :=
        (Complex.differentiableAt_Gamma _ (fun m hm ↦ by
          have := hre2
          rw [hm] at this
          simp at this
          linarith)).comp z ((differentiableAt_id.add (differentiableAt_const _)).div_const 2)
      have heq : DirichletCharacter.gammaFactor χ =
          fun w ↦ (Real.pi : ℂ) ^ (-(w + (parityExp χ : ℂ)) / 2) *
            Complex.Gamma ((w + (parityExp χ : ℂ)) / 2) := by
        ext w; exact gammaFactor_eq_pi_mul_Gamma χ w
      rw [heq]
      exact (hdiff1.mul hdiff2).differentiableWithinAt
    exact hd.analyticAt (hopen_re.mem_nhds hre)
  have hL_top : analyticOrderAt (DirichletCharacter.LFunction χ) ρ ≠ ⊤ := by
    intro htop
    have hzero : DirichletCharacter.LFunction χ =ᶠ[𝓝 ρ] 0 := analyticOrderAt_eq_top.mp htop
    rcases hχρ with hχ | hρ1
    · have hd : Differentiable ℂ (DirichletCharacter.LFunction χ) :=
        differentiable_LFunction_of_ne_one hχ
      have heq : Set.EqOn (DirichletCharacter.LFunction χ) 0 Set.univ :=
        (hd.differentiableOn.analyticOnNhd isOpen_univ).eqOn_of_preconnected_of_eventuallyEq
          analyticOnNhd_const isPreconnected_univ (z₀ := ρ) (Set.mem_univ ρ) hzero
      have h2 : DirichletCharacter.LFunction χ 2 = 0 := heq (Set.mem_univ 2)
      exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ)
        (by norm_num : (1 : ℝ) ≤ (2 : ℂ).re) h2
    · by_cases hχ : χ = 1
      · have hzero1 : DirichletCharacter.LFunctionTrivChar₁ q =ᶠ[𝓝 ρ] 0 := by
          filter_upwards [isOpen_ne.mem_nhds hρ1, hzero] with z hz1 hz0
          have hz0' : DirichletCharacter.LFunction χ z = 0 := hz0
          have htriv : DirichletCharacter.LFunctionTrivChar q z = 0 := by
            simpa [DirichletCharacter.LFunctionTrivChar, hχ] using hz0'
          rw [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hz1, htriv, mul_zero]
          rfl
        have hd1 := DirichletCharacter.differentiable_LFunctionTrivChar₁ q
        have heq1 : Set.EqOn (DirichletCharacter.LFunctionTrivChar₁ q) 0 Set.univ :=
          (hd1.differentiableOn.analyticOnNhd isOpen_univ).eqOn_of_preconnected_of_eventuallyEq
            analyticOnNhd_const isPreconnected_univ (z₀ := ρ) (Set.mem_univ ρ) hzero1
        have h1 : DirichletCharacter.LFunctionTrivChar₁ q 1 = 0 := heq1 (Set.mem_univ 1)
        exact DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero q h1
      · have hd : Differentiable ℂ (DirichletCharacter.LFunction χ) :=
          differentiable_LFunction_of_ne_one hχ
        have heq : Set.EqOn (DirichletCharacter.LFunction χ) 0 Set.univ :=
          (hd.differentiableOn.analyticOnNhd isOpen_univ).eqOn_of_preconnected_of_eventuallyEq
            analyticOnNhd_const isPreconnected_univ (z₀ := ρ) (Set.mem_univ ρ) hzero
        have h2 : DirichletCharacter.LFunction χ 2 = 0 := heq (Set.mem_univ 2)
        exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ)
          (by norm_num : (1 : ℝ) ≤ (2 : ℂ).re) h2
  have hG_ord0 : analyticOrderAt (DirichletCharacter.gammaFactor χ) ρ = 0 :=
    analyticOrderAt_eq_zero.mpr (Or.inr (gammaFactor_ne_zero_of_re_pos χ hre))
  have hG_top : analyticOrderAt (DirichletCharacter.gammaFactor χ) ρ ≠ ⊤ := by
    rw [hG_ord0]
    exact WithTop.zero_ne_top
  have hev : DirichletCharacter.completedLFunction χ =ᶠ[𝓝 ρ]
      DirichletCharacter.LFunction χ * DirichletCharacter.gammaFactor χ := by
    filter_upwards [hopen_re.mem_nhds hre] with z hz
    have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
    exact completedLFunction_eq_mul_gammaFactor χ (Or.inl hz0)
      (gammaFactor_ne_zero_of_re_pos χ hz)
  have heq_nat : analyticOrderNatAt (DirichletCharacter.completedLFunction χ) ρ =
      analyticOrderNatAt (DirichletCharacter.LFunction χ * DirichletCharacter.gammaFactor χ) ρ :=
    congrArg ENat.toNat (analyticOrderAt_congr hev)
  rw [heq_nat, analyticOrderNatAt_mul hL_ana hG_ana hL_top hG_top]
  have hG_nat0 : analyticOrderNatAt (DirichletCharacter.gammaFactor χ) ρ = 0 := by
    simp [analyticOrderNatAt, hG_ord0]
  rw [hG_nat0, add_zero]

theorem criticalStripZerosL_one_sub_conj_iff {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) (hq : 2 ≤ q) (ρ : ℂ) :
    1 - conj ρ ∈ CriticalStripZerosL χ ↔ ρ ∈ CriticalStripZerosL χ := by
  have hχ_ne : χ ≠ 1 := isPrimitive_ne_one hχ hq
  simp only [← completedLFunction_eq_zero_iff_criticalStrip hχ hq]
  constructor
  · intro h
    have hfeq := completedLFunction_one_sub_primitive hχ (conj ρ)
    rw [h, completedLFunction_star_conj hχ_ne ρ] at hfeq
    have hq0 : (q : ℂ) ^ (conj ρ - 1 / 2) * DirichletCharacter.rootNumber χ ≠ 0 :=
      mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr (NeZero.ne q))))
        (DirichletCharacter.rootNumber_ne_zero hχ)
    have hc0 : conj (DirichletCharacter.completedLFunction χ ρ) = 0 :=
      (mul_eq_zero.mp hfeq.symm).resolve_left hq0
    exact (map_eq_zero (starRingEnd ℂ)).mp hc0
  · intro h
    rw [completedLFunction_one_sub_primitive hχ (conj ρ), completedLFunction_star_conj hχ_ne ρ,
      h, map_zero, mul_zero]

theorem analyticOrderNatAt_LFunction_one_sub_conj {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) (hq : 2 ≤ q)
    {ρ : ℂ} (hre0 : 0 < ρ.re) (hre1 : ρ.re < 1) :
    analyticOrderNatAt (DirichletCharacter.LFunction χ) (1 - conj ρ) =
      analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ := by
  have hχ_ne : χ ≠ 1 := isPrimitive_ne_one hχ hq
  have hre0' : 0 < (1 - conj ρ).re := by simp; linarith
  rw [analyticOrderNatAt_LFunction_eq_completedLFunction χ hre0' (Or.inl hχ_ne),
    analyticOrderNatAt_LFunction_eq_completedLFunction χ hre0 (Or.inl hχ_ne)]
  exact analyticOrderNatAt_completedLFunction_one_sub_conj hχ hq ρ

theorem criticalStripZerosL_one_sub_iff {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) (hq : 2 ≤ q) (ρ : ℂ) :
    1 - ρ ∈ CriticalStripZerosL χ ↔ ρ ∈ CriticalStripZerosL (star χ) := by
  have hstar : (star χ).IsPrimitive := isPrimitive_star hχ
  rw [← completedLFunction_eq_zero_iff_criticalStrip hχ hq,
    ← completedLFunction_eq_zero_iff_criticalStrip hstar hq,
    completedLFunction_one_sub_primitive hχ ρ]
  have hpref : (q : ℂ) ^ (ρ - 1 / 2) * DirichletCharacter.rootNumber χ ≠ 0 :=
    mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr (NeZero.ne q))))
      (DirichletCharacter.rootNumber_ne_zero hχ)
  exact mul_eq_zero.trans (or_iff_right hpref)

theorem analyticOrderNatAt_LFunction_one_sub {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) (hq : 2 ≤ q)
    {ρ : ℂ} (hre0 : 0 < ρ.re) (hre1 : ρ.re < 1) :
    analyticOrderNatAt (DirichletCharacter.LFunction χ) (1 - ρ) =
      analyticOrderNatAt (DirichletCharacter.LFunction (star χ)) ρ := by
  have hχ_ne : χ ≠ 1 := isPrimitive_ne_one hχ hq
  have hstar_ne : star χ ≠ 1 := star_ne_one_of_ne_one hχ_ne
  have hre0' : 0 < (1 - ρ).re := by simp; linarith
  rw [analyticOrderNatAt_LFunction_eq_completedLFunction χ hre0' (Or.inl hχ_ne),
    analyticOrderNatAt_LFunction_eq_completedLFunction (star χ) hre0 (Or.inl hstar_ne)]
  exact analyticOrderNatAt_completedLFunction_one_sub hχ hq ρ

theorem criticalStripZerosL_star_conj_iff {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (ρ : ℂ) :
    conj ρ ∈ CriticalStripZerosL (star χ) ↔ ρ ∈ CriticalStripZerosL χ := by
  simp only [CriticalStripZerosL, Set.mem_ofPred_eq, Complex.conj_re]
  refine and_congr_right fun _ ↦ and_congr_right fun hre1 ↦ ?_
  have hne1 : ρ ≠ 1 := fun h ↦ by simp [h] at hre1
  rw [LFunction_star_conj_of_ne_one χ (Or.inr hne1), (map_eq_zero (starRingEnd ℂ))]

end CriticalStripAndSymmetry

section EntirenessAndOrder

lemma norm_LFunction_le_pi_sq_div_six {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {w : ℂ} (hw : 2 ≤ w.re) :
    ‖DirichletCharacter.LFunction χ w‖ ≤ Real.pi ^ 2 / 6 := by
  have hw1 : 1 < w.re := by linarith
  rw [DirichletCharacter.LFunction_eq_LSeries χ hw1]
  have hle : ∀ n : ℕ, ‖LSeries.term (fun n ↦ χ n) w n‖ ≤ (1 : ℝ) / (n : ℝ) ^ 2 := by
    intro n
    cases n with
    | zero => simp [LSeries.term]
    | succ k =>
      have hk_pos : (0 : ℝ) < (k + 1 : ℝ) := by positivity
      have hk1 : (1 : ℝ) ≤ (k + 1 : ℝ) := by exact_mod_cast Nat.succ_pos k
      rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero k), norm_div,
        Complex.norm_natCast_cpow_of_pos (Nat.succ_pos k), Nat.succ_eq_add_one]
      have hχ_norm : ‖χ ((k + 1 : ℕ) : ZMod q)‖ ≤ 1 := norm_char_le_one χ _
      have hrpow : (k + 1 : ℝ) ^ (2 : ℝ) ≤ (k + 1 : ℝ) ^ w.re :=
        Real.rpow_le_rpow_of_exponent_le hk1 hw
      calc ‖χ ((k + 1 : ℕ) : ZMod q)‖ / ((k + 1 : ℕ) : ℝ) ^ w.re
          ≤ 1 / ((k + 1 : ℕ) : ℝ) ^ w.re := div_le_div_of_nonneg_right hχ_norm (by positivity)
        _ ≤ 1 / ((k + 1 : ℕ) : ℝ) ^ (2 : ℝ) := by
            refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
            simpa using hrpow
        _ = (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 := by norm_cast
  have hsum_norm : Summable (fun n : ℕ ↦ ‖LSeries.term (fun n ↦ χ n) w n‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle hasSum_zeta_two.summable
  calc ‖∑' n : ℕ, LSeries.term (fun n ↦ χ n) w n‖
      ≤ ∑' n : ℕ, ‖LSeries.term (fun n ↦ χ n) w n‖ := norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 2 :=
        hsum_norm.tsum_le_tsum hle hasSum_zeta_two.summable
    _ = Real.pi ^ 2 / 6 := hasSum_zeta_two.tsum_eq

lemma norm_LFunction_le_two_of_two_le_re {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {w : ℂ} (hw : 2 ≤ w.re) :
    ‖DirichletCharacter.LFunction χ w‖ ≤ 2 := by
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have hpi0 : 0 < Real.pi := Real.pi_pos
  exact (norm_LFunction_le_pi_sq_div_six χ hw).trans (by nlinarith)

private lemma complex_gamma_add_nat (u : ℂ) (hu : 0 < u.re) :
    ∀ k : ℕ, Complex.Gamma (u + k) = (∏ j ∈ Finset.range k, (u + j)) * Complex.Gamma u
  | 0 => by simp
  | k + 1 => by
    have hne : u + (k : ℂ) ≠ 0 := by
      intro h
      have hre := congrArg Complex.re h
      simp at hre
      linarith
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc, Complex.Gamma_add_one _ hne,
      complex_gamma_add_nat u hu k, Finset.prod_range_succ]
    ring

private lemma exists_gamma_right_half_bound :
    ∃ M : ℝ, 0 ≤ M ∧
      ∀ z : ℂ, 1 / 4 ≤ z.re → ‖Complex.Gamma z‖ ≤ M * Real.exp (11 * ‖z‖ * Real.log (‖z‖ + 2)) := by
  let K : Set ℂ := {u : ℂ | u.re ∈ Icc (1 / 4 : ℝ) (5 / 4) ∧ u.im ∈ Icc (-1 : ℝ) 1}
  have hK_closed : IsClosed K := by
    have h1 : IsClosed {u : ℂ | u.re ∈ Icc (1 / 4 : ℝ) (5 / 4)} :=
      isClosed_Icc.preimage Complex.continuous_re
    have h2 : IsClosed {u : ℂ | u.im ∈ Icc (-1 : ℝ) 1} :=
      isClosed_Icc.preimage Complex.continuous_im
    exact h1.inter h2
  have hK_sub : K ⊆ Metric.closedBall (0 : ℂ) 3 := by
    intro u hu
    rw [Metric.mem_closedBall, dist_zero_right]
    have hre : |u.re| ≤ 2 := by
      rw [abs_le]
      exact ⟨by linarith [hu.1.1], by linarith [hu.1.2]⟩
    have him : |u.im| ≤ 1 := abs_le.mpr hu.2
    calc ‖u‖ ≤ |u.re| + |u.im| := Complex.norm_le_abs_re_add_abs_im u
      _ ≤ 2 + 1 := add_le_add hre him
      _ = 3 := by norm_num
  have hK_cpt : IsCompact K := (isCompact_closedBall (0 : ℂ) 3).of_isClosed_subset hK_closed hK_sub
  have hK_cont : ContinuousOn Complex.Gamma K := by
    intro u hu
    refine (Complex.differentiableAt_Gamma u fun m hm ↦ ?_).continuousAt.continuousWithinAt
    have hre := congrArg Complex.re hm
    simp at hre
    linarith [hu.1.1]
  obtain ⟨M₀, hM₀⟩ := hK_cpt.exists_bound_of_continuousOn hK_cont
  obtain ⟨c_s, C_s, hc0, hcC, hstrip⟩ := norm_complex_gamma_strip_bounds (1 / 4) (5 / 4)
  let M : ℝ := max (max M₀ C_s) 1
  have hM0 : 0 ≤ M := le_trans zero_le_one (le_max_right _ _)
  have hM_strip : ∀ u : ℂ, u.re ∈ Icc (1 / 4 : ℝ) (5 / 4) → ‖Complex.Gamma u‖ ≤ M * (‖u‖ + 1) := by
    intro u hu
    by_cases him : 1 ≤ |u.im|
    · have hbd := (hstrip (σ := u.re) (t := u.im) hu him).2
      have hre_im : (u.re : ℂ) + (u.im : ℂ) * I = u := Complex.re_add_im u
      rw [hre_im] at hbd
      have hexp : Real.exp (-(Real.pi / 2) * |u.im|) ≤ 1 :=
        Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (abs_nonneg _))
      have hrpow : |u.im| ^ (u.re - 1 / 2) ≤ ‖u‖ + 1 := by
        have h1 : |u.im| ^ (u.re - 1 / 2) ≤ |u.im| ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le him (by linarith [hu.2])
        rw [Real.rpow_one] at h1
        exact h1.trans ((Complex.abs_im_le_norm u).trans (by linarith))
      have hC_pos : 0 ≤ C_s := hc0.le.trans hcC
      have hCM : C_s ≤ M := le_trans (le_max_right M₀ C_s) (le_max_left _ 1)
      calc ‖Complex.Gamma u‖
          ≤ C_s * Real.exp (-(Real.pi / 2) * |u.im|) * |u.im| ^ (u.re - 1 / 2) := hbd
        _ ≤ C_s * 1 * (‖u‖ + 1) := by gcongr
        _ = C_s * (‖u‖ + 1) := by ring
        _ ≤ M * (‖u‖ + 1) := mul_le_mul_of_nonneg_right hCM (by positivity)
    · have him' : u.im ∈ Icc (-1 : ℝ) 1 := abs_le.mp (not_le.mp him).le
      have hMM : M₀ ≤ M := le_trans (le_max_left M₀ C_s) (le_max_left _ 1)
      have h1 : 1 ≤ ‖u‖ + 1 := by linarith [norm_nonneg u]
      calc ‖Complex.Gamma u‖ ≤ M₀ := hM₀ u ⟨hu, him'⟩
        _ ≤ M := hMM
        _ = M * 1 := (mul_one M).symm
        _ ≤ M * (‖u‖ + 1) := mul_le_mul_of_nonneg_left h1 hM0
  refine ⟨M, hM0, fun z hz ↦ ?_⟩
  let k : ℕ := Nat.floor (z.re - 1 / 4)
  let u : ℂ := z - (k : ℂ)
  have hu_re : u.re ∈ Icc (1 / 4 : ℝ) (5 / 4) := by
    have hk_le : (k : ℝ) ≤ z.re - 1 / 4 := Nat.floor_le (by linarith)
    have hlt_k : z.re - 1 / 4 < (k : ℝ) + 1 := Nat.lt_floor_add_one (z.re - 1 / 4)
    have hre_eq : u.re = z.re - (k : ℝ) := by simp [u]
    exact ⟨by linarith, by linarith⟩
  have hu_pos : 0 < u.re := by linarith [hu_re.1]
  have hzk : z = u + (k : ℂ) := by simp [u]
  have hnorm_le : ∀ j : ℕ, j ≤ k → ‖u + (j : ℂ)‖ ≤ ‖z‖ := by
    intro j hj
    have hj_re : 0 ≤ (u + (j : ℂ)).re := by
      have : (u + (j : ℂ)).re = u.re + j := by simp
      linarith [hu_pos]
    have hj_le_re : (u + (j : ℂ)).re ≤ z.re := by
      have h1 : (u + (j : ℂ)).re = z.re - (k : ℝ) + (j : ℝ) := by simp [u]
      have hjr : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast hj
      linarith
    have hj_im : (u + (j : ℂ)).im = z.im := by simp [u]
    rw [Complex.norm_eq_sqrt_sq_add_sq, Complex.norm_eq_sqrt_sq_add_sq, hj_im]
    exact Real.sqrt_le_sqrt (add_le_add (sq_le_sq' (by linarith) hj_le_re) le_rfl)
  have hu_norm : ‖u‖ ≤ ‖z‖ := by
    simpa using hnorm_le 0 (Nat.zero_le k)
  have hgamma := complex_gamma_add_nat u hu_pos k
  rw [← hzk] at hgamma
  have hprod_norm : ‖∏ j ∈ Finset.range k, (u + (j : ℂ))‖ ≤ ‖z‖ ^ k := by
    rw [norm_prod]
    calc ∏ j ∈ Finset.range k, ‖u + (j : ℂ)‖
        ≤ ∏ _j ∈ Finset.range k, ‖z‖ := by
          gcongr with j hj
          exact hnorm_le j (Finset.mem_range.mp hj).le
      _ = ‖z‖ ^ k := by simp
  have hz_norm_ge : 1 / 4 ≤ ‖z‖ := hz.trans (Complex.re_le_norm z)
  have hlog2 : 1 / 2 ≤ Real.log (‖z‖ + 2) := by
    have h2 : (2 : ℝ) ≤ ‖z‖ + 2 := by linarith [norm_nonneg z]
    have hlt : 1 / 2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
    exact hlt.le.trans (Real.log_le_log (by norm_num) h2)
  have hk_le_norm : (k : ℝ) ≤ ‖z‖ := by
    have hk1 : (k : ℝ) ≤ z.re - 1 / 4 := Nat.floor_le (by linarith)
    exact hk1.trans (by linarith [Complex.re_le_norm z])
  have hpow_le : ‖z‖ ^ k ≤ Real.exp (‖z‖ * Real.log (‖z‖ + 2)) := by
    have hz_add : ‖z‖ ≤ ‖z‖ + 2 := by linarith
    have hz_add1 : 1 ≤ ‖z‖ + 2 := by linarith [norm_nonneg z]
    calc ‖z‖ ^ k ≤ (‖z‖ + 2) ^ k := pow_le_pow_left₀ (norm_nonneg z) hz_add k
      _ = (‖z‖ + 2) ^ (k : ℝ) := (Real.rpow_natCast _ k).symm
      _ ≤ (‖z‖ + 2) ^ ‖z‖ := Real.rpow_le_rpow_of_exponent_le hz_add1 hk_le_norm
      _ = Real.exp (Real.log (‖z‖ + 2) * ‖z‖) := Real.rpow_def_of_pos (by linarith [norm_nonneg z]) _
      _ = Real.exp (‖z‖ * Real.log (‖z‖ + 2)) := by ring_nf
  have hlin_le : ‖z‖ + 1 ≤ Real.exp (10 * ‖z‖ * Real.log (‖z‖ + 2)) := by
    have h1 : ‖z‖ + 1 ≤ 5 * ‖z‖ := by linarith
    have h2 : 5 * ‖z‖ ≤ 10 * ‖z‖ * Real.log (‖z‖ + 2) := by
      calc 5 * ‖z‖ = 10 * ‖z‖ * (1 / 2) := by ring
        _ ≤ 10 * ‖z‖ * Real.log (‖z‖ + 2) := mul_le_mul_of_nonneg_left hlog2 (by positivity)
    have h3 : 10 * ‖z‖ * Real.log (‖z‖ + 2) ≤ Real.exp (10 * ‖z‖ * Real.log (‖z‖ + 2)) := by
      linarith [Real.add_one_le_exp (10 * ‖z‖ * Real.log (‖z‖ + 2))]
    linarith
  calc ‖Complex.Gamma z‖
      = ‖∏ j ∈ Finset.range k, (u + (j : ℂ))‖ * ‖Complex.Gamma u‖ := by
        rw [hgamma, norm_mul]
    _ ≤ ‖z‖ ^ k * (M * (‖u‖ + 1)) := by
        gcongr
        exact hM_strip u hu_re
    _ ≤ ‖z‖ ^ k * (M * (‖z‖ + 1)) := by gcongr
    _ = M * (‖z‖ ^ k * (‖z‖ + 1)) := by ring
    _ ≤ M * (Real.exp (‖z‖ * Real.log (‖z‖ + 2)) *
          Real.exp (10 * ‖z‖ * Real.log (‖z‖ + 2))) := by
        gcongr
    _ = M * Real.exp (11 * ‖z‖ * Real.log (‖z‖ + 2)) := by
        rw [← Real.exp_add]
        congr 2
        ring

private lemma norm_completedLFunction_half_re_le {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ_ne : χ ≠ 1) :
    ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ ∀ w : ℂ, 1 / 2 ≤ w.re → 2 ≤ ‖w‖ →
      ‖DirichletCharacter.completedLFunction χ w‖ ≤
        C * Real.exp (D * ‖w‖ * Real.log (‖w‖ + 2)) := by
  obtain ⟨M, hM0, hgamma⟩ := exists_gamma_right_half_bound
  let κ : ℝ := parityExp χ
  have hκ0 : 0 ≤ κ := Nat.cast_nonneg _
  let C : ℝ := 4 * (q + 48 * (q : ℝ) ^ 2 + 2) * M
  let D : ℝ := 2 + 11 * (1 + κ / 2) * (Real.log (κ + 2) + 1)
  have hC0 : 0 ≤ C := by positivity
  have hD0 : 0 ≤ D := by
    have : 0 ≤ Real.log (κ + 2) := Real.log_nonneg (by linarith)
    positivity
  refine ⟨C, D, hC0, hD0, fun w hw hw2 ↦ ?_⟩
  have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw2; norm_num at hw2
  have hw_re_pos : 0 < w.re := by linarith
  have hcomp : DirichletCharacter.completedLFunction χ w =
      DirichletCharacter.LFunction χ w *
        ((Real.pi : ℂ) ^ (-(w + (parityExp χ : ℂ)) / 2) *
          Complex.Gamma ((w + (parityExp χ : ℂ)) / 2)) := by
    rw [completedLFunction_eq_mul_gammaFactor χ (Or.inl hw0)
      (gammaFactor_ne_zero_of_re_pos χ hw_re_pos), gammaFactor_eq_pi_mul_Gamma]
  rw [hcomp, norm_mul, norm_mul]
  have hlog4 : 1 ≤ Real.log (‖w‖ + 2) := by
    have h4 : (4 : ℝ) ≤ ‖w‖ + 2 := by linarith
    have h2 : 1 < 2 * Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hl4 : 1 < Real.log 4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      simpa using h2
    exact hl4.le.trans (Real.log_le_log (by norm_num) h4)
  have hL_bd : ‖DirichletCharacter.LFunction χ w‖ ≤
      4 * (q + 48 * (q : ℝ) ^ 2 + 2) * Real.exp (2 * ‖w‖ * Real.log (‖w‖ + 2)) := by
    have hpoly : ‖DirichletCharacter.LFunction χ w‖ ≤ (q + 48 * (q : ℝ) ^ 2 + 2) * (‖w‖ + 2) ^ 2 := by
      by_cases hw2_re : w.re ≤ 2
      · have hstrip := norm_LFunction_strip_poly_le hχ_ne (by linarith : -(1 / 2 : ℝ) ≤ w.re) hw2_re
        have him : |w.im| + 2 ≤ ‖w‖ + 2 := by linarith [Complex.abs_im_le_norm w]
        have hsq : (|w.im| + 2) ^ 2 ≤ (‖w‖ + 2) ^ 2 := pow_le_pow_left₀ (by positivity) him 2
        calc ‖DirichletCharacter.LFunction χ w‖
            ≤ (q + 48 * (q : ℝ) ^ 2) * (|w.im| + 2) ^ 2 := hstrip
          _ ≤ (q + 48 * (q : ℝ) ^ 2) * (‖w‖ + 2) ^ 2 := by gcongr
          _ ≤ (q + 48 * (q : ℝ) ^ 2 + 2) * (‖w‖ + 2) ^ 2 := by
              refine mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      · have h2le : 2 ≤ w.re := (not_le.mp hw2_re).le
        have hL2 := norm_LFunction_le_two_of_two_le_re χ h2le
        have hsq : (1 : ℝ) ≤ (‖w‖ + 2) ^ 2 := by nlinarith [norm_nonneg w]
        calc ‖DirichletCharacter.LFunction χ w‖ ≤ 2 := hL2
          _ ≤ (q + 48 * (q : ℝ) ^ 2 + 2) * 1 := by nlinarith
          _ ≤ (q + 48 * (q : ℝ) ^ 2 + 2) * (‖w‖ + 2) ^ 2 := by gcongr
    have hsq_exp : (‖w‖ + 2) ^ 2 ≤ 4 * Real.exp (2 * ‖w‖ * Real.log (‖w‖ + 2)) := by
      have hw_add : ‖w‖ + 2 ≤ 2 * ‖w‖ := by linarith
      have hsq1 : (‖w‖ + 2) ^ 2 ≤ 4 * ‖w‖ ^ 2 := by
        calc (‖w‖ + 2) ^ 2 ≤ (2 * ‖w‖) ^ 2 := pow_le_pow_left₀ (by positivity) hw_add 2
          _ = 4 * ‖w‖ ^ 2 := by ring
      have hexp1 : ‖w‖ ≤ Real.exp ‖w‖ := by linarith [Real.add_one_le_exp ‖w‖]
      have hexp2 : ‖w‖ ^ 2 ≤ Real.exp (2 * ‖w‖) := by
        calc ‖w‖ ^ 2 ≤ (Real.exp ‖w‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hexp1 2
          _ = Real.exp (2 * ‖w‖) := by rw [← Real.exp_nat_mul]; norm_num
      have hexp3 : Real.exp (2 * ‖w‖) ≤ Real.exp (2 * ‖w‖ * Real.log (‖w‖ + 2)) := by
        refine Real.exp_le_exp.mpr ?_
        calc 2 * ‖w‖ = 2 * ‖w‖ * 1 := by ring
          _ ≤ 2 * ‖w‖ * Real.log (‖w‖ + 2) := mul_le_mul_of_nonneg_left hlog4 (by positivity)
      linarith
    calc ‖DirichletCharacter.LFunction χ w‖
        ≤ (q + 48 * (q : ℝ) ^ 2 + 2) * (‖w‖ + 2) ^ 2 := hpoly
      _ ≤ (q + 48 * (q : ℝ) ^ 2 + 2) * (4 * Real.exp (2 * ‖w‖ * Real.log (‖w‖ + 2))) := by gcongr
      _ = 4 * (q + 48 * (q : ℝ) ^ 2 + 2) * Real.exp (2 * ‖w‖ * Real.log (‖w‖ + 2)) := by ring
  have hpi_bd : ‖(Real.pi : ℂ) ^ (-(w + (parityExp χ : ℂ)) / 2)‖ ≤ 1 := by
    have hre : (-(w + (parityExp χ : ℂ)) / 2).re ≤ 0 := by
      have : (-(w + (parityExp χ : ℂ)) / 2).re = -(w.re + κ) / 2 := by
        simp [κ, Complex.add_re, Complex.natCast_re]
      rw [this]
      linarith
    rw [Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.two_le_pi]) hre
  let z : ℂ := (w + (parityExp χ : ℂ)) / 2
  have hz_re : 1 / 4 ≤ z.re := by
    have : z.re = (w.re + κ) / 2 := by simp [z, κ, Complex.add_re, Complex.natCast_re]
    rw [this]; linarith
  have hz_norm : ‖z‖ ≤ (1 + κ / 2) * ‖w‖ := by
    have h1 : ‖w + (parityExp χ : ℂ)‖ ≤ ‖w‖ + κ := by
      calc ‖w + (parityExp χ : ℂ)‖ ≤ ‖w‖ + ‖(parityExp χ : ℂ)‖ := norm_add_le _ _
        _ = ‖w‖ + κ := by simp [κ]
    have h2 : ‖z‖ = ‖w + (parityExp χ : ℂ)‖ / 2 := by simp [z]
    rw [h2]
    nlinarith
  have hz_log : Real.log (‖z‖ + 2) ≤ (Real.log (κ + 2) + 1) * Real.log (‖w‖ + 2) := by
    have h3 : ‖z‖ + 2 ≤ (κ + 2) * ‖w‖ := by nlinarith
    have h4 : Real.log (‖z‖ + 2) ≤ Real.log ((κ + 2) * ‖w‖) :=
      Real.log_le_log (by positivity) h3
    rw [Real.log_mul (by positivity) (by positivity)] at h4
    have h5 : Real.log ‖w‖ ≤ Real.log (‖w‖ + 2) := Real.log_le_log (by positivity) (by linarith)
    have h6 : Real.log (κ + 2) ≤ Real.log (κ + 2) * Real.log (‖w‖ + 2) := by
      have : 0 ≤ Real.log (κ + 2) := Real.log_nonneg (by linarith)
      nlinarith
    linarith
  have hgamma_bd : ‖Complex.Gamma z‖ ≤
      M * Real.exp ((11 * (1 + κ / 2) * (Real.log (κ + 2) + 1)) * ‖w‖ * Real.log (‖w‖ + 2)) := by
    refine (hgamma z hz_re).trans ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hM0
    calc 11 * ‖z‖ * Real.log (‖z‖ + 2)
        ≤ 11 * ((1 + κ / 2) * ‖w‖) * ((Real.log (κ + 2) + 1) * Real.log (‖w‖ + 2)) := by
          gcongr
          exact Real.log_nonneg (by linarith [norm_nonneg z])
      _ = (11 * (1 + κ / 2) * (Real.log (κ + 2) + 1)) * ‖w‖ * Real.log (‖w‖ + 2) := by ring
  calc ‖DirichletCharacter.LFunction χ w‖ *
        (‖(Real.pi : ℂ) ^ (-(w + (parityExp χ : ℂ)) / 2)‖ * ‖Complex.Gamma z‖)
      ≤ (4 * (q + 48 * (q : ℝ) ^ 2 + 2) * Real.exp (2 * ‖w‖ * Real.log (‖w‖ + 2))) *
          (1 * (M * Real.exp ((11 * (1 + κ / 2) * (Real.log (κ + 2) + 1)) *
            ‖w‖ * Real.log (‖w‖ + 2)))) := by gcongr
    _ = C * (Real.exp (2 * ‖w‖ * Real.log (‖w‖ + 2)) *
          Real.exp ((11 * (1 + κ / 2) * (Real.log (κ + 2) + 1)) *
            ‖w‖ * Real.log (‖w‖ + 2))) := by
        simp only [C]; ring
    _ = C * Real.exp (D * ‖w‖ * Real.log (‖w‖ + 2)) := by
        rw [← Real.exp_add]
        congr 2
        simp only [D]
        ring

theorem norm_completedLFunction_le_exp_norm_mul_log {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) (hq : 2 ≤ q) :
    ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ ∀ w : ℂ, 3 ≤ ‖w‖ →
      ‖DirichletCharacter.completedLFunction χ w‖ ≤
        C * Real.exp (D * ‖w‖ * Real.log (‖w‖ + 2)) := by
  have hχ_ne : χ ≠ 1 := isPrimitive_ne_one hχ hq
  have hstar_ne : star χ ≠ 1 := star_ne_one_of_ne_one hχ_ne
  obtain ⟨C₁, D₁, hC₁0, hD₁0, hbd₁⟩ := norm_completedLFunction_half_re_le hχ_ne
  obtain ⟨C₂, D₂, hC₂0, hD₂0, hbd₂⟩ := norm_completedLFunction_half_re_le hstar_ne
  let C : ℝ := max C₁ C₂
  let D : ℝ := max D₁ (4 * D₂ + 2 * Real.log q + 2)
  have hC0 : 0 ≤ C := le_max_of_le_left hC₁0
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_of_lt hq
  have hlogq : 0 ≤ Real.log q := Real.log_nonneg hq1
  have hD0 : 0 ≤ D := le_max_of_le_left hD₁0
  refine ⟨C, D, hC0, hD0, fun w hw3 ↦ ?_⟩
  have hw2 : 2 ≤ ‖w‖ := by linarith
  have hlog_ge1 : 1 ≤ Real.log (‖w‖ + 2) := by
    have h4 : (4 : ℝ) ≤ ‖w‖ + 2 := by linarith
    have h2 : 1 < 2 * Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hl4 : 1 < Real.log 4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      simpa using h2
    exact hl4.le.trans (Real.log_le_log (by norm_num) h4)
  by_cases hre : 1 / 2 ≤ w.re
  · calc ‖DirichletCharacter.completedLFunction χ w‖
        ≤ C₁ * Real.exp (D₁ * ‖w‖ * Real.log (‖w‖ + 2)) := hbd₁ w hre hw2
      _ ≤ C * Real.exp (D * ‖w‖ * Real.log (‖w‖ + 2)) := by
          gcongr
          · exact le_max_left _ _
          · exact le_max_left _ _
  · have hre_lt : w.re < 1 / 2 := not_le.mp hre
    have h1w_re : 1 / 2 ≤ (1 - w).re := by simp; linarith
    have h1w_norm2 : 2 ≤ ‖1 - w‖ := by
      have : ‖w‖ - ‖(1 : ℂ)‖ ≤ ‖w - 1‖ := norm_sub_norm_le w 1
      rw [norm_one, norm_sub_rev] at this
      linarith
    have h1w_norm_le : ‖1 - w‖ ≤ 2 * ‖w‖ := by
      calc ‖1 - w‖ ≤ ‖(1 : ℂ)‖ + ‖w‖ := norm_sub_le 1 w
        _ = 1 + ‖w‖ := by rw [norm_one]
        _ ≤ 2 * ‖w‖ := by linarith
    have hlog_1w : Real.log (‖1 - w‖ + 2) ≤ Real.log (‖w‖ + 2) + Real.log 2 := by
      have hsub : ‖1 - w‖ + 2 ≤ 2 * (‖w‖ + 2) := by linarith
      calc Real.log (‖1 - w‖ + 2) ≤ Real.log (2 * (‖w‖ + 2)) :=
            Real.log_le_log (by positivity) hsub
        _ = Real.log 2 + Real.log (‖w‖ + 2) := Real.log_mul (by norm_num) (by positivity)
        _ = Real.log (‖w‖ + 2) + Real.log 2 := by ring
    have hfeq := completedLFunction_one_sub_primitive hχ (1 - w)
    have h11 : 1 - (1 - w) = w := by ring
    rw [h11] at hfeq
    rw [hfeq, norm_mul, norm_mul, norm_rootNumber_primitive hχ, mul_one]
    have hq_bd : ‖(q : ℂ) ^ ((1 - w) - 1 / 2)‖ ≤
        Real.exp ((2 * Real.log q) * ‖w‖ * Real.log (‖w‖ + 2)) := by
      have hq_pos : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hq_pos]
      have hre_exp : ((1 - w) - 1 / 2).re = 1 / 2 - w.re := by simp; ring
      rw [hre_exp]
      have hexp_le : 1 / 2 - w.re ≤ 2 * ‖w‖ := by
        linarith [neg_le_abs w.re, Complex.abs_re_le_norm w]
      calc (q : ℝ) ^ (1 / 2 - w.re) ≤ (q : ℝ) ^ (2 * ‖w‖) :=
            Real.rpow_le_rpow_of_exponent_le hq1 hexp_le
        _ = Real.exp (Real.log q * (2 * ‖w‖)) := Real.rpow_def_of_pos hq_pos _
        _ ≤ Real.exp ((2 * Real.log q) * ‖w‖ * Real.log (‖w‖ + 2)) := by
            refine Real.exp_le_exp.mpr ?_
            calc Real.log q * (2 * ‖w‖) = (2 * Real.log q) * ‖w‖ * 1 := by ring
              _ ≤ (2 * Real.log q) * ‖w‖ * Real.log (‖w‖ + 2) :=
                  mul_le_mul_of_nonneg_left hlog_ge1 (by positivity)
    have hcomp_bd : ‖DirichletCharacter.completedLFunction (star χ) (1 - w)‖ ≤
        C₂ * Real.exp ((4 * D₂ + 2) * ‖w‖ * Real.log (‖w‖ + 2)) := by
      refine (hbd₂ (1 - w) h1w_re h1w_norm2).trans ?_
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC₂0
      have hlog2_le : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
      have hD₂_1w : D₂ * ‖1 - w‖ * Real.log (‖1 - w‖ + 2) ≤
          D₂ * (2 * ‖w‖) * (Real.log (‖w‖ + 2) + 1) := by
        gcongr
        · exact Real.log_nonneg (by linarith [norm_nonneg (1 - w)])
        · linarith
      have hw_mul : 2 * D₂ * ‖w‖ ≤ 2 * D₂ * ‖w‖ * Real.log (‖w‖ + 2) := by
        calc 2 * D₂ * ‖w‖ = 2 * D₂ * ‖w‖ * 1 := by ring
          _ ≤ 2 * D₂ * ‖w‖ * Real.log (‖w‖ + 2) := mul_le_mul_of_nonneg_left hlog_ge1 (by positivity)
      have hwl_nonneg : 0 ≤ ‖w‖ * Real.log (‖w‖ + 2) := by positivity
      calc D₂ * ‖1 - w‖ * Real.log (‖1 - w‖ + 2)
          ≤ D₂ * (2 * ‖w‖) * (Real.log (‖w‖ + 2) + 1) := hD₂_1w
        _ = 2 * D₂ * ‖w‖ * Real.log (‖w‖ + 2) + 2 * D₂ * ‖w‖ := by ring
        _ ≤ 2 * D₂ * ‖w‖ * Real.log (‖w‖ + 2) + 2 * D₂ * ‖w‖ * Real.log (‖w‖ + 2) := by linarith
        _ = 4 * D₂ * (‖w‖ * Real.log (‖w‖ + 2)) := by ring
        _ ≤ (4 * D₂ + 2) * ‖w‖ * Real.log (‖w‖ + 2) := by nlinarith
    calc ‖(q : ℂ) ^ ((1 - w) - 1 / 2)‖ *
          ‖DirichletCharacter.completedLFunction (star χ) (1 - w)‖
        ≤ Real.exp ((2 * Real.log q) * ‖w‖ * Real.log (‖w‖ + 2)) *
            (C₂ * Real.exp ((4 * D₂ + 2) * ‖w‖ * Real.log (‖w‖ + 2))) := by gcongr
      _ = C₂ * Real.exp ((4 * D₂ + 2 * Real.log q + 2) * ‖w‖ * Real.log (‖w‖ + 2)) := by
          rw [mul_left_comm, ← Real.exp_add]
          congr 2
          ring
      _ ≤ C * Real.exp (D * ‖w‖ * Real.log (‖w‖ + 2)) := by
          gcongr
          · exact le_max_right _ _
          · exact le_max_right _ _

theorem entireOrderLe_completedLFunction_one {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) (hq : 2 ≤ q) :
    EntireOrderLe (DirichletCharacter.completedLFunction χ) 1 := by
  have hχ_ne : χ ≠ 1 := isPrimitive_ne_one hχ hq
  have hdiff : Differentiable ℂ (DirichletCharacter.completedLFunction χ) :=
    differentiable_completedLFunction_of_ne_one hχ_ne
  refine entireOrderLe_of_eventually_exp hdiff fun δ hδ ↦ ?_
  obtain ⟨C, D, hC0, hD0, hbd⟩ := norm_completedLFunction_le_exp_norm_mul_log hχ hq
  refine ⟨C, D * (1 + 1 / δ), 3, by norm_num, fun w hw3 ↦ ?_⟩
  refine (hbd w hw3).trans ?_
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC0
  have hw0 : 0 < ‖w‖ := by linarith
  have hw1 : 1 ≤ ‖w‖ := by linarith
  have hlog2 : Real.log (‖w‖ + 2) ≤ (1 + 1 / δ) * ‖w‖ ^ δ := by
    have h2w : ‖w‖ + 2 ≤ 2 * ‖w‖ := by linarith
    have hlog_mul : Real.log (‖w‖ + 2) ≤ Real.log 2 + Real.log ‖w‖ := by
      calc Real.log (‖w‖ + 2) ≤ Real.log (2 * ‖w‖) := Real.log_le_log (by positivity) h2w
        _ = Real.log 2 + Real.log ‖w‖ := Real.log_mul (by norm_num) hw0.ne'
    have hlog2_le1 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    have hpow_ge1 : 1 ≤ ‖w‖ ^ δ := Real.one_le_rpow hw1 hδ.le
    have hlog_pow : Real.log ‖w‖ ≤ (1 / δ) * ‖w‖ ^ δ := by
      have hdelta : Real.log (‖w‖ ^ δ) = δ * Real.log ‖w‖ := Real.log_rpow hw0 δ
      have hlin : Real.log (‖w‖ ^ δ) ≤ ‖w‖ ^ δ := by
        linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hw0 δ)]
      calc Real.log ‖w‖ = (1 / δ) * (δ * Real.log ‖w‖) := by field_simp [hδ.ne']
        _ = (1 / δ) * Real.log (‖w‖ ^ δ) := by rw [hdelta]
        _ ≤ (1 / δ) * ‖w‖ ^ δ := mul_le_mul_of_nonneg_left hlin (by positivity)
    nlinarith
  have hmul : ‖w‖ * ‖w‖ ^ δ = ‖w‖ ^ (1 + δ) := by
    rw [Real.rpow_add hw0, Real.rpow_one]
  calc D * ‖w‖ * Real.log (‖w‖ + 2)
      ≤ D * ‖w‖ * ((1 + 1 / δ) * ‖w‖ ^ δ) := mul_le_mul_of_nonneg_left hlog2 (by positivity)
    _ = D * (1 + 1 / δ) * (‖w‖ * ‖w‖ ^ δ) := by ring
    _ = D * (1 + 1 / δ) * ‖w‖ ^ (1 + δ) := by rw [hmul]

theorem hasFiniteOrder_completedLFunction {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) (hq : 2 ≤ q) :
    HasFiniteOrder (DirichletCharacter.completedLFunction χ) :=
  ⟨1, zero_le_one, entireOrderLe_completedLFunction_one hχ hq⟩

end EntirenessAndOrder

section HadamardAndLogDeriv

private lemma completedLFunction_ne_zero_fn {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) (hq : 2 ≤ q) :
    DirichletCharacter.completedLFunction χ ≠ 0 := by
  intro h
  have h2 := congrFun h (2 : ℂ)
  exact DirichletCharacter.completedLFunction_ne_zero_of_one_le_re χ
    (Or.inl (isPrimitive_ne_one hχ hq)) (by norm_num : (1 : ℝ) ≤ (2 : ℂ).re) h2

private lemma analyticOrderNatAt_completedLFunction_zero {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) (hq : 2 ≤ q) :
    analyticOrderNatAt (DirichletCharacter.completedLFunction χ) 0 = 0 := by
  have h0 : DirichletCharacter.completedLFunction χ 0 ≠ 0 :=
    completedLFunction_ne_zero_of_re_nonpos_of_isPrimitive hχ hq (by norm_num)
  simp [analyticOrderNatAt, analyticOrderAt_eq_zero.mpr (Or.inr h0)]

theorem hadamard_factorization_completedLFunction {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) (hq : 2 ≤ q) :
    (∃ (zs : List ℂ) (A B : ℂ),
        (∀ a ∈ zs, a ∈ CriticalStripZerosL χ) ∧
          (∀ z : ℂ, z ≠ 0 → List.count z zs =
            analyticOrderNatAt (DirichletCharacter.completedLFunction χ) z) ∧
          ∀ z : ℂ, DirichletCharacter.completedLFunction χ z =
            Complex.exp (A + B * z) *
              (zs.map fun a ↦ weierstrassPrimaryFactor 1 (z / a)).prod) ∨
      (∃ (a : ℕ → ℂ) (A B : ℂ),
        (∀ n : ℕ, a n ∈ CriticalStripZerosL χ) ∧
          (∀ R : ℝ, {n | ‖a n‖ ≤ R}.Finite) ∧
          (∀ z : ℂ, z ≠ 0 → {n | a n = z}.ncard =
            analyticOrderNatAt (DirichletCharacter.completedLFunction χ) z) ∧
          (Summable fun n : ℕ ↦ ‖a n‖ ^ (-2 : ℝ)) ∧
          ∀ z : ℂ, DirichletCharacter.completedLFunction χ z =
            Complex.exp (A + B * z) * canonicalProduct a 1 z) := by
  have hχ_ne : χ ≠ 1 := isPrimitive_ne_one hχ hq
  have hdiff := differentiable_completedLFunction_of_ne_one hχ_ne
  have hne := completedLFunction_ne_zero_fn hχ hq
  have hord := entireOrderLe_completedLFunction_one hχ hq
  have h0 := analyticOrderNatAt_completedLFunction_zero hχ hq
  rcases hadamard_factorization_genus_one hdiff hne zero_le_one hord (by norm_num : (1 : ℝ) < 2) with
    ⟨zs, A, B, hzs0, hcount, hprod⟩ | ⟨a, A, B, ha0, hfin, hncard, hsum, hprod⟩
  · refine Or.inl ⟨zs, A, B, fun a ha ↦ ?_, hcount, fun z ↦ ?_⟩
    · have hcnt : List.count a zs ≠ 0 := Nat.ne_of_gt (List.count_pos_iff.mpr ha)
      have ha0' : a ≠ 0 := hzs0 a ha
      rw [hcount a ha0'] at hcnt
      have hzero : DirichletCharacter.completedLFunction χ a = 0 :=
        apply_eq_zero_of_analyticOrderNatAt_ne_zero hcnt
      exact (completedLFunction_eq_zero_iff_criticalStrip hχ hq a).mp hzero
    · simpa [h0] using hprod z
  · refine Or.inr ⟨a, A, B, fun n ↦ ?_, hfin, hncard, hsum, fun z ↦ ?_⟩
    · have hfin_n : {k : ℕ | a k = a n}.Finite :=
        (hfin ‖a n‖).subset fun k hk ↦ show ‖a k‖ ≤ ‖a n‖ by rw [show a k = a n from hk]
      have hne_empty : {k : ℕ | a k = a n}.Nonempty := ⟨n, rfl⟩
      have hpos : 0 < {k : ℕ | a k = a n}.ncard :=
        Set.ncard_pos hfin_n |>.mpr hne_empty
      have hord_ne : analyticOrderNatAt (DirichletCharacter.completedLFunction χ) (a n) ≠ 0 := by
        rw [← hncard (a n) (ha0 n)]
        exact hpos.ne'
      have hzero : DirichletCharacter.completedLFunction χ (a n) = 0 :=
        apply_eq_zero_of_analyticOrderNatAt_ne_zero hord_ne
      exact (completedLFunction_eq_zero_iff_criticalStrip hχ hq (a n)).mp hzero
    · simpa [h0] using hprod z

theorem hadamard_logDeriv_completedLFunction {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) (hq : 2 ≤ q) :
    (∃ (zs : List ℂ) (A B : ℂ),
        (∀ a ∈ zs, a ∈ CriticalStripZerosL χ) ∧
          (∀ z : ℂ, z ≠ 0 → List.count z zs =
            analyticOrderNatAt (DirichletCharacter.completedLFunction χ) z) ∧
          (∀ z : ℂ, DirichletCharacter.completedLFunction χ z =
            Complex.exp (A + B * z) *
              (zs.map fun a ↦ weierstrassPrimaryFactor 1 (z / a)).prod) ∧
          ∀ z : ℂ, z ≠ 0 → DirichletCharacter.completedLFunction χ z ≠ 0 →
            deriv (DirichletCharacter.completedLFunction χ) z /
              DirichletCharacter.completedLFunction χ z =
              B + (zs.map fun a ↦ 1 / (z - a) + 1 / a).sum) ∨
      (∃ (a : ℕ → ℂ) (A B : ℂ),
        (∀ n : ℕ, a n ∈ CriticalStripZerosL χ) ∧
          (∀ R : ℝ, {n | ‖a n‖ ≤ R}.Finite) ∧
          (∀ z : ℂ, z ≠ 0 → {n | a n = z}.ncard =
            analyticOrderNatAt (DirichletCharacter.completedLFunction χ) z) ∧
          (Summable fun n : ℕ ↦ ‖a n‖ ^ (-2 : ℝ)) ∧
          (∀ z : ℂ, DirichletCharacter.completedLFunction χ z =
            Complex.exp (A + B * z) * canonicalProduct a 1 z) ∧
          ∀ z : ℂ, z ≠ 0 → DirichletCharacter.completedLFunction χ z ≠ 0 →
            deriv (DirichletCharacter.completedLFunction χ) z /
              DirichletCharacter.completedLFunction χ z =
              B + ∑' n : ℕ, (1 / (z - a n) + 1 / a n)) := by
  have hχ_ne : χ ≠ 1 := isPrimitive_ne_one hχ hq
  have hdiff := differentiable_completedLFunction_of_ne_one hχ_ne
  have hne := completedLFunction_ne_zero_fn hχ hq
  have hord := entireOrderLe_completedLFunction_one hχ hq
  have h0 := analyticOrderNatAt_completedLFunction_zero hχ hq
  rcases hadamard_logDeriv_genus_one hdiff hne zero_le_one hord (by norm_num : (1 : ℝ) < 2) with
    ⟨zs, A, B, hzs0, hcount, hprod, hlog⟩ | ⟨a, A, B, ha0, hfin, hncard, hsum, hprod, hlog⟩
  · refine Or.inl ⟨zs, A, B, fun a ha ↦ ?_, hcount, fun z ↦ ?_, fun z hz0 hfz ↦ ?_⟩
    · have hcnt : List.count a zs ≠ 0 := Nat.ne_of_gt (List.count_pos_iff.mpr ha)
      rw [hcount a (hzs0 a ha)] at hcnt
      exact (completedLFunction_eq_zero_iff_criticalStrip hχ hq a).mp
        (apply_eq_zero_of_analyticOrderNatAt_ne_zero hcnt)
    · simpa [h0] using hprod z
    · simpa [h0] using hlog z hz0 hfz
  · refine Or.inr ⟨a, A, B, fun n ↦ ?_, hfin, hncard, hsum, fun z ↦ ?_, fun z hz0 hfz ↦ ?_⟩
    · have hfin_n : {k : ℕ | a k = a n}.Finite :=
        (hfin ‖a n‖).subset fun k hk ↦ show ‖a k‖ ≤ ‖a n‖ by rw [show a k = a n from hk]
      have hpos : 0 < {k : ℕ | a k = a n}.ncard :=
        Set.ncard_pos hfin_n |>.mpr ⟨n, rfl⟩
      have hord_ne : analyticOrderNatAt (DirichletCharacter.completedLFunction χ) (a n) ≠ 0 := by
        rw [← hncard (a n) (ha0 n)]
        exact hpos.ne'
      exact (completedLFunction_eq_zero_iff_criticalStrip hχ hq (a n)).mp
        (apply_eq_zero_of_analyticOrderNatAt_ne_zero hord_ne)
    · simpa [h0] using hprod z
    · simpa [h0] using hlog z hz0 hfz

theorem logDeriv_gammaFactor_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : DirichletCharacter.gammaFactor χ s ≠ 0) :
    logDeriv (DirichletCharacter.gammaFactor χ) s =
      -(1 / 2 : ℂ) * (Real.log Real.pi : ℂ) +
        (1 / 2 : ℂ) * AnalyticTools.Gamma.digamma ((s + (parityExp χ : ℂ)) / 2) := by
  have heq : DirichletCharacter.gammaFactor χ =
      (fun w : ℂ ↦ (Real.pi : ℂ) ^ (-(w + (parityExp χ : ℂ)) / 2)) *
        (fun w : ℂ ↦ Complex.Gamma ((w + (parityExp χ : ℂ)) / 2)) := by
    ext w
    exact gammaFactor_eq_pi_mul_Gamma χ w
  rw [heq]
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  let f₁ : ℂ → ℂ := fun w ↦ (Real.pi : ℂ) ^ (-(w + (parityExp χ : ℂ)) / 2)
  let f₂ : ℂ → ℂ := fun w ↦ Complex.Gamma ((w + (parityExp χ : ℂ)) / 2)
  have hf₁_ne : f₁ s ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hpi_ne)
  have hf₂_ne : f₂ s ≠ 0 := by
    intro h2
    apply hs
    rw [heq]
    simp [f₂, h2]
  have hnopole : ∀ m : ℕ, (s + (parityExp χ : ℂ)) / 2 ≠ -(m : ℂ) := by
    intro m hm
    apply hs
    rw [gammaFactor_eq_zero_iff]
    exact ⟨m, by linear_combination 2 * hm⟩
  have hf₁_deriv : HasDerivAt f₁
      ((-(1 / 2 : ℂ) * Complex.log (Real.pi : ℂ)) * f₁ s) s := by
    have hg : HasDerivAt (fun w : ℂ ↦ -(w + (parityExp χ : ℂ)) / 2) (-(1 / 2 : ℂ)) s := by
      have h0 : HasDerivAt (fun w : ℂ ↦ w + (parityExp χ : ℂ)) 1 s :=
        (hasDerivAt_id s).add_const _
      exact (h0.neg.div_const 2).congr_deriv (by ring)
    have hc := hg.const_cpow (Or.inl hpi_ne)
    convert hc using 1
    simp only [f₁]
    ring
  have hf₂_diff_g : HasDerivAt (fun w : ℂ ↦ (w + (parityExp χ : ℂ)) / 2) (1 / 2 : ℂ) s := by
    have h0 : HasDerivAt (fun w : ℂ ↦ w + (parityExp χ : ℂ)) 1 s :=
      (hasDerivAt_id s).add_const _
    simpa using h0.div_const 2
  have hG_diff : DifferentiableAt ℂ Complex.Gamma ((s + (parityExp χ : ℂ)) / 2) :=
    Complex.differentiableAt_Gamma _ hnopole
  have hf₂_deriv : HasDerivAt f₂
      (deriv Complex.Gamma ((s + (parityExp χ : ℂ)) / 2) * (1 / 2 : ℂ)) s :=
    hG_diff.hasDerivAt.comp s hf₂_diff_g
  rw [logDeriv_mul s hf₁_ne hf₂_ne hf₁_deriv.differentiableAt hf₂_deriv.differentiableAt]
  have hlog₁ : logDeriv f₁ s = -(1 / 2 : ℂ) * (Real.log Real.pi : ℂ) := by
    rw [logDeriv_apply, hf₁_deriv.deriv, mul_div_cancel_right₀ _ hf₁_ne,
      Complex.ofReal_log Real.pi_pos.le]
  have hlog₂ : logDeriv f₂ s =
      (1 / 2 : ℂ) * AnalyticTools.Gamma.digamma ((s + (parityExp χ : ℂ)) / 2) := by
    rw [logDeriv_apply, hf₂_deriv.deriv, AnalyticTools.Gamma.digamma_def]
    dsimp only [f₂]
    ring
  rw [hlog₁, hlog₂]

theorem logDeriv_completedLFunction_eq_add_gammaFactor {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hq : 2 ≤ q) {s : ℂ}
    (hs1 : χ ≠ 1 ∨ s ≠ 1) (hLs : DirichletCharacter.LFunction χ s ≠ 0)
    (hGs : DirichletCharacter.gammaFactor χ s ≠ 0) :
    logDeriv (DirichletCharacter.completedLFunction χ) s =
      logDeriv (DirichletCharacter.LFunction χ) s +
        (-(1 / 2 : ℂ) * (Real.log Real.pi : ℂ) +
          (1 / 2 : ℂ) * AnalyticTools.Gamma.digamma ((s + (parityExp χ : ℂ)) / 2)) := by
  have hq1 : q ≠ 1 := by omega
  have hG_cont : ContinuousAt (DirichletCharacter.gammaFactor χ) s := by
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hnopole : ∀ m : ℕ, (s + (parityExp χ : ℂ)) / 2 ≠ -(m : ℂ) := by
      intro m hm
      apply hGs
      rw [gammaFactor_eq_zero_iff]
      exact ⟨m, by linear_combination 2 * hm⟩
    have hdiff : DifferentiableAt ℂ (DirichletCharacter.gammaFactor χ) s := by
      have heq : DirichletCharacter.gammaFactor χ =
          fun w ↦ (Real.pi : ℂ) ^ (-(w + (parityExp χ : ℂ)) / 2) *
            Complex.Gamma ((w + (parityExp χ : ℂ)) / 2) := by
        ext w; exact gammaFactor_eq_pi_mul_Gamma χ w
      rw [heq]
      refine DifferentiableAt.mul ?_ ?_
      · exact (((differentiableAt_id.add (differentiableAt_const _)).neg.div_const 2).const_cpow
          (Or.inl hpi_ne))
      · exact (Complex.differentiableAt_Gamma _ hnopole).comp s
          ((differentiableAt_id.add (differentiableAt_const _)).div_const 2)
    exact hdiff.continuousAt
  have hev : DirichletCharacter.completedLFunction χ =ᶠ[𝓝 s]
      DirichletCharacter.LFunction χ * DirichletCharacter.gammaFactor χ := by
    filter_upwards [hG_cont.eventually_ne hGs] with w hw
    exact completedLFunction_eq_mul_gammaFactor χ (Or.inr hq1) hw
  rw [(logDeriv_congr_nhds hev).eq_of_nhds]
  have hL_diff : DifferentiableAt ℂ (DirichletCharacter.LFunction χ) s :=
    DirichletCharacter.differentiableAt_LFunction χ s hs1.symm
  have hG_diff : DifferentiableAt ℂ (DirichletCharacter.gammaFactor χ) s := by
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hnopole : ∀ m : ℕ, (s + (parityExp χ : ℂ)) / 2 ≠ -(m : ℂ) := by
      intro m hm
      apply hGs
      rw [gammaFactor_eq_zero_iff]
      exact ⟨m, by linear_combination 2 * hm⟩
    have heq : DirichletCharacter.gammaFactor χ =
        fun w ↦ (Real.pi : ℂ) ^ (-(w + (parityExp χ : ℂ)) / 2) *
          Complex.Gamma ((w + (parityExp χ : ℂ)) / 2) := by
      ext w; exact gammaFactor_eq_pi_mul_Gamma χ w
    rw [heq]
    refine DifferentiableAt.mul ?_ ?_
    · exact (((differentiableAt_id.add (differentiableAt_const _)).neg.div_const 2).const_cpow
        (Or.inl hpi_ne))
    · exact (Complex.differentiableAt_Gamma _ hnopole).comp s
        ((differentiableAt_id.add (differentiableAt_const _)).div_const 2)
  rw [logDeriv_mul s hLs hGs hL_diff hG_diff, logDeriv_gammaFactor_eq χ hGs]

lemma logDeriv_completedLFunction_eq_add_gammaFactor_eq {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hq : 2 ≤ q) {s : ℂ}
    (hs1 : χ ≠ 1 ∨ s ≠ 1) (hLs : DirichletCharacter.LFunction χ s ≠ 0)
    (hGs : DirichletCharacter.gammaFactor χ s ≠ 0) :
    logDeriv (DirichletCharacter.completedLFunction χ) s =
      logDeriv (DirichletCharacter.LFunction χ) s +
        (-(1 / 2 : ℂ) * (Real.log Real.pi : ℂ) +
          (1 / 2 : ℂ) * AnalyticTools.Gamma.digamma ((s + (parityExp χ : ℂ)) / 2)) :=
  logDeriv_completedLFunction_eq_add_gammaFactor χ hq hs1 hLs hGs

theorem hadamard_logDeriv_LFunction_primitive {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) (hq : 2 ≤ q) :
    (∃ (zs : List ℂ) (B : ℂ),
        (∀ a ∈ zs, a ∈ CriticalStripZerosL χ) ∧
          (∀ z : ℂ, z ≠ 0 → List.count z zs =
            analyticOrderNatAt (DirichletCharacter.completedLFunction χ) z) ∧
          ∀ s : ℂ, s ≠ 0 → DirichletCharacter.LFunction χ s ≠ 0 →
            DirichletCharacter.gammaFactor χ s ≠ 0 →
              deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s =
                B + (1 / 2 : ℂ) * (Real.log Real.pi : ℂ) -
                  (1 / 2 : ℂ) * AnalyticTools.Gamma.digamma ((s + (parityExp χ : ℂ)) / 2) +
                  (zs.map fun a ↦ 1 / (s - a) + 1 / a).sum) ∨
      (∃ (a : ℕ → ℂ) (B : ℂ),
        (∀ n : ℕ, a n ∈ CriticalStripZerosL χ) ∧
          (∀ R : ℝ, {n | ‖a n‖ ≤ R}.Finite) ∧
          (∀ z : ℂ, z ≠ 0 → {n | a n = z}.ncard =
            analyticOrderNatAt (DirichletCharacter.completedLFunction χ) z) ∧
          (Summable fun n : ℕ ↦ ‖a n‖ ^ (-2 : ℝ)) ∧
          ∀ s : ℂ, s ≠ 0 → DirichletCharacter.LFunction χ s ≠ 0 →
            DirichletCharacter.gammaFactor χ s ≠ 0 →
              deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s =
                B + (1 / 2 : ℂ) * (Real.log Real.pi : ℂ) -
                  (1 / 2 : ℂ) * AnalyticTools.Gamma.digamma ((s + (parityExp χ : ℂ)) / 2) +
                  ∑' n : ℕ, (1 / (s - a n) + 1 / a n)) := by
  have hχ_ne : χ ≠ 1 := isPrimitive_ne_one hχ hq
  have hq1 : q ≠ 1 := by omega
  rcases hadamard_logDeriv_completedLFunction hχ hq with
    ⟨zs, A, B, hzs, hcount, _, hlog⟩ | ⟨a, A, B, ha, hfin, hncard, hsum, _, hlog⟩
  · refine Or.inl ⟨zs, B, hzs, hcount, fun s hs0 hLs hGs ↦ ?_⟩
    have hcomp_ne : DirichletCharacter.completedLFunction χ s ≠ 0 := by
      rw [completedLFunction_eq_mul_gammaFactor χ (Or.inr hq1) hGs]
      exact mul_ne_zero hLs hGs
    have hsplit := logDeriv_completedLFunction_eq_add_gammaFactor χ hq (Or.inl hχ_ne) hLs hGs
    rw [logDeriv_apply, logDeriv_apply, hlog s hs0 hcomp_ne] at hsplit
    linear_combination -hsplit
  · refine Or.inr ⟨a, B, ha, hfin, hncard, hsum, fun s hs0 hLs hGs ↦ ?_⟩
    have hcomp_ne : DirichletCharacter.completedLFunction χ s ≠ 0 := by
      rw [completedLFunction_eq_mul_gammaFactor χ (Or.inr hq1) hGs]
      exact mul_ne_zero hLs hGs
    have hsplit := logDeriv_completedLFunction_eq_add_gammaFactor χ hq (Or.inl hχ_ne) hLs hGs
    rw [logDeriv_apply, logDeriv_apply, hlog s hs0 hcomp_ne] at hsplit
    linear_combination -hsplit

private lemma principalChar_mul_eq_self {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) :
    principalChar q * ψ = ψ := by
  ext a
  simp [principalChar]

private lemma differentiableAt_finset_prod_fn {ι : Type*} (S : Finset ι)
    (f : ι → ℂ → ℂ) (s : ℂ) (hf : ∀ i ∈ S, DifferentiableAt ℂ (f i) s) :
    DifferentiableAt ℂ (fun w : ℂ ↦ ∏ i ∈ S, f i w) s := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [differentiableAt_const]
  | insert a S ha ih =>
    have ha_diff : DifferentiableAt ℂ (f a) s := hf a (Finset.mem_insert_self a S)
    have hS_diff : DifferentiableAt ℂ (fun w : ℂ ↦ ∏ i ∈ S, f i w) s :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simpa only [Finset.prod_insert ha] using ha_diff.fun_mul hS_diff

lemma neZero_conductor {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    NeZero χ.conductor :=
  ⟨(Nat.pos_of_dvd_of_pos (conductor_dvd χ) (NeZero.pos q)).ne'⟩

theorem logDeriv_LFunction_eq_primitive_add_euler {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q)
    [NeZero χ.conductor] {s : ℂ} (hχs : χ ≠ 1 ∨ s ≠ 1)
    (hψs : DirichletCharacter.LFunction χ.primitiveCharacter s ≠ 0)
    (heul : ∀ p ∈ q.primeFactors, 1 - χ.primitiveCharacter p * (p : ℂ) ^ (-s) ≠ 0) :
    deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s =
      deriv (DirichletCharacter.LFunction χ.primitiveCharacter) s /
          DirichletCharacter.LFunction χ.primitiveCharacter s +
        ∑ p ∈ q.primeFactors,
          (χ.primitiveCharacter p * Complex.log (p : ℂ) * (p : ℂ) ^ (-s)) /
            (1 - χ.primitiveCharacter p * (p : ℂ) ^ (-s)) := by
  let ψ := χ.primitiveCharacter
  have hψ_ne_or : ψ ≠ 1 ∨ s ≠ 1 := by
    rcases hχs with hχ | hs
    · refine Or.inl ?_
      intro h1
      apply hχ
      have hch : DirichletCharacter.changeLevel (conductor_dvd χ) ψ = χ := by
        rw [← principalChar_mul_eq_self (DirichletCharacter.changeLevel (conductor_dvd χ) ψ)]
        exact (induced_factorization_eq χ).symm
      rw [← hch, h1]
      exact DirichletCharacter.changeLevel_one _
    · exact Or.inr hs
  have hopen : IsOpen {w : ℂ | ψ ≠ 1 ∨ w ≠ 1} := by
    by_cases h : ψ = 1 <;> simp [h, isOpen_ne]
  have hev : DirichletCharacter.LFunction χ =ᶠ[𝓝 s]
      DirichletCharacter.LFunction ψ *
        (fun w : ℂ ↦ ∏ p ∈ q.primeFactors, (1 - ψ p * (p : ℂ) ^ (-w))) := by
    filter_upwards [hopen.mem_nhds hψ_ne_or] with w hw
    have hch : DirichletCharacter.changeLevel (conductor_dvd χ) ψ = χ := by
      rw [← principalChar_mul_eq_self (DirichletCharacter.changeLevel (conductor_dvd χ) ψ)]
      exact (induced_factorization_eq χ).symm
    change DirichletCharacter.LFunction χ w =
      DirichletCharacter.LFunction ψ w * ∏ p ∈ q.primeFactors, (1 - ψ p * (p : ℂ) ^ (-w))
    conv_lhs => rw [← hch]
    exact LFunction_changeLevel_eq (conductor_dvd χ) ψ hw
  have hg_diff : ∀ p ∈ q.primeFactors,
      DifferentiableAt ℂ (fun w : ℂ ↦ 1 - ψ p * (p : ℂ) ^ (-w)) s := by
    intro p hp
    have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_mem_primeFactors hp).ne'
    exact (differentiableAt_const 1).sub
      ((differentiableAt_const _).mul ((differentiableAt_id.neg).const_cpow (Or.inl hp_ne)))
  have hprod_ne : (∏ p ∈ q.primeFactors, (1 - ψ p * (p : ℂ) ^ (-s))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr heul
  have hprod_diff : DifferentiableAt ℂ
      (fun w : ℂ ↦ ∏ p ∈ q.primeFactors, (1 - ψ p * (p : ℂ) ^ (-w))) s :=
    differentiableAt_finset_prod_fn q.primeFactors (fun p w ↦ 1 - ψ p * (p : ℂ) ^ (-w)) s hg_diff
  have hψ_diff : DifferentiableAt ℂ (DirichletCharacter.LFunction ψ) s :=
    DirichletCharacter.differentiableAt_LFunction ψ s hψ_ne_or.symm
  rw [← logDeriv_apply, (logDeriv_congr_nhds hev).eq_of_nhds,
    logDeriv_mul s hψs hprod_ne hψ_diff hprod_diff]
  have hprod_log := logDeriv_prod (s := q.primeFactors)
    (f := fun p w ↦ 1 - ψ p * (p : ℂ) ^ (-w)) (x := s) heul (fun p hp ↦ hg_diff p hp)
  have heq_prod : (fun w : ℂ ↦ ∏ p ∈ q.primeFactors, (1 - ψ p * (p : ℂ) ^ (-w))) =
      ∏ p ∈ q.primeFactors, fun w : ℂ ↦ 1 - ψ p * (p : ℂ) ^ (-w) := by
    ext w; simp
  rw [heq_prod, hprod_log]
  congr 1
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_mem_primeFactors hp).ne'
  have hpow : HasDerivAt (fun w : ℂ ↦ (p : ℂ) ^ (-w))
      (-Complex.log (p : ℂ) * (p : ℂ) ^ (-s)) s := by
    have hneg : HasDerivAt (fun w : ℂ ↦ -w) (-1) s := (hasDerivAt_id s).neg
    have hc := hneg.const_cpow (Or.inl hp_ne)
    refine hc.congr_deriv ?_
    ring
  have hg : HasDerivAt (fun w : ℂ ↦ 1 - ψ p * (p : ℂ) ^ (-w))
      (ψ p * Complex.log (p : ℂ) * (p : ℂ) ^ (-s)) s := by
    have hc := (hasDerivAt_const s (1 : ℂ)).sub (hpow.const_mul (ψ p))
    convert hc using 1
    ring
  rw [logDeriv_apply, hg.deriv]

theorem hadamard_logDeriv_LFunction_of_ne_one {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} [NeZero χ.conductor] (hχ : χ ≠ 1) :
    let ψ := χ.primitiveCharacter
    (∃ (zs : List ℂ) (B : ℂ),
        (∀ a ∈ zs, a ∈ CriticalStripZerosL ψ) ∧
          (∀ z : ℂ, z ≠ 0 → List.count z zs =
            analyticOrderNatAt (DirichletCharacter.completedLFunction ψ) z) ∧
          ∀ s : ℂ, s ≠ 0 → DirichletCharacter.LFunction ψ s ≠ 0 →
            DirichletCharacter.gammaFactor ψ s ≠ 0 →
            (∀ p ∈ q.primeFactors, 1 - ψ p * (p : ℂ) ^ (-s) ≠ 0) →
              deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s =
                B + (1 / 2 : ℂ) * (Real.log Real.pi : ℂ) -
                  (1 / 2 : ℂ) * AnalyticTools.Gamma.digamma ((s + (parityExp ψ : ℂ)) / 2) +
                  (zs.map fun a ↦ 1 / (s - a) + 1 / a).sum +
                  ∑ p ∈ q.primeFactors,
                    (ψ p * Complex.log (p : ℂ) * (p : ℂ) ^ (-s)) /
                      (1 - ψ p * (p : ℂ) ^ (-s))) ∨
      (∃ (a : ℕ → ℂ) (B : ℂ),
        (∀ n : ℕ, a n ∈ CriticalStripZerosL ψ) ∧
          (∀ R : ℝ, {n | ‖a n‖ ≤ R}.Finite) ∧
          (∀ z : ℂ, z ≠ 0 → {n | a n = z}.ncard =
            analyticOrderNatAt (DirichletCharacter.completedLFunction ψ) z) ∧
          (Summable fun n : ℕ ↦ ‖a n‖ ^ (-2 : ℝ)) ∧
          ∀ s : ℂ, s ≠ 0 → DirichletCharacter.LFunction ψ s ≠ 0 →
            DirichletCharacter.gammaFactor ψ s ≠ 0 →
            (∀ p ∈ q.primeFactors, 1 - ψ p * (p : ℂ) ^ (-s) ≠ 0) →
              deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s =
                B + (1 / 2 : ℂ) * (Real.log Real.pi : ℂ) -
                  (1 / 2 : ℂ) * AnalyticTools.Gamma.digamma ((s + (parityExp ψ : ℂ)) / 2) +
                  (∑' n : ℕ, (1 / (s - a n) + 1 / a n)) +
                  ∑ p ∈ q.primeFactors,
                    (ψ p * Complex.log (p : ℂ) * (p : ℂ) ^ (-s)) /
                      (1 - ψ p * (p : ℂ) ^ (-s))) := by
  have hd_pos : 3 ≤ χ.conductor := three_le_conductor_of_ne_one hχ
  have hψ_prim : χ.primitiveCharacter.IsPrimitive :=
    DirichletCharacter.primitiveCharacter_isPrimitive χ
  have hd2 : 2 ≤ χ.conductor := by omega
  rcases hadamard_logDeriv_LFunction_primitive hψ_prim hd2 with
    ⟨zs, B, hzs, hcount, hlog⟩ | ⟨a, B, ha, hfin, hncard, hsum, hlog⟩
  · refine Or.inl ⟨zs, B, hzs, hcount, fun s hs0 hψs hGs heul ↦ ?_⟩
    rw [logDeriv_LFunction_eq_primitive_add_euler χ (Or.inl hχ) hψs heul,
      hlog s hs0 hψs hGs]
  · refine Or.inr ⟨a, B, ha, hfin, hncard, hsum, fun s hs0 hψs hGs heul ↦ ?_⟩
    rw [logDeriv_LFunction_eq_primitive_add_euler χ (Or.inl hχ) hψs heul,
      hlog s hs0 hψs hGs]

end HadamardAndLogDeriv

end AnalyticNumberTheory.DirichletLFunctions
