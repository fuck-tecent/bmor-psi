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
import Conjectures.Cuts.Refute266c09b7c2a91ad52f285e6a.ANTDirichletLFunctionsZeroFreeRegionPart1

-- Adapted from the analytic number theory library maintained by lixiang90.
-- Apache-2.0: https://www.apache.org/licenses/LICENSE-2.0
-- Copyright (c) 2026, the original library contributors; see the accompanying source ledger.
-- Changes: local module layout and explicit expressions.

open Complex Filter MeromorphicOn Metric Real Set MeasureTheory
open scoped Topology Nat ArithmeticFunction ArithmeticFunction.Moebius LSeries

namespace AnalyticNumberTheory.DirichletLFunctions
section ClassicalZeroFreeRegion
theorem zeroFreeRegion_complex :
    ∃ c : ℝ, 0 < c ∧ ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q),
      IsComplexChar χ → ∀ s : ℂ, 1 - c / Real.log ((q : ℝ) * (|s.im| + 2)) ≤ s.re →
        DirichletCharacter.LFunction χ s ≠ 0 := by
  obtain ⟨C_zeta, hC_zeta, hzeta_bd⟩ := neg_logDeriv_riemannZeta_real_le
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let K_const : ℝ := (3 * C_zeta + 16 * Real.log 2) / Real.log 2 + 120
  obtain ⟨δ, hδ_pos, hδ_le_a, hδ_K, hδ_log⟩ :=
    replayedZeroFreeRegionExists_small_delta (Real.log 2 / 8) 408 K_const (1 / 160 * Real.log 2)
      (by positivity) (by norm_num) (by positivity) (by positivity)
  let c : ℝ := δ / 8
  refine ⟨c, by positivity, fun {q} _ χ hχ ρ hρ_re hρ_zero ↦ ?_⟩
  have hχ2 : χ ^ 2 ≠ 1 := (isComplexChar_iff_not_isReal χ).mp hχ |> fun h ↦ by
    rwa [isReal_iff_sq_eq_one] at h
  have hχ1 : χ ≠ 1 := fun h ↦ hχ2 (by simp [h])
  by_cases hre1 : 1 ≤ ρ.re
  · exact LFunction_ne_zero_on_re_one χ hre1 (Or.inl hχ1) hρ_zero
  push Not at hre1
  let t : ℝ := ρ.im
  let β : ℝ := ρ.re
  have hβ_lt1 : β < 1 := hre1
  let L : ℝ := Real.log ((q : ℝ) * (|t| + 2))
  have hβ_ge : 1 - c / L ≤ β := hρ_re
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hL_ge : Real.log 2 ≤ L := Real.log_le_log (by norm_num) (by nlinarith [abs_nonneg t])
  have hL_pos : 0 < L := lt_of_lt_of_le hlog2 hL_ge
  let η : ℝ := δ / L
  have hη_pos : 0 < η := div_pos hδ_pos hL_pos
  have hη_le : η ≤ 1 / 8 := by
    rw [div_le_iff₀ hL_pos]
    nlinarith
  let σ₀ : ℝ := 1 + η
  have hσ₀_gt1 : 1 < σ₀ := by linarith
  have hσ₀_le2 : σ₀ ≤ 2 := by linarith
  have h341 := three_four_one_neg_logDeriv_nonneg χ hσ₀_gt1 t
  have hterm1 : (-deriv riemannZeta (σ₀ : ℂ) / riemannZeta (σ₀ : ℂ)).re ≤ 1 / η + C_zeta := by
    simpa [σ₀] using hzeta_bd σ₀ ⟨hσ₀_gt1, hσ₀_le2⟩
  have hρ_mem : ρ ∈ Metric.closedBall (((1 + η : ℝ) : ℂ) + (t : ℂ) * I) (1 / 4 : ℝ) := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hsub : ρ - (((1 + η : ℝ) : ℂ) + (t : ℂ) * I) = (((β - (1 + η) : ℝ) : ℂ)) := by
      apply Complex.ext <;> simp [β, t]
    rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
    have hc_le_eighth : c / L ≤ 1 / 8 := by
      rw [div_le_iff₀ hL_pos]
      dsimp only [c]
      nlinarith
    linarith
  have hL1 := landau_LFunction_center_sub_zero_le hχ1 hη_pos (by linarith) t hρ_mem hρ_zero
  have hL2 := replayedZeroFreeRegionLandau_LFunction_center_le hχ2 hη_pos (by linarith) (2 * t)
  obtain ⟨hlog_eta, hlog_2t⟩ := replayedZeroFreeRegionLog_408_div_eta_le (q := q) t hδ_pos
  have hsub_rho_re : (((((1 + η : ℝ) : ℂ) + (t : ℂ) * I - ρ)⁻¹).re) = 1 / (σ₀ - β) := by
    have hsub : ((1 + η : ℝ) : ℂ) + (t : ℂ) * I - ρ = ((σ₀ - β : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [σ₀, β, t]
    rw [hsub, ← Complex.ofReal_inv, Complex.ofReal_re, one_div]
  rw [hsub_rho_re] at hL1
  have hld_eq : ∀ {ψ : DirichletCharacter ℂ q} {z : ℂ},
      -deriv (DirichletCharacter.LFunction ψ) z / DirichletCharacter.LFunction ψ z =
      -logDeriv (DirichletCharacter.LFunction ψ) z := by
    intro ψ z
    simp [logDeriv_apply, neg_div]
  rw [hld_eq, hld_eq] at h341
  have hlog_eta' : Real.log (408 / η) ≤ Real.log (408 / δ) + L := hlog_eta
  have hlog_2t' : Real.log ((q : ℝ) * (|2 * t| + 2)) ≤ L + Real.log 2 := hlog_2t
  have hterm2 : -(logDeriv (DirichletCharacter.LFunction χ) ((σ₀ : ℂ) + (t : ℂ) * I)).re ≤
      8 * Real.log (408 / δ) + 24 * L - 1 / (σ₀ - β) := by
    change -(logDeriv (DirichletCharacter.LFunction χ) (((1 + η : ℝ) : ℂ) + (t : ℂ) * I)).re ≤ _
    linarith [hL1, hlog_eta']
  have hterm3 : -(logDeriv (DirichletCharacter.LFunction (χ ^ 2))
      ((σ₀ : ℂ) + ((2 * t : ℝ) : ℂ) * I)).re ≤
      8 * Real.log (408 / δ) + 24 * L + 16 * Real.log 2 := by
    change -(logDeriv (DirichletCharacter.LFunction (χ ^ 2))
      (((1 + η : ℝ) : ℂ) + ((2 * t : ℝ) : ℂ) * I)).re ≤ _
    linarith [hL2, hlog_eta', hlog_2t']
  have h_comb : 4 / (σ₀ - β) ≤ 3 / η + (3 * C_zeta + 16 * Real.log 2 + 120 * L) +
      40 * Real.log (408 / δ) := by
    have hre_neg : ∀ z : ℂ, (-logDeriv (DirichletCharacter.LFunction χ) z).re =
        -(logDeriv (DirichletCharacter.LFunction χ) z).re := fun _ ↦ rfl
    have hre_neg2 : ∀ z : ℂ, (-logDeriv (DirichletCharacter.LFunction (χ ^ 2)) z).re =
        -(logDeriv (DirichletCharacter.LFunction (χ ^ 2)) z).re := fun _ ↦ rfl
    rw [hre_neg, hre_neg2] at h341
    have hmul4 : 4 * (1 / (σ₀ - β)) = 4 / (σ₀ - β) := by ring
    have hmul3 : 3 * (1 / η) = 3 / η := by ring
    linarith [hterm1, hterm2, hterm3, h341, hmul4, hmul3]
  have h_part1 : (3 * C_zeta + 16 * Real.log 2 + 120 * L) ≤ K_const * L := by
    have h1 : 1 ≤ L / Real.log 2 := (one_le_div hlog2).2 hL_ge
    have hpos : 0 ≤ 3 * C_zeta + 16 * Real.log 2 := by positivity
    dsimp only [K_const]
    have hmul1 : 3 * C_zeta + 16 * Real.log 2 ≤ (3 * C_zeta + 16 * Real.log 2) * (L / Real.log 2) :=
      le_mul_of_one_le_right hpos h1
    have hmul2 : (3 * C_zeta + 16 * Real.log 2) * (L / Real.log 2) =
        ((3 * C_zeta + 16 * Real.log 2) / Real.log 2) * L := by ring
    linarith
  have hη_inv : L / δ = 1 / η := by
    dsimp only [η]
    have hδ_ne : δ ≠ 0 := hδ_pos.ne'
    have hL_ne : L ≠ 0 := hL_pos.ne'
    field_simp [hδ_ne, hL_ne]
  have h_part1_mul : K_const * L ≤ (1 / 4) / η := by
    have hlog2_le1 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
    calc
      K_const * L = (δ * K_const) * (L / δ) := by field_simp [hδ_pos.ne']
      _ ≤ (1 / 160 * Real.log 2) * (1 / η) := by
          rw [hη_inv]
          exact mul_le_mul_of_nonneg_right hδ_K (by positivity)
      _ ≤ (1 / 4) * (1 / η) := by nlinarith [div_pos one_pos hη_pos]
      _ = (1 / 4) / η := by ring
  have h_part2_mul : 40 * Real.log (408 / δ) ≤ (1 / 4) / η := by
    have hmul : 40 * (δ * Real.log (408 / δ)) ≤ 1 / 4 * L := by
      calc
        40 * (δ * Real.log (408 / δ)) ≤ 40 * (1 / 160 * Real.log 2) := by linarith
        _ = 1 / 4 * Real.log 2 := by ring
        _ ≤ 1 / 4 * L := by linarith
    have hdiv := div_le_div_of_nonneg_right hmul hδ_pos.le
    calc
      40 * Real.log (408 / δ) = (40 * (δ * Real.log (408 / δ))) / δ := by field_simp [hδ_pos.ne']
      _ ≤ (1 / 4 * L) / δ := hdiv
      _ = 1 / 4 * (L / δ) := by ring
      _ = (1 / 4) / η := by rw [hη_inv]; ring
  have h_upper : 4 / (σ₀ - β) ≤ (7 / 2) / η := by
    have : 3 / η + (1 / 4) / η + (1 / 4) / η = (7 / 2) / η := by ring
    linarith
  have hσ_sub : (8 / 7) * η ≤ σ₀ - β := by
    have hpos : 0 < σ₀ - β := by linarith
    rw [div_le_div_iff₀ hpos hη_pos] at h_upper
    linarith
  have hβ_le : β ≤ 1 - η / 7 := by dsimp only [σ₀] at hσ_sub; linarith
  have hc_lt : c / L < η / 7 := by
    dsimp only [c, η]
    rw [div_right_comm]
    nlinarith [div_pos hδ_pos hL_pos]
  linarith [hβ_ge]

theorem zeroFreeRegion_principal :
    ∃ c : ℝ, 0 < c ∧ ∀ {q : ℕ} [NeZero q] (s : ℂ), s ≠ 1 →
      1 - c / Real.log ((q : ℝ) * (|s.im| + 2)) ≤ s.re →
        DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q) s ≠ 0 := by
  obtain ⟨c₀, hc₀_pos, hzeta⟩ := zeta_zeroFreeRegion
  let c : ℝ := min c₀ (Real.log 2 / 2)
  refine ⟨c, lt_min hc₀_pos (by positivity), fun {q} _ s hs1 hs_re ↦ ?_⟩
  rw [LFunction_one_eq_mul_riemannZeta hs1]
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hL_ge : Real.log 2 ≤ Real.log ((q : ℝ) * (|s.im| + 2)) :=
    Real.log_le_log (by norm_num) (by nlinarith [abs_nonneg s.im])
  have hs_pos : 0 < s.re := by
    have hc_le : c / Real.log ((q : ℝ) * (|s.im| + 2)) ≤ 1 / 2 := by
      rw [div_le_iff₀ (lt_of_lt_of_le (Real.log_pos (by norm_num)) hL_ge)]
      have h1 : c ≤ Real.log 2 / 2 := min_le_right _ _
      linarith
    linarith
  have hprod_ne : (∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-s))) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun p hp ↦ ?_
    have hprime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hprime.pos
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hprime.two_le
    have hnorm : ‖(p : ℂ) ^ (-s)‖ < 1 := by
      rw [norm_natCast_cpow_of_pos hprime.pos, Complex.neg_re]
      exact Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by linarith)
    exact sub_ne_zero.mpr fun heq ↦ by
      rw [← heq, norm_one] at hnorm
      exact lt_irrefl _ hnorm
  have hL_im_le : Real.log (|s.im| + 2) ≤ Real.log ((q : ℝ) * (|s.im| + 2)) :=
    Real.log_le_log (by linarith [abs_nonneg s.im]) (by nlinarith [abs_nonneg s.im])
  have hc₀_le : 1 - c₀ / Real.log (|s.im| + 2) ≤ s.re := by
    have h1 : c / Real.log ((q : ℝ) * (|s.im| + 2)) ≤ c₀ / Real.log (|s.im| + 2) :=
      div_le_div₀ (by positivity) (min_le_left _ _) (Real.log_pos (by linarith [abs_nonneg s.im]))
        hL_im_le
    linarith
  exact mul_ne_zero hprod_ne (hzeta s hs1 hc₀_le)

private lemma real_nonreal_large_im_term3
    {C_z1 δ t L η σ₀ : ℝ} {q : ℕ} [NeZero q]
    (hC_z1 : 1 ≤ C_z1)
    (hz1_bd : ∀ {η : ℝ}, 0 < η → η ≤ 1 / 4 → ∀ T : ℝ,
      -(logDeriv zetaOne (((1 + η : ℝ) : ℂ) + (T : ℂ) * I)).re ≤
        8 * (Real.log (C_z1 / η ^ 2) + 2 * Real.log (|T| + 3)))
    (hδ_pos : 0 < δ) (hq1 : (1 : ℝ) ≤ q) (hL_def : L = Real.log ((q : ℝ) * (|t| + 2)))
    (hη_def : η = δ / L) (hη_le : η ≤ 1 / 8) (hσ₀_def : σ₀ = 1 + η)
    (ht_ge : η / 2 ≤ |t|) :
    (-deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q))
        ((σ₀ : ℂ) + ((2 * t : ℝ) : ℂ) * I) /
      DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q)
        ((σ₀ : ℂ) + ((2 * t : ℝ) : ℂ) * I)).re ≤
      16 * Real.log ((Real.sqrt C_z1 + 1) / δ) + 33 * L + 16 * Real.log 2 + 1 / (2 * η) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hq_pos : (0 : ℝ) < q := by linarith
  have hL_ge : Real.log 2 ≤ L := by
    rw [hL_def]; exact Real.log_le_log (by norm_num) (by nlinarith [abs_nonneg t])
  have hL_pos : 0 < L := lt_of_lt_of_le hlog2 hL_ge
  have hη_pos : 0 < η := by rw [hη_def]; exact div_pos hδ_pos hL_pos
  have hσ₀_gt1 : 1 < σ₀ := by rw [hσ₀_def]; linarith
  have hs2_ne : ((σ₀ : ℂ) + ((2 * t : ℝ) : ℂ) * I) ≠ 1 := fun h ↦ by
    have := congr_arg Complex.re h
    simp at this
    linarith
  have hdiff_1q := norm_logDeriv_LFunction_one_sub_riemannZeta_le (q := q)
    (s := (σ₀ : ℂ) + ((2 * t : ℝ) : ℂ) * I) (by simpa using hσ₀_gt1)
  have hre_1q : -(logDeriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q))
      ((σ₀ : ℂ) + ((2 * t : ℝ) : ℂ) * I)).re ≤
      -(logDeriv riemannZeta ((σ₀ : ℂ) + ((2 * t : ℝ) : ℂ) * I)).re + Real.log q := by
    have hsub := (Complex.abs_re_le_norm _).trans hdiff_1q
    rw [Complex.sub_re] at hsub
    linarith [(abs_le.mp hsub).1]
  have hlog_q_le : Real.log q ≤ L := by
    rw [hL_def]; exact Real.log_le_log hq_pos (by nlinarith [abs_nonneg t])
  have hld2_eq : -logDeriv riemannZeta ((σ₀ : ℂ) + ((2 * t : ℝ) : ℂ) * I) =
      -logDeriv zetaOne ((σ₀ : ℂ) + ((2 * t : ℝ) : ℂ) * I) +
        (((σ₀ : ℂ) + ((2 * t : ℝ) : ℂ) * I) - 1)⁻¹ := by
    rw [replayedZeroFreeRegionLogDeriv_riemannZeta_eq_zetaOne hs2_ne
      (AnalyticNumberTheory.RiemannZeta.riemannZeta_ne_zero_of_one_lt_re (by simpa using hσ₀_gt1))]
    ring
  have hinv2_re : (((σ₀ : ℂ) + ((2 * t : ℝ) : ℂ) * I - 1)⁻¹).re ≤ 1 / (2 * η) := by
    have hsub : (σ₀ : ℂ) + ((2 * t : ℝ) : ℂ) * I - 1 = (η : ℂ) + ((2 * t : ℝ) : ℂ) * I := by
      apply Complex.ext <;> simp [hσ₀_def]
    rw [hsub, replayedZeroFreeRegionRe_inv_add_mul_I]
    have h2t : η ≤ |2 * t| := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have htsq : η ^ 2 ≤ 4 * t ^ 2 := by
      have hsq := sq_le_sq' (by linarith [abs_nonneg (2 * t)]) h2t
      rw [sq_abs] at hsq
      linarith
    have hden : 2 * η ^ 2 ≤ η ^ 2 + (2 * t) ^ 2 := by linarith
    calc
      η / (η ^ 2 + (2 * t) ^ 2) ≤ η / (2 * η ^ 2) :=
        div_le_div_of_nonneg_left hη_pos.le (by positivity) hden
      _ = 1 / (2 * η) := by field_simp [hη_pos.ne']
  have hz1 := hz1_bd hη_pos (by linarith) (2 * t)
  have hlog_Cz : Real.log (C_z1 / η ^ 2) ≤
      2 * Real.log ((Real.sqrt C_z1 + 1) / δ) + 2 * L := by
    have h1 : C_z1 / η ^ 2 ≤ ((Real.sqrt C_z1 + 1) / δ) ^ 2 * L ^ 2 := by
      have hnum : C_z1 ≤ (Real.sqrt C_z1 + 1) ^ 2 := by
        have hsq : C_z1 = Real.sqrt C_z1 ^ 2 := (Real.sq_sqrt (by linarith)).symm
        nlinarith [Real.sqrt_nonneg C_z1]
      have heq_eta : C_z1 / η ^ 2 = C_z1 * L ^ 2 / δ ^ 2 := by
        rw [hη_def]; field_simp [hδ_pos.ne', hL_pos.ne']
      rw [heq_eta]
      calc
        C_z1 * L ^ 2 / δ ^ 2 ≤ ((Real.sqrt C_z1 + 1) ^ 2) * L ^ 2 / δ ^ 2 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hnum (sq_nonneg L)) (sq_nonneg δ)
        _ = ((Real.sqrt C_z1 + 1) / δ) ^ 2 * L ^ 2 := by ring
    have hlog_L : Real.log L ≤ L := (Real.log_le_sub_one_of_pos hL_pos).trans (by linarith)
    calc
      Real.log (C_z1 / η ^ 2) ≤ Real.log (((Real.sqrt C_z1 + 1) / δ) ^ 2 * L ^ 2) :=
        Real.log_le_log (by positivity) h1
      _ = 2 * Real.log ((Real.sqrt C_z1 + 1) / δ) + 2 * Real.log L := by
          rw [Real.log_mul (pow_ne_zero 2 (by positivity)) (pow_ne_zero 2 hL_pos.ne'),
            Real.log_pow, Real.log_pow]
          push_cast
          ring
      _ ≤ 2 * Real.log ((Real.sqrt C_z1 + 1) / δ) + 2 * L := by linarith
  have hlog_2t_3 : Real.log (|2 * t| + 3) ≤ L + Real.log 2 := by
    have h1 : |2 * t| + 3 ≤ 2 * ((q : ℝ) * (|t| + 2)) := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      calc
        2 * |t| + 3 ≤ 2 * (|t| + 2) := by linarith
        _ = 2 * (1 * (|t| + 2)) := by ring
        _ ≤ 2 * ((q : ℝ) * (|t| + 2)) := by gcongr
    calc
      Real.log (|2 * t| + 3) ≤ Real.log (2 * ((q : ℝ) * (|t| + 2))) :=
        Real.log_le_log (by positivity) h1
      _ = Real.log 2 + L := by rw [hL_def, Real.log_mul (by norm_num) (by positivity)]
      _ = L + Real.log 2 := by ring
  rw [show -deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q))
      ((σ₀ : ℂ) + ((2 * t : ℝ) : ℂ) * I) /
      DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q)
        ((σ₀ : ℂ) + ((2 * t : ℝ) : ℂ) * I) =
    -logDeriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q))
      ((σ₀ : ℂ) + ((2 * t : ℝ) : ℂ) * I) by rw [logDeriv_apply, neg_div]]
  have h1 : -(logDeriv riemannZeta ((σ₀ : ℂ) + ((2 * t : ℝ) : ℂ) * I)).re ≤
      16 * Real.log ((Real.sqrt C_z1 + 1) / δ) + 32 * L + 16 * Real.log 2 + 1 / (2 * η) := by
    have hre_add : -(logDeriv riemannZeta ((σ₀ : ℂ) + ((2 * t : ℝ) : ℂ) * I)).re =
        (-logDeriv zetaOne ((σ₀ : ℂ) + ((2 * t : ℝ) : ℂ) * I)).re +
          (((σ₀ : ℂ) + ((2 * t : ℝ) : ℂ) * I - 1)⁻¹).re := by
      rw [← Complex.neg_re, hld2_eq, Complex.add_re]
    rw [hre_add, hσ₀_def]
    have hz1' : (-logDeriv zetaOne (((1 + η : ℝ) : ℂ) + ((2 * t : ℝ) : ℂ) * I)).re ≤
        8 * (Real.log (C_z1 / η ^ 2) + 2 * Real.log (|2 * t| + 3)) := hz1
    have hinv2' : (((((1 + η : ℝ) : ℂ) + ((2 * t : ℝ) : ℂ) * I - 1)⁻¹)).re ≤ 1 / (2 * η) := by
      simpa [hσ₀_def] using hinv2_re
    linarith [hz1', hinv2', hlog_Cz, hlog_2t_3]
  have hre1q : (-logDeriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q))
      ((σ₀ : ℂ) + ((2 * t : ℝ) : ℂ) * I)).re =
      -(logDeriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q))
        ((σ₀ : ℂ) + ((2 * t : ℝ) : ℂ) * I)).re := rfl
  rw [hre1q]
  linarith [hre_1q, h1, hlog_q_le]

private lemma zeroFreeRegion_real_nonreal_large_im
    {C_zeta C_z1 δ K_const : ℝ} (hC_zeta : 0 < C_zeta) (hC_z1 : 1 ≤ C_z1)
    (hzeta_bd : ∀ σ ∈ Set.Ioc (1 : ℝ) 2,
      (-deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ)).re ≤ 1 / (σ - 1) + C_zeta)
    (hz1_bd : ∀ {η : ℝ}, 0 < η → η ≤ 1 / 4 → ∀ T : ℝ,
      -(logDeriv zetaOne (((1 + η : ℝ) : ℂ) + (T : ℂ) * I)).re ≤
        8 * (Real.log (C_z1 / η ^ 2) + 2 * Real.log (|T| + 3)))
    (hK_def : K_const = (3 * C_zeta + 16 * Real.log 3 + 121) / Real.log 2 + 129)
    (hδ_pos : 0 < δ) (hδ_K : δ * K_const ≤ 1 / 640 * Real.log 2)
    (hδ_log : δ * Real.log ((max 408 (Real.sqrt C_z1 + 1)) / δ) ≤ 1 / 640 * Real.log 2)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hreal : IsReal χ) (hχ1 : χ ≠ 1)
    {ρ : ℂ} (hρ_re : 1 - (δ / 16) / Real.log ((q : ℝ) * (|ρ.im| + 2)) ≤ ρ.re)
    (hβ_lt1 : ρ.re < 1) (hρ_zero : DirichletCharacter.LFunction χ ρ = 0)
    (hη_le : δ / Real.log ((q : ℝ) * (|ρ.im| + 2)) ≤ 1 / 8)
    (ht_ge : (δ / Real.log ((q : ℝ) * (|ρ.im| + 2))) / 2 ≤ |ρ.im|) : False := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
  let t : ℝ := ρ.im
  let β : ℝ := ρ.re
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hq_pos : (0 : ℝ) < q := by linarith
  let L : ℝ := Real.log ((q : ℝ) * (|t| + 2))
  have hL_ge : Real.log 2 ≤ L := Real.log_le_log (by norm_num) (by nlinarith [abs_nonneg t])
  have hL_pos : 0 < L := lt_of_lt_of_le hlog2 hL_ge
  let η : ℝ := δ / L
  have hη_pos : 0 < η := div_pos hδ_pos hL_pos
  have hη_le' : η ≤ 1 / 8 := hη_le
  let σ₀ : ℝ := 1 + η
  have hσ₀_gt1 : 1 < σ₀ := by linarith
  have hσ₀_le2 : σ₀ ≤ 2 := by linarith
  have h_one_sub_β_η : 1 - β ≤ η / 16 := by
    have h1 : 1 - β ≤ (δ / 16) / L := by linarith [hρ_re]
    rwa [div_right_comm] at h1
  have hη_inv : L / δ = 1 / η := by
    dsimp only [η]
    field_simp [hδ_pos.ne', hL_pos.ne']
  have hlog_408_le : Real.log (408 / δ) ≤ Real.log ((max 408 (Real.sqrt C_z1 + 1)) / δ) :=
    Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (le_max_left _ _) hδ_pos.le)
  have hlog_Cz_le : Real.log ((Real.sqrt C_z1 + 1) / δ) ≤
      Real.log ((max 408 (Real.sqrt C_z1 + 1)) / δ) :=
    Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (le_max_right _ _) hδ_pos.le)
  have hχ2 : χ ^ 2 = 1 := (isReal_iff_sq_eq_one χ).mp hreal
  have h341 := three_four_one_neg_logDeriv_nonneg χ hσ₀_gt1 t
  rw [hχ2] at h341
  have hterm1 : (-deriv riemannZeta (σ₀ : ℂ) / riemannZeta (σ₀ : ℂ)).re ≤ 1 / η + C_zeta := by
    simpa [σ₀] using hzeta_bd σ₀ ⟨hσ₀_gt1, hσ₀_le2⟩
  have hρ_mem : ρ ∈ Metric.closedBall (((1 + η : ℝ) : ℂ) + (t : ℂ) * I) (1 / 4 : ℝ) := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hsub : ρ - (((1 + η : ℝ) : ℂ) + (t : ℂ) * I) = (((β - (1 + η) : ℝ) : ℂ)) := by
      apply Complex.ext <;> simp [β, t]
    rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
    linarith
  have hL1 := landau_LFunction_center_sub_zero_le hχ1 hη_pos (by linarith) t hρ_mem hρ_zero
  have hsub_rho_re : (((((1 + η : ℝ) : ℂ) + (t : ℂ) * I - ρ)⁻¹).re) = 1 / (σ₀ - β) := by
    have hsub : ((1 + η : ℝ) : ℂ) + (t : ℂ) * I - ρ = ((σ₀ - β : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [σ₀, β, t]
    rw [hsub, ← Complex.ofReal_inv, Complex.ofReal_re, one_div]
  rw [hsub_rho_re] at hL1
  obtain ⟨hlog_eta, _⟩ := replayedZeroFreeRegionLog_408_div_eta_le (q := q) t hδ_pos
  have hlog_eta' : Real.log (408 / η) ≤ Real.log (408 / δ) + L := hlog_eta
  have hterm2 : (-deriv (DirichletCharacter.LFunction χ) ((σ₀ : ℂ) + (t : ℂ) * I) /
      DirichletCharacter.LFunction χ ((σ₀ : ℂ) + (t : ℂ) * I)).re ≤
      8 * Real.log (408 / δ) + 24 * L - 1 / (σ₀ - β) := by
    rw [show -deriv (DirichletCharacter.LFunction χ) ((σ₀ : ℂ) + (t : ℂ) * I) /
        DirichletCharacter.LFunction χ ((σ₀ : ℂ) + (t : ℂ) * I) =
      -logDeriv (DirichletCharacter.LFunction χ) (((1 + η : ℝ) : ℂ) + (t : ℂ) * I) by
        simp [σ₀, logDeriv_apply, neg_div]]
    have hre : (-logDeriv (DirichletCharacter.LFunction χ) (((1 + η : ℝ) : ℂ) + (t : ℂ) * I)).re =
        -(logDeriv (DirichletCharacter.LFunction χ) (((1 + η : ℝ) : ℂ) + (t : ℂ) * I)).re := rfl
    rw [hre]
    linarith [hL1, hlog_eta']
  have hterm3 := real_nonreal_large_im_term3 hC_z1 hz1_bd hδ_pos hq1 rfl rfl (by linarith) rfl ht_ge
  have hmul3 : 3 * (1 / η) = 3 / η := by ring
  have hmul4 : 4 * (1 / (σ₀ - β)) = 4 / (σ₀ - β) := by ring
  have hterm2' : (-deriv (DirichletCharacter.LFunction χ) ((σ₀ : ℂ) + (t : ℂ) * I) /
      DirichletCharacter.LFunction χ ((σ₀ : ℂ) + (t : ℂ) * I)).re ≤
      8 * Real.log ((max 408 (Real.sqrt C_z1 + 1)) / δ) + 24 * L - 1 / (σ₀ - β) := by
    linarith [hterm2, hlog_408_le]
  have hterm3' : (-deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q))
      ((σ₀ : ℂ) + ((2 * t : ℝ) : ℂ) * I) /
      DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q)
        ((σ₀ : ℂ) + ((2 * t : ℝ) : ℂ) * I)).re ≤
      16 * Real.log ((max 408 (Real.sqrt C_z1 + 1)) / δ) + 33 * L + 16 * Real.log 2 + 1 / (2 * η) := by
    linarith [hterm3, hlog_Cz_le]
  have h_comb : 4 / (σ₀ - β) ≤ 3 / η + 1 / (2 * η) + (3 * C_zeta + 16 * Real.log 2 + 129 * L) +
      48 * Real.log ((max 408 (Real.sqrt C_z1 + 1)) / δ) := by
    linarith [hterm1, hterm2', hterm3', h341, hmul3, hmul4]
  have h_part1 : 3 * C_zeta + 16 * Real.log 2 + 129 * L ≤ K_const * L := by
    have h1 : 1 ≤ L / Real.log 2 := (one_le_div hlog2).2 hL_ge
    have hlog2_le_3 : Real.log 2 ≤ Real.log 3 := Real.log_le_log (by norm_num) (by norm_num)
    have hpos : 0 ≤ 3 * C_zeta + 16 * Real.log 3 + 121 := by positivity
    have hmul1 : 3 * C_zeta + 16 * Real.log 2 ≤
        (3 * C_zeta + 16 * Real.log 3 + 121) * (L / Real.log 2) := by
      have hle : 3 * C_zeta + 16 * Real.log 2 ≤ 3 * C_zeta + 16 * Real.log 3 + 121 := by linarith
      exact hle.trans (le_mul_of_one_le_right hpos h1)
    have hmul2 : (3 * C_zeta + 16 * Real.log 3 + 121) * (L / Real.log 2) =
        ((3 * C_zeta + 16 * Real.log 3 + 121) / Real.log 2) * L := by ring
    calc
      3 * C_zeta + 16 * Real.log 2 + 129 * L
        ≤ (3 * C_zeta + 16 * Real.log 3 + 121) * (L / Real.log 2) + 129 * L := add_le_add hmul1 le_rfl
      _ = (((3 * C_zeta + 16 * Real.log 3 + 121) / Real.log 2) + 129) * L := by
            rw [hmul2]; ring
      _ = K_const * L := by rw [hK_def]
  have h_part1_mul : K_const * L ≤ (1 / 8) / η := by
    calc
      K_const * L = (δ * K_const) * (L / δ) := by field_simp [hδ_pos.ne']
      _ ≤ (1 / 640 * Real.log 2) * (1 / η) := by
          rw [hη_inv]
          exact mul_le_mul_of_nonneg_right hδ_K (by positivity)
      _ ≤ (1 / 8) * (1 / η) := mul_le_mul_of_nonneg_right (by linarith [hlog2_le1]) (by positivity)
      _ = (1 / 8) / η := by ring
  have h_part2_mul : 48 * Real.log ((max 408 (Real.sqrt C_z1 + 1)) / δ) ≤ (1 / 8) / η := by
    have hmul : 48 * (δ * Real.log ((max 408 (Real.sqrt C_z1 + 1)) / δ)) ≤ 1 / 8 * L := by
      calc
        48 * (δ * Real.log ((max 408 (Real.sqrt C_z1 + 1)) / δ)) ≤
            48 * (1 / 640 * Real.log 2) := mul_le_mul_of_nonneg_left hδ_log (by norm_num)
        _ = 3 / 40 * Real.log 2 := by ring
        _ ≤ 1 / 8 * Real.log 2 := by linarith
        _ ≤ 1 / 8 * L := mul_le_mul_of_nonneg_left hL_ge (by norm_num)
    have hdiv := div_le_div_of_nonneg_right hmul hδ_pos.le
    calc
      48 * Real.log ((max 408 (Real.sqrt C_z1 + 1)) / δ)
        = (48 * (δ * Real.log ((max 408 (Real.sqrt C_z1 + 1)) / δ))) / δ := by
            field_simp [hδ_pos.ne']
      _ ≤ (1 / 8 * L) / δ := hdiv
      _ = 1 / 8 * (L / δ) := by ring
      _ = (1 / 8) / η := by rw [hη_inv]; ring
  have h_upper : 4 / (σ₀ - β) ≤ (15 / 4) / η := by
    have : 3 / η + 1 / (2 * η) + (1 / 8) / η + (1 / 8) / η = (15 / 4) / η := by ring
    linarith
  have hσ_sub : (16 / 15) * η ≤ σ₀ - β := by
    have hpos : 0 < σ₀ - β := by linarith
    rw [div_le_div_iff₀ hpos hη_pos] at h_upper
    linarith
  have hβ_le : β ≤ 1 - η / 15 := by dsimp only [σ₀] at hσ_sub; linarith
  linarith [h_one_sub_β_η, hη_pos]

private lemma zeroFreeRegion_real_nonreal_small_im
    {C_zeta C_z1 δ K_const : ℝ} (hC_zeta : 0 < C_zeta)
    (hzeta_bd : ∀ σ ∈ Set.Ioc (1 : ℝ) 2,
      (-deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ)).re ≤ 1 / (σ - 1) + C_zeta)
    (hK_def : K_const = (3 * C_zeta + 16 * Real.log 3 + 121) / Real.log 2 + 129)
    (hδ_pos : 0 < δ) (hδ_K : δ * K_const ≤ 1 / 640 * Real.log 2)
    (hδ_log : δ * Real.log ((max 408 (Real.sqrt C_z1 + 1)) / δ) ≤ 1 / 640 * Real.log 2)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hreal : IsReal χ) (hχ1 : χ ≠ 1)
    {ρ : ℂ} (hρ_im : ρ.im ≠ 0)
    (hρ_re : 1 - (δ / 16) / Real.log ((q : ℝ) * (|ρ.im| + 2)) ≤ ρ.re)
    (hβ_lt1 : ρ.re < 1) (hρ_zero : DirichletCharacter.LFunction χ ρ = 0)
    (hη_le : δ / Real.log ((q : ℝ) * (|ρ.im| + 2)) ≤ 1 / 8)
    (ht_lt : |ρ.im| < (δ / Real.log ((q : ℝ) * (|ρ.im| + 2))) / 2) : False := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
  let t : ℝ := ρ.im
  let β : ℝ := ρ.re
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  let L : ℝ := Real.log ((q : ℝ) * (|t| + 2))
  have hL_ge : Real.log 2 ≤ L := Real.log_le_log (by norm_num) (by nlinarith [abs_nonneg t])
  have hL_pos : 0 < L := lt_of_lt_of_le hlog2 hL_ge
  let η : ℝ := δ / L
  have hη_pos : 0 < η := div_pos hδ_pos hL_pos
  have hη_le' : η ≤ 1 / 8 := hη_le
  have ht_lt' : |t| < η / 2 := ht_lt
  let σ₀ : ℝ := 1 + η
  have hσ₀_gt1 : 1 < σ₀ := by linarith
  have hσ₀_le2 : σ₀ ≤ 2 := by linarith
  have h_one_sub_β_η : 1 - β ≤ η / 16 := by
    have h1 : 1 - β ≤ (δ / 16) / L := by linarith [hρ_re]
    rwa [div_right_comm] at h1
  have hη_inv : L / δ = 1 / η := by
    dsimp only [η]
    field_simp [hδ_pos.ne', hL_pos.ne']
  have hlog_408_le : Real.log (408 / δ) ≤ Real.log ((max 408 (Real.sqrt C_z1 + 1)) / δ) :=
    Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (le_max_left _ _) hδ_pos.le)
  have hstar_zero : DirichletCharacter.LFunction χ (star ρ) = 0 := by
    rw [LFunction_conj_of_isReal hχ1 hreal ρ, hρ_zero, star_zero]
  have hstar_ne : star ρ ≠ ρ := by
    intro heq
    have him := congr_arg Complex.im heq
    simp only [Complex.star_def, Complex.conj_im] at him
    exact hρ_im (by linarith)
  have hρ_mem : ρ ∈ Metric.closedBall ((1 + η : ℝ) : ℂ) (1 / 4 : ℝ) := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hnorm : ‖ρ - ((1 + η : ℝ) : ℂ)‖ ≤ |β - (1 + η)| + |t| := by
      simpa [β, t] using Complex.norm_le_abs_re_add_abs_im (ρ - ((1 + η : ℝ) : ℂ))
    rw [abs_of_neg (by linarith)] at hnorm
    linarith
  have hstar_mem : star ρ ∈ Metric.closedBall ((1 + η : ℝ) : ℂ) (1 / 4 : ℝ) := by
    rw [Metric.mem_closedBall, dist_eq_norm, show star ρ - ((1 + η : ℝ) : ℂ) =
      star (ρ - ((1 + η : ℝ) : ℂ)) by simp, norm_star]
    simpa [Metric.mem_closedBall, dist_eq_norm] using hρ_mem
  have htwo := replayedZeroFreeRegionLandau_LFunction_center_sub_two_zeros_le hχ1 hη_pos (by linarith)
    hρ_mem hstar_mem hρ_zero (Or.inl ⟨hstar_ne, hstar_zero⟩)
  have hupper_ld : -(1 / η + C_zeta) ≤
      -(logDeriv (DirichletCharacter.LFunction χ) ((1 + η : ℝ) : ℂ)).re := by
    have h1 := norm_re_logDeriv_LFunction_le_neg_logDeriv_zeta χ hσ₀_gt1
    have h2 := hzeta_bd σ₀ ⟨hσ₀_gt1, hσ₀_le2⟩
    have h3 : ((logDeriv (DirichletCharacter.LFunction χ) (σ₀ : ℂ)).re) ≤
        |((logDeriv (DirichletCharacter.LFunction χ) (σ₀ : ℂ)).re)| := le_abs_self _
    dsimp only [σ₀] at h1 h2 h3 ⊢
    rw [show 1 + η - 1 = η by ring] at h2
    linarith
  have hinv_re_ρ : ((((1 + η : ℝ) : ℂ) - ρ)⁻¹).re = (1 + η - β) / ((1 + η - β) ^ 2 + t ^ 2) := by
    have hsub : ((1 + η : ℝ) : ℂ) - ρ = ((1 + η - β : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * I := by
      apply Complex.ext <;> simp [β, t]
    rw [hsub, replayedZeroFreeRegionRe_inv_add_mul_I]
    ring
  have hinv_re_star : ((((1 + η : ℝ) : ℂ) - star ρ)⁻¹).re =
      (1 + η - β) / ((1 + η - β) ^ 2 + t ^ 2) := by
    have hsub : ((1 + η : ℝ) : ℂ) - star ρ = ((1 + η - β : ℝ) : ℂ) + (t : ℂ) * I := by
      apply Complex.ext <;> simp [β, t]
    rw [hsub, replayedZeroFreeRegionRe_inv_add_mul_I]
  have hL2q_le : Real.log (2 * (q : ℝ)) ≤ L := by
    refine Real.log_le_log (by positivity) ?_
    nlinarith [abs_nonneg t]
  have h_log408_le' : Real.log (408 / η) ≤ Real.log (408 / δ) + L := by
    have hL_le : L ≤ (q : ℝ) * (|t| + 2) :=
      (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    have h1 : 408 / η ≤ (408 / δ) * ((q : ℝ) * (|t| + 2)) := by
      calc
        408 / η = (408 / δ) * L := by dsimp only [η]; rw [div_div_eq_mul_div, div_mul_eq_mul_div]
        _ ≤ (408 / δ) * ((q : ℝ) * (|t| + 2)) := mul_le_mul_of_nonneg_left hL_le (by positivity)
    calc
      Real.log (408 / η) ≤ Real.log ((408 / δ) * ((q : ℝ) * (|t| + 2))) :=
        Real.log_le_log (by positivity) h1
      _ = Real.log (408 / δ) + L := Real.log_mul (by positivity) (by positivity)
  have h_comb_2 : 2 * (1 + η - β) / ((1 + η - β) ^ 2 + t ^ 2) ≤
      1 / η + C_zeta + 8 * Real.log (408 / δ) + 24 * L := by
    rw [hinv_re_ρ, hinv_re_star] at htwo
    have heq2 : 2 * (1 + η - β) / ((1 + η - β) ^ 2 + t ^ 2) =
        (1 + η - β) / ((1 + η - β) ^ 2 + t ^ 2) + (1 + η - β) / ((1 + η - β) ^ 2 + t ^ 2) := by
      ring
    linarith [htwo, hupper_ld, hL2q_le, h_log408_le', heq2]
  have h_part1 : C_zeta + 24 * L ≤ K_const * L := by
    have h1 : 1 ≤ L / Real.log 2 := (one_le_div hlog2).2 hL_ge
    have hpos : 0 ≤ C_zeta := hC_zeta.le
    have hmul : C_zeta ≤ (C_zeta / Real.log 2) * L := by
      calc
        C_zeta = C_zeta * 1 := (mul_one _).symm
        _ ≤ C_zeta * (L / Real.log 2) := mul_le_mul_of_nonneg_left h1 hpos
        _ = (C_zeta / Real.log 2) * L := by ring
    have h3pos : 0 < 3 * C_zeta + 16 * Real.log 3 + 121 := by
      have : 0 < Real.log 3 := Real.log_pos (by norm_num)
      linarith
    have hcoeff : C_zeta / Real.log 2 + 24 ≤ K_const := by
      rw [hK_def]
      have : C_zeta ≤ 3 * C_zeta + 16 * Real.log 3 + 121 := by
        have : 0 < Real.log 3 := Real.log_pos (by norm_num)
        linarith
      have : C_zeta / Real.log 2 ≤ (3 * C_zeta + 16 * Real.log 3 + 121) / Real.log 2 :=
        div_le_div_of_nonneg_right this hlog2.le
      linarith
    have := mul_le_mul_of_nonneg_right hcoeff hL_pos.le
    linarith
  have h_part1_mul : K_const * L ≤ (1 / 8) / η := by
    calc
      K_const * L = (δ * K_const) * (L / δ) := by field_simp [hδ_pos.ne']
      _ ≤ (1 / 640 * Real.log 2) * (1 / η) := by
          rw [hη_inv]
          exact mul_le_mul_of_nonneg_right hδ_K (by positivity)
      _ ≤ (1 / 8) * (1 / η) := by nlinarith [div_pos one_pos hη_pos]
      _ = (1 / 8) / η := by ring
  have h_part2_mul : 8 * Real.log (408 / δ) ≤ (1 / 8) / η := by
    have hmul : 8 * (δ * Real.log (408 / δ)) ≤ 1 / 8 * L := by
      calc
        8 * (δ * Real.log (408 / δ)) ≤ 8 * (δ * Real.log ((max 408 (Real.sqrt C_z1 + 1)) / δ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog_408_le hδ_pos.le) (by norm_num)
        _ ≤ 8 * (1 / 640 * Real.log 2) := mul_le_mul_of_nonneg_left hδ_log (by norm_num)
        _ = 1 / 80 * Real.log 2 := by ring
        _ ≤ 1 / 8 * L := by linarith
    have hdiv := div_le_div_of_nonneg_right hmul hδ_pos.le
    calc
      8 * Real.log (408 / δ) = (8 * (δ * Real.log (408 / δ))) / δ := by field_simp [hδ_pos.ne']
      _ ≤ (1 / 8 * L) / δ := hdiv
      _ = (1 / 8) * (L / δ) := by ring
      _ = (1 / 8) / η := by rw [hη_inv]; ring
  have h_upper : 2 * (1 + η - β) / ((1 + η - β) ^ 2 + t ^ 2) ≤ (5 / 4) / η := by
    have : 1 / η + (1 / 8) / η + (1 / 8) / η = (5 / 4) / η := by ring
    linarith
  have h_lo_num : η ≤ 1 + η - β := by linarith
  have h_hi_num : 1 + η - β ≤ (17 / 16) * η := by linarith
  have h_den_le : (1 + η - β) ^ 2 + t ^ 2 ≤ (353 / 256) * η ^ 2 := by
    have h1 : (1 + η - β) ^ 2 ≤ ((17 / 16) * η) ^ 2 :=
      sq_le_sq' (by linarith) h_hi_num
    have h2 : t ^ 2 ≤ (η / 2) ^ 2 := by
      have hsq := sq_le_sq' (by linarith [neg_abs_le t] : -(η / 2) ≤ t)
        (by linarith [le_abs_self t] : t ≤ η / 2)
      exact hsq
    nlinarith
  have h_lower : (512 / 353) / η ≤ 2 * (1 + η - β) / ((1 + η - β) ^ 2 + t ^ 2) := by
    have hnum : 2 * η ≤ 2 * (1 + η - β) := by linarith
    have hden_pos : 0 < (1 + η - β) ^ 2 + t ^ 2 := by positivity
    calc
      (512 / 353) / η = (2 * η) / ((353 / 256) * η ^ 2) := by
          field_simp [hη_pos.ne']
          ring
      _ ≤ (2 * (1 + η - β)) / ((353 / 256) * η ^ 2) :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ ≤ (2 * (1 + η - β)) / ((1 + η - β) ^ 2 + t ^ 2) :=
          div_le_div_of_nonneg_left (by linarith) hden_pos h_den_le
  have hcmp : (512 / 353 : ℝ) / η ≤ (5 / 4) / η := h_lower.trans h_upper
  have hmul : (512 / 353 : ℝ) ≤ 5 / 4 := by
    have := mul_le_mul_of_nonneg_right hcmp hη_pos.le
    field_simp [hη_pos.ne'] at this
    linarith
  norm_num at hmul

theorem zeroFreeRegion_real_nonreal :
    ∃ c : ℝ, 0 < c ∧ ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q),
      IsReal χ → χ ≠ 1 → ∀ s : ℂ, s.im ≠ 0 →
        1 - c / Real.log ((q : ℝ) * (|s.im| + 2)) ≤ s.re →
          DirichletCharacter.LFunction χ s ≠ 0 := by
  obtain ⟨C_zeta, hC_zeta, hzeta_bd⟩ := neg_logDeriv_riemannZeta_real_le
  obtain ⟨C_z1, hC_z1, hz1_bd⟩ := replayedZeroFreeRegionLandau_zetaOne_center_exists
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let K_const : ℝ := (3 * C_zeta + 16 * Real.log 3 + 121) / Real.log 2 + 129
  obtain ⟨δ, hδ_pos, hδ_le_a, hδ_K, hδ_log⟩ :=
    replayedZeroFreeRegionExists_small_delta (Real.log 2 / 8) (max 408 (Real.sqrt C_z1 + 1)) K_const (1 / 640 * Real.log 2)
      (by positivity) (by positivity) (by positivity) (by positivity)
  let c : ℝ := δ / 16
  refine ⟨c, by positivity, fun {q} _ χ hreal hχ1 ρ hρ_im hρ_re hρ_zero ↦ ?_⟩
  by_cases hre1 : 1 ≤ ρ.re
  · exact LFunction_ne_zero_on_re_one χ hre1 (Or.inl hχ1) hρ_zero
  push Not at hre1
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hL_ge : Real.log 2 ≤ Real.log ((q : ℝ) * (|ρ.im| + 2)) :=
    Real.log_le_log (by norm_num) (by nlinarith [abs_nonneg ρ.im])
  have hL_pos : 0 < Real.log ((q : ℝ) * (|ρ.im| + 2)) := lt_of_lt_of_le hlog2 hL_ge
  have hη_le : δ / Real.log ((q : ℝ) * (|ρ.im| + 2)) ≤ 1 / 8 := by
    rw [div_le_iff₀ hL_pos]
    nlinarith
  by_cases ht_ge : (δ / Real.log ((q : ℝ) * (|ρ.im| + 2))) / 2 ≤ |ρ.im|
  · exact zeroFreeRegion_real_nonreal_large_im hC_zeta hC_z1 hzeta_bd hz1_bd rfl
      hδ_pos hδ_K hδ_log χ hreal hχ1 hρ_re hre1 hρ_zero hη_le ht_ge
  · push Not at ht_ge
    exact zeroFreeRegion_real_nonreal_small_im hC_zeta hzeta_bd rfl
      hδ_pos hδ_K hδ_log χ hreal hχ1 hρ_im hρ_re hre1 hρ_zero hη_le ht_ge

theorem zeroFreeRegion_real_at_most_one :
    ∃ c : ℝ, 0 < c ∧ ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q),
      IsReal χ → χ ≠ 1 →
      Set.Subsingleton {β : ℝ | 1 - c / Real.log (2 * (q : ℝ)) ≤ β ∧
        DirichletCharacter.LFunction χ (β : ℂ) = 0} ∧
      ∀ β : ℝ, 1 - c / Real.log (2 * (q : ℝ)) ≤ β →
        DirichletCharacter.LFunction χ (β : ℂ) = 0 →
        β < 1 ∧ analyticOrderNatAt (DirichletCharacter.LFunction χ) (β : ℂ) = 1 := by
  obtain ⟨C_zeta, hC_zeta, hzeta_bd⟩ := neg_logDeriv_riemannZeta_real_le
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let K_const : ℝ := C_zeta / Real.log 2 + 24
  obtain ⟨δ, hδ_pos, hδ_le_a, hδ_K, hδ_log⟩ :=
    replayedZeroFreeRegionExists_small_delta (Real.log 2 / 8) 408 K_const (1 / 64 * Real.log 2)
      (by positivity) (by norm_num) (by positivity) (by positivity)
  let c : ℝ := δ / 16
  refine ⟨c, by positivity, fun {q} _ χ hreal hχ1 ↦ ?_⟩
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  let L : ℝ := Real.log (2 * (q : ℝ))
  have hL_ge : Real.log 2 ≤ L := Real.log_le_log (by norm_num) (by linarith)
  have hL_pos : 0 < L := lt_of_lt_of_le hlog2 hL_ge
  let η : ℝ := δ / L
  have hη_pos : 0 < η := div_pos hδ_pos hL_pos
  have hη_le : η ≤ 1 / 8 := by
    rw [div_le_iff₀ hL_pos]
    nlinarith
  let σ₀ : ℝ := 1 + η
  have hσ₀_gt1 : 1 < σ₀ := by linarith
  have hσ₀_le2 : σ₀ ≤ 2 := by linarith
  have hupper_ld : -(1 / η + C_zeta) ≤
      -(logDeriv (DirichletCharacter.LFunction χ) ((1 + η : ℝ) : ℂ)).re := by
    have h1 := norm_re_logDeriv_LFunction_le_neg_logDeriv_zeta χ hσ₀_gt1
    have h2 := hzeta_bd σ₀ ⟨hσ₀_gt1, hσ₀_le2⟩
    have h3 : ((logDeriv (DirichletCharacter.LFunction χ) (σ₀ : ℂ)).re) ≤
        |((logDeriv (DirichletCharacter.LFunction χ) (σ₀ : ℂ)).re)| := le_abs_self _
    dsimp only [σ₀] at h1 h2 h3 ⊢
    rw [show 1 + η - 1 = η by ring] at h2
    linarith
  have hη_inv : L / δ = 1 / η := by dsimp only [η]; rw [one_div_div]
  have h_log408_le : Real.log (408 / η) ≤ Real.log (408 / δ) + L := by
    have hL_le : L ≤ 2 * (q : ℝ) := (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    have h1 : 408 / η ≤ (408 / δ) * (2 * (q : ℝ)) := by
      calc
        408 / η = (408 / δ) * L := by dsimp only [η]; rw [div_div_eq_mul_div, div_mul_eq_mul_div]
        _ ≤ (408 / δ) * (2 * (q : ℝ)) := mul_le_mul_of_nonneg_left hL_le (by positivity)
    calc
      Real.log (408 / η) ≤ Real.log ((408 / δ) * (2 * (q : ℝ))) :=
        Real.log_le_log (by positivity) h1
      _ = Real.log (408 / δ) + L := Real.log_mul (by positivity) (by positivity)
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
  have h_err : C_zeta + 8 * Real.log (408 / δ) + 24 * L ≤ (1 / 4) / η := by
    have h_p1 : C_zeta + 24 * L ≤ K_const * L := by
      have h1 : 1 ≤ L / Real.log 2 := (one_le_div hlog2).2 hL_ge
      have hmul : C_zeta ≤ (C_zeta / Real.log 2) * L := by
        calc
          C_zeta = C_zeta * 1 := (mul_one _).symm
          _ ≤ C_zeta * (L / Real.log 2) := mul_le_mul_of_nonneg_left h1 hC_zeta.le
          _ = (C_zeta / Real.log 2) * L := by ring
      dsimp only [K_const]
      linarith
    have h_p1_mul : K_const * L ≤ (1 / 8) / η := by
      calc
        K_const * L = (δ * K_const) * (L / δ) := by field_simp [hδ_pos.ne']
        _ ≤ (1 / 64 * Real.log 2) * (1 / η) := by
            rw [hη_inv]
            exact mul_le_mul_of_nonneg_right hδ_K (by positivity)
        _ ≤ (1 / 8) * (1 / η) := by nlinarith [div_pos one_pos hη_pos]
        _ = (1 / 8) / η := by ring
    have h_p2_mul : 8 * Real.log (408 / δ) ≤ (1 / 8) / η := by
      have hmul : 8 * (δ * Real.log (408 / δ)) ≤ 1 / 8 * L := by
        calc
          8 * (δ * Real.log (408 / δ)) ≤ 8 * (1 / 64 * Real.log 2) := by linarith
          _ = 1 / 8 * Real.log 2 := by ring
          _ ≤ 1 / 8 * L := by linarith
      have hdiv := div_le_div_of_nonneg_right hmul hδ_pos.le
      calc
        8 * Real.log (408 / δ) = (8 * (δ * Real.log (408 / δ))) / δ := by field_simp [hδ_pos.ne']
        _ ≤ (1 / 8 * L) / δ := hdiv
        _ = 1 / 8 * (L / δ) := by ring
        _ = (1 / 8) / η := by rw [hη_inv]; ring
    have : (1 / 8) / η + (1 / 8) / η = (1 / 4) / η := by ring
    linarith
  have hmem_of_ge : ∀ β : ℝ, 1 - c / L ≤ β → DirichletCharacter.LFunction χ (β : ℂ) = 0 →
      β < 1 ∧ (β : ℂ) ∈ Metric.closedBall ((1 + η : ℝ) : ℂ) (1 / 4 : ℝ) ∧
        (16 / 17) / η ≤ ((((1 + η : ℝ) : ℂ) - (β : ℂ))⁻¹).re := by
    intro β hβ_ge hβ_zero
    have hβ_lt : β < 1 := by
      by_contra hge
      push Not at hge
      exact LFunction_ne_zero_on_re_one χ (by simpa using hge) (Or.inl hχ1) hβ_zero
    have hsub_hi : 1 + η - β ≤ (17 / 16) * η := by
      dsimp only [c, η] at hβ_ge ⊢
      rw [div_right_comm] at hβ_ge
      linarith
    have hmem : (β : ℂ) ∈ Metric.closedBall ((1 + η : ℝ) : ℂ) (1 / 4 : ℝ) := by
      rw [Metric.mem_closedBall, dist_eq_norm, show (β : ℂ) - ((1 + η : ℝ) : ℂ) =
        ((β - (1 + η) : ℝ) : ℂ) by push_cast; ring, Complex.norm_real, Real.norm_eq_abs,
        abs_of_neg (by linarith)]
      linarith
    have hinv_ge : (16 / 17) / η ≤ ((((1 + η : ℝ) : ℂ) - (β : ℂ))⁻¹).re := by
      rw [show ((1 + η : ℝ) : ℂ) - (β : ℂ) = ((1 + η - β : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_inv, Complex.ofReal_re]
      calc
        (16 / 17) / η = ((17 / 16) * η)⁻¹ := by
            have hne : η ≠ 0 := hη_pos.ne'
            field_simp [hne]
        _ ≤ (1 + η - β)⁻¹ := inv_anti₀ (by linarith) hsub_hi
    exact ⟨hβ_lt, hmem, hinv_ge⟩
  constructor
  · intro β₁ h₁ β₂ h₂
    by_contra hne
    obtain ⟨_, hmem₁, hge₁⟩ := hmem_of_ge β₁ h₁.1 h₁.2
    obtain ⟨_, hmem₂, hge₂⟩ := hmem_of_ge β₂ h₂.1 h₂.2
    have hne_c : (β₂ : ℂ) ≠ (β₁ : ℂ) := by exact_mod_cast Ne.symm hne
    have htwo := replayedZeroFreeRegionLandau_LFunction_center_sub_two_zeros_le hχ1 hη_pos (by linarith)
      hmem₁ hmem₂ h₁.2 (Or.inl ⟨hne_c, h₂.2⟩)
    rw [show Real.log (2 * (q : ℝ)) = L from rfl] at htwo
    have hcontr : (32 / 17) / η ≤ (5 / 4) / η := by
      have h1 : (16 / 17) / η + (16 / 17) / η = (32 / 17) / η := by ring
      have h2 : 1 / η + (1 / 4) / η = (5 / 4) / η := by ring
      linarith [htwo, hupper_ld, h_err, h_log408_le, hge₁, hge₂, h1, h2]
    have : (32 / 17 : ℝ) ≤ 5 / 4 := by
      have := mul_le_mul_of_nonneg_right hcontr hη_pos.le
      field_simp [hη_pos.ne'] at this
      linarith
    norm_num at this
  · intro β hβ_ge hβ_zero
    obtain ⟨hβ_lt, hmem, hge⟩ := hmem_of_ge β hβ_ge hβ_zero
    refine ⟨hβ_lt, ?_⟩
    have hd_ne : deriv (DirichletCharacter.LFunction χ) (β : ℂ) ≠ 0 := by
      intro hd0
      have htwo := replayedZeroFreeRegionLandau_LFunction_center_sub_two_zeros_le hχ1 hη_pos (by linarith)
        hmem hmem hβ_zero (Or.inr ⟨rfl, hd0⟩)
      rw [show Real.log (2 * (q : ℝ)) = L from rfl] at htwo
      have hcontr : (32 / 17) / η ≤ (5 / 4) / η := by
        have h1 : (16 / 17) / η + (16 / 17) / η = (32 / 17) / η := by ring
        have h2 : 1 / η + (1 / 4) / η = (5 / 4) / η := by ring
        linarith [htwo, hupper_ld, h_err, h_log408_le, hge, h1, h2]
      have : (32 / 17 : ℝ) ≤ 5 / 4 := by
        have := mul_le_mul_of_nonneg_right hcontr hη_pos.le
        field_simp [hη_pos.ne'] at this
        linarith
      norm_num at this
    have hf_diff : Differentiable ℂ (DirichletCharacter.LFunction χ) :=
      DirichletCharacter.differentiable_LFunction hχ1
    let g : ℂ → ℂ := dslope (DirichletCharacter.LFunction χ) (β : ℂ)
    have hg_diff : Differentiable ℂ g := by
      rw [← differentiableOn_univ]
      exact (differentiableOn_dslope (isOpen_univ.mem_nhds (Set.mem_univ (β : ℂ)))).mpr
        hf_diff.differentiableOn
    have hf_an : AnalyticAt ℂ (DirichletCharacter.LFunction χ) (β : ℂ) :=
      (hf_diff.differentiableOn.analyticOnNhd isOpen_univ) _ (Set.mem_univ _)
    have hg_an : AnalyticAt ℂ g (β : ℂ) :=
      (hg_diff.differentiableOn.analyticOnNhd isOpen_univ) _ (Set.mem_univ _)
    have hg_ne : g (β : ℂ) ≠ 0 := by simpa [g, dslope_same] using hd_ne
    have hfac : ∀ᶠ z in 𝓝 (β : ℂ), DirichletCharacter.LFunction χ z = (z - (β : ℂ)) ^ 1 • g z := by
      filter_upwards with z
      by_cases hz : z = (β : ℂ)
      · subst hz; simp [hβ_zero]
      · simp only [pow_one, smul_eq_mul, g, dslope_of_ne _ hz, slope_def_module, hβ_zero, sub_zero]
        have hne : z - (β : ℂ) ≠ 0 := sub_ne_zero.mpr hz
        field_simp [hne]
    have hord : analyticOrderAt (DirichletCharacter.LFunction χ) (β : ℂ) = (1 : ℕ) :=
      (hf_an.analyticOrderAt_eq_natCast).2 ⟨g, hg_an, hg_ne, hfac⟩
    simp [analyticOrderNatAt, hord]

theorem zeroFreeRegion :
    ∃ c : ℝ, 0 < c ∧ ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
      (χ ≠ 1 ∨ s ≠ 1) →
      1 - c / Real.log ((q : ℝ) * (|s.im| + 2)) ≤ s.re →
      DirichletCharacter.LFunction χ s = 0 →
      IsReal χ ∧ χ ≠ 1 ∧ s.im = 0 ∧ s.re < 1 ∧
        analyticOrderNatAt (DirichletCharacter.LFunction χ) s = 1 ∧
        ∀ t : ℝ, 1 - c / Real.log (2 * (q : ℝ)) ≤ t →
          DirichletCharacter.LFunction χ (t : ℂ) = 0 → t = s.re := by
  obtain ⟨c₁, hc₁, hcomp⟩ := zeroFreeRegion_complex
  obtain ⟨c₂, hc₂, hprin⟩ := zeroFreeRegion_principal
  obtain ⟨c₃, hc₃, hrnr⟩ := zeroFreeRegion_real_nonreal
  obtain ⟨c₄, hc₄, hrreal⟩ := zeroFreeRegion_real_at_most_one
  let c : ℝ := min (min c₁ c₂) (min c₃ c₄)
  have hc_pos : 0 < c := lt_min (lt_min hc₁ hc₂) (lt_min hc₃ hc₄)
  refine ⟨c, hc_pos, fun {q} _ χ s hχs hs_re hs_zero ↦ ?_⟩
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hL_pos : 0 < Real.log ((q : ℝ) * (|s.im| + 2)) :=
    Real.log_pos (by nlinarith [abs_nonneg s.im])
  rcases eq_or_ne χ 1 with rfl | hχ1
  · have hs1 : s ≠ 1 := hχs.resolve_left (fun h ↦ h rfl)
    have hc2_le : 1 - c₂ / Real.log ((q : ℝ) * (|s.im| + 2)) ≤ s.re := by
      have : c ≤ c₂ := (min_le_left _ _).trans (min_le_right _ _)
      have : c / Real.log ((q : ℝ) * (|s.im| + 2)) ≤ c₂ / Real.log ((q : ℝ) * (|s.im| + 2)) :=
        div_le_div_of_nonneg_right this hL_pos.le
      linarith
    exact False.elim (hprin s hs1 hc2_le hs_zero)
  rcases trichotomy χ with h_prin | hquad | hcx
  · exact False.elim (hχ1 ((isPrincipal_iff).mp h_prin))
  · have hreal : IsReal χ := (isReal_iff_sq_eq_one χ).mpr hquad.2
    have him0 : s.im = 0 := by
      by_contra him_ne
      have hc3_le : 1 - c₃ / Real.log ((q : ℝ) * (|s.im| + 2)) ≤ s.re := by
        have : c ≤ c₃ := (min_le_right _ _).trans (min_le_left _ _)
        have : c / Real.log ((q : ℝ) * (|s.im| + 2)) ≤ c₃ / Real.log ((q : ℝ) * (|s.im| + 2)) :=
          div_le_div_of_nonneg_right this hL_pos.le
        linarith
      exact hrnr χ hreal hχ1 s him_ne hc3_le hs_zero
    have hs_real : s = (s.re : ℂ) := Complex.ext rfl (by simp [him0])
    have hs_zero_r : DirichletCharacter.LFunction χ (s.re : ℂ) = 0 := by rwa [← hs_real]
    have hc4_le : 1 - c₄ / Real.log (2 * (q : ℝ)) ≤ s.re := by
      have hL0 : Real.log ((q : ℝ) * (|s.im| + 2)) = Real.log (2 * (q : ℝ)) := by
        simp [him0, mul_comm]
      rw [hL0] at hs_re
      have : c ≤ c₄ := (min_le_right _ _).trans (min_le_right _ _)
      have hL2q : 0 < Real.log (2 * (q : ℝ)) := Real.log_pos (by linarith)
      have : c / Real.log (2 * (q : ℝ)) ≤ c₄ / Real.log (2 * (q : ℝ)) :=
        div_le_div_of_nonneg_right this hL2q.le
      linarith
    obtain ⟨hsub, hprop⟩ := hrreal χ hreal hχ1
    obtain ⟨hre_lt, hord⟩ := hprop s.re hc4_le hs_zero_r
    refine ⟨hreal, hχ1, him0, hre_lt, ?_, fun t ht_ge ht_zero ↦ ?_⟩
    · rwa [hs_real]
    · have ht_c4 : 1 - c₄ / Real.log (2 * (q : ℝ)) ≤ t := by
        have : c ≤ c₄ := (min_le_right _ _).trans (min_le_right _ _)
        have hL2q : 0 < Real.log (2 * (q : ℝ)) := Real.log_pos (by linarith)
        have : c / Real.log (2 * (q : ℝ)) ≤ c₄ / Real.log (2 * (q : ℝ)) :=
          div_le_div_of_nonneg_right this hL2q.le
        linarith
      exact hsub ⟨ht_c4, ht_zero⟩ ⟨hc4_le, hs_zero_r⟩
  · have hc1_le : 1 - c₁ / Real.log ((q : ℝ) * (|s.im| + 2)) ≤ s.re := by
      have : c ≤ c₁ := (min_le_left _ _).trans (min_le_left _ _)
      have : c / Real.log ((q : ℝ) * (|s.im| + 2)) ≤ c₁ / Real.log ((q : ℝ) * (|s.im| + 2)) :=
        div_le_div_of_nonneg_right this hL_pos.le
      linarith
    exact False.elim (hcomp χ hcx s hc1_le hs_zero)

private lemma norm_partial_char_sum_le {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (n : ℕ) : ‖∑ k ∈ Finset.Icc 1 n, χ k‖ ≤ q := by
  let k0 : ℕ := n / q
  let r : ℕ := n % q
  have hsplit : Finset.Icc 1 n = (Finset.range k0).biUnion (fun j ↦ Finset.Ioc (j * q) (j * q + q)) ∪
      Finset.Ioc (k0 * q) n := by
    ext m
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_biUnion, Finset.mem_range, Finset.mem_Ioc]
    constructor
    · rintro ⟨hm1, hmn⟩
      by_cases hm_le : m ≤ k0 * q
      · left
        have hm_pos : 0 < m := hm1
        have hq_pos : 0 < q := NeZero.pos q
        refine ⟨(m - 1) / q, ?_, ?_, ?_⟩
        · rw [Nat.div_lt_iff_lt_mul hq_pos]
          omega
        · have hdm := Nat.div_add_mod (m - 1) q
          rw [mul_comm q _] at hdm
          have hmod : (m - 1) % q < q := Nat.mod_lt _ hq_pos
          omega
        · have hdm := Nat.div_add_mod (m - 1) q
          rw [mul_comm q _] at hdm
          have hmod : (m - 1) % q < q := Nat.mod_lt _ hq_pos
          omega
      · right
        omega
    · rintro (⟨j, hj, hm1, hm2⟩ | ⟨hm1, hm2⟩)
      · have : j + 1 ≤ k0 := hj
        have hle : j * q + q ≤ k0 * q := by nlinarith
        have hkq : k0 * q ≤ n := Nat.div_mul_le_self n q
        omega
      · omega
  have hdisj_all : ∀ j₁ ∈ Finset.range k0, ∀ j₂ ∈ Finset.range k0, j₁ ≠ j₂ →
      Disjoint (Finset.Ioc (j₁ * q) (j₁ * q + q)) (Finset.Ioc (j₂ * q) (j₂ * q + q)) := by
    intro j₁ _ j₂ _ hne
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    simp only [Finset.mem_Ioc] at hm1 hm2
    rcases lt_or_gt_of_ne hne with h | h
    · have : j₁ + 1 ≤ j₂ := h
      nlinarith
    · have : j₂ + 1 ≤ j₁ := h
      nlinarith
  have hdisj_tail : Disjoint ((Finset.range k0).biUnion (fun j ↦ Finset.Ioc (j * q) (j * q + q)))
      (Finset.Ioc (k0 * q) n) := by
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_Ioc] at hm1 hm2
    rcases hm1 with ⟨j, hj, _, hm_hi⟩
    have : j + 1 ≤ k0 := hj
    nlinarith
  have hsum_blocks : ∑ k ∈ (Finset.range k0).biUnion (fun j ↦ Finset.Ioc (j * q) (j * q + q)), χ k = 0 := by
    rw [Finset.sum_biUnion hdisj_all]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    classical
    exact (sum_Ioc_period_eq χ (j * q)).trans (ite_eq_right_iff.mpr fun h ↦ absurd h hχ)
  rw [hsplit, Finset.sum_union hdisj_tail, hsum_blocks, zero_add]
  have hcard : (Finset.Ioc (k0 * q) n).card ≤ q := by
    rw [Nat.card_Ioc]
    have hdiv := Nat.div_add_mod n q
    rw [mul_comm q k0] at hdiv
    have hmod := Nat.mod_lt n (NeZero.pos q)
    omega
  calc
    ‖∑ k ∈ Finset.Ioc (k0 * q) n, χ k‖ ≤ ∑ _k ∈ Finset.Ioc (k0 * q) n, ‖χ _k‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ Finset.Ioc (k0 * q) n, (1 : ℝ) := Finset.sum_le_sum fun k _ ↦ norm_char_le_one χ _
    _ = ((Finset.Ioc (k0 * q) n).card : ℝ) := by simp
    _ ≤ (q : ℝ) := by exact_mod_cast hcard

theorem norm_LFunction_near_one_explicit {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (s : ℂ)
    (hs_lo : 1 - 1 / (2 * Real.log (q + 2)) ≤ s.re) (hs_hi : s.re ≤ 2) (him : |s.im| ≤ 1) :
    ‖DirichletCharacter.LFunction χ s‖ ≤ 18 * Real.log (q + 2) := by
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq_pos : (0 : ℝ) < q := by linarith
  have hlog_q2 : 1 ≤ Real.log (q + 2) := by
    have : Real.exp 1 ≤ (q : ℝ) + 2 := by
      have := Real.exp_one_lt_d9
      linarith
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) this
  have hs_pos : 0 < s.re := by
    have : 1 / (2 * Real.log (q + 2)) ≤ 1 / 2 := by
      rw [one_div_le_one_div (by positivity) (by norm_num)]
      linarith
    linarith
  have hs_ge_half : 1 / 2 ≤ s.re := by
    have : 1 / (2 * Real.log (q + 2)) ≤ 1 / 2 := by
      rw [one_div_le_one_div (by positivity) (by norm_num)]
      linarith
    linarith
  rw [LFunction_eq_mul_integral_of_zero_lt_re hχ hs_pos]
  let S : ℝ → ℂ := fun t ↦ ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, χ k
  have hS_eq : ∀ t : ℝ, ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, χ k = S t := fun _ ↦ rfl
  have hS_meas : Measurable S :=
    (measurable_from_top (f := fun k : ℕ ↦ ∑ x ∈ Finset.Icc 1 k, χ x)).comp Nat.measurable_floor
  have hS_q : ∀ t : ℝ, ‖S t‖ ≤ q := fun t ↦ norm_partial_char_sum_le hχ ⌊t⌋₊
  have hS_t : ∀ t : ℝ, 0 ≤ t → ‖S t‖ ≤ t := fun t ht ↦ by
    calc
      ‖S t‖ ≤ ∑ _k ∈ Finset.Icc 1 ⌊t⌋₊, (1 : ℝ) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ norm_char_le_one χ _)
      _ = (⌊t⌋₊ : ℝ) := by simp
      _ ≤ t := Nat.floor_le ht
  have hint_full : IntegrableOn (fun t : ℝ ↦ S t * (t : ℂ) ^ (-s - 1)) (Set.Ioi 1) := by
    have hdom : IntegrableOn (fun t : ℝ ↦ (q : ℝ) * t ^ (-s.re - 1)) (Set.Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul (q : ℝ)
    refine hdom.mono' ?_ (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ?_)
    · exact (hS_meas.mul ((Complex.continuous_ofReal.measurable).pow_const (-s - 1))).aestronglyMeasurable
    · have ht_pos : (0 : ℝ) < t := lt_trans zero_lt_one (Set.mem_Ioi.mp ht)
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht_pos]
      simpa using mul_le_mul_of_nonneg_right (hS_q t) (Real.rpow_nonneg ht_pos.le _)
  have hint_Ioc : IntegrableOn (fun t : ℝ ↦ S t * (t : ℂ) ^ (-s - 1)) (Set.Ioc 1 q) :=
    hint_full.mono_set Set.Ioc_subset_Ioi_self
  have hint_Ioi_q : IntegrableOn (fun t : ℝ ↦ S t * (t : ℂ) ^ (-s - 1)) (Set.Ioi q) :=
    hint_full.mono_set (Set.Ioi_subset_Ioi (by linarith))
  have hsplit : Set.Ioi (1 : ℝ) = Set.Ioc (1 : ℝ) q ∪ Set.Ioi (q : ℝ) := by
    ext t
    simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
    constructor
    · intro ht
      by_cases htq : t ≤ q
      · exact Or.inl ⟨ht, htq⟩
      · exact Or.inr (lt_of_not_ge htq)
    · rintro (⟨ht, _⟩ | htq)
      · exact ht
      · linarith
  have hdisj : Disjoint (Set.Ioc (1 : ℝ) q) (Set.Ioi (q : ℝ)) := by
    rw [Set.disjoint_left]
    intro t ht1 ht2
    linarith [ht1.2, Set.mem_Ioi.mp ht2]
  have hint_split : ∫ t in Set.Ioi (1 : ℝ), S t * (t : ℂ) ^ (-s - 1) =
      (∫ t in Set.Ioc (1 : ℝ) q, S t * (t : ℂ) ^ (-s - 1)) +
        ∫ t in Set.Ioi (q : ℝ), S t * (t : ℂ) ^ (-s - 1) := by
    rw [hsplit]
    exact MeasureTheory.setIntegral_union hdisj measurableSet_Ioi hint_Ioc hint_Ioi_q
  have hq_rpow : (q : ℝ) ^ (1 - s.re) ≤ 2 := by
    have h_exp_le : 1 - s.re ≤ 1 / (2 * Real.log (q + 2)) := by linarith
    have h1 : (q : ℝ) ^ (1 - s.re) ≤ (q : ℝ) ^ (1 / (2 * Real.log (q + 2))) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) h_exp_le
    have h2 : (q : ℝ) ^ (1 / (2 * Real.log (q + 2))) ≤ ((q : ℝ) + 2) ^ (1 / (2 * Real.log (q + 2))) :=
      Real.rpow_le_rpow hq_pos.le (by linarith) (by positivity)
    have h3 : ((q : ℝ) + 2) ^ (1 / (2 * Real.log (q + 2))) = Real.exp (1 / 2) := by
      rw [Real.rpow_def_of_pos (by linarith)]
      have hne : Real.log (q + 2) ≠ 0 := by linarith
      field_simp [hne]
    have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
        rw [← Real.exp_nat_mul]
        norm_num
      have hexp1 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    linarith
  have hIoc_bd : ‖∫ t in Set.Ioc (1 : ℝ) q, S t * (t : ℂ) ^ (-s - 1)‖ ≤ 2 * Real.log (q + 2) := by
    have hdom_Ioc : IntegrableOn (fun t : ℝ ↦ (2 : ℝ) * t⁻¹) (Set.Ioc 1 q) := by
      refine ContinuousOn.integrableOn_Icc (f := fun t : ℝ ↦ 2 * t⁻¹) ?_ |>.mono_set Set.Ioc_subset_Icc_self
      intro t ht
      exact (continuousAt_const.mul (continuousAt_inv₀ (by linarith [ht.1]))).continuousWithinAt
    have hmono : ∫ t in Set.Ioc (1 : ℝ) q, ‖S t * (t : ℂ) ^ (-s - 1)‖ ≤
        ∫ t in Set.Ioc (1 : ℝ) q, (2 : ℝ) * t⁻¹ := by
      refine MeasureTheory.setIntegral_mono_on (hint_Ioc.norm) hdom_Ioc measurableSet_Ioc fun t ht ↦ ?_
      have ht1 : 1 ≤ t := ht.1.le
      have ht_pos : 0 < t := by linarith
      have htq : t ≤ q := ht.2
      have hnorm : ‖S t * (t : ℂ) ^ (-s - 1)‖ ≤ t ^ (-s.re) := by
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht_pos]
        have heq : (t : ℝ) * t ^ (-s.re - 1) = t ^ (-s.re) := by
          conv_rhs => rw [show (-s.re : ℝ) = 1 + (-s.re - 1) by ring, Real.rpow_add ht_pos,
            Real.rpow_one]
        calc
          ‖S t‖ * t ^ ((-s - 1).re) ≤ t * t ^ (-s.re - 1) := by
              simpa using mul_le_mul_of_nonneg_right (hS_t t ht_pos.le) (Real.rpow_nonneg ht_pos.le _)
          _ = t ^ (-s.re) := heq
      have ht_pow : t ^ (-s.re) ≤ 2 * t⁻¹ := by
        have heq : t ^ (-s.re) = t ^ (1 - s.re) * t⁻¹ := by
          rw [show (-s.re : ℝ) = (1 - s.re) + (-1 : ℝ) by ring, Real.rpow_add ht_pos,
            Real.rpow_neg_one]
        have ht1s : t ^ (1 - s.re) ≤ 2 := by
          by_cases hre1 : s.re ≤ 1
          · exact (Real.rpow_le_rpow ht_pos.le htq (by linarith)).trans hq_rpow
          · push Not at hre1
            have : t ^ (1 - s.re) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ht1 (by linarith)
            linarith
        rw [heq]
        exact mul_le_mul_of_nonneg_right ht1s (by positivity)
      exact hnorm.trans ht_pow
    have heval : ∫ t in Set.Ioc (1 : ℝ) q, (2 : ℝ) * t⁻¹ = 2 * Real.log q := by
      rw [MeasureTheory.integral_const_mul, ← intervalIntegral.integral_of_le (by linarith : (1 : ℝ) ≤ q),
        integral_inv (by intro hx; rw [Set.uIcc_of_le (by linarith)] at hx; linarith [hx.1]),
        div_one]
    have hlog_le : Real.log q ≤ Real.log (q + 2) := Real.log_le_log hq_pos (by linarith)
    calc
      ‖∫ t in Set.Ioc (1 : ℝ) q, S t * (t : ℂ) ^ (-s - 1)‖
        ≤ ∫ t in Set.Ioc (1 : ℝ) q, ‖S t * (t : ℂ) ^ (-s - 1)‖ :=
          MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ ∫ t in Set.Ioc (1 : ℝ) q, (2 : ℝ) * t⁻¹ := hmono
      _ = 2 * Real.log q := heval
      _ ≤ 2 * Real.log (q + 2) := by linarith
  have hIoi_bd : ‖∫ t in Set.Ioi (q : ℝ), S t * (t : ℂ) ^ (-s - 1)‖ ≤ 4 := by
    have hdom_q : IntegrableOn (fun t : ℝ ↦ (q : ℝ) * t ^ (-s.re - 1)) (Set.Ioi q) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) hq_pos).const_mul (q : ℝ)
    have hmono : ∫ t in Set.Ioi (q : ℝ), ‖S t * (t : ℂ) ^ (-s - 1)‖ ≤
        ∫ t in Set.Ioi (q : ℝ), (q : ℝ) * t ^ (-s.re - 1) := by
      refine MeasureTheory.setIntegral_mono_on hint_Ioi_q.norm hdom_q measurableSet_Ioi fun t ht ↦ ?_
      have ht_pos : (0 : ℝ) < t := lt_trans hq_pos (Set.mem_Ioi.mp ht)
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht_pos]
      simpa using mul_le_mul_of_nonneg_right (hS_q t) (Real.rpow_nonneg ht_pos.le _)
    have heval_rpow : ∫ t in Set.Ioi (q : ℝ), t ^ (-s.re - 1) = (q : ℝ) ^ (-s.re) / s.re := by
      have hint_r : IntegrableOn (fun t : ℝ ↦ t ^ (-s.re - 1)) (Set.Ioi q) :=
        integrableOn_Ioi_rpow_of_lt (by linarith) hq_pos
      have htend := intervalIntegral_tendsto_integral_Ioi (q : ℝ) hint_r tendsto_id
      have hev : ∀ᶠ R in atTop, ∫ t in (q : ℝ)..R, t ^ (-s.re - 1) =
          (R ^ (-s.re) - (q : ℝ) ^ (-s.re)) / (-s.re) := by
        filter_upwards [eventually_ge_atTop (q : ℝ)] with R hR
        have h0 : (0 : ℝ) ∉ Set.uIcc (q : ℝ) R := by
          rw [Set.uIcc_of_le hR]; intro hmem; linarith [hmem.1]
        rw [integral_rpow (Or.inr ⟨by linarith, h0⟩), show -s.re - 1 + 1 = -s.re by ring]
      have hlim : Tendsto (fun R : ℝ ↦ (R ^ (-s.re) - (q : ℝ) ^ (-s.re)) / (-s.re)) atTop
          (𝓝 ((q : ℝ) ^ (-s.re) / s.re)) := by
        have h0 : Tendsto (fun R : ℝ ↦ R ^ (-s.re)) atTop (𝓝 0) := tendsto_rpow_neg_atTop hs_pos
        have hdiv := (h0.sub (tendsto_const_nhds (x := (q : ℝ) ^ (-s.re)))).div_const (-s.re)
        have hval : (0 - (q : ℝ) ^ (-s.re)) / (-s.re) = (q : ℝ) ^ (-s.re) / s.re := by
          have hs_ne : s.re ≠ 0 := hs_pos.ne'
          field_simp [hs_ne]
          ring
        rwa [hval] at hdiv
      exact tendsto_nhds_unique htend (hlim.congr' (hev.mono fun _ h ↦ h.symm))
    have hmul_val : (q : ℝ) * ((q : ℝ) ^ (-s.re) / s.re) = (q : ℝ) ^ (1 - s.re) / s.re := by
      rw [show (1 - s.re : ℝ) = 1 + (-s.re) by ring, Real.rpow_add hq_pos, Real.rpow_one]
      ring
    calc
      ‖∫ t in Set.Ioi (q : ℝ), S t * (t : ℂ) ^ (-s - 1)‖
        ≤ ∫ t in Set.Ioi (q : ℝ), ‖S t * (t : ℂ) ^ (-s - 1)‖ :=
          MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ ∫ t in Set.Ioi (q : ℝ), (q : ℝ) * t ^ (-s.re - 1) := hmono
      _ = (q : ℝ) * ∫ t in Set.Ioi (q : ℝ), t ^ (-s.re - 1) := MeasureTheory.integral_const_mul _ _
      _ = (q : ℝ) ^ (1 - s.re) / s.re := by rw [heval_rpow, hmul_val]
      _ ≤ 2 / (1 / 2) := div_le_div₀ (by positivity) hq_rpow (by norm_num) hs_ge_half
      _ = 4 := by norm_num
  have hs_norm : ‖s‖ ≤ 3 := by
    calc
      ‖s‖ ≤ |s.re| + |s.im| := Complex.norm_le_abs_re_add_abs_im s
      _ = s.re + |s.im| := by rw [abs_of_pos hs_pos]
      _ ≤ 2 + 1 := add_le_add hs_hi him
      _ = 3 := by norm_num
  rw [norm_mul]
  change ‖s‖ * ‖∫ t in Set.Ioi (1 : ℝ), S t * (t : ℂ) ^ (-s - 1)‖ ≤ 18 * Real.log (q + 2)
  rw [hint_split]
  have hint_bd : ‖(∫ t in Set.Ioc (1 : ℝ) q, S t * (t : ℂ) ^ (-s - 1)) +
      ∫ t in Set.Ioi (q : ℝ), S t * (t : ℂ) ^ (-s - 1)‖ ≤ 6 * Real.log (q + 2) := by
    calc
      ‖(∫ t in Set.Ioc (1 : ℝ) q, S t * (t : ℂ) ^ (-s - 1)) +
          ∫ t in Set.Ioi (q : ℝ), S t * (t : ℂ) ^ (-s - 1)‖
        ≤ ‖∫ t in Set.Ioc (1 : ℝ) q, S t * (t : ℂ) ^ (-s - 1)‖ +
            ‖∫ t in Set.Ioi (q : ℝ), S t * (t : ℂ) ^ (-s - 1)‖ := norm_add_le _ _
      _ ≤ 2 * Real.log (q + 2) + 4 := add_le_add hIoc_bd hIoi_bd
      _ ≤ 6 * Real.log (q + 2) := by linarith
  calc
    ‖s‖ * ‖(∫ t in Set.Ioc (1 : ℝ) q, S t * (t : ℂ) ^ (-s - 1)) +
        ∫ t in Set.Ioi (q : ℝ), S t * (t : ℂ) ^ (-s - 1)‖
      ≤ 3 * (6 * Real.log (q + 2)) := mul_le_mul hs_norm hint_bd (norm_nonneg _) (by norm_num)
    _ = 18 * Real.log (q + 2) := by ring

theorem norm_LFunction_near_one_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} [NeZero q] (_hq : 2 ≤ q) {χ : DirichletCharacter ℂ q}, χ ≠ 1 →
      ∀ s : ℂ, 1 - 1 / (2 * Real.log (q + 2)) ≤ s.re → s.re ≤ 2 → |s.im| ≤ 1 →
        ‖DirichletCharacter.LFunction χ s‖ ≤ C * Real.log (q + 2) :=
  ⟨18, by norm_num, fun {q} _ hq {χ} hχ => norm_LFunction_near_one_explicit hq hχ⟩

theorem norm_deriv_LFunction_near_one_explicit {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (σ : ℝ)
    (hσ_lo : 1 - 1 / (4 * Real.log (q + 2)) ≤ σ) (hσ_hi : σ ≤ 1) :
    ‖deriv (DirichletCharacter.LFunction χ) (σ : ℂ)‖ ≤ 72 * (Real.log (q + 2)) ^ 2 := by
  let C₀ : ℝ := 18
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hlog_q2 : 1 ≤ Real.log (q + 2) := by
    have : Real.exp 1 ≤ (q : ℝ) + 2 := by
      have := Real.exp_one_lt_d9; linarith
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) this
  let r : ℝ := 1 / (4 * Real.log (q + 2))
  have hr_pos : 0 < r := by positivity
  have hr_le_quarter : r ≤ 1 / 4 := by
    dsimp only [r]
    rw [one_div_le_one_div (by positivity) (by norm_num)]
    linarith
  have hcauchy : ∮ w in C((σ : ℂ), r), (1 / (w - (σ : ℂ)) ^ 2) •
      DirichletCharacter.LFunction χ w =
      (2 * Real.pi * Complex.I) • deriv (DirichletCharacter.LFunction χ) (σ : ℂ) :=
    (DirichletCharacter.differentiable_LFunction hχ).differentiableOn.deriv_eq_smul_circleIntegral
      hr_pos
  have hsphere : ∀ w ∈ Metric.sphere (σ : ℂ) r,
      ‖(1 / (w - (σ : ℂ)) ^ 2) • DirichletCharacter.LFunction χ w‖ ≤
        (1 / r ^ 2) * (C₀ * Real.log (q + 2)) := by
    intro w hw
    rw [Metric.mem_sphere, dist_eq_norm] at hw
    have hw_re_lo : 1 - 1 / (2 * Real.log (q + 2)) ≤ w.re := by
      have hre : |w.re - σ| ≤ r := by
        calc
          |w.re - σ| = |(w - (σ : ℂ)).re| := by simp
          _ ≤ ‖w - (σ : ℂ)‖ := Complex.abs_re_le_norm _
          _ = r := hw
      have h1 : σ - r ≤ w.re := by linarith [(abs_le.mp hre).1]
      have h2 : 1 / (4 * Real.log (q + 2)) + 1 / (4 * Real.log (q + 2)) = 1 / (2 * Real.log (q + 2)) := by
        ring
      dsimp only [r] at h1
      linarith
    have hw_re_hi : w.re ≤ 2 := by
      have hre : |w.re - σ| ≤ r := by
        calc
          |w.re - σ| = |(w - (σ : ℂ)).re| := by simp
          _ ≤ ‖w - (σ : ℂ)‖ := Complex.abs_re_le_norm _
          _ = r := hw
      linarith [(abs_le.mp hre).2]
    have hw_im : |w.im| ≤ 1 := by
      have him : |w.im| ≤ r := by
        calc
          |w.im| = |(w - (σ : ℂ)).im| := by simp
          _ ≤ ‖w - (σ : ℂ)‖ := Complex.abs_im_le_norm _
          _ = r := hw
      linarith
    have hLw := norm_LFunction_near_one_explicit hq hχ w hw_re_lo hw_re_hi hw_im
    rw [norm_smul, norm_div, norm_one, norm_pow, hw]
    exact mul_le_mul_of_nonneg_left hLw (by positivity)
  have hint_norm := circleIntegral.norm_integral_le_of_norm_le_const hr_pos.le hsphere
  rw [hcauchy, norm_smul, Complex.norm_mul, Complex.norm_mul, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one] at hint_norm
  have hpi : 0 < 2 * Real.pi := by positivity
  have hcancel : (2 * Real.pi) * ‖deriv (DirichletCharacter.LFunction χ) (σ : ℂ)‖ ≤
      (2 * Real.pi) * ((C₀ * Real.log (q + 2)) / r) := by
    calc
      (2 * Real.pi) * ‖deriv (DirichletCharacter.LFunction χ) (σ : ℂ)‖
        ≤ 2 * Real.pi * r * ((1 / r ^ 2) * (C₀ * Real.log (q + 2))) := hint_norm
      _ = (2 * Real.pi) * ((C₀ * Real.log (q + 2)) / r) := by
          have hr_ne : r ≠ 0 := hr_pos.ne'
          field_simp [hr_ne]
  have hdiv : ‖deriv (DirichletCharacter.LFunction χ) (σ : ℂ)‖ ≤ (C₀ * Real.log (q + 2)) / r :=
    le_of_mul_le_mul_left hcancel hpi
  calc
    ‖deriv (DirichletCharacter.LFunction χ) (σ : ℂ)‖ ≤ (C₀ * Real.log (q + 2)) / r := hdiv
    _ = 4 * C₀ * (Real.log (q + 2)) ^ 2 := by
        dsimp only [r]
        have hne : Real.log (q + 2) ≠ 0 := by linarith
        field_simp [hne]
    _ = 72 * (Real.log (q + 2)) ^ 2 := by norm_num [C₀]

theorem norm_deriv_LFunction_near_one_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} [NeZero q] (_hq : 2 ≤ q) {χ : DirichletCharacter ℂ q}, χ ≠ 1 →
      ∀ σ : ℝ, 1 - 1 / (4 * Real.log (q + 2)) ≤ σ → σ ≤ 1 →
        ‖deriv (DirichletCharacter.LFunction χ) (σ : ℂ)‖ ≤ C * (Real.log (q + 2)) ^ 2 :=
  ⟨72, by norm_num, fun {q} _ hq {χ} hχ => norm_deriv_LFunction_near_one_explicit hq hχ⟩

theorem norm_logDeriv_LFunction_re_gt_one_le :
    ∃ C_zeta : ℝ, 0 < C_zeta ∧ ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
      1 < s.re → s.re ≤ 2 →
      ‖logDeriv (DirichletCharacter.LFunction χ) s‖ ≤ 1 / (s.re - 1) + C_zeta := by
  obtain ⟨C_zeta, hC_zeta, hzeta_bd⟩ := neg_logDeriv_riemannZeta_real_le
  refine ⟨C_zeta, hC_zeta, fun {q} _ χ s hs1 hs2 ↦ ?_⟩
  have hL := neg_logDeriv_LFunction_eq_LSeries χ hs1
  have hZ := neg_logDeriv_riemannZeta_eq_LSeries (s := (s.re : ℂ)) (by simpa using hs1)
  have hnorm_eq : ‖logDeriv (DirichletCharacter.LFunction χ) s‖ =
      ‖-deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s‖ := by
    rw [logDeriv_apply, show -deriv (DirichletCharacter.LFunction χ) s /
      DirichletCharacter.LFunction χ s =
      -(deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s) by ring,
      norm_neg]
  have hnorm_le : ‖-deriv (DirichletCharacter.LFunction χ) s /
      DirichletCharacter.LFunction χ s‖ ≤
      (-deriv riemannZeta (s.re : ℂ) / riemannZeta (s.re : ℂ)).re := by
    rw [hL.2, hZ.2]
    have hre_eq : (LSeries (fun n ↦ (Λ n : ℂ)) (s.re : ℂ)).re =
        ∑' n : ℕ, (LSeries.term (fun n ↦ (Λ n : ℂ)) (s.re : ℂ) n).re := by
      simpa [LSeries] using Complex.reCLM.map_tsum hZ.1
    have hsum_re : Summable (fun n ↦ (LSeries.term (fun n ↦ (Λ n : ℂ)) (s.re : ℂ) n).re) :=
      Complex.reCLM.summable hZ.1
    rw [hre_eq]
    refine (norm_tsum_le_tsum_norm hL.1.norm).trans ?_
    refine hL.1.norm.tsum_le_tsum (fun n ↦ ?_) hsum_re
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term]
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hpow_norm : ‖(n : ℂ) ^ s‖ = (n : ℝ) ^ s.re :=
      norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn) s
    have hpow_re : (n : ℂ) ^ (-(s.re : ℂ)) = (((n : ℝ) ^ (-s.re) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_neg, Complex.ofReal_cpow hn_pos.le]
    have hterm_chi : ‖LSeries.term (fun k ↦ χ k * (Λ k : ℂ)) s n‖ =
        ‖χ n‖ * (Λ n / (n : ℝ) ^ s.re) := by
      rw [LSeries.term_of_ne_zero hn, norm_div, hpow_norm, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, mul_div_assoc]
    have hterm_zeta : (LSeries.term (fun k ↦ (Λ k : ℂ)) (s.re : ℂ) n).re =
        Λ n / (n : ℝ) ^ s.re := by
      rw [LSeries.term_of_ne_zero hn, div_eq_mul_inv, ← Complex.cpow_neg, hpow_re,
        ← Complex.ofReal_mul, Complex.ofReal_re, Real.rpow_neg hn_pos.le, div_eq_mul_inv]
    rw [hterm_chi, hterm_zeta]
    exact mul_le_of_le_one_left (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity))
      (norm_char_le_one χ (n : ZMod q))
  rw [hnorm_eq]
  exact hnorm_le.trans (hzeta_bd s.re ⟨hs1, hs2⟩)

theorem norm_logDeriv_LFunction_zeroFreeRegion_le :
    ∃ c' > 0, ∃ C > 0, ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q),
      χ ≠ 1 → ∀ s : ℂ, (IsComplexChar χ ∨ 1 ≤ |s.im|) →
      1 - c' / Real.log ((q : ℝ) * (|s.im| + 2)) ≤ s.re → s.re ≤ 2 →
      ‖logDeriv (DirichletCharacter.LFunction χ) s‖ ≤ C * (Real.log ((q : ℝ) * (|s.im| + 2))) ^ 2 := by
  obtain ⟨c, hc_pos, hzfr⟩ := zeroFreeRegion
  obtain ⟨C_zeta, hC_zeta, hgt1_bd⟩ := norm_logDeriv_LFunction_re_gt_one_le
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let c₁ : ℝ := min c (Real.log 2 / 4)
  have hc₁_pos : 0 < c₁ := lt_min hc_pos (by positivity)
  let c' : ℝ := c₁ / 16
  have hc'_pos : 0 < c' := by positivity
  let C_bc : ℝ := (60 / c₁) * (Real.log (5100 * (4 / c₁ + 1)) / Real.log 2 + 3)
  let C_right : ℝ := (4 / c₁) / Real.log 2 + C_zeta / (Real.log 2) ^ 2
  let C : ℝ := max 1 (max C_bc C_right)
  refine ⟨c', hc'_pos, C, by positivity, fun {q} _ χ hχ s hcond hs_lo hs_hi ↦ ?_⟩
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  let L : ℝ := Real.log ((q : ℝ) * (|s.im| + 2))
  have hL_ge : Real.log 2 ≤ L := Real.log_le_log (by norm_num) (by nlinarith [abs_nonneg s.im])
  have hL_pos : 0 < L := lt_of_lt_of_le hlog2 hL_ge
  by_cases hs_right : 1 + c₁ / (4 * L) ≤ s.re
  · have hbd := hgt1_bd χ s (by linarith [div_pos hc₁_pos (by positivity : 0 < 4 * L)]) hs_hi
    have hinv : 1 / (s.re - 1) ≤ (4 / c₁) * L := by
      have h4c : 0 < c₁ / (4 * L) := by positivity
      have hsub : c₁ / (4 * L) ≤ s.re - 1 := by linarith
      have hsre1 : 0 < s.re - 1 := by linarith
      rw [one_div_le hsre1 (by positivity)]
      calc
        1 / ((4 / c₁) * L) = c₁ / (4 * L) := by field_simp [hc₁_pos.ne', hL_pos.ne']
        _ ≤ s.re - 1 := hsub
    have hL_div : L ≤ (1 / Real.log 2) * L ^ 2 := by
      have h1 : 1 ≤ L / Real.log 2 := (one_le_div hlog2).2 hL_ge
      calc
        L = L * 1 := (mul_one L).symm
        _ ≤ L * (L / Real.log 2) := mul_le_mul_of_nonneg_left h1 hL_pos.le
        _ = (1 / Real.log 2) * L ^ 2 := by ring
    have hCz_bd : C_zeta ≤ (C_zeta / (Real.log 2) ^ 2) * L ^ 2 := by
      have h1 : (Real.log 2) ^ 2 ≤ L ^ 2 := sq_le_sq' (by linarith) hL_ge
      calc
        C_zeta = (C_zeta / (Real.log 2) ^ 2) * (Real.log 2) ^ 2 := by field_simp [hlog2.ne']
        _ ≤ (C_zeta / (Real.log 2) ^ 2) * L ^ 2 := mul_le_mul_of_nonneg_left h1 (by positivity)
    have hC_ge : C_right ≤ C := (le_max_right _ _).trans (le_max_right _ _)
    calc
      ‖logDeriv (DirichletCharacter.LFunction χ) s‖ ≤ 1 / (s.re - 1) + C_zeta := hbd
      _ ≤ (4 / c₁) * L + C_zeta := by linarith
      _ ≤ (4 / c₁) * ((1 / Real.log 2) * L ^ 2) + (C_zeta / (Real.log 2) ^ 2) * L ^ 2 := by
          gcongr
      _ = C_right * L ^ 2 := by dsimp only [C_right]; ring
      _ ≤ C * L ^ 2 := mul_le_mul_of_nonneg_right hC_ge (sq_nonneg L)
  · push Not at hs_right
    let η : ℝ := c₁ / (4 * L)
    let z₀ : ℂ := ((1 + η : ℝ) : ℂ) + (s.im : ℂ) * I
    let R : ℝ := c₁ / (2 * L)
    let r : ℝ := c₁ / (3 * L)
    have hR_pos : 0 < R := by positivity
    have hr_pos : 0 < r := by positivity
    have hrR : r < R := by
      dsimp only [r, R]
      exact div_lt_div_of_pos_left hc₁_pos (by positivity) (by linarith)
    have hR_le_eighth : R ≤ 1 / 8 := by
      dsimp only [R]
      rw [div_le_iff₀ (by positivity)]
      have hc1_le : c₁ ≤ Real.log 2 / 4 := min_le_right _ _
      nlinarith
    have hs_mem : s ∈ Metric.closedBall z₀ r := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hsub : s - z₀ = ((s.re - (1 + η) : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [z₀]
      rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
      have h1 : 1 + η - s.re ≤ η + c' / L := by linarith
      dsimp only [η, c', r] at h1 ⊢
      have h2 : c₁ / (4 * L) + c₁ / 16 / L ≤ c₁ / (3 * L) := by
        have hpos : (0 : ℝ) < c₁ / L := by positivity
        calc
          c₁ / (4 * L) + c₁ / 16 / L = (5 / 16) * (c₁ / L) := by ring
          _ ≤ (1 / 3) * (c₁ / L) := mul_le_mul_of_nonneg_right (by norm_num) hpos.le
          _ = c₁ / (3 * L) := by ring
      linarith
    have hball_ne : ∀ w ∈ Metric.ball z₀ R, DirichletCharacter.LFunction χ w ≠ 0 := by
      intro w hw hzero
      rw [Metric.mem_ball, dist_eq_norm] at hw
      have hw_re_lo : 1 - c₁ / (4 * L) < w.re := by
        have hre : |w.re - z₀.re| < R := by
          calc
            |w.re - z₀.re| = |(w - z₀).re| := by simp
            _ ≤ ‖w - z₀‖ := Complex.abs_re_le_norm _
            _ < R := hw
        have hz₀_re : z₀.re = 1 + η := by simp [z₀]
        rw [hz₀_re] at hre
        dsimp only [η, R] at hre ⊢
        have h1 : 1 + c₁ / (4 * L) - c₁ / (2 * L) = 1 - c₁ / (4 * L) := by ring
        linarith [(abs_lt.mp hre).1]
      have hw_im_diff : |w.im - s.im| < R := by
        calc
          |w.im - s.im| = |(w - z₀).im| := by simp [z₀]
          _ ≤ ‖w - z₀‖ := Complex.abs_im_le_norm _
          _ < R := hw
      have hw_im_hi : |w.im| + 2 ≤ 2 * (|s.im| + 2) := by
        have h1 : |w.im| ≤ |s.im| + R := by
          have := (abs_lt.mp hw_im_diff).1
          have := (abs_lt.mp hw_im_diff).2
          rw [abs_le]
          constructor <;> linarith [neg_abs_le s.im, le_abs_self s.im]
        linarith [abs_nonneg s.im]
      have hw_L_le : Real.log ((q : ℝ) * (|w.im| + 2)) ≤ 2 * L := by
        have hpos_w : (0 : ℝ) < (q : ℝ) * (|w.im| + 2) := by positivity
        have hne_qt : (q : ℝ) * (|s.im| + 2) ≠ 0 := by positivity
        calc
          Real.log ((q : ℝ) * (|w.im| + 2)) ≤ Real.log (2 * ((q : ℝ) * (|s.im| + 2))) :=
            Real.log_le_log hpos_w (by nlinarith [abs_nonneg s.im])
          _ = Real.log 2 + L := Real.log_mul (by norm_num) hne_qt
          _ ≤ 2 * L := by linarith
      have hw_re_zfr : 1 - c / Real.log ((q : ℝ) * (|w.im| + 2)) ≤ w.re := by
        have hc1_le_c : c₁ ≤ c := min_le_left _ _
        have hw_L_pos : 0 < Real.log ((q : ℝ) * (|w.im| + 2)) :=
          Real.log_pos (by nlinarith [abs_nonneg w.im])
        have hfrac : c₁ / (4 * L) ≤ c / Real.log ((q : ℝ) * (|w.im| + 2)) := by
          rw [div_le_div_iff₀ (by positivity) hw_L_pos]
          calc
            c₁ * Real.log ((q : ℝ) * (|w.im| + 2)) ≤ c * (2 * L) :=
              mul_le_mul hc1_le_c hw_L_le hw_L_pos.le hc_pos.le
            _ ≤ c * (4 * L) := by nlinarith
        linarith
      have hres := hzfr χ w (Or.inl hχ) hw_re_zfr hzero
      rcases hcond with hcx | him1
      · exact (isComplexChar_iff_not_isReal χ).mp hcx hres.1
      · have hw_im_ne : w.im ≠ 0 := by
          intro hw0
          rw [hw0, zero_sub, abs_neg] at hw_im_diff
          linarith
        exact hw_im_ne hres.2.2.1
    let M : ℝ := 5100 * (4 / c₁ + 1) * ((q : ℝ) * (|s.im| + 2)) ^ 3
    have hball_bd : ∀ w ∈ Metric.ball z₀ R,
        ‖DirichletCharacter.LFunction χ w / DirichletCharacter.LFunction χ z₀‖ ≤ M := by
      intro w hw
      rw [Metric.mem_ball, dist_eq_norm] at hw
      have hw_re_lo : 1 / 2 ≤ w.re := by
        have hre : |w.re - z₀.re| < R := by
          calc
            |w.re - z₀.re| = |(w - z₀).re| := by simp
            _ ≤ ‖w - z₀‖ := Complex.abs_re_le_norm _
            _ < R := hw
        have hz₀_re : z₀.re = 1 + η := by simp [z₀]
        linarith [(abs_lt.mp hre).1, show (0 : ℝ) < η by positivity]
      have hw_im_diff : |w.im - s.im| < R := by
        calc
          |w.im - s.im| = |(w - z₀).im| := by simp [z₀]
          _ ≤ ‖w - z₀‖ := Complex.abs_im_le_norm _
          _ < R := hw
      have hw_im_hi : |w.im| + 2 ≤ 2 * (|s.im| + 2) := by
        have h1 : |w.im| ≤ |s.im| + R := by
          have := (abs_lt.mp hw_im_diff).1
          have := (abs_lt.mp hw_im_diff).2
          rw [abs_le]
          constructor <;> linarith [neg_abs_le s.im, le_abs_self s.im]
        linarith [abs_nonneg s.im]
      have hLw : ‖DirichletCharacter.LFunction χ w‖ ≤ 204 * ((q : ℝ) * (|s.im| + 2)) ^ 2 := by
        have hbd := norm_LFunction_re_ge_half_le hχ hw_re_lo
        have hq_poly : (q : ℝ) + 48 * (q : ℝ) ^ 2 + 2 ≤ 51 * (q : ℝ) ^ 2 := by nlinarith
        have him_sq : (|w.im| + 2) ^ 2 ≤ 4 * (|s.im| + 2) ^ 2 :=
          sq_le_sq' (by linarith [abs_nonneg w.im, abs_nonneg s.im]) hw_im_hi |>.trans_eq (by ring)
        calc
          ‖DirichletCharacter.LFunction χ w‖ ≤ (q + 48 * (q : ℝ) ^ 2 + 2) * (|w.im| + 2) ^ 2 := hbd
          _ ≤ (51 * (q : ℝ) ^ 2) * (4 * (|s.im| + 2) ^ 2) :=
            mul_le_mul hq_poly him_sq (sq_nonneg _) (by positivity)
          _ = 204 * ((q : ℝ) * (|s.im| + 2)) ^ 2 := by ring
      have hinv : ‖(DirichletCharacter.LFunction χ z₀)⁻¹‖ ≤ (4 / c₁ + 1) * ((q : ℝ) * (|s.im| + 2)) := by
        have hz₀_gt1 : 1 < z₀.re := by simp [z₀]; positivity
        have h1 := norm_inv_LFunction_le_one_add_inv χ hz₀_gt1
        have hz₀_sub : z₀.re - 1 = η := by simp [z₀]
        rw [hz₀_sub] at h1
        have hL_le_q : L ≤ (q : ℝ) * (|s.im| + 2) :=
          (Real.log_le_sub_one_of_pos (by nlinarith [abs_nonneg s.im])).trans (by
            nlinarith [abs_nonneg s.im])
        have h1_le_q : (1 : ℝ) ≤ (q : ℝ) * (|s.im| + 2) := by nlinarith [abs_nonneg s.im]
        calc
          ‖(DirichletCharacter.LFunction χ z₀)⁻¹‖ ≤ 1 + 1 / η := h1
          _ = 1 + (4 / c₁) * L := by dsimp only [η]; rw [one_div_div]; ring
          _ ≤ (q : ℝ) * (|s.im| + 2) + (4 / c₁) * ((q : ℝ) * (|s.im| + 2)) := by gcongr
          _ = (4 / c₁ + 1) * ((q : ℝ) * (|s.im| + 2)) := by ring
      rw [div_eq_mul_inv, norm_mul]
      calc
        ‖DirichletCharacter.LFunction χ w‖ * ‖(DirichletCharacter.LFunction χ z₀)⁻¹‖
          ≤ (204 * ((q : ℝ) * (|s.im| + 2)) ^ 2) * ((4 / c₁ + 1) * ((q : ℝ) * (|s.im| + 2))) :=
            mul_le_mul hLw hinv (norm_nonneg _) (by positivity)
        _ = 204 * (4 / c₁ + 1) * ((q : ℝ) * (|s.im| + 2)) ^ 3 := by ring
        _ ≤ M := by
            dsimp only [M]
            have : (0 : ℝ) ≤ (4 / c₁ + 1) * ((q : ℝ) * (|s.im| + 2)) ^ 3 := by positivity
            nlinarith
    have hbc :=
      AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.landau_logDeriv_le_of_ne_zero
        hr_pos.le hrR (DirichletCharacter.differentiable_LFunction hχ).differentiableOn
        hball_ne hball_bd hs_mem
    have hcoeff : 2 * (R + r) / (R - r) ^ 2 = (60 / c₁) * L := by
      dsimp only [R, r]
      have hc1_ne : c₁ ≠ 0 := hc₁_pos.ne'
      have hL_ne : L ≠ 0 := hL_pos.ne'
      field_simp [hc1_ne, hL_ne]
      ring
    have hlogM : Real.log M ≤ (Real.log (5100 * (4 / c₁ + 1)) / Real.log 2 + 3) * L := by
      dsimp only [M]
      have hqt_pos : (0 : ℝ) < (q : ℝ) * (|s.im| + 2) := by nlinarith [abs_nonneg s.im]
      rw [Real.log_mul (by positivity) (pow_ne_zero 3 hqt_pos.ne'), Real.log_pow]
      push_cast
      have h1 : 1 ≤ L / Real.log 2 := (one_le_div hlog2).2 hL_ge
      have hc_pos : 0 < Real.log (5100 * (4 / c₁ + 1)) := by
        apply Real.log_pos
        have : 0 < 4 / c₁ := by positivity
        linarith
      calc
        Real.log (5100 * (4 / c₁ + 1)) + 3 * L
          ≤ Real.log (5100 * (4 / c₁ + 1)) * (L / Real.log 2) + 3 * L := by nlinarith
        _ = (Real.log (5100 * (4 / c₁ + 1)) / Real.log 2 + 3) * L := by ring
    have hC_ge : C_bc ≤ C := (le_max_left _ _).trans (le_max_right _ _)
    calc
      ‖logDeriv (DirichletCharacter.LFunction χ) s‖
        ≤ 2 * (R + r) / (R - r) ^ 2 * Real.log M := hbc
      _ = (60 / c₁) * L * Real.log M := by rw [hcoeff]
      _ ≤ (60 / c₁) * L * ((Real.log (5100 * (4 / c₁ + 1)) / Real.log 2 + 3) * L) :=
          mul_le_mul_of_nonneg_left hlogM (by positivity)
      _ = C_bc * L ^ 2 := by dsimp only [C_bc]; ring
      _ ≤ C * L ^ 2 := mul_le_mul_of_nonneg_right hC_ge (sq_nonneg L)

end ClassicalZeroFreeRegion

end AnalyticNumberTheory.DirichletLFunctions
