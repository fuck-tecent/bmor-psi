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
import Conjectures.Cuts.Refute266c09b7c2a91ad52f285e6a.ANTDirichletLFunctionsZeroFreeRegionPart2

-- Adapted from the analytic number theory library maintained by lixiang90.
-- Apache-2.0: https://www.apache.org/licenses/LICENSE-2.0
-- Copyright (c) 2026, the original library contributors; see the accompanying source ledger.
-- Changes: local module layout and explicit expressions.

open Complex Filter MeromorphicOn Metric Real Set MeasureTheory
open scoped Topology Nat ArithmeticFunction ArithmeticFunction.Moebius LSeries

namespace AnalyticNumberTheory.DirichletLFunctions
section LandauTheorem

theorem changeLevel_isReal {d q : ℕ} (hd : d ∣ q) {χ : DirichletCharacter ℂ d}
    (hreal : IsReal χ) : IsReal (DirichletCharacter.changeLevel hd χ) := by
  rw [isReal_iff_sq_eq_one] at hreal ⊢
  rw [← map_pow, hreal, map_one]

theorem changeLevel_ne_one_of_distinct_primitive {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂]
    {χ₁ : DirichletCharacter ℂ q₁} {χ₂ : DirichletCharacter ℂ q₂}
    (hp₁ : χ₁.IsPrimitive) (hp₂ : χ₂.IsPrimitive)
    (hr₁ : IsReal χ₁) (h₁ : χ₁ ≠ 1) (h₂ : χ₂ ≠ 1)
    (hneq : (⟨q₁, χ₁⟩ : Σ q : ℕ, DirichletCharacter ℂ q) ≠ ⟨q₂, χ₂⟩) :
    let ψ₁ : DirichletCharacter ℂ (q₁ * q₂) := DirichletCharacter.changeLevel (dvd_mul_right q₁ q₂) χ₁
    let ψ₂ : DirichletCharacter ℂ (q₁ * q₂) := DirichletCharacter.changeLevel (dvd_mul_left q₂ q₁) χ₂
    ψ₁ ≠ 1 ∧ ψ₂ ≠ 1 ∧ ψ₁ * ψ₂ ≠ 1 := by
  have : NeZero (q₁ * q₂) := inferInstance
  intro ψ₁ ψ₂
  have hψ₁ : ψ₁ ≠ 1 := by
    intro h
    have hc := conductor_changeLevel_of_isPrimitive (dvd_mul_right q₁ q₂) hp₁
    change ψ₁.conductor = q₁ at hc
    rw [h, DirichletCharacter.conductor_one] at hc
    have hq₁ : q₁ = 1 := hc.symm
    subst hq₁
    exact h₁ (DirichletCharacter.level_one χ₁)
  have hψ₂ : ψ₂ ≠ 1 := by
    intro h
    have hc := conductor_changeLevel_of_isPrimitive (dvd_mul_left q₂ q₁) hp₂
    change ψ₂.conductor = q₂ at hc
    rw [h, DirichletCharacter.conductor_one] at hc
    have hq₂ : q₂ = 1 := hc.symm
    subst hq₂
    exact h₂ (DirichletCharacter.level_one χ₂)
  refine ⟨hψ₁, hψ₂, fun hprod ↦ ?_⟩
  have hψ₁_sq : ψ₁ * ψ₁ = 1 := by
    have hsq := (isReal_iff_sq_eq_one ψ₁).mp (changeLevel_isReal (dvd_mul_right q₁ q₂) hr₁)
    rwa [← sq]
  have hψ_eq : ψ₁ = ψ₂ := by
    calc
      ψ₁ = ψ₁ * 1 := (mul_one ψ₁).symm
      _ = ψ₁ * (ψ₁ * ψ₂) := by rw [hprod]
      _ = (ψ₁ * ψ₁) * ψ₂ := by rw [mul_assoc]
      _ = 1 * ψ₂ := by rw [hψ₁_sq]
      _ = ψ₂ := one_mul ψ₂
  have hq_eq : q₁ = q₂ := by
    have hc₁ := conductor_changeLevel_of_isPrimitive (dvd_mul_right q₁ q₂) hp₁
    have hc₂ := conductor_changeLevel_of_isPrimitive (dvd_mul_left q₂ q₁) hp₂
    change ψ₁.conductor = q₁ at hc₁
    change ψ₂.conductor = q₂ at hc₂
    rw [← hc₁, hψ_eq, hc₂]
  subst hq_eq
  have hχ_eq : χ₁ = χ₂ :=
    DirichletCharacter.changeLevel_injective (dvd_mul_right q₁ q₁) hψ_eq
  exact hneq (congrArg (Sigma.mk q₁) hχ_eq)

private lemma four_char_term_nonneg {q : ℕ} [NeZero q] {ψ₁ ψ₂ : DirichletCharacter ℂ q}
    (hr₁ : IsReal ψ₁) (hr₂ : IsReal ψ₂) {σ : ℝ} (_hσ : 1 < σ) (n : ℕ) :
    0 ≤ (LSeries.term (fun k ↦ (Λ k : ℂ)) (σ : ℂ) n).re +
        (LSeries.term (fun k ↦ ψ₁ k * (Λ k : ℂ)) (σ : ℂ) n).re +
        (LSeries.term (fun k ↦ ψ₂ k * (Λ k : ℂ)) (σ : ℂ) n).re +
        (LSeries.term (fun k ↦ (ψ₁ * ψ₂) k * (Λ k : ℂ)) (σ : ℂ) n).re := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [LSeries.term]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hpow_re : (n : ℂ) ^ (-(σ : ℂ)) = (((n : ℝ) ^ (-σ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_neg, Complex.ofReal_cpow hn_pos.le]
  have hterm : ∀ ψ : DirichletCharacter ℂ q,
      (LSeries.term (fun k ↦ ψ k * (Λ k : ℂ)) (σ : ℂ) n).re =
        Λ n * (n : ℝ) ^ (-σ) * (ψ n).re := by
    intro ψ
    rw [LSeries.term_of_ne_zero hn, div_eq_mul_inv, ← Complex.cpow_neg, hpow_re]
    have heq : ψ n * (Λ n : ℂ) * (((n : ℝ) ^ (-σ) : ℝ) : ℂ) =
        (((Λ n * (n : ℝ) ^ (-σ) : ℝ) : ℂ)) * ψ n := by push_cast; ring
    rw [heq, Complex.re_ofReal_mul]
  have hterm_z : (LSeries.term (fun k ↦ (Λ k : ℂ)) (σ : ℂ) n).re = Λ n * (n : ℝ) ^ (-σ) := by
    rw [LSeries.term_of_ne_zero hn, div_eq_mul_inv, ← Complex.cpow_neg, hpow_re,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hterm_z, hterm ψ₁, hterm ψ₂, hterm (ψ₁ * ψ₂)]
  have him₁ : (ψ₁ n).im = 0 := hr₁ (n : ZMod q)
  have him₂ : (ψ₂ n).im = 0 := hr₂ (n : ZMod q)
  have hprod_re : ((ψ₁ * ψ₂) n).re = (ψ₁ n).re * (ψ₂ n).re := by
    change (ψ₁ (n : ZMod q) * ψ₂ (n : ZMod q)).re = _
    rw [Complex.mul_re, him₁, him₂, mul_zero, sub_zero]
  have hfactor : Λ n * (n : ℝ) ^ (-σ) + Λ n * (n : ℝ) ^ (-σ) * (ψ₁ n).re +
      Λ n * (n : ℝ) ^ (-σ) * (ψ₂ n).re + Λ n * (n : ℝ) ^ (-σ) * ((ψ₁ * ψ₂) n).re =
      (Λ n * (n : ℝ) ^ (-σ)) * ((1 + (ψ₁ n).re) * (1 + (ψ₂ n).re)) := by
    rw [hprod_re]; ring
  rw [hfactor]
  have h1 : 0 ≤ 1 + (ψ₁ n).re := by
    have := (abs_le.mp ((Complex.abs_re_le_norm (ψ₁ n)).trans (norm_char_le_one ψ₁ (n : ZMod q)))).1
    linarith
  have h2 : 0 ≤ 1 + (ψ₂ n).re := by
    have := (abs_le.mp ((Complex.abs_re_le_norm (ψ₂ n)).trans (norm_char_le_one ψ₂ (n : ZMod q)))).1
    linarith
  exact mul_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg hn_pos.le _))
    (mul_nonneg h1 h2)

private lemma four_char_neg_logDeriv_nonneg {q : ℕ} [NeZero q]
    {ψ₁ ψ₂ : DirichletCharacter ℂ q} (hr₁ : IsReal ψ₁) (hr₂ : IsReal ψ₂)
    {σ : ℝ} (hσ : 1 < σ) :
    0 ≤ (-deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ)).re +
        (-deriv (DirichletCharacter.LFunction ψ₁) (σ : ℂ) /
          DirichletCharacter.LFunction ψ₁ (σ : ℂ)).re +
        (-deriv (DirichletCharacter.LFunction ψ₂) (σ : ℂ) /
          DirichletCharacter.LFunction ψ₂ (σ : ℂ)).re +
        (-deriv (DirichletCharacter.LFunction (ψ₁ * ψ₂)) (σ : ℂ) /
          DirichletCharacter.LFunction (ψ₁ * ψ₂) (σ : ℂ)).re := by
  have hs : 1 < (σ : ℂ).re := by simpa using hσ
  obtain ⟨hz_s, hz_eq⟩ := neg_logDeriv_riemannZeta_eq_LSeries hs
  obtain ⟨h1_s, h1_eq⟩ := neg_logDeriv_LFunction_eq_LSeries ψ₁ hs
  obtain ⟨h2_s, h2_eq⟩ := neg_logDeriv_LFunction_eq_LSeries ψ₂ hs
  obtain ⟨h12_s, h12_eq⟩ := neg_logDeriv_LFunction_eq_LSeries (ψ₁ * ψ₂) hs
  rw [hz_eq, h1_eq, h2_eq, h12_eq, LSeries, LSeries, LSeries, LSeries]
  have hz_re := (Complex.reCLM.hasSum hz_s.hasSum).tsum_eq.symm
  have h1_re := (Complex.reCLM.hasSum h1_s.hasSum).tsum_eq.symm
  have h2_re := (Complex.reCLM.hasSum h2_s.hasSum).tsum_eq.symm
  have h12_re := (Complex.reCLM.hasSum h12_s.hasSum).tsum_eq.symm
  simp only [Complex.reCLM_apply] at hz_re h1_re h2_re h12_re
  rw [hz_re, h1_re, h2_re, h12_re]
  have hz_sr : Summable fun n ↦ (LSeries.term (fun k ↦ (Λ k : ℂ)) (σ : ℂ) n).re :=
    (Complex.reCLM.hasSum hz_s.hasSum).summable
  have h1_sr : Summable fun n ↦ (LSeries.term (fun k ↦ ψ₁ k * (Λ k : ℂ)) (σ : ℂ) n).re :=
    (Complex.reCLM.hasSum h1_s.hasSum).summable
  have h2_sr : Summable fun n ↦ (LSeries.term (fun k ↦ ψ₂ k * (Λ k : ℂ)) (σ : ℂ) n).re :=
    (Complex.reCLM.hasSum h2_s.hasSum).summable
  have h12_sr : Summable fun n ↦ (LSeries.term (fun k ↦ (ψ₁ * ψ₂) k * (Λ k : ℂ)) (σ : ℂ) n).re :=
    (Complex.reCLM.hasSum h12_s.hasSum).summable
  rw [← hz_sr.tsum_add h1_sr, ← (hz_sr.add h1_sr).tsum_add h2_sr,
    ← ((hz_sr.add h1_sr).add h2_sr).tsum_add h12_sr]
  exact tsum_nonneg fun n ↦ four_char_term_nonneg hr₁ hr₂ hσ n

theorem landau_two_characters :
    ∃ c_L : ℝ, 0 < c_L ∧ ∀ {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂]
      {χ₁ : DirichletCharacter ℂ q₁} {χ₂ : DirichletCharacter ℂ q₂},
      χ₁.IsPrimitive → χ₂.IsPrimitive →
      IsReal χ₁ → IsReal χ₂ → χ₁ ≠ 1 → χ₂ ≠ 1 →
      (⟨q₁, χ₁⟩ : Σ q : ℕ, DirichletCharacter ℂ q) ≠ ⟨q₂, χ₂⟩ →
      ∀ {β₁ β₂ : ℝ}, 0 < β₁ → 0 < β₂ →
        DirichletCharacter.LFunction χ₁ (β₁ : ℂ) = 0 →
        DirichletCharacter.LFunction χ₂ (β₂ : ℂ) = 0 →
        min β₁ β₂ < 1 - c_L / Real.log ((q₁ : ℝ) * q₂ + 2) := by
  obtain ⟨C_zeta, hC_zeta, hzeta_bd⟩ := neg_logDeriv_riemannZeta_real_le
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let K_const : ℝ := C_zeta / Real.log 2 + 120
  obtain ⟨δ, hδ_pos, hδ_le_a, hδ_K, hδ_log⟩ :=
    replayedZeroFreeRegionExists_small_delta (Real.log 2 / 8) 408 K_const (1 / 192 * Real.log 2)
      (by positivity) (by norm_num) (by positivity) (by positivity)
  let c_L : ℝ := δ / 32
  refine ⟨c_L, by positivity, fun {q₁ q₂} _ _ {χ₁ χ₂} hp₁ hp₂ hr₁ hr₂ h₁ h₂ hneq
      {β₁ β₂} _ _ hz₁ hz₂ ↦ ?_⟩
  by_contra hcontr
  push Not at hcontr
  have hβ₁_ge : 1 - c_L / Real.log ((q₁ : ℝ) * q₂ + 2) ≤ β₁ :=
    le_trans hcontr (min_le_left _ _)
  have hβ₂_ge : 1 - c_L / Real.log ((q₁ : ℝ) * q₂ + 2) ≤ β₂ :=
    le_trans hcontr (min_le_right _ _)
  have hβ₁_lt : β₁ < 1 := by
    by_contra hle
    push Not at hle
    exact LFunction_ne_zero_on_re_one χ₁ (by simpa using hle) (Or.inl h₁) hz₁
  have hβ₂_lt : β₂ < 1 := by
    by_contra hle
    push Not at hle
    exact LFunction_ne_zero_on_re_one χ₂ (by simpa using hle) (Or.inl h₂) hz₂
  let q : ℕ := q₁ * q₂
  have : NeZero q := inferInstance
  let ψ₁ : DirichletCharacter ℂ q := DirichletCharacter.changeLevel (dvd_mul_right q₁ q₂) χ₁
  let ψ₂ : DirichletCharacter ℂ q := DirichletCharacter.changeLevel (dvd_mul_left q₂ q₁) χ₂
  obtain ⟨hψ₁, hψ₂, hψ₁₂⟩ := changeLevel_ne_one_of_distinct_primitive hp₁ hp₂ hr₁ h₁ h₂ hneq
  have hrψ₁ : IsReal ψ₁ := changeLevel_isReal (dvd_mul_right q₁ q₂) hr₁
  have hrψ₂ : IsReal ψ₂ := changeLevel_isReal (dvd_mul_left q₂ q₁) hr₂
  have hψ₁_zero : DirichletCharacter.LFunction ψ₁ (β₁ : ℂ) = 0 := by
    dsimp only [ψ₁]
    rw [LFunction_changeLevel_eq (dvd_mul_right q₁ q₂) χ₁ (Or.inl h₁), hz₁, zero_mul]
  have hψ₂_zero : DirichletCharacter.LFunction ψ₂ (β₂ : ℂ) = 0 := by
    dsimp only [ψ₂]
    rw [LFunction_changeLevel_eq (dvd_mul_left q₂ q₁) χ₂ (Or.inl h₂), hz₂, zero_mul]
  have hq₁ : (1 : ℝ) ≤ q₁ := by exact_mod_cast NeZero.pos q₁
  have hq₂ : (1 : ℝ) ≤ q₂ := by exact_mod_cast NeZero.pos q₂
  have hq : (1 : ℝ) ≤ q := by
    dsimp only [q]
    push_cast
    nlinarith
  let L : ℝ := Real.log ((q₁ : ℝ) * q₂ + 2)
  have hL_ge : Real.log 2 ≤ L := Real.log_le_log (by norm_num) (by nlinarith)
  have hL_pos : 0 < L := lt_of_lt_of_le hlog2 hL_ge
  let η : ℝ := δ / L
  have hη_pos : 0 < η := div_pos hδ_pos hL_pos
  have hη_le : η ≤ 1 / 8 := by
    rw [div_le_iff₀ hL_pos]
    nlinarith
  let σ₀ : ℝ := 1 + η
  have hσ₀_gt1 : 1 < σ₀ := by linarith
  have hσ₀_le2 : σ₀ ≤ 2 := by linarith
  have hfour := four_char_neg_logDeriv_nonneg hrψ₁ hrψ₂ hσ₀_gt1
  have hterm_z : (-deriv riemannZeta (σ₀ : ℂ) / riemannZeta (σ₀ : ℂ)).re ≤ 1 / η + C_zeta := by
    simpa [σ₀] using hzeta_bd σ₀ ⟨hσ₀_gt1, hσ₀_le2⟩
  have hq2_le : Real.log (2 * (q : ℝ)) ≤ 2 * L := by
    have hmul_le : 2 * (q : ℝ) ≤ ((q₁ : ℝ) * q₂ + 2) ^ 2 := by
      have : (q : ℝ) = (q₁ : ℝ) * q₂ := by dsimp only [q]; push_cast; ring
      rw [this]
      nlinarith
    calc
      Real.log (2 * (q : ℝ)) ≤ Real.log (((q₁ : ℝ) * q₂ + 2) ^ 2) :=
        Real.log_le_log (by positivity) hmul_le
      _ = 2 * L := by
          rw [Real.log_pow]
          push_cast
          ring
  have hlog408_le : Real.log (408 / η) ≤ Real.log (408 / δ) + L := by
    have hL_le : L ≤ (q₁ : ℝ) * q₂ + 2 :=
      (Real.log_le_sub_one_of_pos (by nlinarith)).trans (by linarith)
    have h1 : 408 / η ≤ (408 / δ) * ((q₁ : ℝ) * q₂ + 2) := by
      calc
        408 / η = (408 / δ) * L := by dsimp only [η]; rw [div_div_eq_mul_div, div_mul_eq_mul_div]
        _ ≤ (408 / δ) * ((q₁ : ℝ) * q₂ + 2) := mul_le_mul_of_nonneg_left hL_le (by positivity)
    calc
      Real.log (408 / η) ≤ Real.log ((408 / δ) * ((q₁ : ℝ) * q₂ + 2)) :=
        Real.log_le_log (by positivity) h1
      _ = Real.log (408 / δ) + L := Real.log_mul (by positivity) (by nlinarith)
  have hmk_mem : ∀ β : ℝ, 1 - c_L / L ≤ β → β < 1 →
      (β : ℂ) ∈ Metric.closedBall ((1 + η : ℝ) : ℂ) (1 / 4 : ℝ) ∧
        (32 / 33) / η ≤ ((((1 + η : ℝ) : ℂ) - (β : ℂ))⁻¹).re := by
    intro β hβ_ge hβ_lt
    have hsub_hi : 1 + η - β ≤ (33 / 32) * η := by
      dsimp only [c_L, η] at hβ_ge ⊢
      rw [div_right_comm] at hβ_ge
      linarith
    have hmem : (β : ℂ) ∈ Metric.closedBall ((1 + η : ℝ) : ℂ) (1 / 4 : ℝ) := by
      rw [Metric.mem_closedBall, dist_eq_norm, show (β : ℂ) - ((1 + η : ℝ) : ℂ) =
        ((β - (1 + η) : ℝ) : ℂ) by push_cast; ring, Complex.norm_real, Real.norm_eq_abs,
        abs_of_neg (by linarith)]
      linarith
    have hinv_ge : (32 / 33) / η ≤ ((((1 + η : ℝ) : ℂ) - (β : ℂ))⁻¹).re := by
      rw [show ((1 + η : ℝ) : ℂ) - (β : ℂ) = ((1 + η - β : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_inv, Complex.ofReal_re]
      calc
        (32 / 33) / η = ((33 / 32) * η)⁻¹ := by field_simp [hη_pos.ne']
        _ ≤ (1 + η - β)⁻¹ := inv_anti₀ (by linarith) hsub_hi
    exact ⟨hmem, hinv_ge⟩
  obtain ⟨hmem₁, hge₁⟩ := hmk_mem β₁ hβ₁_ge hβ₁_lt
  obtain ⟨hmem₂, hge₂⟩ := hmk_mem β₂ hβ₂_ge hβ₂_lt
  have hL1 := landau_LFunction_center_sub_zero_le hψ₁ hη_pos (by linarith) 0 (by simpa using hmem₁) hψ₁_zero
  have hL2 := landau_LFunction_center_sub_zero_le hψ₂ hη_pos (by linarith) 0 (by simpa using hmem₂) hψ₂_zero
  have hL12 := replayedZeroFreeRegionLandau_LFunction_center_le hψ₁₂ hη_pos (by linarith) 0
  simp only [Complex.ofReal_zero, zero_mul, add_zero, abs_zero, zero_add] at hL1 hL2 hL12
  have hld_eq : ∀ ψ : DirichletCharacter ℂ q,
      (-deriv (DirichletCharacter.LFunction ψ) (σ₀ : ℂ) /
        DirichletCharacter.LFunction ψ (σ₀ : ℂ)).re =
        -(logDeriv (DirichletCharacter.LFunction ψ) ((1 + η : ℝ) : ℂ)).re := by
    intro ψ
    rw [show -deriv (DirichletCharacter.LFunction ψ) (σ₀ : ℂ) /
        DirichletCharacter.LFunction ψ (σ₀ : ℂ) =
      -logDeriv (DirichletCharacter.LFunction ψ) ((1 + η : ℝ) : ℂ) by
        rw [logDeriv_apply, neg_div]]
    rfl
  rw [hld_eq ψ₁, hld_eq ψ₂, hld_eq (ψ₁ * ψ₂)] at hfour
  have hq2_le' : Real.log ((q : ℝ) * 2) ≤ 2 * L := by rw [mul_comm]; exact hq2_le
  have hcomb : (32 / 33) / η + (32 / 33) / η ≤
      1 / η + C_zeta + 24 * Real.log (408 / δ) + 120 * L := by
    linarith [hfour, hterm_z, hL1, hL2, hL12, hge₁, hge₂, hq2_le', hlog408_le]
  have hη_inv : L / δ = 1 / η := by dsimp only [η]; rw [one_div_div]
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
  have h_p1 : C_zeta + 120 * L ≤ K_const * L := by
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
      _ ≤ (1 / 192 * Real.log 2) * (1 / η) := by
          rw [hη_inv]
          exact mul_le_mul_of_nonneg_right hδ_K (by positivity)
      _ ≤ (1 / 8) * (1 / η) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (1 / 8) / η := by ring
  have h_p2_mul : 24 * Real.log (408 / δ) ≤ (1 / 8) / η := by
    have hmul : 24 * (δ * Real.log (408 / δ)) ≤ 1 / 8 * L := by
      calc
        24 * (δ * Real.log (408 / δ)) ≤ 24 * (1 / 192 * Real.log 2) :=
            mul_le_mul_of_nonneg_left hδ_log (by norm_num)
        _ = 1 / 8 * Real.log 2 := by ring
        _ ≤ 1 / 8 * L := mul_le_mul_of_nonneg_left hL_ge (by norm_num)
    have hdiv := div_le_div_of_nonneg_right hmul hδ_pos.le
    calc
      24 * Real.log (408 / δ) = (24 * (δ * Real.log (408 / δ))) / δ := by field_simp [hδ_pos.ne']
      _ ≤ (1 / 8 * L) / δ := hdiv
      _ = 1 / 8 * (L / δ) := by ring
      _ = (1 / 8) / η := by rw [hη_inv]; ring
  have hcontra : (64 / 33 : ℝ) / η ≤ (5 / 4) / η := by
    have h1 : (32 / 33) / η + (32 / 33) / η = (64 / 33) / η := by ring
    have h2 : 1 / η + (1 / 8) / η + (1 / 8) / η = (5 / 4) / η := by ring
    linarith
  have hfinal : (64 / 33 : ℝ) ≤ 5 / 4 := by
    have := mul_le_mul_of_nonneg_right hcontra hη_pos.le
    field_simp [hη_pos.ne'] at this
    linarith
  norm_num at hfinal

end LandauTheorem

section EstermannEngine

private lemma riemannZeta_bound_sphere_two :
    ∃ C_ζ : ℝ, 0 < C_ζ ∧ ∀ z ∈ Metric.sphere (2 : ℂ) (3 / 2 : ℝ), ‖riemannZeta z‖ ≤ C_ζ := by
  have hcomp : IsCompact (Metric.closedBall (2 : ℂ) (3 / 2 : ℝ)) :=
    isCompact_closedBall (2 : ℂ) (3 / 2 : ℝ)
  have hne : (Metric.closedBall (2 : ℂ) (3 / 2 : ℝ)).Nonempty :=
    ⟨2, Metric.mem_closedBall_self (by norm_num)⟩
  obtain ⟨z₀, _, hz₀_max⟩ :=
    hcomp.exists_isMaxOn hne differentiable_zetaOne.continuous.norm.continuousOn
  let C_ζ : ℝ := 2 * (‖zetaOne z₀‖ + 1)
  refine ⟨C_ζ, by positivity, fun z hz ↦ ?_⟩
  rw [Metric.mem_sphere, dist_eq_norm] at hz
  have hz_sub_ge : 1 / 2 ≤ ‖z - 1‖ := by
    have hrev := norm_sub_norm_le (z - 2) (-1 : ℂ)
    rw [show (z - 2) - (-1 : ℂ) = z - 1 by ring, norm_neg, norm_one, hz] at hrev
    linarith
  have hz_ne1 : z ≠ 1 := fun h ↦ by
    subst h
    norm_num at hz_sub_ge
  have hz_mem : z ∈ Metric.closedBall (2 : ℂ) (3 / 2 : ℝ) := by
    rw [Metric.mem_closedBall, dist_eq_norm, hz]
  have hzeta_one_le : ‖zetaOne z‖ ≤ ‖zetaOne z₀‖ := hz₀_max hz_mem
  have heq : ‖riemannZeta z‖ = ‖zetaOne z‖ / ‖z - 1‖ := by
    rw [zetaOne_eq_sub_one_mul hz_ne1, norm_mul]
    have hnz : ‖z - 1‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hz_ne1)
    field_simp [hnz]
  rw [heq]
  calc
    ‖zetaOne z‖ / ‖z - 1‖ ≤ ‖zetaOne z₀‖ / (1 / 2) :=
      div_le_div₀ (norm_nonneg _) hzeta_one_le (by norm_num) hz_sub_ge
    _ = 2 * ‖zetaOne z₀‖ := by ring
    _ ≤ C_ζ := by dsimp only [C_ζ]; linarith

private lemma iteratedDeriv_inv_sub_one (k : ℕ) :
    Set.EqOn (iteratedDeriv k (fun w : ℂ ↦ (w - 1)⁻¹))
      (fun w : ℂ ↦ (-1 : ℂ) ^ k * (k ! : ℂ) * (w - 1)⁻¹ ^ (k + 1)) {w : ℂ | w ≠ 1} := by
  induction k with
  | zero =>
      intro w _
      simp
  | succ k ih =>
      intro w hw
      have hopen : IsOpen ({z : ℂ | z ≠ 1}) := isOpen_compl_singleton
      have hev : iteratedDeriv k (fun w : ℂ ↦ (w - 1)⁻¹) =ᶠ[𝓝 w]
          fun z : ℂ ↦ (-1 : ℂ) ^ k * (k ! : ℂ) * (z - 1)⁻¹ ^ (k + 1) := by
        filter_upwards [hopen.mem_nhds hw] with z hz
        exact ih hz
      rw [iteratedDeriv_succ, hev.deriv_eq]
      have h1 : HasDerivAt (fun z : ℂ ↦ (z - 1)⁻¹) (-((w - 1)⁻¹ ^ 2)) w := by
        have hlin : HasDerivAt (fun z : ℂ ↦ z - 1) 1 w := (hasDerivAt_id w).sub_const 1
        have hne : w - 1 ≠ 0 := sub_ne_zero.mpr hw
        convert hlin.inv hne using 1
        field_simp [hne]
      have h2 : HasDerivAt (fun z : ℂ ↦ (z - 1)⁻¹ ^ (k + 1))
          (((k + 1 : ℕ) : ℂ) * (w - 1)⁻¹ ^ k * (-((w - 1)⁻¹ ^ 2))) w := by
        convert h1.pow (k + 1) using 1
        simp
      have h3 : HasDerivAt (fun z : ℂ ↦ (-1 : ℂ) ^ k * (k ! : ℂ) * (z - 1)⁻¹ ^ (k + 1))
          ((-1 : ℂ) ^ k * (k ! : ℂ) * (((k + 1 : ℕ) : ℂ) * (w - 1)⁻¹ ^ k * (-((w - 1)⁻¹ ^ 2)))) w :=
        h2.const_mul _
      rw [h3.deriv, pow_succ, Nat.factorial_succ]
      push_cast
      ring

private lemma differentiable_dslope_entire {f : ℂ → ℂ} (hf : Differentiable ℂ f) (c : ℂ) :
    Differentiable ℂ (dslope f c) := by
  rw [← differentiableOn_univ]
  exact (differentiableOn_dslope (isOpen_univ.mem_nhds (Set.mem_univ c))).mpr hf.differentiableOn

private lemma logMul_iterate_nonneg_real {a : ℕ → ℂ}
    (ha : ∀ n : ℕ, 0 ≤ (a n).re ∧ (a n).im = 0) :
    ∀ k n : ℕ, 1 ≤ n →
      0 ≤ (((LSeries.logMul^[k] a) n)).re ∧ (((LSeries.logMul^[k] a) n)).im = 0 := by
  intro k
  induction k with
  | zero =>
      intro n _
      exact ha n
  | succ k ih =>
      intro n hn
      rw [Function.iterate_succ_apply']
      dsimp only [LSeries.logMul]
      have hlog : Complex.log (n : ℂ) = ((Real.log n : ℝ) : ℂ) := by
        rw [← Complex.ofReal_natCast, Complex.ofReal_log (by positivity)]
      have hre : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
      obtain ⟨ih_re, ih_im⟩ := ih n hn
      rw [hlog, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, ih_im]
      exact ⟨by simp only [mul_zero, sub_zero]; exact mul_nonneg hre ih_re, by ring⟩

private lemma lseries_logMul_iterate_nonneg_real {a : ℕ → ℂ}
    (ha : ∀ n : ℕ, 0 ≤ (a n).re ∧ (a n).im = 0)
    (ha_abs : LSeries.abscissaOfAbsConv a ≤ 1) (k : ℕ) :
    0 ≤ (LSeries (LSeries.logMul^[k] a) 2).re ∧ (LSeries (LSeries.logMul^[k] a) 2).im = 0 := by
  have hab : LSeries.abscissaOfAbsConv (LSeries.logMul^[k] a) < (2 : ℂ).re := by
    rw [LSeries.abscissaOfAbsConv_logPowMul]
    exact lt_of_le_of_lt ha_abs (by simp only [Complex.re_ofNat]; exact_mod_cast (by norm_num : (1 : ℝ) < 2))
  have hsum : LSeriesSummable (LSeries.logMul^[k] a) 2 :=
    LSeriesSummable_of_abscissaOfAbsConv_lt_re hab
  have hre_term : ∀ n : ℕ, 0 ≤ (LSeries.term (LSeries.logMul^[k] a) 2 n).re ∧
      (LSeries.term (LSeries.logMul^[k] a) 2 n).im = 0 := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term]
    obtain ⟨hre, him⟩ := logMul_iterate_nonneg_real ha k n (Nat.pos_of_ne_zero hn)
    have hpow : (n : ℂ) ^ (2 : ℂ) = (((n : ℝ) ^ 2 : ℝ) : ℂ) := by norm_cast
    rw [LSeries.term_of_ne_zero hn, hpow, div_eq_mul_inv, ← Complex.ofReal_inv,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, him]
    exact ⟨by simp only [mul_zero, sub_zero]; exact mul_nonneg hre (inv_nonneg.mpr (sq_nonneg _)), by ring⟩
  have hts_re := (Complex.reCLM.hasSum hsum.hasSum).tsum_eq
  have hts_im := (Complex.imCLM.hasSum hsum.hasSum).tsum_eq
  simp only [Complex.reCLM_apply, Complex.imCLM_apply] at hts_re hts_im
  rw [LSeries, ← hts_re, ← hts_im]
  have hzero : ∀ n, (LSeries.term (LSeries.logMul^[k] a) 2 n).im = 0 :=
    fun n ↦ (hre_term n).2
  exact ⟨tsum_nonneg fun n ↦ (hre_term n).1, by simp_rw [hzero]; exact tsum_zero⟩

private noncomputable def estermannG (F : ℂ → ℂ) (z : ℂ) : ℂ :=
  F 1 * dslope zetaOne 1 z + zetaOne z * dslope F 1 z

private lemma estermannG_differentiable {F : ℂ → ℂ} (hF_diff : Differentiable ℂ F) :
    Differentiable ℂ (estermannG F) :=
  ((differentiable_dslope_entire differentiable_zetaOne 1).const_mul (F 1)).add
    (differentiable_zetaOne.mul (differentiable_dslope_entire hF_diff 1))

private lemma estermannG_eq (F : ℂ → ℂ) {z : ℂ} (hz : z ≠ 1) :
    estermannG F z = riemannZeta z * F z - F 1 / (z - 1) := by
  have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr hz
  dsimp only [estermannG]
  rw [dslope_of_ne _ hz, dslope_of_ne _ hz, slope_def_module, slope_def_module,
    zetaOne_one, zetaOne_eq_sub_one_mul hz, smul_eq_mul, smul_eq_mul]
  field_simp [hz1]
  ring

private lemma estermannG_coeff_bound {C_ζ B : ℝ} (hC_ζ : 0 < C_ζ) (hB : 0 ≤ B)
    (hzeta_sphere : ∀ z ∈ Metric.sphere (2 : ℂ) (3 / 2 : ℝ), ‖riemannZeta z‖ ≤ C_ζ)
    {F : ℂ → ℂ} (hF_diff : Differentiable ℂ F)
    (hF_ball : ∀ z ∈ Metric.closedBall (2 : ℂ) (3 / 2 : ℝ), ‖F z‖ ≤ B) (k : ℕ) :
    ‖(k ! : ℂ)⁻¹ * iteratedDeriv k (estermannG F) 2‖ ≤ (C_ζ + 2) * B * (2 / 3 : ℝ) ^ k := by
  have h1_ball : (1 : ℂ) ∈ Metric.closedBall (2 : ℂ) (3 / 2 : ℝ) := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    norm_num
  have hF1_le : ‖F 1‖ ≤ B := hF_ball 1 h1_ball
  have hG_sphere : ∀ z ∈ Metric.sphere (2 : ℂ) (3 / 2 : ℝ),
      ‖estermannG F z‖ ≤ (C_ζ + 2) * B := by
    intro z hz
    have hz_norm : ‖z - 2‖ = 3 / 2 := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
    have hz_sub_ge : 1 / 2 ≤ ‖z - 1‖ := by
      have hrev := norm_sub_norm_le (z - 2) (-1 : ℂ)
      rw [show (z - 2) - (-1 : ℂ) = z - 1 by ring, norm_neg, norm_one, hz_norm] at hrev
      linarith
    have hz_ne1 : z ≠ 1 := fun h ↦ by subst h; norm_num at hz_sub_ge
    have hz_ball : z ∈ Metric.closedBall (2 : ℂ) (3 / 2 : ℝ) := Metric.sphere_subset_closedBall hz
    rw [estermannG_eq F hz_ne1]
    have h1 := hzeta_sphere z hz
    have h2 := hF_ball z hz_ball
    have hinv : ‖(z - 1)⁻¹‖ ≤ 2 := by
      rw [norm_inv]
      have : (1 / 2 : ℝ)⁻¹ = 2 := by norm_num
      exact (inv_anti₀ (by norm_num) hz_sub_ge).trans_eq this
    calc
      ‖riemannZeta z * F z - F 1 / (z - 1)‖
        ≤ ‖riemannZeta z * F z‖ + ‖F 1 / (z - 1)‖ := norm_sub_le _ _
      _ = ‖riemannZeta z‖ * ‖F z‖ + ‖F 1‖ * ‖(z - 1)⁻¹‖ := by
          rw [norm_mul, div_eq_mul_inv, norm_mul]
      _ ≤ C_ζ * B + B * 2 := add_le_add (mul_le_mul h1 h2 (norm_nonneg _) hC_ζ.le)
          (mul_le_mul hF1_le hinv (norm_nonneg _) hB)
      _ = (C_ζ + 2) * B := by ring
  have hcauchy := DifferentiableOn.circleIntegral_one_div_sub_center_pow_smul
    (c := (2 : ℂ)) (by norm_num : (0 : ℝ) < 3 / 2) k
    (((estermannG_differentiable hF_diff).differentiableOn) :
      DifferentiableOn ℂ (estermannG F) (Metric.closedBall (2 : ℂ) (3 / 2 : ℝ)))
  have hint_bd : ‖∮ z in C((2 : ℂ), (3 / 2 : ℝ)), (1 / (z - 2) ^ (k + 1)) • estermannG F z‖ ≤
      2 * Real.pi * (3 / 2 : ℝ) * (((C_ζ + 2) * B) / (3 / 2 : ℝ) ^ (k + 1)) := by
    refine circleIntegral.norm_integral_le_of_norm_le_const (by norm_num) fun z hz ↦ ?_
    have hzn : ‖z - 2‖ = 3 / 2 := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
    rw [norm_smul, norm_div, norm_one, norm_pow, hzn, one_div, mul_comm, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (hG_sphere z hz) (by positivity)
  rw [hcauchy, norm_smul] at hint_bd
  have hnorm_lhs : ‖2 * (Real.pi : ℂ) * I / (k ! : ℂ)‖ * ‖iteratedDeriv k (estermannG F) 2‖ =
      (2 * Real.pi) * ‖(k ! : ℂ)⁻¹ * iteratedDeriv k (estermannG F) 2‖ := by
    rw [div_eq_mul_inv, norm_mul, norm_mul, Complex.norm_mul, Complex.norm_mul, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, norm_inv]
    ring
  rw [hnorm_lhs] at hint_bd
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hsub : ((C_ζ + 2) * B) / (3 / 2 : ℝ) ^ (k + 1) =
      (C_ζ + 2) * B * ((2 / 3 : ℝ) ^ k * (2 / 3 : ℝ)) := by
    have h1 : ((3 / 2 : ℝ) ^ (k + 1))⁻¹ = (2 / 3 : ℝ) ^ k * (2 / 3 : ℝ) := by
      rw [← inv_pow, show (3 / 2 : ℝ)⁻¹ = (2 / 3 : ℝ) by norm_num, pow_succ]
    rw [div_eq_mul_inv _ ((3 / 2 : ℝ) ^ (k + 1)), h1]
  have hrhs : 2 * Real.pi * (3 / 2 : ℝ) * (((C_ζ + 2) * B) / (3 / 2 : ℝ) ^ (k + 1)) =
      (2 * Real.pi) * ((C_ζ + 2) * B * (2 / 3 : ℝ) ^ k) := by
    rw [hsub]
    ring
  rw [hrhs] at hint_bd
  exact le_of_mul_le_mul_left hint_bd h2pi

private lemma estermannG_iteratedDeriv {F : ℂ → ℂ} {a : ℕ → ℂ}
    (hF_diff : Differentiable ℂ F) (ha_abs : LSeries.abscissaOfAbsConv a ≤ 1)
    (h_eq : ∀ s : ℂ, 1 < s.re → riemannZeta s * F s = LSeries a s) (k : ℕ) :
    iteratedDeriv k (estermannG F) 2 =
      (-1 : ℂ) ^ k * LSeries (LSeries.logMul^[k] a) 2 -
        F 1 * ((-1 : ℂ) ^ k * (k ! : ℂ)) := by
  have hopen : IsOpen {w : ℂ | 1 < w.re} := isOpen_lt continuous_const continuous_re
  have h2mem : (2 : ℂ) ∈ {w : ℂ | 1 < w.re} := by norm_num
  have hG_nhd2 : estermannG F =ᶠ[𝓝 (2 : ℂ)] fun w ↦ LSeries a w - F 1 * (w - 1)⁻¹ := by
    filter_upwards [hopen.mem_nhds h2mem] with w hw
    have hw1 : w ≠ 1 := fun h ↦ by subst h; simp at hw
    rw [estermannG_eq F hw1, h_eq w hw, div_eq_mul_inv]
  have hL_cont : ContDiffAt ℂ k (LSeries a) 2 := by
    have hdiff_on : DifferentiableOn ℂ (fun w ↦ riemannZeta w * F w) {w : ℂ | 1 < w.re} := by
      intro w hw
      have hw1 : w ≠ 1 := fun h ↦ by subst h; simp at hw
      exact ((differentiableAt_riemannZeta hw1).mul (hF_diff w)).differentiableWithinAt
    have hcont_prod : ContDiffAt ℂ k (fun w ↦ riemannZeta w * F w) 2 :=
      (((hdiff_on.analyticOnNhd hopen).contDiffOn hopen.uniqueDiffOn).contDiffAt
        (hopen.mem_nhds h2mem)).of_le le_top
    have hev_eq : LSeries a =ᶠ[𝓝 (2 : ℂ)] fun w ↦ riemannZeta w * F w := by
      filter_upwards [hopen.mem_nhds h2mem] with w hw
      exact (h_eq w hw).symm
    exact hcont_prod.congr_of_eventuallyEq hev_eq
  have hinv_cont : ContDiffAt ℂ k (fun w : ℂ ↦ F 1 * (w - 1)⁻¹) 2 := by
    have hdiff_inv : DifferentiableOn ℂ (fun w : ℂ ↦ F 1 * (w - 1)⁻¹) {w | 1 < w.re} := by
      refine DifferentiableOn.const_mul (DifferentiableOn.inv ?_ ?_) (F 1)
      · exact differentiable_id.differentiableOn.sub_const (1 : ℂ)
      · intro w hw
        exact sub_ne_zero.mpr fun h ↦ by
          have hre := congrArg Complex.re h
          simp only [Complex.one_re] at hre
          have : (1 : ℝ) < w.re := hw
          linarith
    exact ((hdiff_inv.analyticOnNhd hopen).contDiffOn hopen.uniqueDiffOn).contDiffAt
      (hopen.mem_nhds h2mem) |>.of_le le_top
  rw [hG_nhd2.iteratedDeriv_eq k]
  change iteratedDeriv k (LSeries a - fun w : ℂ ↦ F 1 * (w - 1)⁻¹) 2 = _
  rw [iteratedDeriv_sub hL_cont hinv_cont,
    iteratedDeriv_const_mul_field,
    LSeries_iteratedDeriv k (lt_of_le_of_lt ha_abs
      (by simp only [Complex.re_ofNat]; exact_mod_cast (by norm_num : (1 : ℝ) < 2))),
    iteratedDeriv_inv_sub_one k (by norm_num : (2 : ℂ) ∈ {w : ℂ | w ≠ 1})]
  simp only [show (2 : ℂ) - 1 = 1 by norm_num, inv_one, one_pow, mul_one]

private lemma estermann_cseq_lower_bound {a : ℕ → ℂ}
    (ha_nn : ∀ n : ℕ, 0 ≤ (a n).re ∧ (a n).im = 0)
    (ha_one : a 1 = 1) (ha_abs : LSeries.abscissaOfAbsConv a ≤ 1) :
    (∀ k : ℕ, 0 ≤ (k ! : ℝ)⁻¹ * (LSeries (LSeries.logMul^[k] a) 2).re) ∧
      1 ≤ ((0 ! : ℝ)⁻¹ * (LSeries (LSeries.logMul^[0] a) 2).re) := by
  refine ⟨fun k ↦ mul_nonneg (by positivity) (lseries_logMul_iterate_nonneg_real ha_nn ha_abs k).1, ?_⟩
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, Function.iterate_zero, id_eq]
  have hsum2 : LSeriesSummable a 2 :=
    LSeriesSummable_of_abscissaOfAbsConv_lt_re
      (lt_of_le_of_lt ha_abs (by simp only [Complex.re_ofNat]; exact_mod_cast (by norm_num : (1 : ℝ) < 2)))
  have hsum_re : Summable fun n ↦ (LSeries.term a 2 n).re :=
    (Complex.reCLM.hasSum hsum2.hasSum).summable
  have hterm_nn : ∀ n : ℕ, 0 ≤ (LSeries.term a 2 n).re := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term]
    have hpow : (n : ℂ) ^ (2 : ℂ) = (((n : ℝ) ^ 2 : ℝ) : ℂ) := by norm_cast
    rw [LSeries.term_of_ne_zero hn, hpow, div_eq_mul_inv, ← Complex.ofReal_inv,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, (ha_nn n).2, zero_mul, sub_zero]
    exact mul_nonneg (ha_nn n).1 (by positivity)
  have hts_re := (Complex.reCLM.hasSum hsum2.hasSum).tsum_eq
  simp only [Complex.reCLM_apply] at hts_re
  rw [LSeries, ← hts_re]
  have h1 : (LSeries.term a 2 1).re = 1 := by simp [LSeries.term, ha_one]
  rw [← h1]
  exact hsum_re.le_tsum 1 (fun n _ ↦ hterm_nn n)

private lemma estermann_term_re_eq {G : ℂ → ℂ} {a : ℕ → ℂ} {F : ℂ → ℂ} {β : ℝ} (k : ℕ)
    (hiter : iteratedDeriv k G 2 =
      (-1 : ℂ) ^ k * LSeries (LSeries.logMul^[k] a) 2 - F 1 * ((-1 : ℂ) ^ k * (k ! : ℂ))) :
    (((k ! : ℂ)⁻¹ • ((β : ℂ) - 2) ^ k • iteratedDeriv k G 2)).re =
      ((k ! : ℝ)⁻¹ * (LSeries (LSeries.logMul^[k] a) 2).re) * (2 - β) ^ k -
        (F 1).re * (2 - β) ^ k := by
  rw [smul_eq_mul, smul_eq_mul, hiter]
  have hsub_eq : ((β : ℂ) - 2) ^ k = (-1 : ℂ) ^ k * (((2 - β : ℝ) ^ k : ℝ) : ℂ) := by
    rw [show (β : ℂ) - 2 = (-1 : ℂ) * ((2 - β : ℝ) : ℂ) by push_cast; ring, mul_pow]
    push_cast
    rfl
  have hsign : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by
    rw [← mul_pow]
    norm_num
  have hcalc : (k ! : ℂ)⁻¹ * ((-1 : ℂ) ^ k * (((2 - β : ℝ) ^ k : ℝ) : ℂ)) *
      ((-1 : ℂ) ^ k * LSeries (LSeries.logMul^[k] a) 2 - F 1 * ((-1 : ℂ) ^ k * (k ! : ℂ))) =
      ((((k ! : ℝ)⁻¹ * (2 - β) ^ k : ℝ) : ℂ)) * LSeries (LSeries.logMul^[k] a) 2 -
        F 1 * (((2 - β : ℝ) ^ k : ℝ) : ℂ) := by
    have hk_ne : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    calc
      (k ! : ℂ)⁻¹ * ((-1 : ℂ) ^ k * (((2 - β : ℝ) ^ k : ℝ) : ℂ)) *
          ((-1 : ℂ) ^ k * LSeries (LSeries.logMul^[k] a) 2 - F 1 * ((-1 : ℂ) ^ k * (k ! : ℂ)))
        = ((-1 : ℂ) ^ k * (-1 : ℂ) ^ k) * (((k ! : ℂ)⁻¹ * (((2 - β : ℝ) ^ k : ℝ) : ℂ)) *
            LSeries (LSeries.logMul^[k] a) 2) -
          ((-1 : ℂ) ^ k * (-1 : ℂ) ^ k) * ((k ! : ℂ)⁻¹ * (k ! : ℂ)) *
            F 1 * (((2 - β : ℝ) ^ k : ℝ) : ℂ) := by ring
      _ = ((((k ! : ℝ)⁻¹ * (2 - β) ^ k : ℝ) : ℂ)) * LSeries (LSeries.logMul^[k] a) 2 -
          F 1 * (((2 - β : ℝ) ^ k : ℝ) : ℂ) := by
          rw [hsign, inv_mul_cancel₀ hk_ne]
          push_cast
          ring
  rw [hsub_eq, ← mul_assoc, hcalc, Complex.sub_re, Complex.re_ofReal_mul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  ring

private noncomputable def estermannTerm (G : ℂ → ℂ) (β : ℝ) (k : ℕ) : ℂ :=
  (k ! : ℂ)⁻¹ • ((β : ℂ) - 2) ^ k • iteratedDeriv k G 2

private lemma estermann_tail_bound {C_ζ B β : ℝ} (hC_ζ : 0 < C_ζ) (hB : 0 ≤ B)
    (hβ_lo : 3 / 4 ≤ β) (hβ_lt : β < 1) {G : ℂ → ℂ} (hG_diff : Differentiable ℂ G)
    (hcoeff_bd : ∀ k : ℕ, ‖(k ! : ℂ)⁻¹ * iteratedDeriv k G 2‖ ≤ (C_ζ + 2) * B * (2 / 3 : ℝ) ^ k)
    (N : ℕ) :
    HasSum (fun k ↦ (estermannTerm G β k).re) (G (β : ℂ)).re ∧
      |∑' m : ℕ, (estermannTerm G β (m + N)).re| ≤ 6 * ((C_ζ + 2) * B) * (5 / 6 : ℝ) ^ N := by
  have ht_re_hasSum : HasSum (fun k ↦ (estermannTerm G β k).re) (G (β : ℂ)).re := by
    have ht0 := Complex.reCLM.hasSum (Complex.hasSum_taylorSeries_of_entire hG_diff 2 (β : ℂ))
    simp only [Complex.reCLM_apply] at ht0
    simpa only [estermannTerm] using ht0
  refine ⟨ht_re_hasSum, ?_⟩
  have hsplit := (hasSum_nat_add_iff' (f := fun k ↦ (estermannTerm G β k).re) N).2 ht_re_hasSum
  have hr_pos : 0 ≤ 2 - β := by linarith only [hβ_lt]
  have hprod_le : (2 / 3 : ℝ) * (2 - β) ≤ 5 / 6 := by linarith only [hβ_lo]
  have hterm_bd : ∀ m : ℕ, ‖(estermannTerm G β (m + N)).re‖ ≤
      ((C_ζ + 2) * B * (5 / 6 : ℝ) ^ N) * (5 / 6 : ℝ) ^ m := by
    intro m
    let k := m + N
    have hre_norm : ‖(estermannTerm G β k).re‖ ≤ ‖estermannTerm G β k‖ := by
      simpa [Real.norm_eq_abs] using Complex.abs_re_le_norm (estermannTerm G β k)
    have htk_norm : ‖estermannTerm G β k‖ ≤ (C_ζ + 2) * B * (2 / 3 : ℝ) ^ k * (2 - β) ^ k := by
      dsimp only [estermannTerm]
      rw [smul_eq_mul, smul_eq_mul, mul_left_comm, norm_mul, norm_pow,
        show (β : ℂ) - 2 = ((-(2 - β) : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg hr_pos]
      rw [mul_comm ((2 - β) ^ k)]
      exact mul_le_mul_of_nonneg_right (hcoeff_bd k) (pow_nonneg hr_pos k)
    calc
      ‖(estermannTerm G β k).re‖ ≤ ‖estermannTerm G β k‖ := hre_norm
      _ ≤ (C_ζ + 2) * B * (2 / 3 : ℝ) ^ k * (2 - β) ^ k := htk_norm
      _ = (C_ζ + 2) * B * ((2 / 3 : ℝ) * (2 - β)) ^ k := by
          rw [mul_assoc _ ((2 / 3 : ℝ) ^ k), ← mul_pow]
      _ ≤ (C_ζ + 2) * B * (5 / 6 : ℝ) ^ k :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hprod_le k) (by positivity)
      _ = ((C_ζ + 2) * B * (5 / 6 : ℝ) ^ N) * (5 / 6 : ℝ) ^ m := by
          dsimp only [k]
          rw [pow_add]
          ring
  have hsum_geom : Summable fun m : ℕ ↦ ((C_ζ + 2) * B * (5 / 6 : ℝ) ^ N) * (5 / 6 : ℝ) ^ m :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  calc
    |∑' m : ℕ, (estermannTerm G β (m + N)).re| = ‖∑' m : ℕ, (estermannTerm G β (m + N)).re‖ :=
        (Real.norm_eq_abs _).symm
    _ ≤ ∑' m : ℕ, ‖(estermannTerm G β (m + N)).re‖ := norm_tsum_le_tsum_norm (hsplit.summable.norm)
    _ ≤ ∑' m : ℕ, ((C_ζ + 2) * B * (5 / 6 : ℝ) ^ N) * (5 / 6 : ℝ) ^ m :=
        hsplit.summable.norm.tsum_le_tsum hterm_bd hsum_geom
    _ = ((C_ζ + 2) * B * (5 / 6 : ℝ) ^ N) * ∑' m : ℕ, (5 / 6 : ℝ) ^ m := tsum_mul_left
    _ = ((C_ζ + 2) * B * (5 / 6 : ℝ) ^ N) * (1 - 5 / 6 : ℝ)⁻¹ := by
        rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    _ = 6 * ((C_ζ + 2) * B) * (5 / 6 : ℝ) ^ N := by norm_num; ring

private lemma estermann_taylor_lower_bound :
    ∃ C_E : ℝ, 0 < C_E ∧ ∀ (F : ℂ → ℂ) (a : ℕ → ℂ) (B : ℝ),
      0 ≤ B →
      Differentiable ℂ F →
      (∀ z ∈ Metric.closedBall (2 : ℂ) (3 / 2 : ℝ), ‖F z‖ ≤ B) →
      (∀ n : ℕ, 0 ≤ (a n).re ∧ (a n).im = 0) →
      a 1 = 1 →
      LSeries.abscissaOfAbsConv a ≤ 1 →
      (∀ s : ℂ, 1 < s.re → riemannZeta s * F s = LSeries a s) →
      ∀ {β : ℝ}, 3 / 4 ≤ β → β < 1 →
        (riemannZeta (β : ℂ) * F (β : ℂ)).re ≤ 0 →
        ∀ N : ℕ, 1 ≤ N →
          1 - 6 * (C_E * B) * (5 / 6 : ℝ) ^ N ≤
            (F 1).re * ((2 - β) ^ N / (1 - β)) := by
  obtain ⟨C_ζ, hC_ζ, hzeta_sphere⟩ := riemannZeta_bound_sphere_two
  refine ⟨C_ζ + 2, by positivity, fun F a B hB hF_diff hF_ball ha_nn ha_one ha_abs h_eq
      {β} hβ_lo hβ_lt h_neg N hN ↦ ?_⟩
  have hG_diff : Differentiable ℂ (estermannG F) := estermannG_differentiable hF_diff
  have hcoeff_bd : ∀ k : ℕ,
      ‖(k ! : ℂ)⁻¹ * iteratedDeriv k (estermannG F) 2‖ ≤ (C_ζ + 2) * B * (2 / 3 : ℝ) ^ k :=
    estermannG_coeff_bound hC_ζ hB hzeta_sphere hF_diff hF_ball
  have hiterG : ∀ k : ℕ, iteratedDeriv k (estermannG F) 2 =
      (-1 : ℂ) ^ k * LSeries (LSeries.logMul^[k] a) 2 - F 1 * ((-1 : ℂ) ^ k * (k ! : ℂ)) :=
    estermannG_iteratedDeriv hF_diff ha_abs h_eq
  obtain ⟨hcseq_nn, hcseq_0⟩ := estermann_cseq_lower_bound ha_nn ha_one ha_abs
  obtain ⟨ht_re_hasSum, htail_bd⟩ :=
    estermann_tail_bound hC_ζ hB hβ_lo hβ_lt hG_diff hcoeff_bd N
  let t : ℕ → ℂ := estermannTerm (estermannG F) β
  let cseq : ℕ → ℝ := fun k ↦ (k ! : ℝ)⁻¹ * (LSeries (LSeries.logMul^[k] a) 2).re
  have hsplit := (hasSum_nat_add_iff' (f := fun k ↦ (t k).re) N).2 ht_re_hasSum
  have hsum_eq : ∑ k ∈ Finset.range N, (t k).re + ∑' m : ℕ, (t (m + N)).re =
      (estermannG F (β : ℂ)).re := by
    rw [hsplit.tsum_eq]
    ring
  have hsum_N_eval : ∑ k ∈ Finset.range N, (t k).re =
      ∑ k ∈ Finset.range N, cseq k * (2 - β) ^ k -
        (F 1).re * (((2 - β) ^ N - 1) / (1 - β)) := by
    have hcongr : ∑ k ∈ Finset.range N, (t k).re =
        ∑ k ∈ Finset.range N, (cseq k * (2 - β) ^ k - (F 1).re * (2 - β) ^ k) :=
      Finset.sum_congr rfl fun k _ ↦ by
        dsimp only [t, estermannTerm]
        exact estermann_term_re_eq k (hiterG k)
    rw [hcongr, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hgeom : ∑ k ∈ Finset.range N, (2 - β) ^ k = ((2 - β) ^ N - 1) / (1 - β) := by
      have hne1 : (2 - β : ℝ) ≠ 1 := by linarith only [hβ_lt]
      rw [geom_sum_eq hne1, show (2 - β : ℝ) - 1 = 1 - β by ring]
    rw [hgeom]
  have hc_sum_ge : 1 ≤ ∑ k ∈ Finset.range N, cseq k * (2 - β) ^ k := by
    have h0mem : 0 ∈ Finset.range N := Finset.mem_range.mpr hN
    have hge : cseq 0 * (2 - β) ^ 0 ≤ ∑ k ∈ Finset.range N, cseq k * (2 - β) ^ k :=
      Finset.single_le_sum
        (fun k _ ↦ mul_nonneg (hcseq_nn k) (pow_nonneg (by linarith only [hβ_lt]) _)) h0mem
    have h0 : 1 ≤ cseq 0 * (2 - β) ^ 0 := by
      dsimp only [cseq]
      simpa using hcseq_0
    exact h0.trans hge
  have hG_beta : (estermannG F (β : ℂ)).re ≤ (F 1).re / (1 - β) := by
    have hne : (β : ℂ) ≠ 1 := by exact_mod_cast hβ_lt.ne
    rw [estermannG_eq F hne, Complex.sub_re]
    have hdiv_eq : (F 1 / ((β : ℂ) - 1)).re = -((F 1).re / (1 - β)) := by
      rw [show (β : ℂ) - 1 = (-(1 - β : ℝ) : ℂ) by push_cast; ring,
        div_neg, Complex.neg_re, Complex.div_ofReal_re]
    linarith only [h_neg, hdiv_eq]
  have htail_lo : -(6 * ((C_ζ + 2) * B) * (5 / 6 : ℝ) ^ N) ≤ ∑' m : ℕ, (t (m + N)).re :=
    (abs_le.mp htail_bd).1
  calc
    1 - 6 * ((C_ζ + 2) * B) * (5 / 6 : ℝ) ^ N
      ≤ ∑ k ∈ Finset.range N, cseq k * (2 - β) ^ k + ∑' m : ℕ, (t (m + N)).re := by
          linarith only [hc_sum_ge, htail_lo]
    _ = ∑ k ∈ Finset.range N, (t k).re + ∑' m : ℕ, (t (m + N)).re +
          (F 1).re * (((2 - β) ^ N - 1) / (1 - β)) := by rw [hsum_N_eval]; ring
    _ = (estermannG F (β : ℂ)).re + (F 1).re * (((2 - β) ^ N - 1) / (1 - β)) := by
          rw [hsum_eq]
    _ ≤ (F 1).re / (1 - β) + (F 1).re * (((2 - β) ^ N - 1) / (1 - β)) := by
          linarith only [hG_beta]
    _ = (F 1).re * ((2 - β) ^ N / (1 - β)) := by
        have hne : 1 - β ≠ 0 := by linarith only [hβ_lt]
        field_simp [hne]
        ring

lemma replayedZeroFreeRegionEstermann_taylor_half_lower_bound :
    ∃ C_E : ℝ, 0 < C_E ∧ ∀ (F : ℂ → ℂ) (a : ℕ → ℂ) (B : ℝ),
      0 ≤ B →
      Differentiable ℂ F →
      (∀ z ∈ Metric.closedBall (2 : ℂ) (3 / 2 : ℝ), ‖F z‖ ≤ B) →
      (∀ n : ℕ, 0 ≤ (a n).re ∧ (a n).im = 0) →
      a 1 = 1 →
      LSeries.abscissaOfAbsConv a ≤ 1 →
      (∀ s : ℂ, 1 < s.re → riemannZeta s * F s = LSeries a s) →
      ∀ {β : ℝ}, 3 / 4 ≤ β → β < 1 →
        (riemannZeta (β : ℂ) * F (β : ℂ)).re ≤ 0 →
        ∃ N : ℕ, 1 ≤ N ∧
          (N : ℝ) ≤ Real.log (12 * (C_E * B + 1)) / Real.log (6 / 5) + 2 ∧
          (1 / 2 : ℝ) ≤ (F 1).re * ((2 - β) ^ N / (1 - β)) := by
  obtain ⟨C_E, hC_E, hmain⟩ := estermann_taylor_lower_bound
  refine ⟨C_E, hC_E, fun F a B hB hF_diff hF_ball ha_nn ha_one ha_abs h_eq
      {β} hβ_lo hβ_lt h_neg ↦ ?_⟩
  let N : ℕ := Nat.ceil (Real.log (12 * (C_E * B + 1)) / Real.log (6 / 5)) + 1
  have h12_ge : 12 ≤ 12 * (C_E * B + 1) := by nlinarith
  have hlog65 : 0 < Real.log (6 / 5 : ℝ) := Real.log_pos (by norm_num)
  have hlog12_pos : 0 < Real.log (12 * (C_E * B + 1)) := Real.log_pos (by linarith)
  have hratio_nn : 0 ≤ Real.log (12 * (C_E * B + 1)) / Real.log (6 / 5) :=
    div_nonneg hlog12_pos.le hlog65.le
  have hN_ge1 : 1 ≤ N := Nat.le_add_left 1 _
  have hN_le : (N : ℝ) ≤ Real.log (12 * (C_E * B + 1)) / Real.log (6 / 5) + 2 := by
    have hceil := Nat.ceil_lt_add_one hratio_nn
    dsimp only [N]
    push_cast
    linarith
  have hN_ge_ratio : Real.log (12 * (C_E * B + 1)) / Real.log (6 / 5) ≤ (N : ℝ) :=
    (Nat.le_ceil _).trans (by dsimp only [N]; push_cast; linarith)
  have hpow65 : 12 * (C_E * B + 1) ≤ (6 / 5 : ℝ) ^ N := by
    have h1 : Real.log (12 * (C_E * B + 1)) ≤ (N : ℝ) * Real.log (6 / 5) := by
      rwa [div_le_iff₀ hlog65] at hN_ge_ratio
    rw [← Real.log_pow (6 / 5 : ℝ) N] at h1
    have hexp := Real.exp_le_exp.mpr h1
    rwa [Real.exp_log (by linarith), Real.exp_log (by positivity)] at hexp
  have hpow56 : (5 / 6 : ℝ) ^ N ≤ 1 / (12 * (C_E * B + 1)) := by
    rw [show (5 / 6 : ℝ) = (6 / 5 : ℝ)⁻¹ by norm_num, inv_pow, one_div]
    exact inv_anti₀ (by linarith) hpow65
  have htail_half : 6 * (C_E * B) * (5 / 6 : ℝ) ^ N ≤ 1 / 2 := by
    have hne : C_E * B + 1 ≠ 0 := by positivity
    calc
      6 * (C_E * B) * (5 / 6 : ℝ) ^ N
        ≤ 6 * (C_E * B) * (1 / (12 * (C_E * B + 1))) :=
          mul_le_mul_of_nonneg_left hpow56 (by positivity)
      _ = (1 / 2 : ℝ) * ((C_E * B) / (C_E * B + 1)) := by field_simp [hne]; ring
      _ ≤ (1 / 2 : ℝ) * 1 := mul_le_mul_of_nonneg_left
          ((div_le_one (by positivity)).2 (by linarith)) (by norm_num)
      _ = 1 / 2 := mul_one _
  have hbd := hmain F a B hB hF_diff hF_ball ha_nn ha_one ha_abs h_eq hβ_lo hβ_lt h_neg N hN_ge1
  exact ⟨N, hN_ge1, hN_le, by linarith⟩

end EstermannEngine

section PageTheorem

open scoped ComplexOrder

private lemma zetaMul_nonneg_real {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hr : IsReal χ) (n : ℕ) :
    0 ≤ (χ.zetaMul n).re ∧ (χ.zetaMul n).im = 0 := by
  have hsq : χ ^ 2 = 1 := (isReal_iff_sq_eq_one χ).mp hr
  have h := Complex.nonneg_iff.mp (DirichletCharacter.zetaMul_nonneg hsq n)
  exact ⟨h.1, h.2.symm⟩

private lemma zetaMul_one {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    χ.zetaMul 1 = 1 :=
  χ.isMultiplicative_zetaMul.map_one

private lemma zetaMul_abscissa {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    LSeries.abscissaOfAbsConv (χ.zetaMul : ℕ → ℂ) ≤ 1 := by
  refine LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy ↦ ?_
  exact χ.LSeriesSummable_zetaMul (by simpa using hy)

private lemma zetaMul_LSeries_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s * DirichletCharacter.LFunction χ s = LSeries (χ.zetaMul : ℕ → ℂ) s := by
  rw [DirichletCharacter.zetaMul, ← ArithmeticFunction.coe_mul, LSeries_convolution']
  · rw [DirichletCharacter.LFunction_eq_LSeries χ hs]
    congr 1
    · simp_rw [← ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs, ← ArithmeticFunction.natCoe_apply]
    · exact LSeries_congr χ.apply_eq_toArithmeticFunction_apply s
  · exact ArithmeticFunction.LSeriesSummable_zeta_iff.mpr hs
  · refine (LSeriesSummable_congr s fun h ↦ (χ.apply_eq_toArithmeticFunction_apply h).symm).mpr ?_
    exact DirichletCharacter.LSeriesSummable_of_one_lt_re χ hs

lemma replayedZeroFreeRegionPage_LFunction_ball_bound {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) :
    ∀ z ∈ Metric.closedBall (2 : ℂ) (3 / 2 : ℝ),
      ‖DirichletCharacter.LFunction χ z‖ ≤ 1000 * (q : ℝ) ^ 2 := by
  intro z hz
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hz_dist : ‖z - 2‖ ≤ 3 / 2 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
  have hre : 1 / 2 ≤ z.re := by
    have h := (Complex.abs_re_le_norm (z - 2)).trans hz_dist
    simp only [Complex.sub_re, Complex.re_ofNat] at h
    linarith [(abs_le.mp h).1]
  have him : |z.im| ≤ 3 / 2 := by
    have h := (Complex.abs_im_le_norm (z - 2)).trans hz_dist
    simpa using h
  have hbd := norm_LFunction_re_ge_half_le hχ hre
  have hq_poly : (q : ℝ) + 48 * (q : ℝ) ^ 2 + 2 ≤ 51 * (q : ℝ) ^ 2 := by nlinarith
  have him_sq : (|z.im| + 2) ^ 2 ≤ 13 := by nlinarith [abs_nonneg z.im]
  calc
    ‖DirichletCharacter.LFunction χ z‖ ≤ ((q : ℝ) + 48 * (q : ℝ) ^ 2 + 2) * (|z.im| + 2) ^ 2 := hbd
    _ ≤ (51 * (q : ℝ) ^ 2) * 13 := mul_le_mul hq_poly him_sq (sq_nonneg _) (by positivity)
    _ ≤ 1000 * (q : ℝ) ^ 2 := by nlinarith [sq_nonneg (q : ℝ)]

private lemma page_LFunction_real_pos_of_no_zero {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (hr : IsReal χ) {β : ℝ} (hβ_le : β ≤ 1)
    (hno : ∀ σ ∈ Set.Icc β 1, DirichletCharacter.LFunction χ (σ : ℂ) ≠ 0) :
    0 < (DirichletCharacter.LFunction χ (β : ℂ)).re := by
  let f : ℝ → ℝ := fun x ↦ (DirichletCharacter.LFunction χ (x : ℂ)).re
  have hf_cont : Continuous f :=
    Complex.continuous_re.comp
      ((DirichletCharacter.differentiable_LFunction hχ).continuous.comp Complex.continuous_ofReal)
  have hf1 : 0 < f 1 := by simpa [f] using LFunction_one_pos_of_isReal hχ hr
  by_contra hle
  push Not at hle
  obtain ⟨σ, hσ_mem, hσ_zero⟩ := intermediate_value_Icc hβ_le hf_cont.continuousOn ⟨hle, hf1.le⟩
  have hzero : DirichletCharacter.LFunction χ (σ : ℂ) = 0 :=
    Complex.ext hσ_zero (LFunction_real_im_zero hχ hr σ)
  exact hno σ hσ_mem hzero

private lemma page_lower_bound_of_no_zero_aux :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1 / 4 ∧ ∀ {q : ℕ} [NeZero q], 2 ≤ q →
      ∀ {χ : DirichletCharacter ℂ q}, χ ≠ 1 → IsReal χ →
        ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
          (∀ σ ∈ Set.Icc (1 - δ / Real.log ((q : ℝ) + 2)) 1,
            DirichletCharacter.LFunction χ (σ : ℂ) ≠ 0) →
          δ / (2 * Real.exp 1 * Real.log ((q : ℝ) + 2)) ≤
            (DirichletCharacter.LFunction χ 1).re := by
  obtain ⟨C_E, hC_E, hhalf⟩ := replayedZeroFreeRegionEstermann_taylor_half_lower_bound
  let K : ℝ := 12 * (1000 * C_E + 1)
  have hK_ge : 12 ≤ K := by dsimp only [K]; nlinarith
  have hlog65 : 0 < Real.log (6 / 5 : ℝ) := Real.log_pos (by norm_num)
  have hlogK : 0 < Real.log K := Real.log_pos (by linarith)
  let M : ℝ := (2 + Real.log K) / Real.log (6 / 5) + 2
  have hM_pos : 0 < M := by positivity
  let δ₀ : ℝ := min (1 / 4) (1 / M)
  have hδ₀_pos : 0 < δ₀ := lt_min (by norm_num) (one_div_pos.mpr hM_pos)
  refine ⟨δ₀, hδ₀_pos, min_le_left _ _, fun {q} _ hq {χ} hχ hr δ hδ_pos hδ_le hno ↦ ?_⟩
  let L : ℝ := Real.log ((q : ℝ) + 2)
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hL_ge1 : 1 ≤ L := by
    have hexp : Real.exp 1 ≤ (q : ℝ) + 2 := Real.exp_one_lt_d9.le.trans (by linarith)
    exact (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) hexp)
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL_ge1
  have hδ_le_quarter : δ ≤ 1 / 4 := hδ_le.trans (min_le_left _ _)
  have hδ_le_invM : δ ≤ 1 / M := hδ_le.trans (min_le_right _ _)
  let β : ℝ := 1 - δ / L
  have hdiv_pos : 0 < δ / L := div_pos hδ_pos hL_pos
  have hβ_lt : β < 1 := sub_lt_self 1 hdiv_pos
  have hβ_lo : 3 / 4 ≤ β := by
    have hdiv_le : δ / L ≤ 1 / 4 := by
      calc
        δ / L ≤ (1 / 4) / 1 := div_le_div₀ (by norm_num) hδ_le_quarter zero_lt_one hL_ge1
        _ = 1 / 4 := div_one _
    dsimp only [β]
    rw [show (3 / 4 : ℝ) = 1 - 1 / 4 by norm_num]
    exact sub_le_sub_left hdiv_le 1
  have hβ_Ioo : β ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, hβ_lt⟩
  have hLβ_pos : 0 < (DirichletCharacter.LFunction χ (β : ℂ)).re :=
    page_LFunction_real_pos_of_no_zero hχ hr hβ_lt.le hno
  have hζ_neg := riemannZeta_neg_on_Ioo hβ_Ioo
  have hprod_nonpos : (riemannZeta (β : ℂ) * DirichletCharacter.LFunction χ (β : ℂ)).re ≤ 0 := by
    have hζ_le0 : (riemannZeta (β : ℂ)).re ≤ 0 :=
      hζ_neg.2.trans (div_nonpos_of_nonneg_of_nonpos hβ_Ioo.1.le (by linarith))
    rw [Complex.mul_re, hζ_neg.1, LFunction_real_im_zero hχ hr β, mul_zero, sub_zero]
    exact mul_nonpos_of_nonpos_of_nonneg hζ_le0 hLβ_pos.le
  obtain ⟨N, _, hN_le, hhalf_bd⟩ := hhalf (DirichletCharacter.LFunction χ) (χ.zetaMul : ℕ → ℂ)
    (1000 * (q : ℝ) ^ 2) (by positivity) (DirichletCharacter.differentiable_LFunction hχ)
    (replayedZeroFreeRegionPage_LFunction_ball_bound hχ) (zetaMul_nonneg_real hr) (zetaMul_one χ)
    (zetaMul_abscissa χ) (fun s hs ↦ zetaMul_LSeries_eq χ hs) hβ_lo hβ_lt hprod_nonpos
  have hN_le_ML : (N : ℝ) ≤ M * L := by
    have hq_sq : (q : ℝ) ^ 2 ≤ ((q : ℝ) + 2) ^ 2 := by nlinarith
    have h1_sq : (1 : ℝ) ≤ ((q : ℝ) + 2) ^ 2 := by nlinarith
    have harg_le : 12 * (C_E * (1000 * (q : ℝ) ^ 2) + 1) ≤ K * ((q : ℝ) + 2) ^ 2 := by
      dsimp only [K]
      nlinarith
    have hlog_arg : Real.log (12 * (C_E * (1000 * (q : ℝ) ^ 2) + 1)) ≤
        Real.log K + 2 * L := by
      have hpos1 : 0 < 12 * (C_E * (1000 * (q : ℝ) ^ 2) + 1) := by positivity
      calc
        Real.log (12 * (C_E * (1000 * (q : ℝ) ^ 2) + 1))
          ≤ Real.log (K * ((q : ℝ) + 2) ^ 2) := Real.log_le_log hpos1 harg_le
        _ = Real.log K + Real.log (((q : ℝ) + 2) ^ 2) :=
            Real.log_mul (by positivity) (by positivity)
        _ = Real.log K + 2 * L := by
            rw [Real.log_pow]
            dsimp only [L]
            ring
    have hlog_le_prod : Real.log K + 2 * L ≤ (2 + Real.log K) * L := by
      nlinarith [hL_ge1, hlogK]
    calc
      (N : ℝ) ≤ Real.log (12 * (C_E * (1000 * (q : ℝ) ^ 2) + 1)) / Real.log (6 / 5) + 2 := hN_le
      _ ≤ ((2 + Real.log K) * L) / Real.log (6 / 5) + 2 * L := add_le_add (div_le_div_of_nonneg_right (hlog_arg.trans hlog_le_prod) hlog65.le)
            (by linarith [hL_ge1])
      _ = M * L := by dsimp only [M]; ring
  have hpow_le_exp : (2 - β) ^ N ≤ Real.exp 1 := by
    have hadd_exp : 2 - β ≤ Real.exp (1 - β) := by
      linarith [Real.add_one_le_exp (1 - β)]
    have hN_mul_le : (N : ℝ) * (1 - β) ≤ 1 := by
      have h1β : 1 - β = δ / L := by dsimp only [β]; ring
      have hMδ : M * δ ≤ 1 := by
        rw [mul_comm]
        exact (le_div_iff₀ hM_pos).mp hδ_le_invM
      calc
        (N : ℝ) * (1 - β) = (N : ℝ) * (δ / L) := by rw [h1β]
        _ ≤ (M * L) * (δ / L) := mul_le_mul_of_nonneg_right hN_le_ML (by positivity)
        _ = M * δ := by field_simp [hL_pos.ne']
        _ ≤ 1 := hMδ
    calc
      (2 - β) ^ N ≤ (Real.exp (1 - β)) ^ N := pow_le_pow_left₀ (by linarith) hadd_exp N
      _ = Real.exp ((N : ℝ) * (1 - β)) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp 1 := Real.exp_le_exp.mpr hN_mul_le
  have hL1_pos : 0 < (DirichletCharacter.LFunction χ 1).re := LFunction_one_pos_of_isReal hχ hr
  have h1β_pos : 0 < 1 - β := by dsimp only [β]; rw [sub_sub_cancel]; exact div_pos hδ_pos hL_pos
  have hbound1 : 1 / 2 ≤ (DirichletCharacter.LFunction χ 1).re * (Real.exp 1 / (δ / L)) := by
    have hfrac_le : (2 - β) ^ N / (1 - β) ≤ Real.exp 1 / (δ / L) := by
      rw [show 1 - β = δ / L by dsimp only [β]; ring]
      exact div_le_div_of_nonneg_right hpow_le_exp (div_pos hδ_pos hL_pos).le
    exact hhalf_bd.trans (mul_le_mul_of_nonneg_left hfrac_le hL1_pos.le)
  have hcoeff_pos : 0 < δ / (2 * Real.exp 1 * L) := by positivity
  rw [div_le_iff₀ (by positivity)]
  have hmul := mul_le_mul_of_nonneg_right hbound1 (div_pos hδ_pos hL_pos).le
  have hsim1 : (1 / 2 : ℝ) * (δ / L) = δ / (2 * L) := by ring
  have hsim2 : (DirichletCharacter.LFunction χ 1).re * (Real.exp 1 / (δ / L)) * (δ / L) =
      (DirichletCharacter.LFunction χ 1).re * Real.exp 1 := by
    have hne : δ / L ≠ 0 := (div_pos hδ_pos hL_pos).ne'
    field_simp [hne]
  rw [hsim1, hsim2] at hmul
  have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
  calc
    δ = (2 * L) * (δ / (2 * L)) := by field_simp [hL_pos.ne']
    _ ≤ (2 * L) * ((DirichletCharacter.LFunction χ 1).re * Real.exp 1) :=
        mul_le_mul_of_nonneg_left hmul (by positivity)
    _ = (DirichletCharacter.LFunction χ 1).re * (2 * Real.exp 1 * L) := by ring

theorem page_theorem_of_no_zero :
    ∃ c : ℝ, 0 < c ∧ ∀ {q : ℕ} [NeZero q], 2 ≤ q → ∀ {χ : DirichletCharacter ℂ q},
      χ ≠ 1 → IsReal χ → ∀ δ : ℝ, 0 < δ →
        (∀ σ ∈ Set.Icc (1 - δ / Real.log ((q : ℝ) + 2)) 1,
          DirichletCharacter.LFunction χ (σ : ℂ) ≠ 0) →
        c * min δ 1 / Real.log ((q : ℝ) + 2) ≤ (DirichletCharacter.LFunction χ 1).re := by
  obtain ⟨δ₀, hδ₀_pos, hδ₀_le, haux⟩ := page_lower_bound_of_no_zero_aux
  refine ⟨δ₀ / (2 * Real.exp 1), by positivity, fun {q} _ hq {χ} hχ hr δ hδ_pos hno ↦ ?_⟩
  let δ' : ℝ := min δ δ₀
  have hδ'_pos : 0 < δ' := lt_min hδ_pos hδ₀_pos
  have hδ'_le : δ' ≤ δ₀ := min_le_right _ _
  have hL_pos : 0 < Real.log ((q : ℝ) + 2) := by
    have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
    exact Real.log_pos (by linarith)
  have hno' : ∀ σ ∈ Set.Icc (1 - δ' / Real.log ((q : ℝ) + 2)) 1,
      DirichletCharacter.LFunction χ (σ : ℂ) ≠ 0 := by
    intro σ hσ
    apply hno σ
    refine ⟨?_, hσ.2⟩
    have hdiv : δ' / Real.log ((q : ℝ) + 2) ≤ δ / Real.log ((q : ℝ) + 2) :=
      div_le_div_of_nonneg_right (min_le_left _ _) hL_pos.le
    exact (sub_le_sub_left hdiv 1).trans hσ.1
  have hbd := haux hq hχ hr δ' hδ'_pos hδ'_le hno'
  have hmin_le : δ₀ * min δ 1 ≤ δ' := by
    refine le_min ?_ ?_
    · calc
        δ₀ * min δ 1 ≤ 1 * δ := mul_le_mul (by linarith) (min_le_left _ _)
            (le_min hδ_pos.le zero_le_one) zero_le_one
        _ = δ := one_mul δ
    · exact mul_le_of_le_one_right hδ₀_pos.le (min_le_right _ _)
  calc
    (δ₀ / (2 * Real.exp 1)) * min δ 1 / Real.log ((q : ℝ) + 2)
      = (δ₀ * min δ 1) / (2 * Real.exp 1 * Real.log ((q : ℝ) + 2)) := by ring
    _ ≤ δ' / (2 * Real.exp 1 * Real.log ((q : ℝ) + 2)) :=
        div_le_div_of_nonneg_right hmin_le (by positivity)
    _ ≤ (DirichletCharacter.LFunction χ 1).re := hbd

theorem page_theorem :
    ∃ c_P c₁ : ℝ, 0 < c_P ∧ 0 < c₁ ∧ ∀ Q : ℝ, 2 ≤ Q →
      ∃ exc : Σ q : ℕ, DirichletCharacter ℂ q,
        ∀ {q : ℕ} [NeZero q], 2 ≤ q → (q : ℝ) ≤ Q →
          ∀ {χ : DirichletCharacter ℂ q}, χ.IsPrimitive → IsReal χ → χ ≠ 1 →
            (⟨q, χ⟩ : Σ m : ℕ, DirichletCharacter ℂ m) ≠ exc →
            (∀ σ ∈ Set.Icc (1 - c_P / Real.log (Q + 2)) 1,
              DirichletCharacter.LFunction χ (σ : ℂ) ≠ 0) ∧
            c₁ / Real.log (Q + 2) ≤ (DirichletCharacter.LFunction χ 1).re := by
  obtain ⟨c_L, hc_L, hlandau⟩ := landau_two_characters
  obtain ⟨c₀, hc₀, hnozero⟩ := page_theorem_of_no_zero
  let c_P : ℝ := min (c_L / 2) (1 / 4)
  have hc_P_pos : 0 < c_P := lt_min (by positivity) (by norm_num)
  refine ⟨c_P, c₀ * c_P, hc_P_pos, mul_pos hc₀ hc_P_pos, fun Q hQ ↦ ?_⟩
  have hLQ_ge1 : 1 ≤ Real.log (Q + 2) := by
    have hexp : Real.exp 1 ≤ Q + 2 := Real.exp_one_lt_d9.le.trans (by linarith)
    exact (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) hexp)
  have hLQ_pos : 0 < Real.log (Q + 2) := lt_of_lt_of_le zero_lt_one hLQ_ge1
  have hcP_div : c_P / Real.log (Q + 2) ≤ 1 / 4 := by
    calc
      c_P / Real.log (Q + 2) ≤ (1 / 4) / 1 :=
          div_le_div₀ (by norm_num) (min_le_right _ _) zero_lt_one hLQ_ge1
      _ = 1 / 4 := div_one _
  have hno_to_L1 : ∀ {q : ℕ} [NeZero q], 2 ≤ q → (q : ℝ) ≤ Q →
      ∀ {χ : DirichletCharacter ℂ q}, IsReal χ → χ ≠ 1 →
        (∀ σ ∈ Set.Icc (1 - c_P / Real.log (Q + 2)) 1,
          DirichletCharacter.LFunction χ (σ : ℂ) ≠ 0) →
        c₀ * c_P / Real.log (Q + 2) ≤ (DirichletCharacter.LFunction χ 1).re := by
    intro q _ hq hqQ χ hr hχ hno
    have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
    have hLq_pos : 0 < Real.log ((q : ℝ) + 2) := Real.log_pos (by linarith)
    let δ : ℝ := c_P * Real.log ((q : ℝ) + 2) / Real.log (Q + 2)
    have hδ_pos : 0 < δ := by positivity
    have hδ_le1 : δ ≤ 1 := by
      have hlog_le : Real.log ((q : ℝ) + 2) ≤ Real.log (Q + 2) :=
        Real.log_le_log (by linarith) (by linarith)
      have hcP_le1 : c_P ≤ 1 := (min_le_right _ _).trans (by norm_num)
      calc
        δ ≤ 1 * (Real.log ((q : ℝ) + 2) / Real.log (Q + 2)) := by
            dsimp only [δ]; rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_right hcP_le1 (by positivity)
        _ ≤ 1 * 1 := mul_le_mul_of_nonneg_left ((div_le_one hLQ_pos).mpr hlog_le) zero_le_one
        _ = 1 := one_mul 1
    have hno_scaled : ∀ σ ∈ Set.Icc (1 - δ / Real.log ((q : ℝ) + 2)) 1,
        DirichletCharacter.LFunction χ (σ : ℂ) ≠ 0 := by
      have hdiv_eq : δ / Real.log ((q : ℝ) + 2) = c_P / Real.log (Q + 2) := by
        dsimp only [δ]
        field_simp [hLq_pos.ne', hLQ_pos.ne']
      simpa only [hdiv_eq] using hno
    have hbd := hnozero hq hχ hr δ hδ_pos hno_scaled
    have heq_lhs : c₀ * min δ 1 / Real.log ((q : ℝ) + 2) = c₀ * c_P / Real.log (Q + 2) := by
      rw [min_eq_left hδ_le1]
      dsimp only [δ]
      field_simp [hLq_pos.ne', hLQ_pos.ne']
    rwa [heq_lhs] at hbd
  by_cases hEx : ∃ (q₀ : ℕ) (_ : NeZero q₀), 2 ≤ q₀ ∧ (q₀ : ℝ) ≤ Q ∧
      ∃ χ₀ : DirichletCharacter ℂ q₀, χ₀.IsPrimitive ∧ IsReal χ₀ ∧ χ₀ ≠ 1 ∧
        ∃ β₀ ∈ Set.Icc (1 - c_P / Real.log (Q + 2)) 1,
          DirichletCharacter.LFunction χ₀ (β₀ : ℂ) = 0
  · obtain ⟨q₀, hnz₀, hq₀_ge, hq₀_le, χ₀, hp₀, hr₀, hχ₀, β₀, hβ₀_mem, hβ₀_zero⟩ := hEx
    refine ⟨⟨q₀, χ₀⟩, fun {q} _ hq hqQ {χ} hp hr hχ hneq ↦ ?_⟩
    have hno : ∀ σ ∈ Set.Icc (1 - c_P / Real.log (Q + 2)) 1,
        DirichletCharacter.LFunction χ (σ : ℂ) ≠ 0 := by
      intro β hβ_mem hβ_zero
      have hsub_ge : (3 / 4 : ℝ) ≤ 1 - c_P / Real.log (Q + 2) := by
        have := sub_le_sub_left hcP_div 1
        linarith only [this]
      have hβ_pos : 0 < β := by linarith only [hβ_mem.1, hsub_ge]
      have hβ₀_pos : 0 < β₀ := by linarith only [hβ₀_mem.1, hsub_ge]
      have hmin := hlandau hp hp₀ hr hr₀ hχ hχ₀ hneq hβ_pos hβ₀_pos hβ_zero hβ₀_zero
      have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
      have hq₀2 : (2 : ℝ) ≤ q₀ := by exact_mod_cast hq₀_ge
      have hprod_le : (q : ℝ) * q₀ + 2 ≤ (Q + 2) ^ 2 := by nlinarith
      have hlog_le : Real.log ((q : ℝ) * q₀ + 2) ≤ 2 * Real.log (Q + 2) := by
        calc
          Real.log ((q : ℝ) * q₀ + 2) ≤ Real.log ((Q + 2) ^ 2) :=
              Real.log_le_log (by positivity) hprod_le
          _ = 2 * Real.log (Q + 2) := by rw [Real.log_pow]; ring
      have hcL_le : c_P / Real.log (Q + 2) ≤ c_L / Real.log ((q : ℝ) * q₀ + 2) := by
        calc
          c_P / Real.log (Q + 2) ≤ (c_L / 2) / Real.log (Q + 2) :=
              div_le_div_of_nonneg_right (min_le_left _ _) hLQ_pos.le
          _ = c_L / (2 * Real.log (Q + 2)) := by ring
          _ ≤ c_L / Real.log ((q : ℝ) * q₀ + 2) :=
              div_le_div_of_nonneg_left hc_L.le (Real.log_pos (by nlinarith)) hlog_le
      have hmin_ge : 1 - c_P / Real.log (Q + 2) ≤ min β β₀ := le_min hβ_mem.1 hβ₀_mem.1
      have hcL_sub : 1 - c_L / Real.log ((q : ℝ) * q₀ + 2) ≤ 1 - c_P / Real.log (Q + 2) :=
        sub_le_sub_left hcL_le 1
      linarith only [hmin, hcL_sub, hmin_ge]
    exact ⟨hno, hno_to_L1 hq hqQ hr hχ hno⟩
  · refine ⟨⟨1, 1⟩, fun {q} _ hq hqQ {χ} hp hr hχ _ ↦ ?_⟩
    have hno : ∀ σ ∈ Set.Icc (1 - c_P / Real.log (Q + 2)) 1,
        DirichletCharacter.LFunction χ (σ : ℂ) ≠ 0 := by
      intro β hβ_mem hβ_zero
      exact hEx ⟨q, inferInstance, hq, hqQ, χ, hp, hr, hχ, β, hβ_mem, hβ_zero⟩
    exact ⟨hno, hno_to_L1 hq hqQ hr hχ hno⟩

theorem page_theorem_pow_range :
    ∃ c_P c₁ : ℝ, 0 < c_P ∧ 0 < c₁ ∧ ∀ (Q A : ℝ), 2 ≤ Q → 1 ≤ A →
      ∃ exc : Σ q : ℕ, DirichletCharacter ℂ q,
        ∀ {q : ℕ} [NeZero q], 2 ≤ q → (q : ℝ) ≤ Q ^ A →
          ∀ {χ : DirichletCharacter ℂ q}, χ.IsPrimitive → IsReal χ → χ ≠ 1 →
            (⟨q, χ⟩ : Σ m : ℕ, DirichletCharacter ℂ m) ≠ exc →
            (∀ σ ∈ Set.Icc (1 - c_P / (A * Real.log (Q + 2))) 1,
              DirichletCharacter.LFunction χ (σ : ℂ) ≠ 0) ∧
            c₁ / (A * Real.log (Q + 2)) ≤ (DirichletCharacter.LFunction χ 1).re := by
  obtain ⟨c_P, c₁, hc_P, hc₁, hpage⟩ := page_theorem
  refine ⟨c_P / 2, c₁ / 2, by positivity, by positivity, fun Q A hQ hA ↦ ?_⟩
  have hQpow_ge2 : 2 ≤ Q ^ A :=
    hQ.trans (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by linarith) hA)
  obtain ⟨exc, hexc⟩ := hpage (Q ^ A) hQpow_ge2
  refine ⟨exc, fun {q} _ hq hq_le {χ} hp hr hχ hneq ↦ ?_⟩
  obtain ⟨hno, hval⟩ := hexc hq hq_le hp hr hχ hneq
  have hlog2_le : Real.log 2 ≤ Real.log (Q + 2) :=
    Real.log_le_log (by norm_num) (by linarith)
  have hlogQ_le : Real.log Q ≤ Real.log (Q + 2) :=
    Real.log_le_log (by linarith) (by linarith)
  have hlog_bound : Real.log (Q ^ A + 2) ≤ 2 * A * Real.log (Q + 2) := by
    have hpow2 : Q ^ A + 2 ≤ 2 * Q ^ A := by linarith
    calc
      Real.log (Q ^ A + 2) ≤ Real.log (2 * Q ^ A) := Real.log_le_log (by positivity) hpow2
      _ = Real.log 2 + Real.log (Q ^ A) := Real.log_mul (by norm_num) (by positivity)
      _ = Real.log 2 + A * Real.log Q := by rw [Real.log_rpow (by linarith)]
      _ ≤ 1 * Real.log (Q + 2) + A * Real.log (Q + 2) := add_le_add (by rw [one_mul]; exact hlog2_le)
            (mul_le_mul_of_nonneg_left hlogQ_le (by linarith))
      _ ≤ (A + A) * Real.log (Q + 2) := by
          rw [← add_mul]
          exact mul_le_mul_of_nonneg_right (add_le_add hA le_rfl) (Real.log_nonneg (by linarith))
      _ = 2 * A * Real.log (Q + 2) := by ring
  have hlog_pos : 0 < Real.log (Q ^ A + 2) := Real.log_pos (by linarith)
  refine ⟨fun σ hσ ↦ hno σ ⟨?_, hσ.2⟩, ?_⟩
  · have hdiv : c_P / 2 / (A * Real.log (Q + 2)) ≤ c_P / Real.log (Q ^ A + 2) := by
      calc
        c_P / 2 / (A * Real.log (Q + 2)) = c_P / (2 * A * Real.log (Q + 2)) := by ring
        _ ≤ c_P / Real.log (Q ^ A + 2) := div_le_div_of_nonneg_left hc_P.le hlog_pos hlog_bound
    exact (sub_le_sub_left hdiv 1).trans hσ.1
  · calc
      c₁ / 2 / (A * Real.log (Q + 2)) = c₁ / (2 * A * Real.log (Q + 2)) := by ring
      _ ≤ c₁ / Real.log (Q ^ A + 2) := div_le_div_of_nonneg_left hc₁.le hlog_pos hlog_bound
      _ ≤ (DirichletCharacter.LFunction χ 1).re := hval

end PageTheorem

end AnalyticNumberTheory.DirichletLFunctions
