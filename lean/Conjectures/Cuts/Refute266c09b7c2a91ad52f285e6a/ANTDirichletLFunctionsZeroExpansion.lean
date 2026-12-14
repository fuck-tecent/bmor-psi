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
import Conjectures.Cuts.Refute266c09b7c2a91ad52f285e6a.ANTDirichletLFunctionsZeroExpansionPart1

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

section LocalJensenBounds

private lemma summable_inv_nat_sq_sub_one :
    Summable (fun k : ℕ ↦ (1 : ℝ) / ((k + 2 : ℕ) : ℝ) ^ 2) := by
  have h : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) := hasSum_zeta_two.summable
  exact (summable_nat_add_iff 2).mpr h

lemma re_LFunction_two_add_ge {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ) :
    2 - Real.pi ^ 2 / 6 ≤ (DirichletCharacter.LFunction χ (2 + (t : ℂ) * I)).re := by
  let s : ℂ := 2 + (t : ℂ) * I
  have hs_re : 1 < s.re := by simp [s]
  rw [DirichletCharacter.LFunction_eq_LSeries χ hs_re]
  have hsum : LSeriesSummable (fun n ↦ χ n) s :=
    DirichletCharacter.LSeriesSummable_of_one_lt_re χ hs_re
  have h1sum : Summable (fun b : ℕ ↦ LSeries.term (fun n ↦ χ n) s (b + 1)) :=
    hsum.comp_injective (add_left_injective 1)
  have hsplit1 : (∑' n : ℕ, LSeries.term (fun n ↦ χ n) s n) =
      LSeries.term (fun n ↦ χ n) s 0 +
        LSeries.term (fun n ↦ χ n) s 1 +
          ∑' k : ℕ, LSeries.term (fun n ↦ χ n) s (k + 2) := by
    rw [hsum.tsum_eq_zero_add, h1sum.tsum_eq_zero_add]
    ring_nf
  have h0 : LSeries.term (fun n ↦ χ n) s 0 = 0 := by simp [LSeries.term]
  have h1 : LSeries.term (fun n ↦ χ n) s 1 = 1 := by simp
  change 2 - Real.pi ^ 2 / 6 ≤ (∑' n : ℕ, LSeries.term (fun n ↦ χ n) s n).re
  rw [hsplit1, h0, h1, zero_add]
  have hre : (1 + ∑' k : ℕ, LSeries.term (fun n ↦ χ n) s (k + 2)).re =
      1 + (∑' k : ℕ, LSeries.term (fun n ↦ χ n) s (k + 2)).re := by simp
  rw [hre]
  have htail_norm : ‖∑' k : ℕ, LSeries.term (fun n ↦ χ n) s (k + 2)‖ ≤ Real.pi ^ 2 / 6 - 1 := by
    have hle : ∀ k : ℕ,
        ‖LSeries.term (fun n ↦ χ n) s (k + 2)‖ ≤ (1 : ℝ) / ((k + 2 : ℕ) : ℝ) ^ 2 := by
      intro k
      rw [LSeries.term_of_ne_zero (by omega : k + 2 ≠ 0), norm_div,
        Complex.norm_natCast_cpow_of_pos (by omega : 0 < k + 2)]
      have hre2 : s.re = 2 := by simp [s]
      rw [hre2]
      have hχ1 : ‖χ ((k + 2 : ℕ) : ZMod q)‖ ≤ 1 := norm_char_le_one χ _
      refine (div_le_div_of_nonneg_right hχ1 (by positivity)).trans ?_
      norm_cast
    have hsn : Summable (fun k : ℕ ↦ ‖LSeries.term (fun n ↦ χ n) s (k + 2)‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle summable_inv_nat_sq_sub_one
    have hzeta_split : (∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 2) =
        (1 : ℝ) / (0 : ℝ) ^ 2 + (1 : ℝ) / (1 : ℝ) ^ 2 +
          ∑' k : ℕ, (1 : ℝ) / ((k + 2 : ℕ) : ℝ) ^ 2 := by
      have hz := hasSum_zeta_two.summable
      have hz1 : Summable (fun b : ℕ ↦ (1 : ℝ) / ((b + 1 : ℕ) : ℝ) ^ 2) :=
        hz.comp_injective (add_left_injective 1)
      rw [hz.tsum_eq_zero_add, hz1.tsum_eq_zero_add]
      simp [one_div, add_assoc]
    have hzeta_tail : (∑' k : ℕ, (1 : ℝ) / ((k + 2 : ℕ) : ℝ) ^ 2) = Real.pi ^ 2 / 6 - 1 := by
      rw [hasSum_zeta_two.tsum_eq] at hzeta_split
      norm_num at hzeta_split
      have hzeta_inv : (∑' k : ℕ, (((k : ℝ) + 2) ^ 2)⁻¹) = Real.pi ^ 2 / 6 - 1 := by linarith
      simpa only [one_div, Nat.cast_add, Nat.cast_ofNat] using hzeta_inv
    calc ‖∑' k : ℕ, LSeries.term (fun n ↦ χ n) s (k + 2)‖
        ≤ ∑' k : ℕ, ‖LSeries.term (fun n ↦ χ n) s (k + 2)‖ := norm_tsum_le_tsum_norm hsn
      _ ≤ ∑' k : ℕ, (1 : ℝ) / ((k + 2 : ℕ) : ℝ) ^ 2 :=
          hsn.tsum_le_tsum hle summable_inv_nat_sq_sub_one
      _ = Real.pi ^ 2 / 6 - 1 := hzeta_tail
  have habs_re := Complex.abs_re_le_norm (∑' k : ℕ, LSeries.term (fun n ↦ χ n) s (k + 2))
  have hneg := (abs_le.mp (habs_re.trans htail_norm)).1
  linarith

lemma re_LFunction_two_add_pos {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ) :
    0 < (DirichletCharacter.LFunction χ (2 + (t : ℂ) * I)).re := by
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have hpi0 : 0 < Real.pi := Real.pi_pos
  have h2 : 0 < 2 - Real.pi ^ 2 / 6 := by nlinarith
  exact h2.trans_le (re_LFunction_two_add_ge χ t)

lemma norm_LFunction_inv_le_of_two_le_re {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {w : ℂ} (hw : 2 ≤ w.re) :
    ‖DirichletCharacter.LFunction χ w‖⁻¹ ≤ 2 := by
  have hw1 : 1 < w.re := by linarith
  let fχ : ArithmeticFunction ℂ :=
    ⟨fun n ↦ if n = 0 then 0 else χ n, by simp⟩
  let gχ : ArithmeticFunction ℂ :=
    ⟨fun n ↦ (ArithmeticFunction.moebius n : ℂ) * χ n, by simp⟩
  have hmul_one : fχ * gχ = (1 : ArithmeticFunction ℂ) := by
    ext n
    cases n with
    | zero => simp
    | succ k =>
      have hn : k + 1 ≠ 0 := Nat.succ_ne_zero k
      rw [ArithmeticFunction.mul_apply]
      have hconv : (∑ x ∈ (k + 1).divisorsAntidiagonal, fχ x.1 * gχ x.2) =
          (∑ x ∈ (k + 1).divisorsAntidiagonal, (ArithmeticFunction.moebius x.2 : ℂ)) *
            χ ((k + 1 : ℕ) : ZMod q) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hx' := Nat.mem_divisorsAntidiagonal.mp hx
        have hx1 : x.1 ≠ 0 := by
          intro h0
          rw [h0, zero_mul] at hx'
          exact hn hx'.1.symm
        have hmul_eq : χ (x.1 : ZMod q) * χ (x.2 : ZMod q) = χ ((k + 1 : ℕ) : ZMod q) := by
          have hnat : x.1 * x.2 = k + 1 := hx'.1
          have hz : (x.1 : ZMod q) * (x.2 : ZMod q) = ((k + 1 : ℕ) : ZMod q) := by
            simpa [Nat.cast_mul] using congrArg (Nat.cast : ℕ → ZMod q) hnat
          rw [← map_mul, hz]
        simp only [fχ, gχ, ArithmeticFunction.coe_mk]
        split_ifs with h0
        · exact absurd h0 hx1
        · linear_combination (ArithmeticFunction.moebius x.2 : ℂ) * hmul_eq
      rw [hconv]
      have hswap : (∑ x ∈ (k + 1).divisorsAntidiagonal, (ArithmeticFunction.moebius x.2 : ℂ)) =
          ∑ d ∈ (k + 1).divisors, (ArithmeticFunction.moebius d : ℂ) := by
        rw [← Nat.sum_divisorsAntidiagonal' (fun _ y ↦ (ArithmeticFunction.moebius y : ℂ))]
      have hmob : (∑ d ∈ (k + 1).divisors, ArithmeticFunction.moebius d) =
          if k + 1 = 1 then 1 else 0 := by
        have hm := congrArg (fun f : ArithmeticFunction ℤ ↦ f (k + 1))
          ArithmeticFunction.moebius_mul_coe_zeta
        rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply] at hm
        have hsum_eq : (∑ x ∈ (k + 1).divisorsAntidiagonal,
            ArithmeticFunction.moebius x.1 * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) x.2) =
            ∑ d ∈ (k + 1).divisors, ArithmeticFunction.moebius d := by
          have h1 : ∀ x ∈ (k + 1).divisorsAntidiagonal,
              ArithmeticFunction.moebius x.1 * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) x.2 =
                ArithmeticFunction.moebius x.1 := by
            intro x hx
            have hx' := Nat.mem_divisorsAntidiagonal.mp hx
            have hx2 : x.2 ≠ 0 := by
              intro h0
              rw [h0, mul_zero] at hx'
              exact hn hx'.1.symm
            simp [ArithmeticFunction.zeta_apply, hx2]
          rw [Finset.sum_congr rfl h1]
          exact Nat.sum_divisorsAntidiagonal (fun d _ ↦ ArithmeticFunction.moebius d)
        rw [hsum_eq] at hm
        exact hm
      have hmobC : (∑ d ∈ (k + 1).divisors, (ArithmeticFunction.moebius d : ℂ)) =
          if k + 1 = 1 then 1 else 0 := by
        have := congrArg (Int.cast : ℤ → ℂ) hmob
        push_cast at this
        simpa using this
      rw [hswap, hmobC]
      by_cases hk1 : k + 1 = 1
      · have hk0 : k = 0 := by omega
        subst hk0
        simp
      · simp only [hk1, ↓reduceIte, zero_mul]
        exact (ArithmeticFunction.one_apply_ne hk1).symm
  have hf_sum : LSeriesSummable (fun n ↦ fχ n) w := by
    have hs := DirichletCharacter.LSeriesSummable_of_one_lt_re χ hw1
    refine hs.congr fun n ↦ ?_
    cases n with
    | zero => simp [LSeries.term]
    | succ k => simp [fχ]
  have hg_norm : ∀ n : ℕ, ‖LSeries.term (fun n ↦ gχ n) w n‖ ≤ (1 : ℝ) / (n : ℝ) ^ 2 := by
    intro n
    cases n with
    | zero => simp [LSeries.term]
    | succ k =>
      rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero k), norm_div,
        Complex.norm_natCast_cpow_of_pos (Nat.succ_pos k), Nat.succ_eq_add_one]
      have hmob_le : ‖(ArithmeticFunction.moebius (k + 1) : ℂ)‖ ≤ 1 := by
        rw [ArithmeticFunction.moebius]
        dsimp only [ArithmeticFunction.coe_mk]
        split_ifs <;> simp
      have hg_le : ‖gχ (k + 1)‖ ≤ 1 := by
        simp only [gχ, ArithmeticFunction.coe_mk, norm_mul, Nat.cast_add, Nat.cast_one]
        calc ‖(ArithmeticFunction.moebius (k + 1) : ℂ)‖ * ‖χ ((k : ZMod q) + 1)‖
            ≤ 1 * 1 := mul_le_mul hmob_le (norm_char_le_one χ _) (norm_nonneg _) zero_le_one
          _ = 1 := mul_one 1
      have hrpow : ((k + 1 : ℕ) : ℝ) ^ (2 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ w.re :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.succ_pos k) hw
      calc ‖gχ (k + 1)‖ / ((k + 1 : ℕ) : ℝ) ^ w.re
          ≤ 1 / ((k + 1 : ℕ) : ℝ) ^ w.re := div_le_div_of_nonneg_right hg_le (by positivity)
        _ ≤ 1 / ((k + 1 : ℕ) : ℝ) ^ (2 : ℝ) :=
            div_le_div_of_nonneg_left zero_le_one (by positivity) hrpow
        _ = (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 := by norm_cast
  have hg_sum : LSeriesSummable (fun n ↦ gχ n) w := by
    rw [LSeriesSummable]
    exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hg_norm hasSum_zeta_two.summable |>.of_norm
  have hprod_eq := ArithmeticFunction.LSeries_mul' hf_sum hg_sum
  have h1_series : LSeries (fun n ↦ ((1 : ArithmeticFunction ℂ) n)) w = 1 := by
    rw [LSeries]
    calc ∑' n : ℕ, LSeries.term (fun n ↦ ((1 : ArithmeticFunction ℂ) n)) w n
        = LSeries.term (fun n ↦ ((1 : ArithmeticFunction ℂ) n)) w 1 := by
          refine tsum_eq_single 1 fun n hn ↦ ?_
          cases n with
          | zero => simp [LSeries.term]
          | succ m =>
            rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero m),
              ArithmeticFunction.one_apply_ne hn, zero_div]
      _ = 1 := by simp [ArithmeticFunction.one_apply]
  rw [hmul_one, h1_series] at hprod_eq
  have hf_eq : LSeries (fun n ↦ fχ n) w = DirichletCharacter.LFunction χ w := by
    rw [DirichletCharacter.LFunction_eq_LSeries χ hw1]
    refine tsum_congr fun n ↦ ?_
    cases n with
    | zero => simp [LSeries.term]
    | succ k => simp [fχ]
  rw [hf_eq] at hprod_eq
  have hinv : (DirichletCharacter.LFunction χ w)⁻¹ = LSeries (fun n ↦ gχ n) w := by
    have hL_ne : DirichletCharacter.LFunction χ w ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hprod_eq
      exact one_ne_zero hprod_eq
    field_simp [hL_ne]
    exact hprod_eq
  rw [← norm_inv, hinv]
  have hsn : Summable (fun n : ℕ ↦ ‖LSeries.term (fun n ↦ gχ n) w n‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hg_norm hasSum_zeta_two.summable
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have hpi0 : 0 < Real.pi := Real.pi_pos
  calc ‖∑' n : ℕ, LSeries.term (fun n ↦ gχ n) w n‖
      ≤ ∑' n : ℕ, ‖LSeries.term (fun n ↦ gχ n) w n‖ := norm_tsum_le_tsum_norm hsn
    _ ≤ ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 2 := hsn.tsum_le_tsum hg_norm hasSum_zeta_two.summable
    _ = Real.pi ^ 2 / 6 := hasSum_zeta_two.tsum_eq
    _ ≤ 2 := by nlinarith

private lemma criticalStrip_unit_mem_closedBall (T : ℝ) {ρ : ℂ}
    (hre0 : 0 < ρ.re) (hre1 : ρ.re < 1) (him0 : T ≤ ρ.im) (him1 : ρ.im ≤ T + 1) :
    ρ ∈ Metric.closedBall ((2 : ℂ) + (T + 1 / 2 : ℝ) * I) (9 / 4) := by
  rw [Metric.mem_closedBall, dist_eq_norm]
  have hre : (ρ - ((2 : ℂ) + (T + 1 / 2 : ℝ) * I)).re ^ 2 ≤ 4 := by
    have : (ρ - ((2 : ℂ) + (T + 1 / 2 : ℝ) * I)).re = ρ.re - 2 := by simp
    rw [this]
    nlinarith
  have him : (ρ - ((2 : ℂ) + (T + 1 / 2 : ℝ) * I)).im ^ 2 ≤ 1 / 4 := by
    have : (ρ - ((2 : ℂ) + (T + 1 / 2 : ℝ) * I)).im = ρ.im - (T + 1 / 2) := by simp
    rw [this]
    nlinarith
  rw [Complex.norm_eq_sqrt_sq_add_sq]
  refine Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩

noncomputable def jensenUnitZeroDensityConst : ℝ :=
  12 / Real.log (10 / 9)

lemma jensenUnitZeroDensityConst_pos : 0 < jensenUnitZeroDensityConst := by
  rw [jensenUnitZeroDensityConst]
  exact div_pos (by norm_num) (Real.log_pos (by norm_num))

theorem zeroCount_LFunction_unit_interval_le {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (T : ℝ) :
    (zeroCount (DirichletCharacter.LFunction χ) ((2 : ℂ) + (T + 1 / 2 : ℝ) * I) (9 / 4) : ℝ) ≤
      jensenUnitZeroDensityConst * Real.log ((q : ℝ) * (|T| + 2)) := by
  let z₀ : ℂ := (2 : ℂ) + (T + 1 / 2 : ℝ) * I
  let M : ℝ := 343 * (q : ℝ) ^ 2 * (|T| + 2) ^ 2
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hM0 : 0 < M := by positivity
  have hana : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ) (Metric.closedBall z₀ (5 / 2)) :=
    ((differentiable_LFunction_of_ne_one hχ).differentiableOn.analyticOnNhd isOpen_univ).mono
      (Set.subset_univ _)
  have hz₀_re : 2 ≤ z₀.re := by simp [z₀]
  have hinv_le : ‖DirichletCharacter.LFunction χ z₀‖⁻¹ ≤ 2 :=
    norm_LFunction_inv_le_of_two_le_re χ hz₀_re
  have hz₀_norm : 1 / 2 ≤ ‖DirichletCharacter.LFunction χ z₀‖ := by
    have hpos : 0 < ‖DirichletCharacter.LFunction χ z₀‖ := by
      by_contra hle
      have h0 : ‖DirichletCharacter.LFunction χ z₀‖ = 0 :=
        le_antisymm (not_lt.mp hle) (norm_nonneg _)
      exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ)
        (by linarith) (norm_eq_zero.mp h0)
    exact inv_anti₀ (inv_pos.mpr hpos) hinv_le |> fun h ↦ by simpa using h
  have hz₀_ne : DirichletCharacter.LFunction χ z₀ ≠ 0 := by
    intro h0
    simp only [h0, norm_zero] at hz₀_norm
    linarith
  have hsphere : ∀ z ∈ Metric.sphere z₀ (5 / 2),
      ‖DirichletCharacter.LFunction χ z‖ ≤ M := by
    intro z hz
    have hdist : ‖z - z₀‖ = 5 / 2 := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
    have hre_lo : -(1 / 2 : ℝ) ≤ z.re := by
      have : |z.re - z₀.re| ≤ ‖z - z₀‖ := by
        simpa [Complex.sub_re] using Complex.abs_re_le_norm (z - z₀)
      have hz0r : z₀.re = 2 := by simp [z₀]
      linarith [(abs_le.mp (this.trans_eq hdist)).1]
    have him_bd : |z.im| ≤ |T| + 3 := by
      have h1 : |z.im - z₀.im| ≤ 5 / 2 := by
        simpa [Complex.sub_im] using (Complex.abs_im_le_norm (z - z₀)).trans_eq hdist
      have hz0i : z₀.im = T + 1 / 2 := by simp [z₀]
      rw [hz0i] at h1
      have := abs_le.mp h1
      rw [abs_le]
      exact ⟨by linarith [neg_le_abs T], by linarith [le_abs_self T]⟩
    by_cases hre2 : z.re ≤ 2
    · have hstrip := norm_LFunction_strip_poly_le hχ hre_lo hre2
      have hq_sq : (q : ℝ) + 48 * (q : ℝ) ^ 2 ≤ 49 * (q : ℝ) ^ 2 := by nlinarith
      have him_sq : (|z.im| + 2) ^ 2 ≤ 7 * (|T| + 2) ^ 2 := by
        have hlin : |z.im| + 2 ≤ 5 / 2 * (|T| + 2) := by
          have : 0 ≤ |T| := abs_nonneg T
          linarith
        calc (|z.im| + 2) ^ 2 ≤ (5 / 2 * (|T| + 2)) ^ 2 := pow_le_pow_left₀ (by positivity) hlin 2
          _ = 25 / 4 * (|T| + 2) ^ 2 := by ring
          _ ≤ 7 * (|T| + 2) ^ 2 := by nlinarith
      calc ‖DirichletCharacter.LFunction χ z‖
          ≤ ((q : ℝ) + 48 * (q : ℝ) ^ 2) * (|z.im| + 2) ^ 2 := hstrip
        _ ≤ (49 * (q : ℝ) ^ 2) * (7 * (|T| + 2) ^ 2) := by gcongr
        _ = M := by simp only [M]; ring
    · have h2le : 2 ≤ z.re := (not_le.mp hre2).le
      have hq_sq : (1 : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith
      have hT_sq : (4 : ℝ) ≤ (|T| + 2) ^ 2 := by nlinarith [abs_nonneg T]
      calc ‖DirichletCharacter.LFunction χ z‖ ≤ 2 := norm_LFunction_le_two_of_two_le_re χ h2le
        _ ≤ M := by
          change 2 ≤ 343 * (q : ℝ) ^ 2 * (|T| + 2) ^ 2
          nlinarith
  have hj := zeroCount_le_sub_log_div_log (f := DirichletCharacter.LFunction χ)
    (by norm_num : (0 : ℝ) < 9 / 4) (by norm_num : (9 / 4 : ℝ) < 5 / 2) hM0 hana hz₀_ne hsphere
  have hdiv : (5 / 2 : ℝ) / (9 / 4) = 10 / 9 := by norm_num
  rw [hdiv] at hj
  have hlog_pos : 0 < Real.log (10 / 9) := Real.log_pos (by norm_num)
  have hlog_inv : -Real.log ‖DirichletCharacter.LFunction χ z₀‖ ≤ Real.log 2 := by
    have : Real.log (1 / 2 : ℝ) ≤ Real.log ‖DirichletCharacter.LFunction χ z₀‖ :=
      Real.log_le_log (by norm_num) hz₀_norm
    rw [one_div, Real.log_inv] at this
    linarith
  have hlog_M : Real.log M ≤ Real.log (343 : ℝ) + 2 * Real.log ((q : ℝ) * (|T| + 2)) := by
    have hM_eq : M = 343 * ((q : ℝ) * (|T| + 2)) ^ 2 := by simp only [M]; ring
    rw [hM_eq, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    norm_num
  have harg_ge2 : 2 ≤ (q : ℝ) * (|T| + 2) := by
    have : 2 ≤ |T| + 2 := by linarith [abs_nonneg T]
    nlinarith
  have hlog2_le : Real.log 2 ≤ Real.log ((q : ℝ) * (|T| + 2)) :=
    Real.log_le_log (by norm_num) harg_ge2
  have h686 : Real.log (343 : ℝ) + Real.log 2 ≤ 10 * Real.log ((q : ℝ) * (|T| + 2)) := by
    have : (343 : ℝ) * 2 ≤ (2 : ℝ) ^ 10 := by norm_num
    calc Real.log 343 + Real.log 2 = Real.log (343 * 2) := (Real.log_mul (by norm_num) (by norm_num)).symm
      _ ≤ Real.log ((2 : ℝ) ^ 10) := Real.log_le_log (by norm_num) this
      _ = 10 * Real.log 2 := by rw [Real.log_pow]; norm_num
      _ ≤ 10 * Real.log ((q : ℝ) * (|T| + 2)) := by linarith
  have hnum : Real.log M - Real.log ‖DirichletCharacter.LFunction χ z₀‖ ≤
      12 * Real.log ((q : ℝ) * (|T| + 2)) := by
    linarith
  calc (zeroCount (DirichletCharacter.LFunction χ) z₀ (9 / 4) : ℝ)
      ≤ (Real.log M - Real.log ‖DirichletCharacter.LFunction χ z₀‖) / Real.log (10 / 9) := hj
    _ ≤ (12 * Real.log ((q : ℝ) * (|T| + 2))) / Real.log (10 / 9) :=
        div_le_div_of_nonneg_right hnum hlog_pos.le
    _ = jensenUnitZeroDensityConst * Real.log ((q : ℝ) * (|T| + 2)) := by
        rw [jensenUnitZeroDensityConst]; ring

theorem finset_card_zeros_unit_interval_le {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (T : ℝ) {S : Finset ℂ}
    (hS : ∀ ρ ∈ S, 0 < ρ.re ∧ ρ.re < 1 ∧ T ≤ ρ.im ∧ ρ.im ≤ T + 1 ∧
      DirichletCharacter.LFunction χ ρ = 0) :
    (S.card : ℝ) ≤ jensenUnitZeroDensityConst * Real.log ((q : ℝ) * (|T| + 2)) := by
  let z₀ : ℂ := (2 : ℂ) + (T + 1 / 2 : ℝ) * I
  have hle_count : (S.card : ℝ) ≤ (zeroCount (DirichletCharacter.LFunction χ) z₀ (9 / 4) : ℝ) := by
    have hana : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ) (Metric.closedBall z₀ (9 / 4)) :=
      ((differentiable_LFunction_of_ne_one hχ).differentiableOn.analyticOnNhd isOpen_univ).mono
        (Set.subset_univ _)
    have hz₀_ne : DirichletCharacter.LFunction χ z₀ ≠ 0 :=
      DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) (by simp [z₀])
    have hS' : ∀ ρ ∈ S, ρ ∈ Metric.closedBall z₀ (9 / 4) ∧ DirichletCharacter.LFunction χ ρ = 0 := by
      intro ρ hρ
      rcases hS ρ hρ with ⟨h0, h1, ht0, ht1, hL0⟩
      exact ⟨criticalStrip_unit_mem_closedBall T h0 h1 ht0 ht1, hL0⟩
    exact_mod_cast finset_card_le_zeroCount (f := DirichletCharacter.LFunction χ)
      (by norm_num : (0 : ℝ) ≤ 9 / 4) hana hz₀_ne hS'
  exact hle_count.trans (zeroCount_LFunction_unit_interval_le hχ T)

end LocalJensenBounds

section ZeroCountingAndRiemannVonMangoldt

def criticalStripZeroSetInRect {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (t₁ t₂ : ℝ) : Set ℂ :=
  {ρ : ℂ | 0 < ρ.re ∧ ρ.re < 1 ∧ t₁ ≤ ρ.im ∧ ρ.im ≤ t₂ ∧ DirichletCharacter.LFunction χ ρ = 0}

lemma criticalStripZeroSetInUnit_finite {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (T : ℝ) :
    (criticalStripZeroSetInRect χ T (T + 1)).Finite := by
  let z₀ : ℂ := (2 : ℂ) + (T + 1 / 2 : ℝ) * I
  by_cases hχ : χ = 1
  · subst hχ
    have hana : AnalyticOnNhd ℂ (DirichletCharacter.LFunctionTrivChar₁ q)
        (Metric.closedBall z₀ (9 / 4)) :=
      ((DirichletCharacter.differentiable_LFunctionTrivChar₁ q).differentiableOn.analyticOnNhd
        isOpen_univ).mono (Set.subset_univ _)
    have hz₀_ne1 : z₀ ≠ 1 := by
      intro h
      have := congrArg Complex.re h
      simp [z₀] at this
    have hL_ne : DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q) z₀ ≠ 0 := by
      intro h0
      have hinv := norm_LFunction_inv_le_of_two_le_re (1 : DirichletCharacter ℂ q)
        (by simp [z₀] : (2 : ℝ) ≤ z₀.re)
      have hz := norm_LFunction_le_two_of_two_le_re (1 : DirichletCharacter ℂ q)
        (by simp [z₀] : (2 : ℝ) ≤ z₀.re)
      have : 0 < ‖DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q) z₀‖ := by
        have := re_LFunction_two_add_pos (1 : DirichletCharacter ℂ q) (T + 1 / 2)
        have hz_eq : z₀ = 2 + ((T + 1 / 2 : ℝ) : ℂ) * I := rfl
        rw [← hz_eq] at this
        exact lt_of_lt_of_le this (Complex.re_le_norm _)
      simp [h0] at this
    have hz₀_ne : DirichletCharacter.LFunctionTrivChar₁ q z₀ ≠ 0 := by
      rw [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hz₀_ne1]
      exact mul_ne_zero (sub_ne_zero.mpr hz₀_ne1) hL_ne
    have hsub : criticalStripZeroSetInRect (1 : DirichletCharacter ℂ q) T (T + 1) ⊆
        zeroSet (DirichletCharacter.LFunctionTrivChar₁ q) z₀ (9 / 4) := by
      intro ρ ⟨h0, h1, ht0, ht1, hL0⟩
      have hρ1 : ρ ≠ 1 := fun h ↦ by simp [h] at h1
      refine ⟨criticalStrip_unit_mem_closedBall T h0 h1 ht0 ht1, ?_⟩
      rw [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hρ1]
      change (ρ - 1) * DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q) ρ = 0
      rw [hL0, mul_zero]
    exact (zeroSet_finite (by norm_num : (0 : ℝ) ≤ 9 / 4) hana hz₀_ne).subset hsub
  · have hana : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ) (Metric.closedBall z₀ (9 / 4)) :=
      ((differentiable_LFunction_of_ne_one hχ).differentiableOn.analyticOnNhd isOpen_univ).mono
        (Set.subset_univ _)
    have hz₀_ne : DirichletCharacter.LFunction χ z₀ ≠ 0 :=
      DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) (by simp [z₀])
    have hsub : criticalStripZeroSetInRect χ T (T + 1) ⊆
        zeroSet (DirichletCharacter.LFunction χ) z₀ (9 / 4) := by
      intro ρ ⟨h0, h1, ht0, ht1, hL0⟩
      exact ⟨criticalStrip_unit_mem_closedBall T h0 h1 ht0 ht1, hL0⟩
    exact (zeroSet_finite (by norm_num : (0 : ℝ) ≤ 9 / 4) hana hz₀_ne).subset hsub

lemma criticalStripZeroSetInRect_finite {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (t₁ t₂ : ℝ) :
    (criticalStripZeroSetInRect χ t₁ t₂).Finite := by
  let N : ℕ := Nat.ceil (t₂ - t₁) + 1
  have hcov : criticalStripZeroSetInRect χ t₁ t₂ ⊆
      ⋃ k ∈ Finset.range N, criticalStripZeroSetInRect χ (t₁ + k) (t₁ + k + 1) := by
    intro ρ ⟨h0, h1, ht0, ht1, hL0⟩
    let k : ℕ := Nat.floor (ρ.im - t₁)
    have hk_le : (k : ℝ) ≤ ρ.im - t₁ := Nat.floor_le (by linarith)
    have hlt_k : ρ.im - t₁ < (k : ℝ) + 1 := Nat.lt_floor_add_one (ρ.im - t₁)
    have hk_lt_N : k < N := by
      have hceil : t₂ - t₁ ≤ Nat.ceil (t₂ - t₁) := Nat.le_ceil _
      have hlt_real : (k : ℝ) < (N : ℝ) := by
        simp only [N, Nat.cast_add, Nat.cast_one]
        linarith
      exact Nat.cast_lt.mp hlt_real
    refine Set.mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr hk_lt_N, ?_⟩
    exact ⟨h0, h1, by linarith, by linarith, hL0⟩
  exact ((Finset.finite_toSet (Finset.range N)).biUnion
    fun k _ ↦ criticalStripZeroSetInUnit_finite χ (t₁ + k)).subset hcov

noncomputable def criticalStripZeroFinset {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (t₁ t₂ : ℝ) : Finset ℂ :=
  (criticalStripZeroSetInRect_finite χ t₁ t₂).toFinset

@[simp]
lemma mem_criticalStripZeroFinset {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {t₁ t₂ : ℝ} {ρ : ℂ} :
    ρ ∈ criticalStripZeroFinset χ t₁ t₂ ↔
      0 < ρ.re ∧ ρ.re < 1 ∧ t₁ ≤ ρ.im ∧ ρ.im ≤ t₂ ∧ DirichletCharacter.LFunction χ ρ = 0 := by
  simp [criticalStripZeroFinset, criticalStripZeroSetInRect]

noncomputable def zeroCountL {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ) : ℕ :=
  ∑ ρ ∈ criticalStripZeroFinset χ (-T) T, analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ

noncomputable def zeroCountHalfL {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ) : ℕ :=
  ∑ ρ ∈ criticalStripZeroFinset χ 0 T, analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ

noncomputable def zeroCountRealStripL {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) : ℕ :=
  ∑ ρ ∈ criticalStripZeroFinset χ 0 0, analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ

lemma zeroCountL_of_neg {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {T : ℝ} (hT : T < 0) :
    zeroCountL χ T = 0 := by
  have hemp : criticalStripZeroFinset χ (-T) T = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro ρ hρ
    rw [mem_criticalStripZeroFinset] at hρ
    linarith
  simp [zeroCountL, hemp]

lemma zeroCountHalfL_of_neg {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {T : ℝ} (hT : T < 0) :
    zeroCountHalfL χ T = 0 := by
  have hemp : criticalStripZeroFinset χ 0 T = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro ρ hρ
    rw [mem_criticalStripZeroFinset] at hρ
    linarith
  simp [zeroCountHalfL, hemp]

lemma zeroCountL_mono {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {T₁ T₂ : ℝ}
    (hT : T₁ ≤ T₂) : zeroCountL χ T₁ ≤ zeroCountL χ T₂ := by
  refine Finset.sum_le_sum_of_subset fun ρ hρ ↦ ?_
  rw [mem_criticalStripZeroFinset] at hρ ⊢
  exact ⟨hρ.1, hρ.2.1, by linarith, by linarith, hρ.2.2.2.2⟩

lemma zeroCountHalfL_mono {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {T₁ T₂ : ℝ}
    (hT : T₁ ≤ T₂) : zeroCountHalfL χ T₁ ≤ zeroCountHalfL χ T₂ := by
  refine Finset.sum_le_sum_of_subset fun ρ hρ ↦ ?_
  rw [mem_criticalStripZeroFinset] at hρ ⊢
  exact ⟨hρ.1, hρ.2.1, hρ.2.2.1, by linarith, hρ.2.2.2.2⟩

theorem zeroCountL_star_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ) :
    zeroCountL (star χ) T = zeroCountL χ T := by
  rw [zeroCountL, zeroCountL]
  refine Finset.sum_bij (fun ρ _ ↦ conj ρ) ?_ ?_ ?_ ?_
  · intro ρ hρ
    rw [mem_criticalStripZeroFinset] at hρ ⊢
    refine ⟨by simpa using hρ.1, by simpa using hρ.2.1, ?_, ?_, ?_⟩
    · simp; linarith
    · simp; linarith
    · have hne1 : ρ ≠ 1 := fun h ↦ by simp [h] at hρ
      have hconj := LFunction_star_conj_of_ne_one (star χ) (Or.inr hne1)
      simp only [star_star] at hconj
      rw [hconj, hρ.2.2.2.2, map_zero]
  · intro ρ₁ _ ρ₂ _ h
    simpa using congrArg conj h
  · intro σ hσ
    rw [mem_criticalStripZeroFinset] at hσ
    refine ⟨conj σ, ?_, by simp⟩
    rw [mem_criticalStripZeroFinset]
    refine ⟨by simpa using hσ.1, by simpa using hσ.2.1, ?_, ?_, ?_⟩
    · simp; linarith
    · simp; linarith
    · have hne1 : σ ≠ 1 := fun h ↦ by simp [h] at hσ
      rw [LFunction_star_conj_of_ne_one χ (Or.inr hne1), hσ.2.2.2.2, map_zero]
  · intro ρ hρ
    rw [mem_criticalStripZeroFinset] at hρ
    have hne1 : ρ ≠ 1 := fun h ↦ by simp [h] at hρ
    have hord := analyticOrderNatAt_LFunction_star_conj (star χ) (Or.inr hne1)
    simp only [star_star] at hord
    exact hord.symm

theorem zeroCountL_add_real_eq_half_add_half_star {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {T : ℝ} (hT : 0 ≤ T) :
    zeroCountL χ T + zeroCountRealStripL χ =
      zeroCountHalfL χ T + zeroCountHalfL (star χ) T := by
  let S := criticalStripZeroFinset χ (-T) T
  let S_hi := criticalStripZeroFinset χ 0 T
  let S_lo := criticalStripZeroFinset χ (-T) 0
  have hunion : S = S_hi ∪ S_lo := by
    ext ρ
    simp only [S, S_hi, S_lo, Finset.mem_union, mem_criticalStripZeroFinset]
    constructor
    · rintro ⟨h0, h1, hlo, hhi, hL⟩
      by_cases h0im : 0 ≤ ρ.im
      · exact Or.inl ⟨h0, h1, h0im, hhi, hL⟩
      · exact Or.inr ⟨h0, h1, hlo, (not_le.mp h0im).le, hL⟩
    · rintro (⟨h0, h1, h0im, hhi, hL⟩ | ⟨h0, h1, hlo, h0im, hL⟩)
      · exact ⟨h0, h1, by linarith, hhi, hL⟩
      · exact ⟨h0, h1, hlo, by linarith, hL⟩
  have hinter : S_hi ∩ S_lo = criticalStripZeroFinset χ 0 0 := by
    ext ρ
    simp only [S_hi, S_lo, Finset.mem_inter, mem_criticalStripZeroFinset]
    constructor
    · rintro ⟨⟨h0, h1, him1, _, hL⟩, ⟨_, _, _, him2, _⟩⟩
      exact ⟨h0, h1, him1, him2, hL⟩
    · rintro ⟨h0, h1, him1, him2, hL⟩
      exact ⟨⟨h0, h1, him1, by linarith, hL⟩, ⟨h0, h1, by linarith, him2, hL⟩⟩
  have hS_lo : ∑ ρ ∈ S_lo, analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ =
      zeroCountHalfL (star χ) T := by
    rw [zeroCountHalfL]
    refine Finset.sum_bij (fun ρ _ ↦ conj ρ) ?_ ?_ ?_ ?_
    · intro ρ hρ
      rw [mem_criticalStripZeroFinset] at hρ ⊢
      have hne1 : ρ ≠ 1 := fun h ↦ by simp [h] at hρ
      refine ⟨by simpa using hρ.1, by simpa using hρ.2.1, ?_, ?_, ?_⟩
      · simp; linarith
      · simp; linarith
      · rw [LFunction_star_conj_of_ne_one χ (Or.inr hne1), hρ.2.2.2.2, map_zero]
    · intro ρ₁ _ ρ₂ _ h
      simpa using congrArg conj h
    · intro σ hσ
      rw [mem_criticalStripZeroFinset] at hσ
      have hne1 : σ ≠ 1 := fun h ↦ by simp [h] at hσ
      refine ⟨conj σ, ?_, by simp⟩
      rw [mem_criticalStripZeroFinset]
      refine ⟨by simpa using hσ.1, by simpa using hσ.2.1, ?_, ?_, ?_⟩
      · simp; linarith
      · simp; linarith
      · have hconj := LFunction_star_conj_of_ne_one (star χ) (Or.inr hne1)
        simp only [star_star] at hconj
        rw [hconj, hσ.2.2.2.2, map_zero]
    · intro ρ hρ
      rw [mem_criticalStripZeroFinset] at hρ
      have hne1 : ρ ≠ 1 := fun h ↦ by simp [h] at hρ
      exact (analyticOrderNatAt_LFunction_star_conj χ (Or.inr hne1)).symm
  have hsum_ui := Finset.sum_union_inter (f := fun ρ ↦ analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ)
    (s₁ := S_hi) (s₂ := S_lo)
  rw [← hunion, hinter] at hsum_ui
  change zeroCountL χ T + zeroCountRealStripL χ =
    zeroCountHalfL χ T + ∑ ρ ∈ S_lo, analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ at hsum_ui
  rw [hS_lo] at hsum_ui
  exact hsum_ui

private lemma sum_order_in_unit_le_zeroCount {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (T : ℝ) :
    ∑ ρ ∈ criticalStripZeroFinset χ T (T + 1),
        analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ ≤
      zeroCount (DirichletCharacter.LFunction χ) ((2 : ℂ) + (T + 1 / 2 : ℝ) * I) (9 / 4) := by
  let z₀ : ℂ := (2 : ℂ) + (T + 1 / 2 : ℝ) * I
  have hana : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ) (Metric.closedBall z₀ (9 / 4)) :=
    ((differentiable_LFunction_of_ne_one hχ).differentiableOn.analyticOnNhd isOpen_univ).mono
      (Set.subset_univ _)
  have hz₀_ne : DirichletCharacter.LFunction χ z₀ ≠ 0 :=
    DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) (by simp [z₀])
  have hfin : (zeroSet (DirichletCharacter.LFunction χ) z₀ (9 / 4)).Finite :=
    zeroSet_finite (by norm_num : (0 : ℝ) ≤ 9 / 4) hana hz₀_ne
  let Z : Finset ℂ := hfin.toFinset
  have hZ : (Z : Set ℂ) = zeroSet (DirichletCharacter.LFunction χ) z₀ (9 / 4) := by
    simp [Z]
  have hzero := zeroCount_eq_sum_analyticOrderNatAt (by norm_num : (0 : ℝ) ≤ 9 / 4) hana hz₀_ne hZ
  rw [hzero]
  refine Finset.sum_le_sum_of_subset fun ρ hρ ↦ ?_
  rw [mem_criticalStripZeroFinset] at hρ
  rw [← Finset.mem_coe, hZ]
  exact ⟨criticalStrip_unit_mem_closedBall T hρ.1 hρ.2.1 hρ.2.2.1 hρ.2.2.2.1, hρ.2.2.2.2⟩

theorem zeroCountHalfL_add_one_sub_le {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {T : ℝ} (_hT : 0 ≤ T) :
    (zeroCountHalfL χ (T + 1) : ℝ) - (zeroCountHalfL χ T : ℝ) ≤
      jensenUnitZeroDensityConst * Real.log ((q : ℝ) * (|T| + 2)) := by
  have hsub : criticalStripZeroFinset χ 0 (T + 1) ⊆
      criticalStripZeroFinset χ 0 T ∪ criticalStripZeroFinset χ T (T + 1) := by
    intro ρ hρ
    rw [Finset.mem_union, mem_criticalStripZeroFinset, mem_criticalStripZeroFinset]
    rw [mem_criticalStripZeroFinset] at hρ
    by_cases hle : ρ.im ≤ T
    · exact Or.inl ⟨hρ.1, hρ.2.1, hρ.2.2.1, hle, hρ.2.2.2.2⟩
    · exact Or.inr ⟨hρ.1, hρ.2.1, (not_le.mp hle).le, hρ.2.2.2.1, hρ.2.2.2.2⟩
  have hsum_nat : zeroCountHalfL χ (T + 1) ≤
      zeroCountHalfL χ T +
        ∑ ρ ∈ criticalStripZeroFinset χ T (T + 1),
          analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ := by
    have h1 := Finset.sum_le_sum_of_subset
      (f := fun ρ ↦ analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ) hsub
    have h2 := Finset.sum_union_inter
      (f := fun ρ ↦ analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ)
      (s₁ := criticalStripZeroFinset χ 0 T) (s₂ := criticalStripZeroFinset χ T (T + 1))
    change zeroCountHalfL χ (T + 1) ≤ _ at h1
    change _ + _ = zeroCountHalfL χ T + _ at h2
    omega
  have hstep : (zeroCountHalfL χ (T + 1) : ℝ) - (zeroCountHalfL χ T : ℝ) ≤
      (zeroCount (DirichletCharacter.LFunction χ) ((2 : ℂ) + (T + 1 / 2 : ℝ) * I) (9 / 4) : ℝ) := by
    have h1 : (zeroCountHalfL χ (T + 1) : ℝ) ≤
        (zeroCountHalfL χ T : ℝ) +
          (∑ ρ ∈ criticalStripZeroFinset χ T (T + 1),
            analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) := by
      exact_mod_cast hsum_nat
    have h2 : (∑ ρ ∈ criticalStripZeroFinset χ T (T + 1),
        analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) ≤
        (zeroCount (DirichletCharacter.LFunction χ) ((2 : ℂ) + (T + 1 / 2 : ℝ) * I) (9 / 4) : ℝ) := by
      exact_mod_cast sum_order_in_unit_le_zeroCount hχ T
    linarith
  exact hstep.trans (zeroCount_LFunction_unit_interval_le hχ T)

theorem zeroCountL_add_one_sub_le {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {T : ℝ} (hT : 0 ≤ T) :
    (zeroCountL χ (T + 1) : ℝ) - (zeroCountL χ T : ℝ) ≤
      3 * jensenUnitZeroDensityConst * Real.log ((q : ℝ) * (|T| + 2)) := by
  have hsub : criticalStripZeroFinset χ (-(T + 1)) (T + 1) ⊆
      criticalStripZeroFinset χ (-T) T ∪
        (criticalStripZeroFinset χ T (T + 1) ∪ criticalStripZeroFinset χ (-(T + 1)) (-T)) := by
    intro ρ hρ
    simp only [Finset.mem_union, mem_criticalStripZeroFinset]
    rw [mem_criticalStripZeroFinset] at hρ
    by_cases hhi : ρ.im ≤ T
    · by_cases hlo : -T ≤ ρ.im
      · exact Or.inl ⟨hρ.1, hρ.2.1, hlo, hhi, hρ.2.2.2.2⟩
      · exact Or.inr (Or.inr ⟨hρ.1, hρ.2.1, hρ.2.2.1, (not_le.mp hlo).le, hρ.2.2.2.2⟩)
    · exact Or.inr (Or.inl ⟨hρ.1, hρ.2.1, (not_le.mp hhi).le, hρ.2.2.2.1, hρ.2.2.2.2⟩)
  have hsum_nat : zeroCountL χ (T + 1) ≤
      zeroCountL χ T +
        (∑ ρ ∈ criticalStripZeroFinset χ T (T + 1),
          analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ +
         ∑ ρ ∈ criticalStripZeroFinset χ (-(T + 1)) (-T),
          analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ) := by
    have h1 := Finset.sum_le_sum_of_subset
      (f := fun ρ ↦ analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ) hsub
    have h2 := Finset.sum_union_inter
      (f := fun ρ ↦ analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ)
      (s₁ := criticalStripZeroFinset χ (-T) T)
      (s₂ := criticalStripZeroFinset χ T (T + 1) ∪ criticalStripZeroFinset χ (-(T + 1)) (-T))
    have h3 := Finset.sum_union_inter
      (f := fun ρ ↦ analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ)
      (s₁ := criticalStripZeroFinset χ T (T + 1)) (s₂ := criticalStripZeroFinset χ (-(T + 1)) (-T))
    change zeroCountL χ (T + 1) ≤ _ at h1
    change _ + _ = zeroCountL χ T + _ at h2
    omega
  have htop := (show (∑ ρ ∈ criticalStripZeroFinset χ T (T + 1),
      analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) ≤
      jensenUnitZeroDensityConst * Real.log ((q : ℝ) * (|T| + 2)) from
    (show (_ : ℝ) ≤ _ by exact_mod_cast sum_order_in_unit_le_zeroCount hχ T).trans
      (zeroCount_LFunction_unit_interval_le hχ T))
  have hbot_unit := (show (∑ ρ ∈ criticalStripZeroFinset χ (-(T + 1)) (-(T + 1) + 1),
      analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) ≤
      jensenUnitZeroDensityConst * Real.log ((q : ℝ) * (|-(T + 1)| + 2)) from
    (show (_ : ℝ) ≤ _ by exact_mod_cast sum_order_in_unit_le_zeroCount hχ (-(T + 1))).trans
      (zeroCount_LFunction_unit_interval_le hχ (-(T + 1))))
  have heq_neg : -(T + 1) + 1 = -T := by ring
  rw [heq_neg] at hbot_unit
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hlog2 : Real.log ((q : ℝ) * (|-(T + 1)| + 2)) ≤ 2 * Real.log ((q : ℝ) * (|T| + 2)) := by
    have harg : (q : ℝ) * (|-(T + 1)| + 2) ≤ 2 * ((q : ℝ) * (|T| + 2)) := by
      have habs : |-(T + 1)| = T + 1 := by rw [abs_neg, abs_of_nonneg (by linarith)]
      have habsT : |T| = T := abs_of_nonneg hT
      rw [habs, habsT]
      nlinarith
    have hge2 : 2 ≤ (q : ℝ) * (|T| + 2) := by
      have : 2 ≤ |T| + 2 := by linarith [abs_nonneg T]
      nlinarith
    have hl2 : Real.log 2 ≤ Real.log ((q : ℝ) * (|T| + 2)) := Real.log_le_log (by norm_num) hge2
    calc Real.log ((q : ℝ) * (|-(T + 1)| + 2))
        ≤ Real.log (2 * ((q : ℝ) * (|T| + 2))) := Real.log_le_log (by positivity) harg
      _ = Real.log 2 + Real.log ((q : ℝ) * (|T| + 2)) := Real.log_mul (by norm_num) (by positivity)
      _ ≤ 2 * Real.log ((q : ℝ) * (|T| + 2)) := by linarith
  have hbot : (∑ ρ ∈ criticalStripZeroFinset χ (-(T + 1)) (-T),
      analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) ≤
      2 * jensenUnitZeroDensityConst * Real.log ((q : ℝ) * (|T| + 2)) := by
    refine hbot_unit.trans ?_
    have hc : 0 < jensenUnitZeroDensityConst := jensenUnitZeroDensityConst_pos
    nlinarith
  have hsum_real : (zeroCountL χ (T + 1) : ℝ) ≤ (zeroCountL χ T : ℝ) +
      ((∑ ρ ∈ criticalStripZeroFinset χ T (T + 1),
          analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) +
       (∑ ρ ∈ criticalStripZeroFinset χ (-(T + 1)) (-T),
          analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ)) := by
    exact_mod_cast hsum_nat
  linarith

private lemma zeroCountL_nat_le {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) :
    ∀ n : ℕ, (zeroCountL χ (n : ℝ) : ℝ) ≤
      3 * jensenUnitZeroDensityConst * ((n : ℝ) + 1) * Real.log ((q : ℝ) * ((n : ℝ) + 2))
  | 0 => by
    have hsub : criticalStripZeroFinset χ (-0) 0 ⊆ criticalStripZeroFinset χ 0 1 := by
      intro ρ hρ
      rw [mem_criticalStripZeroFinset] at hρ ⊢
      exact ⟨hρ.1, hρ.2.1, by linarith, by linarith, hρ.2.2.2.2⟩
    have hnat0 : zeroCountL χ 0 ≤
        zeroCount (DirichletCharacter.LFunction χ) ((2 : ℂ) + (0 + 1 / 2 : ℝ) * I) (9 / 4) :=
      (Finset.sum_le_sum_of_subset hsub).trans (by simpa using sum_order_in_unit_le_zeroCount hχ 0)
    have h0 : (zeroCountL χ 0 : ℝ) ≤
        jensenUnitZeroDensityConst * Real.log ((q : ℝ) * 2) := by
      have h1 : (zeroCountL χ 0 : ℝ) ≤
          (zeroCount (DirichletCharacter.LFunction χ) ((2 : ℂ) + (0 + 1 / 2 : ℝ) * I) (9 / 4) : ℝ) := by
        exact_mod_cast hnat0
      have h2 := zeroCount_LFunction_unit_interval_le hχ 0
      simpa using h1.trans h2
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    have hlog0 : 0 ≤ Real.log ((q : ℝ) * 2) := Real.log_nonneg (by nlinarith)
    have hc : 0 ≤ jensenUnitZeroDensityConst := jensenUnitZeroDensityConst_pos.le
    simpa using h0.trans (by nlinarith)
  | n + 1 => by
    have hstep := zeroCountL_add_one_sub_le hχ (Nat.cast_nonneg n)
    have hih := zeroCountL_nat_le hχ n
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    have hq_n2 : (1 : ℝ) ≤ (q : ℝ) * ((n : ℝ) + 2) := by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith
    have hq_n3 : (1 : ℝ) ≤ (q : ℝ) * (((n + 1 : ℕ) : ℝ) + 2) := by
      push_cast
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith
    have hlog_mono : Real.log ((q : ℝ) * ((n : ℝ) + 2)) ≤
        Real.log ((q : ℝ) * (((n + 1 : ℕ) : ℝ) + 2)) := by
      refine Real.log_le_log (by linarith) ?_
      push_cast
      nlinarith
    have habs : |(n : ℝ)| = (n : ℝ) := abs_of_nonneg (Nat.cast_nonneg n)
    rw [habs] at hstep
    have hc : 0 ≤ jensenUnitZeroDensityConst := jensenUnitZeroDensityConst_pos.le
    have hlog_n2 : 0 ≤ Real.log ((q : ℝ) * ((n : ℝ) + 2)) := Real.log_nonneg hq_n2
    have hlog_n3 : 0 ≤ Real.log ((q : ℝ) * (((n + 1 : ℕ) : ℝ) + 2)) := Real.log_nonneg hq_n3
    have hle1 : (zeroCountL χ ((n + 1 : ℕ) : ℝ) : ℝ) ≤
        (zeroCountL χ (n : ℝ) : ℝ) + 3 * jensenUnitZeroDensityConst * Real.log ((q : ℝ) * ((n : ℝ) + 2)) := by
      push_cast at hstep ⊢
      linarith
    calc (zeroCountL χ ((n + 1 : ℕ) : ℝ) : ℝ)
        ≤ 3 * jensenUnitZeroDensityConst * ((n : ℝ) + 1) * Real.log ((q : ℝ) * ((n : ℝ) + 2)) +
            3 * jensenUnitZeroDensityConst * Real.log ((q : ℝ) * ((n : ℝ) + 2)) := by linarith
      _ = 3 * jensenUnitZeroDensityConst * (((n + 1 : ℕ) : ℝ) + 1) *
            Real.log ((q : ℝ) * ((n : ℝ) + 2)) := by push_cast; ring
      _ ≤ 3 * jensenUnitZeroDensityConst * (((n + 1 : ℕ) : ℝ) + 1) *
            Real.log ((q : ℝ) * (((n + 1 : ℕ) : ℝ) + 2)) := by
          gcongr

theorem zeroCountL_le_mul_log {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    {T : ℝ} (hT : 0 ≤ T) :
    (zeroCountL χ T : ℝ) ≤
      3 * jensenUnitZeroDensityConst * (T + 2) * Real.log ((q : ℝ) * (T + 3)) := by
  let n : ℕ := Nat.ceil T
  have hTn : T ≤ n := Nat.le_ceil T
  have hnT : (n : ℝ) < T + 1 := Nat.ceil_lt_add_one hT
  have hmono : (zeroCountL χ T : ℝ) ≤ (zeroCountL χ n : ℝ) := by
    exact_mod_cast zeroCountL_mono χ hTn
  have hnat := zeroCountL_nat_le hχ n
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hq_n2 : (1 : ℝ) ≤ (q : ℝ) * ((n : ℝ) + 2) := by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  have hlog_n2 : 0 ≤ Real.log ((q : ℝ) * ((n : ℝ) + 2)) := Real.log_nonneg hq_n2
  have hlog_mono : Real.log ((q : ℝ) * ((n : ℝ) + 2)) ≤ Real.log ((q : ℝ) * (T + 3)) := by
    refine Real.log_le_log (by linarith) ?_
    nlinarith
  have hc : 0 ≤ jensenUnitZeroDensityConst := jensenUnitZeroDensityConst_pos.le
  have hlog0 : 0 ≤ Real.log ((q : ℝ) * (T + 3)) :=
    Real.log_nonneg (by nlinarith)
  calc (zeroCountL χ T : ℝ) ≤ (zeroCountL χ n : ℝ) := hmono
    _ ≤ 3 * jensenUnitZeroDensityConst * ((n : ℝ) + 1) * Real.log ((q : ℝ) * ((n : ℝ) + 2)) := hnat
    _ ≤ 3 * jensenUnitZeroDensityConst * (T + 2) * Real.log ((q : ℝ) * ((n : ℝ) + 2)) := by
        refine mul_le_mul_of_nonneg_right ?_ hlog_n2
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ ≤ 3 * jensenUnitZeroDensityConst * (T + 2) * Real.log ((q : ℝ) * (T + 3)) := by
        refine mul_le_mul_of_nonneg_left hlog_mono (by positivity)

theorem integral_re_logDeriv_LFunction_two_add_le {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {a b : ℝ} (_hab : a ≤ b) :
    |∫ t in a..b, (logDeriv (DirichletCharacter.LFunction χ) ((2 : ℂ) + (t : ℂ) * I)).re| ≤
      Real.pi := by
  let γ : ℝ → ℂ := fun t ↦ (2 : ℂ) + (t : ℂ) * I
  let g : ℝ → ℂ := fun t ↦ DirichletCharacter.LFunction χ (γ t)
  have hg_re_pos : ∀ t : ℝ, 0 < (g t).re := fun t ↦ re_LFunction_two_add_pos χ t
  have hg_slit : ∀ t : ℝ, g t ∈ Complex.slitPlane :=
    fun t ↦ Complex.mem_slitPlane_iff.mpr (Or.inl (hg_re_pos t))
  have hγ_ne1 : ∀ t : ℝ, γ t ≠ 1 := by
    intro t h
    have := congrArg Complex.re h
    simp [γ] at this
  have hL_ana_open : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ) {z : ℂ | 1 < z.re} := by
    have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    refine DifferentiableOn.analyticOnNhd ?_ hopen
    intro z hz
    have hz1 : z ≠ 1 := fun h ↦ by simp [h] at hz
    exact (DirichletCharacter.differentiableAt_LFunction χ z (Or.inl hz1)).differentiableWithinAt
  have hderiv_cont : Continuous (fun t : ℝ ↦ (logDeriv (DirichletCharacter.LFunction χ) (γ t)).re) := by
    have hγ_cont : Continuous γ := continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have hγ_mem : ∀ t : ℝ, γ t ∈ {z : ℂ | 1 < z.re} := fun t ↦ by simp [γ]
    have hL_cont : Continuous (fun t : ℝ ↦ DirichletCharacter.LFunction χ (γ t)) :=
      (hL_ana_open.continuousOn.comp_continuous hγ_cont hγ_mem)
    have hLd_cont : Continuous (fun t : ℝ ↦ deriv (DirichletCharacter.LFunction χ) (γ t)) :=
      (hL_ana_open.deriv.continuousOn.comp_continuous hγ_cont hγ_mem)
    have hg_ne0 : ∀ t : ℝ, g t ≠ 0 := fun t h ↦ by have := hg_re_pos t; simp [g, h] at this
    refine Complex.continuous_re.comp (Continuous.div hLd_cont hL_cont hg_ne0)
  have hint : IntervalIntegrable
      (fun t : ℝ ↦ (logDeriv (DirichletCharacter.LFunction χ) (γ t)).re) volume a b :=
    hderiv_cont.intervalIntegrable a b
  have hftoc : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun u : ℝ ↦ (Complex.log (g u)).im)
        (logDeriv (DirichletCharacter.LFunction χ) (γ t)).re t := by
    intro t _
    have hγ_deriv : HasDerivAt γ I t := by
      have h1 : HasDerivAt (fun u : ℝ ↦ (u : ℂ) * I) I t := by
        simpa using Complex.ofRealCLM.hasDerivAt.mul_const I
      simpa [γ] using h1.const_add (2 : ℂ)
    have hL_deriv : HasDerivAt (DirichletCharacter.LFunction χ)
        (deriv (DirichletCharacter.LFunction χ) (γ t)) (γ t) :=
      (DirichletCharacter.differentiableAt_LFunction χ (γ t) (Or.inl (hγ_ne1 t))).hasDerivAt
    have hg_deriv : HasDerivAt g (deriv (DirichletCharacter.LFunction χ) (γ t) * I) t :=
      hL_deriv.comp t hγ_deriv
    have hlog_deriv : HasDerivAt (fun u : ℝ ↦ Complex.log (g u))
        ((g t)⁻¹ * (deriv (DirichletCharacter.LFunction χ) (γ t) * I)) t :=
      (Complex.hasDerivAt_log (hg_slit t)).comp t hg_deriv
    have him_deriv : HasDerivAt (fun u : ℝ ↦ (Complex.log (g u)).im)
        (Complex.imCLM ((g t)⁻¹ * (deriv (DirichletCharacter.LFunction χ) (γ t) * I))) t :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hlog_deriv
    refine him_deriv.congr_deriv ?_
    have heq : (g t)⁻¹ * (deriv (DirichletCharacter.LFunction χ) (γ t) * I) =
        logDeriv (DirichletCharacter.LFunction χ) (γ t) * I := by
      rw [logDeriv_apply]
      change (g t)⁻¹ * (deriv (DirichletCharacter.LFunction χ) (γ t) * I) =
        (deriv (DirichletCharacter.LFunction χ) (γ t) / g t) * I
      ring
    simp only [Complex.imCLM_apply]
    rw [heq]
    simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hftoc hint]
  have harg_le : ∀ t : ℝ, |(Complex.log (g t)).im| ≤ Real.pi / 2 := by
    intro t
    rw [Complex.log_im]
    exact (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (hg_re_pos t))).le
  calc |(Complex.log (g b)).im - (Complex.log (g a)).im|
      ≤ |(Complex.log (g b)).im| + |(Complex.log (g a)).im| := abs_sub _ _
    _ ≤ Real.pi / 2 + Real.pi / 2 := add_le_add (harg_le b) (harg_le a)
    _ = Real.pi := by ring

private lemma stirling_log_half_integral {T : ℝ} (hT : 2 ≤ T) :
    ∫ t in (2 : ℝ)..T, Real.log (t / 2) = T * Real.log (T / (2 * Real.exp 1)) + 2 := by
  have hint : IntervalIntegrable (fun t : ℝ ↦ Real.log (t / 2)) volume 2 T := by
    refine ContinuousOn.intervalIntegrable ?_
    intro t ht
    have ht_pos : t ≠ 0 := by
      have : t ∈ Set.Icc (2 : ℝ) T := by simpa [Set.uIcc_of_le hT] using ht
      linarith [this.1]
    exact ((continuousAt_id.div_const 2).log (div_ne_zero ht_pos two_ne_zero)).continuousWithinAt
  have hftoc : ∀ t ∈ Set.uIcc (2 : ℝ) T,
      HasDerivAt (fun x : ℝ ↦ x * Real.log (x / 2) - x) (Real.log (t / 2)) t := by
    intro t ht
    have ht_pos : 0 < t := by
      have : t ∈ Set.Icc (2 : ℝ) T := by simpa [Set.uIcc_of_le hT] using ht
      linarith [this.1]
    have hdiv : HasDerivAt (fun x : ℝ ↦ x / 2) (1 / 2) t := by
      simpa using (hasDerivAt_id t).div_const (2 : ℝ)
    have hlog : HasDerivAt (fun x : ℝ ↦ Real.log (x / 2)) ((1 / 2) / (t / 2)) t :=
      hdiv.log (by positivity : t / 2 ≠ 0)
    have hmul : HasDerivAt (fun x : ℝ ↦ x * Real.log (x / 2))
        (1 * Real.log (t / 2) + t * ((1 / 2) / (t / 2))) t :=
      (hasDerivAt_id t).mul hlog
    have hsub := hmul.sub (hasDerivAt_id t)
    refine hsub.congr_deriv ?_
    field_simp [ht_pos.ne']
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hftoc hint]
  have hT_pos : 0 < T := by linarith
  have hlog2 : Real.log (2 / 2 : ℝ) = 0 := by norm_num
  have hlog_eq : Real.log (T / (2 * Real.exp 1)) = Real.log (T / 2) - 1 := by
    rw [show T / (2 * Real.exp 1) = (T / 2) / Real.exp 1 by ring,
      Real.log_div (by positivity) (Real.exp_ne_zero 1), Real.log_exp]
  rw [hlog2, hlog_eq]
  ring

private lemma digamma_strip_continuous (a : ℝ) (ha : 1 ≤ a) :
    Continuous (fun t : ℝ ↦ (AnalyticTools.Gamma.digamma ((a : ℂ) + (t / 2 : ℝ) * I)).re) := by
  refine Complex.continuous_re.comp ?_
  rw [continuous_iff_continuousAt]
  intro t
  have hnopole : ∀ m : ℕ, (a : ℂ) + ((t / 2 : ℝ) : ℂ) * I ≠ -(m : ℂ) := by
    intro m hm
    have hre := congrArg Complex.re hm
    simp at hre
    linarith
  have hd : DifferentiableAt ℂ AnalyticTools.Gamma.digamma ((a : ℂ) + ((t / 2 : ℝ) : ℂ) * I) :=
    AnalyticTools.Gamma.differentiableAt_digamma hnopole
  have hc_inner : Continuous (fun u : ℝ ↦ (a : ℂ) + ((u / 2 : ℝ) : ℂ) * I) :=
    continuous_const.add ((Complex.continuous_ofReal.comp (continuous_id.div_const 2)).mul continuous_const)
  exact ContinuousAt.comp (g := AnalyticTools.Gamma.digamma) hd.continuousAt hc_inner.continuousAt

private lemma stirling_digamma_tail_error (a : ℝ) (ha1 : 1 ≤ a) (ha2 : a ≤ 3 / 2)
    (t : ℝ) (ht : 2 ≤ |t|) :
    ‖AnalyticTools.Gamma.digamma ((a : ℂ) + ((t / 2 : ℝ) : ℂ) * I) -
        Complex.log ((a : ℂ) + ((t / 2 : ℝ) : ℂ) * I)‖ ≤
      (1 + 2 * (1 + 8 * ((3 / 2 : ℝ) ^ 2 + 1) ^ (3 / 2 : ℝ)) / 12) / |t| := by
  have ht2 : 1 ≤ |t / 2| := by
    rw [abs_div, abs_two]
    linarith
  have hstrip := norm_digamma_sub_log_strip_le (σ₁ := 1) (σ₂ := 3 / 2) (σ := a) (t := t / 2)
    ⟨ha1, ha2⟩ ht2
  have hmax : max |(1 : ℝ)| |(3 / 2 : ℝ)| = 3 / 2 := by
    norm_num
  rw [hmax] at hstrip
  refine hstrip.trans_eq ?_
  rw [abs_div, abs_two]
  ring

private lemma log_norm_strip_sub_log_half (a : ℝ) (ha1 : 1 ≤ a) (ha2 : a ≤ 3 / 2)
    (t : ℝ) (ht : 2 ≤ |t|) :
    |(Complex.log ((a : ℂ) + ((t / 2 : ℝ) : ℂ) * I)).re - Real.log (|t| / 2)| ≤ 9 / (2 * |t|) := by
  have ht0 : 0 < |t| := by linarith
  rw [Complex.log_re]
  have hnorm_sq : ‖(a : ℂ) + ((t / 2 : ℝ) : ℂ) * I‖ = Real.sqrt (a ^ 2 + (t / 2) ^ 2) := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    simp
  rw [hnorm_sq]
  have hpos_sq : 0 < a ^ 2 + (t / 2) ^ 2 := by positivity
  have hhalf : Real.log (Real.sqrt (a ^ 2 + (t / 2) ^ 2)) =
      (1 / 2) * Real.log (a ^ 2 + (t / 2) ^ 2) := by
    rw [Real.sqrt_eq_rpow, Real.log_rpow hpos_sq]
  rw [hhalf]
  have ht_ne : t ≠ 0 := by intro h; simp [h] at ht; norm_num at ht
  have ht2_pos : 0 < (t / 2) ^ 2 := sq_pos_of_ne_zero (div_ne_zero ht_ne two_ne_zero)
  have hfactor : a ^ 2 + (t / 2) ^ 2 = (|t| / 2) ^ 2 * (1 + (2 * a / t) ^ 2) := by
    have htsq : |t| ^ 2 = t ^ 2 := sq_abs t
    calc a ^ 2 + (t / 2) ^ 2 = a ^ 2 + t ^ 2 / 4 := by ring
      _ = (t ^ 2 / 4) * (1 + (2 * a / t) ^ 2) := by field_simp; ring
      _ = (|t| / 2) ^ 2 * (1 + (2 * a / t) ^ 2) := by
          rw [show (|t| / 2) ^ 2 = t ^ 2 / 4 by rw [div_pow, htsq]; norm_num]
  rw [hfactor, Real.log_mul (by positivity) (by positivity), Real.log_pow]
  simp only [Nat.cast_ofNat]
  have hdiff : (1 / 2 : ℝ) * (2 * Real.log (|t| / 2) + Real.log (1 + (2 * a / t) ^ 2)) -
      Real.log (|t| / 2) = (1 / 2) * Real.log (1 + (2 * a / t) ^ 2) := by ring
  rw [hdiff]
  have hnonneg : 0 ≤ (1 / 2 : ℝ) * Real.log (1 + (2 * a / t) ^ 2) :=
    mul_nonneg (by norm_num) (Real.log_nonneg (by linarith [sq_nonneg (2 * a / t)]))
  rw [abs_of_nonneg hnonneg]
  have hlog1 : Real.log (1 + (2 * a / t) ^ 2) ≤ (2 * a / t) ^ 2 := by
    linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + (2 * a / t) ^ 2)]
  have hsq_bd : (2 * a / t) ^ 2 ≤ 9 / |t| := by
    have h2a : (2 * a) ^ 2 ≤ 9 := by nlinarith
    have htsq : t ^ 2 = |t| ^ 2 := (sq_abs t).symm
    have htabs2 : 2 * |t| ≤ |t| ^ 2 := by nlinarith
    calc (2 * a / t) ^ 2 = (2 * a) ^ 2 / t ^ 2 := by ring
      _ ≤ 9 / |t| ^ 2 := by rw [htsq]; exact div_le_div_of_nonneg_right h2a (by positivity)
      _ ≤ 9 / |t| := div_le_div_of_nonneg_left (by norm_num) ht0 (by nlinarith)
  have h9 : (1 / 2 : ℝ) * (9 / |t|) = 9 / (2 * |t|) := by ring
  linarith

theorem integral_re_digamma_half_asymptotic :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : ℝ), a ∈ Icc (1 : ℝ) (3 / 2) → ∀ T : ℝ, 2 ≤ T →
      |(∫ t in (-T)..T, (AnalyticTools.Gamma.digamma ((a : ℂ) + ((t / 2 : ℝ) : ℂ) * I)).re) -
          2 * (T * Real.log (T / (2 * Real.exp 1)))| ≤ C * Real.log (T + 2) := by
  let K : Set (ℝ × ℝ) := Icc (1 : ℝ) (3 / 2) ×ˢ Icc (-2 : ℝ) 2
  have hK_cpt : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hK_cont : ContinuousOn
      (fun p : ℝ × ℝ ↦ (AnalyticTools.Gamma.digamma ((p.1 : ℂ) + ((p.2 / 2 : ℝ) : ℂ) * I)).re) K := by
    intro p hp
    have hnopole : ∀ m : ℕ, (p.1 : ℂ) + ((p.2 / 2 : ℝ) : ℂ) * I ≠ -(m : ℂ) := by
      intro m hm
      have hre := congrArg Complex.re hm
      simp at hre
      linarith [hp.1.1]
    have hd : ContinuousAt AnalyticTools.Gamma.digamma ((p.1 : ℂ) + ((p.2 / 2 : ℝ) : ℂ) * I) :=
      (AnalyticTools.Gamma.differentiableAt_digamma hnopole).continuousAt
    have hinner : Continuous (fun q : ℝ × ℝ ↦ (q.1 : ℂ) + ((q.2 / 2 : ℝ) : ℂ) * I) :=
      (Complex.continuous_ofReal.comp continuous_fst).add
        ((Complex.continuous_ofReal.comp (continuous_snd.div_const 2)).mul continuous_const)
    have hcomp : ContinuousAt
        (fun q : ℝ × ℝ ↦ AnalyticTools.Gamma.digamma ((q.1 : ℂ) + ((q.2 / 2 : ℝ) : ℂ) * I)) p :=
      ContinuousAt.comp (f := fun q : ℝ × ℝ ↦ (q.1 : ℂ) + ((q.2 / 2 : ℝ) : ℂ) * I)
        (g := AnalyticTools.Gamma.digamma) hd hinner.continuousAt
    exact (Complex.continuous_re.continuousAt.comp hcomp).continuousWithinAt
  obtain ⟨M₀, hM₀⟩ := hK_cpt.exists_bound_of_continuousOn hK_cont
  let M_mid : ℝ := max M₀ 0
  let C_err : ℝ := (1 + 2 * (1 + 8 * ((3 / 2 : ℝ) ^ 2 + 1) ^ (3 / 2 : ℝ)) / 12) + 9 / 2
  have hC_err_pos : 0 ≤ C_err := by positivity
  let C : ℝ := 4 * M_mid + 2 * C_err + 6
  have hC0 : 0 ≤ C := by positivity
  refine ⟨C, hC0, fun a ha T hT ↦ ?_⟩
  let f : ℝ → ℝ := fun t ↦ (AnalyticTools.Gamma.digamma ((a : ℂ) + ((t / 2 : ℝ) : ℂ) * I)).re
  have hf_cont : Continuous f := digamma_strip_continuous a ha.1
  have hsplit : ∫ t in (-T)..T, f t =
      (∫ t in (-T)..(-2 : ℝ), f t) + (∫ t in (-2 : ℝ)..(2 : ℝ), f t) + (∫ t in (2 : ℝ)..T, f t) := by
    have hi1 : IntervalIntegrable f volume (-T) (-2) := hf_cont.intervalIntegrable _ _
    have hi2 : IntervalIntegrable f volume (-2) 2 := hf_cont.intervalIntegrable _ _
    have hi3 : IntervalIntegrable f volume 2 T := hf_cont.intervalIntegrable _ _
    calc ∫ t in (-T)..T, f t
        = (∫ t in (-T)..(2 : ℝ), f t) + (∫ t in (2 : ℝ)..T, f t) :=
          (intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3).symm
      _ = (∫ t in (-T)..(-2 : ℝ), f t) + (∫ t in (-2 : ℝ)..(2 : ℝ), f t) + (∫ t in (2 : ℝ)..T, f t) := by
          rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  have hmid_bd : |∫ t in (-2 : ℝ)..(2 : ℝ), f t| ≤ 4 * M_mid := by
    have hle : ∀ t ∈ Set.uIoc (-2 : ℝ) 2, ‖f t‖ ≤ M_mid := by
      intro t ht
      have ht' : t ∈ Icc (-2 : ℝ) 2 := by
        have := Set.uIoc_subset_uIcc ht
        simpa using this
      exact (hM₀ (a, t) ⟨ha, ht'⟩).trans (le_max_left _ _)
    have hnb := intervalIntegral.norm_integral_le_of_norm_le_const hle
    simpa [Real.norm_eq_abs] using hnb.trans_eq (by norm_num; ring)
  have htail_pt : ∀ t : ℝ, 2 ≤ |t| → |f t - Real.log (|t| / 2)| ≤ C_err / |t| := by
    intro t ht
    have h1 := stirling_digamma_tail_error a ha.1 ha.2 t ht
    have h2 := log_norm_strip_sub_log_half a ha.1 ha.2 t ht
    have hre_sub : |f t - (Complex.log ((a : ℂ) + ((t / 2 : ℝ) : ℂ) * I)).re| ≤
        ‖AnalyticTools.Gamma.digamma ((a : ℂ) + ((t / 2 : ℝ) : ℂ) * I) -
          Complex.log ((a : ℂ) + ((t / 2 : ℝ) : ℂ) * I)‖ := by
      simpa [f, Complex.sub_re] using
        Complex.abs_re_le_norm (AnalyticTools.Gamma.digamma ((a : ℂ) + ((t / 2 : ℝ) : ℂ) * I) -
          Complex.log ((a : ℂ) + ((t / 2 : ℝ) : ℂ) * I))
    calc |f t - Real.log (|t| / 2)|
        ≤ |f t - (Complex.log ((a : ℂ) + ((t / 2 : ℝ) : ℂ) * I)).re| +
            |(Complex.log ((a : ℂ) + ((t / 2 : ℝ) : ℂ) * I)).re - Real.log (|t| / 2)| :=
          abs_sub_le _ _ _
      _ ≤ _ := add_le_add (hre_sub.trans h1) h2
      _ = C_err / |t| := by simp only [C_err]; ring
  have hpos_bd : |(∫ t in (2 : ℝ)..T, f t) - (T * Real.log (T / (2 * Real.exp 1)) + 2)| ≤
      C_err * Real.log T := by
    rw [← stirling_log_half_integral hT]
    have hif : IntervalIntegrable f volume 2 T := hf_cont.intervalIntegrable _ _
    have hilog : IntervalIntegrable (fun t : ℝ ↦ Real.log (t / 2)) volume 2 T := by
      refine ContinuousOn.intervalIntegrable fun t ht ↦ ?_
      have ht' : t ∈ Icc (2 : ℝ) T := by simpa [Set.uIcc_of_le hT] using ht
      have ht_pos : (t : ℝ) ≠ 0 := by linarith [ht'.1]
      exact (((continuous_id.div_const 2).continuousAt).log
        (show (id t / 2) ≠ 0 from div_ne_zero (by change t ≠ 0; linarith [ht'.1]) two_ne_zero)).continuousWithinAt
    rw [← intervalIntegral.integral_sub hif hilog]
    have hinv_int : IntervalIntegrable (fun t : ℝ ↦ C_err / t) volume 2 T := by
      refine ContinuousOn.intervalIntegrable fun t ht ↦ ?_
      have ht' : t ∈ Icc (2 : ℝ) T := by simpa [Set.uIcc_of_le hT] using ht
      exact (continuousAt_const.div continuousAt_id (by change t ≠ 0; linarith [ht'.1])).continuousWithinAt
    have hbound : ∀ᵐ t ∂volume, t ∈ Set.Ioc (2 : ℝ) T → ‖f t - Real.log (t / 2)‖ ≤ C_err / t := by
      refine ae_of_all _ fun t ht ↦ ?_
      have ht2 : 2 ≤ t := ht.1.le
      have h1 := htail_pt t (by rw [abs_of_nonneg (by linarith)]; exact ht2)
      rw [Real.norm_eq_abs]
      simpa only [abs_of_nonneg (by linarith : 0 ≤ t)] using h1
    have hle := intervalIntegral.norm_integral_le_of_norm_le hT hbound hinv_int
    have hinv_val : ∫ t in (2 : ℝ)..T, C_err / t = C_err * (Real.log T - Real.log 2) := by
      have : (fun t : ℝ ↦ C_err / t) = (fun t : ℝ ↦ C_err * t⁻¹) := by ext t; ring
      rw [this, intervalIntegral.integral_const_mul,
        integral_inv_of_pos (by norm_num : (0 : ℝ) < 2) (by linarith : (0 : ℝ) < T),
        Real.log_div (by linarith) (by norm_num)]
    rw [Real.norm_eq_abs, hinv_val] at hle
    have hlog20 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    exact hle.trans (by nlinarith)
  have hneg_bd : |(∫ t in (-T)..(-2 : ℝ), f t) - (T * Real.log (T / (2 * Real.exp 1)) + 2)| ≤
      C_err * Real.log T := by
    have hint_neg : ∫ t in (-T)..(-2 : ℝ), Real.log (|t| / 2) =
        T * Real.log (T / (2 * Real.exp 1)) + 2 := by
      rw [← intervalIntegral.integral_comp_neg (fun t : ℝ ↦ Real.log (|t| / 2))]
      simp only [abs_neg]
      rw [intervalIntegral.integral_congr (fun t ht ↦ by
        have ht' : t ∈ Icc (2 : ℝ) T := by simpa [Set.uIcc_of_le hT] using ht
        rw [abs_of_nonneg (by linarith [ht'.1])])]
      exact stirling_log_half_integral hT
    rw [← hint_neg]
    have hif : IntervalIntegrable f volume (-T) (-2) := hf_cont.intervalIntegrable _ _
    have hilog : IntervalIntegrable (fun t : ℝ ↦ Real.log (|t| / 2)) volume (-T) (-2) := by
      refine ContinuousOn.intervalIntegrable fun t ht ↦ ?_
      have ht' : t ∈ Icc (-T) (-2 : ℝ) := by simpa [Set.uIcc_of_le (by linarith : -T ≤ -2)] using ht
      have htabs : 2 ≤ |t| := by rw [abs_of_nonpos (by linarith [ht'.2])]; linarith [ht'.2]
      exact (((continuous_abs.div_const 2).continuousAt).log
        (div_ne_zero (by linarith) two_ne_zero)).continuousWithinAt
    rw [← intervalIntegral.integral_sub hif hilog]
    have hinv_int : IntervalIntegrable (fun t : ℝ ↦ C_err / (-t)) volume (-T) (-2) := by
      refine ContinuousOn.intervalIntegrable fun t ht ↦ ?_
      have ht' : t ∈ Icc (-T) (-2 : ℝ) := by simpa [Set.uIcc_of_le (by linarith : -T ≤ -2)] using ht
      exact (continuousAt_const.div continuous_id.neg.continuousAt
        (show (-id) t ≠ 0 by dsimp; linarith [ht'.2])).continuousWithinAt
    have hbound : ∀ᵐ t ∂volume, t ∈ Set.Ioc (-T) (-2 : ℝ) → ‖f t - Real.log (|t| / 2)‖ ≤ C_err / (-t) := by
      refine ae_of_all _ fun t ht ↦ ?_
      have htn : t ≤ -2 := ht.2
      have h1 := htail_pt t (by rw [abs_of_nonpos (by linarith)]; linarith)
      rw [Real.norm_eq_abs]
      simpa only [abs_of_nonpos (by linarith : t ≤ 0)] using h1
    have hle := intervalIntegral.norm_integral_le_of_norm_le (by linarith : -T ≤ -2) hbound hinv_int
    have hinv_val : ∫ t in (-T)..(-2 : ℝ), C_err / (-t) = C_err * (Real.log T - Real.log 2) := by
      rw [← intervalIntegral.integral_comp_neg (fun t : ℝ ↦ C_err / (-t))]
      simp only [neg_neg]
      have : (fun t : ℝ ↦ C_err / t) = (fun t : ℝ ↦ C_err * t⁻¹) := by ext t; ring
      rw [this, intervalIntegral.integral_const_mul,
        integral_inv_of_pos (by norm_num : (0 : ℝ) < 2) (by linarith : (0 : ℝ) < T),
        Real.log_div (by linarith) (by norm_num)]
    rw [Real.norm_eq_abs, hinv_val] at hle
    have hlog20 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    exact hle.trans (by nlinarith)
  have hlogT : Real.log T ≤ Real.log (T + 2) := Real.log_le_log (by linarith) (by linarith)
  have hlog_ge1 : 1 ≤ Real.log (T + 2) := by
    have h4 : (4 : ℝ) ≤ T + 2 := by linarith
    have hl4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    have hlt4 : 1 < Real.log 4 := by linarith [Real.log_two_gt_d9]
    exact hlt4.le.trans (Real.log_le_log (by norm_num) h4)
  change |(∫ t in (-T)..T, f t) - 2 * (T * Real.log (T / (2 * Real.exp 1)))| ≤ C * Real.log (T + 2)
  rw [hsplit]
  have hdiff_eq : ((∫ t in (-T)..(-2 : ℝ), f t) + (∫ t in (-2 : ℝ)..(2 : ℝ), f t) +
      (∫ t in (2 : ℝ)..T, f t)) - 2 * (T * Real.log (T / (2 * Real.exp 1))) =
      ((∫ t in (-T)..(-2 : ℝ), f t) - (T * Real.log (T / (2 * Real.exp 1)) + 2)) +
        ((∫ t in (2 : ℝ)..T, f t) - (T * Real.log (T / (2 * Real.exp 1)) + 2)) +
        ((∫ t in (-2 : ℝ)..(2 : ℝ), f t) + 4) := by ring
  rw [hdiff_eq]
  calc |((∫ t in (-T)..(-2 : ℝ), f t) - (T * Real.log (T / (2 * Real.exp 1)) + 2)) +
          ((∫ t in (2 : ℝ)..T, f t) - (T * Real.log (T / (2 * Real.exp 1)) + 2)) +
          ((∫ t in (-2 : ℝ)..(2 : ℝ), f t) + 4)|
      ≤ |(∫ t in (-T)..(-2 : ℝ), f t) - (T * Real.log (T / (2 * Real.exp 1)) + 2)| +
          |(∫ t in (2 : ℝ)..T, f t) - (T * Real.log (T / (2 * Real.exp 1)) + 2)| +
          (|∫ t in (-2 : ℝ)..(2 : ℝ), f t| + 4) := by
          linarith [abs_add_le
            (((∫ t in (-T)..(-2 : ℝ), f t) - (T * Real.log (T / (2 * Real.exp 1)) + 2)) +
              ((∫ t in (2 : ℝ)..T, f t) - (T * Real.log (T / (2 * Real.exp 1)) + 2)))
            ((∫ t in (-2 : ℝ)..(2 : ℝ), f t) + 4),
            abs_add_le
              ((∫ t in (-T)..(-2 : ℝ), f t) - (T * Real.log (T / (2 * Real.exp 1)) + 2))
              ((∫ t in (2 : ℝ)..T, f t) - (T * Real.log (T / (2 * Real.exp 1)) + 2)),
            abs_add_le (∫ t in (-2 : ℝ)..(2 : ℝ), f t) (4 : ℝ),
            show |(4 : ℝ)| = 4 by norm_num]
    _ ≤ C_err * Real.log T + C_err * Real.log T + (4 * M_mid + 4) := by gcongr
    _ ≤ C_err * Real.log (T + 2) + C_err * Real.log (T + 2) +
          (4 * M_mid + 6) * Real.log (T + 2) := by
          have h46 : 4 * M_mid + 4 ≤ (4 * M_mid + 6) * Real.log (T + 2) := by
            have hM0' : 0 ≤ M_mid := le_max_right _ _
            nlinarith
          gcongr
    _ = C * Real.log (T + 2) := by simp only [C]; ring

lemma parityExp_le_one {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    parityExp χ ≤ 1 := by
  have hsq : (χ (-1 : ZMod q)) ^ 2 = 1 := by
    rw [← map_pow]
    norm_num
  rcases sq_eq_one_iff.mp hsq with he | ho
  · rw [parityExp_of_even he]; norm_num
  · rw [parityExp_of_odd ho]

theorem integral_re_logDeriv_completedLFunction_two_add_asymptotic :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ), 2 ≤ T →
      |(1 / (2 * Real.pi)) * (∫ t in (-T)..T,
          (logDeriv (DirichletCharacter.completedLFunction χ) ((2 : ℂ) + (t : ℂ) * I)).re) -
          (T / (2 * Real.pi)) * Real.log (T / (2 * Real.pi * Real.exp 1))| ≤
        C * Real.log (T + 2) := by
  obtain ⟨C_dig, hC_dig0, hdig⟩ := integral_re_digamma_half_asymptotic
  let C : ℝ := C_dig / (4 * Real.pi) + 1
  refine ⟨C, by positivity, fun {q} _ χ T hT ↦ ?_⟩
  let a : ℝ := 1 + (parityExp χ : ℝ) / 2
  have ha_mem : a ∈ Icc (1 : ℝ) (3 / 2) := by
    have hpe : (parityExp χ : ℝ) ≤ 1 := by exact_mod_cast parityExp_le_one χ
    exact ⟨by simp [a]; positivity, by simp [a]; linarith⟩
  have hq2_fake : ∀ t : ℝ,
      (logDeriv (DirichletCharacter.completedLFunction χ) ((2 : ℂ) + (t : ℂ) * I)).re =
        (logDeriv (DirichletCharacter.LFunction χ) ((2 : ℂ) + (t : ℂ) * I)).re +
          (-(1 / 2 : ℝ) * Real.log Real.pi +
            (1 / 2 : ℝ) * (AnalyticTools.Gamma.digamma ((a : ℂ) + ((t / 2 : ℝ) : ℂ) * I)).re) := by
    intro t
    have hs1 : χ ≠ 1 ∨ (2 : ℂ) + (t : ℂ) * I ≠ 1 := Or.inr fun h ↦ by
      have := congrArg Complex.re h
      simp at this
    have hLs : DirichletCharacter.LFunction χ ((2 : ℂ) + (t : ℂ) * I) ≠ 0 := by
      intro h0
      have := re_LFunction_two_add_pos χ t
      simp [h0] at this
    have hGs : DirichletCharacter.gammaFactor χ ((2 : ℂ) + (t : ℂ) * I) ≠ 0 :=
      gammaFactor_ne_zero_of_re_pos χ (by simp)
    have hev : DirichletCharacter.completedLFunction χ =ᶠ[𝓝 ((2 : ℂ) + (t : ℂ) * I)]
        DirichletCharacter.LFunction χ * DirichletCharacter.gammaFactor χ := by
      have hopen : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
      filter_upwards [hopen.mem_nhds (by simp : 0 < ((2 : ℂ) + (t : ℂ) * I).re)] with w hw
      have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw
      exact completedLFunction_eq_mul_gammaFactor χ (Or.inl hw0)
        (gammaFactor_ne_zero_of_re_pos χ hw)
    have hL_diff : DifferentiableAt ℂ (DirichletCharacter.LFunction χ) ((2 : ℂ) + (t : ℂ) * I) :=
      DirichletCharacter.differentiableAt_LFunction χ _ hs1.symm
    have hG_diff : DifferentiableAt ℂ (DirichletCharacter.gammaFactor χ) ((2 : ℂ) + (t : ℂ) * I) := by
      have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have heq : DirichletCharacter.gammaFactor χ =
          fun w ↦ (Real.pi : ℂ) ^ (-(w + (parityExp χ : ℂ)) / 2) *
            Complex.Gamma ((w + (parityExp χ : ℂ)) / 2) := by
        ext w; exact gammaFactor_eq_pi_mul_Gamma χ w
      rw [heq]
      refine DifferentiableAt.mul ?_ ?_
      · exact (((differentiableAt_id.add (differentiableAt_const _)).neg.div_const 2).const_cpow
          (Or.inl hpi_ne))
      · refine (Complex.differentiableAt_Gamma _ fun m hm ↦ ?_).comp _
          ((differentiableAt_id.add (differentiableAt_const _)).div_const 2)
        have hre := congrArg Complex.re hm
        simp at hre
        have : (0 : ℝ) ≤ parityExp χ := Nat.cast_nonneg _
        linarith
    have hsplit := (logDeriv_congr_nhds hev).eq_of_nhds
    rw [hsplit, logDeriv_mul _ hLs hGs hL_diff hG_diff, logDeriv_gammaFactor_eq χ hGs]
    have harg_eq : ((2 : ℂ) + (t : ℂ) * I + (parityExp χ : ℂ)) / 2 =
        (a : ℂ) + ((t / 2 : ℝ) : ℂ) * I := by
      simp only [a, Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_one,
        Complex.ofReal_natCast, Complex.ofReal_ofNat]
      ring
    rw [harg_eq]
    simp
  have hint_eq : ∫ t in (-T)..T,
      (logDeriv (DirichletCharacter.completedLFunction χ) ((2 : ℂ) + (t : ℂ) * I)).re =
      ∫ t in (-T)..T,
        ((logDeriv (DirichletCharacter.LFunction χ) ((2 : ℂ) + (t : ℂ) * I)).re +
          (-(1 / 2 : ℝ) * Real.log Real.pi +
            (1 / 2 : ℝ) * (AnalyticTools.Gamma.digamma ((a : ℂ) + ((t / 2 : ℝ) : ℂ) * I)).re)) :=
    intervalIntegral.integral_congr (fun t _ ↦ hq2_fake t)
  rw [hint_eq]
  have hi_L : IntervalIntegrable
      (fun t : ℝ ↦ (logDeriv (DirichletCharacter.LFunction χ) ((2 : ℂ) + (t : ℂ) * I)).re)
      volume (-T) T := by
    have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have hL_ana : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ) {z : ℂ | 1 < z.re} :=
      DifferentiableOn.analyticOnNhd
        (fun z hz ↦ (DirichletCharacter.differentiableAt_LFunction χ z
          (Or.inl fun h ↦ by simp [h] at hz)).differentiableWithinAt)
        hopen
    have hγ_cont : Continuous (fun t : ℝ ↦ (2 : ℂ) + (t : ℂ) * I) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have hγ_mem : ∀ t : ℝ, ((2 : ℂ) + (t : ℂ) * I) ∈ {z : ℂ | 1 < z.re} := fun t ↦ by simp
    have hcont : Continuous
        (fun t : ℝ ↦ (logDeriv (DirichletCharacter.LFunction χ) ((2 : ℂ) + (t : ℂ) * I)).re) :=
      Complex.continuous_re.comp <| Continuous.div
        (hL_ana.deriv.continuousOn.comp_continuous hγ_cont hγ_mem)
        (hL_ana.continuousOn.comp_continuous hγ_cont hγ_mem)
        fun t h0 ↦ by have := re_LFunction_two_add_pos χ t; simp [h0] at this
    exact hcont.intervalIntegrable _ _
  have hi_G : IntervalIntegrable
      (fun t : ℝ ↦ -(1 / 2 : ℝ) * Real.log Real.pi +
        (1 / 2 : ℝ) * (AnalyticTools.Gamma.digamma ((a : ℂ) + ((t / 2 : ℝ) : ℂ) * I)).re)
      volume (-T) T :=
    (continuous_const.add (continuous_const.mul (digamma_strip_continuous a ha_mem.1))).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hi_L hi_G]
  have hi_dig : IntervalIntegrable
      (fun t : ℝ ↦ (AnalyticTools.Gamma.digamma ((a : ℂ) + ((t / 2 : ℝ) : ℂ) * I)).re)
      volume (-T) T := (digamma_strip_continuous a ha_mem.1).intervalIntegrable _ _
  rw [intervalIntegral.integral_add (intervalIntegrable_const) (hi_dig.const_mul (1 / 2)),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul]
  have hpi_alg : (1 / (2 * Real.pi)) * ((T - -T) • (-(1 / 2 : ℝ) * Real.log Real.pi) +
      (1 / 2 : ℝ) * (2 * (T * Real.log (T / (2 * Real.exp 1))))) -
      (T / (2 * Real.pi)) * Real.log (T / (2 * Real.pi * Real.exp 1)) = 0 := by
    have hlog_pi : Real.log (T / (2 * Real.pi * Real.exp 1)) =
        Real.log (T / (2 * Real.exp 1)) - Real.log Real.pi := by
      rw [show T / (2 * Real.pi * Real.exp 1) = (T / (2 * Real.exp 1)) / Real.pi by ring,
        Real.log_div (by positivity) Real.pi_ne_zero]
    rw [smul_eq_mul, hlog_pi]
    field_simp [Real.pi_ne_zero]
    ring
  have hL_bd := integral_re_logDeriv_LFunction_two_add_le χ (by linarith : -T ≤ T)
  have hdig_bd := hdig a ha_mem T hT
  have hlog4 : 1 ≤ Real.log (T + 2) := by
    have hl4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    have hlt4 : 1 < Real.log 4 := by linarith [Real.log_two_gt_d9]
    exact hlt4.le.trans (Real.log_le_log (by norm_num) (by linarith))
  have hrew : (1 / (2 * Real.pi)) *
        ((∫ t in (-T)..T, (logDeriv (DirichletCharacter.LFunction χ) ((2 : ℂ) + (t : ℂ) * I)).re) +
          ((T - -T) • (-(1 / 2 : ℝ) * Real.log Real.pi) +
            (1 / 2 : ℝ) * (∫ t in (-T)..T,
              (AnalyticTools.Gamma.digamma ((a : ℂ) + ((t / 2 : ℝ) : ℂ) * I)).re))) -
        (T / (2 * Real.pi)) * Real.log (T / (2 * Real.pi * Real.exp 1)) =
      (1 / (2 * Real.pi)) *
          (∫ t in (-T)..T, (logDeriv (DirichletCharacter.LFunction χ) ((2 : ℂ) + (t : ℂ) * I)).re) +
        (1 / (4 * Real.pi)) *
          ((∫ t in (-T)..T, (AnalyticTools.Gamma.digamma ((a : ℂ) + ((t / 2 : ℝ) : ℂ) * I)).re) -
            2 * (T * Real.log (T / (2 * Real.exp 1)))) := by
    linear_combination hpi_alg
  rw [hrew]
  calc |(1 / (2 * Real.pi)) *
          (∫ t in (-T)..T, (logDeriv (DirichletCharacter.LFunction χ) ((2 : ℂ) + (t : ℂ) * I)).re) +
        (1 / (4 * Real.pi)) *
          ((∫ t in (-T)..T, (AnalyticTools.Gamma.digamma ((a : ℂ) + ((t / 2 : ℝ) : ℂ) * I)).re) -
            2 * (T * Real.log (T / (2 * Real.exp 1))))|
      ≤ (1 / (2 * Real.pi)) *
          |∫ t in (-T)..T, (logDeriv (DirichletCharacter.LFunction χ) ((2 : ℂ) + (t : ℂ) * I)).re| +
        (1 / (4 * Real.pi)) *
          |(∫ t in (-T)..T, (AnalyticTools.Gamma.digamma ((a : ℂ) + ((t / 2 : ℝ) : ℂ) * I)).re) -
            2 * (T * Real.log (T / (2 * Real.exp 1)))| := by
          calc _ ≤ _ := abs_add_le _ _
            _ = _ := by
                rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 1 / (2 * Real.pi)),
                  abs_of_pos (by positivity : 0 < 1 / (4 * Real.pi))]
    _ ≤ (1 / (2 * Real.pi)) * Real.pi + (1 / (4 * Real.pi)) * (C_dig * Real.log (T + 2)) := by
        gcongr
    _ = 1 / 2 + (C_dig / (4 * Real.pi)) * Real.log (T + 2) := by
        field_simp [Real.pi_ne_zero]
    _ ≤ C * Real.log (T + 2) := by
        have : 1 / 2 ≤ 1 * Real.log (T + 2) := by linarith
        simp only [C]
        nlinarith

theorem rvm_vertical_edges_main_term_asymptotic :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ), 2 ≤ T →
      |((1 / (2 * Real.pi)) * (∫ t in (-T)..T,
          (logDeriv (DirichletCharacter.completedLFunction χ) ((2 : ℂ) + (t : ℂ) * I)).re)) +
        ((1 / (2 * Real.pi)) * (∫ t in (-T)..T,
          (logDeriv (DirichletCharacter.completedLFunction (star χ)) ((2 : ℂ) + (t : ℂ) * I)).re)) +
        (T / Real.pi) * Real.log (q : ℝ) -
        (T / Real.pi) * Real.log ((q : ℝ) * T / (2 * Real.pi * Real.exp 1))| ≤
        C * Real.log (T + 2) := by
  obtain ⟨C₁, hC₁0, hbd⟩ := integral_re_logDeriv_completedLFunction_two_add_asymptotic
  refine ⟨2 * C₁, by positivity, fun {q} _ χ T hT ↦ ?_⟩
  have h1 := hbd χ T hT
  have h2 := hbd (star χ) T hT
  have hq0 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hlog_alg : (T / Real.pi) * Real.log ((q : ℝ) * T / (2 * Real.pi * Real.exp 1)) =
      2 * ((T / (2 * Real.pi)) * Real.log (T / (2 * Real.pi * Real.exp 1))) +
        (T / Real.pi) * Real.log (q : ℝ) := by
    have heq : (q : ℝ) * T / (2 * Real.pi * Real.exp 1) =
        (q : ℝ) * (T / (2 * Real.pi * Real.exp 1)) := by ring
    rw [heq, Real.log_mul hq0.ne' (by positivity)]
    ring
  rw [hlog_alg]
  have hrew : ((1 / (2 * Real.pi)) * (∫ t in (-T)..T,
        (logDeriv (DirichletCharacter.completedLFunction χ) ((2 : ℂ) + (t : ℂ) * I)).re)) +
      ((1 / (2 * Real.pi)) * (∫ t in (-T)..T,
        (logDeriv (DirichletCharacter.completedLFunction (star χ)) ((2 : ℂ) + (t : ℂ) * I)).re)) +
      (T / Real.pi) * Real.log (q : ℝ) -
      (2 * ((T / (2 * Real.pi)) * Real.log (T / (2 * Real.pi * Real.exp 1))) +
        (T / Real.pi) * Real.log (q : ℝ)) =
      ((1 / (2 * Real.pi)) * (∫ t in (-T)..T,
          (logDeriv (DirichletCharacter.completedLFunction χ) ((2 : ℂ) + (t : ℂ) * I)).re) -
        (T / (2 * Real.pi)) * Real.log (T / (2 * Real.pi * Real.exp 1))) +
      ((1 / (2 * Real.pi)) * (∫ t in (-T)..T,
          (logDeriv (DirichletCharacter.completedLFunction (star χ)) ((2 : ℂ) + (t : ℂ) * I)).re) -
        (T / (2 * Real.pi)) * Real.log (T / (2 * Real.pi * Real.exp 1))) := by ring
  rw [hrew]
  exact (abs_add_le _ _).trans (by linarith)

structure RiemannVonMangoldtContourHypothesis {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) : Type where
  
  horConst : ℝ
  
  horConst_nonneg : 0 ≤ horConst
  

  contour_bound : ∀ T : ℝ, 2 ≤ T →
    (∀ ρ ∈ CriticalStripZerosL χ, ρ.im ≠ T ∧ ρ.im ≠ -T) →
    |(zeroCountL χ T : ℝ) -
      (((1 / (2 * Real.pi)) * ∫ t in (-T)..T,
          (logDeriv (DirichletCharacter.completedLFunction χ) ((2 : ℂ) + (t : ℂ) * I)).re) +
       ((1 / (2 * Real.pi)) * ∫ t in (-T)..T,
          (logDeriv (DirichletCharacter.completedLFunction (star χ)) ((2 : ℂ) + (t : ℂ) * I)).re) +
       (T / Real.pi) * Real.log (q : ℝ))| ≤ horConst * Real.log ((q : ℝ) * T)

theorem zeroCountL_asymptotic_of_zeroFreeHeight {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (H : RiemannVonMangoldtContourHypothesis χ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 2 ≤ T →
      (∀ ρ ∈ CriticalStripZerosL χ, ρ.im ≠ T ∧ ρ.im ≠ -T) →
      |(zeroCountL χ T : ℝ) -
          (T / Real.pi) * Real.log ((q : ℝ) * T / (2 * Real.pi * Real.exp 1))| ≤
        C * Real.log ((q : ℝ) * T) := by
  obtain ⟨C_v, hC_v0, hv⟩ := rvm_vertical_edges_main_term_asymptotic
  refine ⟨H.horConst + 2 * C_v, by linarith [H.horConst_nonneg], fun T hT hzfree ↦ ?_⟩
  have h1 := H.contour_bound T hT hzfree
  have h2 := hv χ T hT
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hlog_T : Real.log (T + 2) ≤ 2 * Real.log ((q : ℝ) * T) := by
    have hT2 : T + 2 ≤ 2 * T := by linarith
    have hqT : 2 ≤ (q : ℝ) * T := by nlinarith
    have hl2 : Real.log 2 ≤ Real.log ((q : ℝ) * T) := Real.log_le_log (by norm_num) hqT
    have hTlqT : Real.log T ≤ Real.log ((q : ℝ) * T) :=
      Real.log_le_log (by linarith) (by nlinarith)
    calc Real.log (T + 2) ≤ Real.log (2 * T) := Real.log_le_log (by positivity) hT2
      _ = Real.log 2 + Real.log T := Real.log_mul (by norm_num) (by linarith)
      _ ≤ 2 * Real.log ((q : ℝ) * T) := by linarith
  have hsum := abs_add_le
    ((zeroCountL χ T : ℝ) -
      (((1 / (2 * Real.pi)) * ∫ t in (-T)..T,
          (logDeriv (DirichletCharacter.completedLFunction χ) ((2 : ℂ) + (t : ℂ) * I)).re) +
       ((1 / (2 * Real.pi)) * ∫ t in (-T)..T,
          (logDeriv (DirichletCharacter.completedLFunction (star χ)) ((2 : ℂ) + (t : ℂ) * I)).re) +
       (T / Real.pi) * Real.log (q : ℝ)))
    ((((1 / (2 * Real.pi)) * ∫ t in (-T)..T,
          (logDeriv (DirichletCharacter.completedLFunction χ) ((2 : ℂ) + (t : ℂ) * I)).re) +
       ((1 / (2 * Real.pi)) * ∫ t in (-T)..T,
          (logDeriv (DirichletCharacter.completedLFunction (star χ)) ((2 : ℂ) + (t : ℂ) * I)).re) +
       (T / Real.pi) * Real.log (q : ℝ)) -
      (T / Real.pi) * Real.log ((q : ℝ) * T / (2 * Real.pi * Real.exp 1)))
  have heq : ((zeroCountL χ T : ℝ) -
      (((1 / (2 * Real.pi)) * ∫ t in (-T)..T,
          (logDeriv (DirichletCharacter.completedLFunction χ) ((2 : ℂ) + (t : ℂ) * I)).re) +
       ((1 / (2 * Real.pi)) * ∫ t in (-T)..T,
          (logDeriv (DirichletCharacter.completedLFunction (star χ)) ((2 : ℂ) + (t : ℂ) * I)).re) +
       (T / Real.pi) * Real.log (q : ℝ))) +
    ((((1 / (2 * Real.pi)) * ∫ t in (-T)..T,
          (logDeriv (DirichletCharacter.completedLFunction χ) ((2 : ℂ) + (t : ℂ) * I)).re) +
       ((1 / (2 * Real.pi)) * ∫ t in (-T)..T,
          (logDeriv (DirichletCharacter.completedLFunction (star χ)) ((2 : ℂ) + (t : ℂ) * I)).re) +
       (T / Real.pi) * Real.log (q : ℝ)) -
      (T / Real.pi) * Real.log ((q : ℝ) * T / (2 * Real.pi * Real.exp 1))) =
      (zeroCountL χ T : ℝ) -
        (T / Real.pi) * Real.log ((q : ℝ) * T / (2 * Real.pi * Real.exp 1)) := by ring
  rw [heq] at hsum
  calc |(zeroCountL χ T : ℝ) -
          (T / Real.pi) * Real.log ((q : ℝ) * T / (2 * Real.pi * Real.exp 1))|
      ≤ H.horConst * Real.log ((q : ℝ) * T) + C_v * Real.log (T + 2) := hsum.trans (add_le_add h1 h2)
    _ ≤ H.horConst * Real.log ((q : ℝ) * T) + C_v * (2 * Real.log ((q : ℝ) * T)) := by
        gcongr
    _ = (H.horConst + 2 * C_v) * Real.log ((q : ℝ) * T) := by ring

private lemma mainTerm_shift_le {q : ℕ} [NeZero q] {T T' : ℝ} (hT : 2 ≤ T)
    (hTT' : T ≤ T') (hT'1 : T' ≤ T + 1) :
    |(T' / Real.pi) * Real.log ((q : ℝ) * T' / (2 * Real.pi * Real.exp 1)) -
        (T / Real.pi) * Real.log ((q : ℝ) * T / (2 * Real.pi * Real.exp 1))| ≤
      (2 / Real.pi + 1) * Real.log ((q : ℝ) * T) + 4 := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hT'_pos : 0 < T' := by linarith
  let F : ℝ → ℝ := fun x ↦ (x / Real.pi) * Real.log ((q : ℝ) * x / (2 * Real.pi * Real.exp 1))
  have hF_diff : DifferentiableOn ℝ F (Set.Icc T T') := by
    intro x hx
    have hx0 : 0 < x := by linarith [hx.1]
    have harg : (q : ℝ) * x / (2 * Real.pi * Real.exp 1) ≠ 0 := by positivity
    exact ((differentiableAt_id.div_const Real.pi).mul
      (((differentiableAt_const _).mul differentiableAt_id |>.div_const _).log harg)).differentiableWithinAt
  have hF_cont : ContinuousOn F (Set.Icc T T') := hF_diff.continuousOn
  have hF_deriv : ∀ x ∈ Set.Ioo T T',
      HasDerivAt F ((1 / Real.pi) * Real.log ((q : ℝ) * x / (2 * Real.pi))) x := by
    intro x hx
    have hx0 : 0 < x := by linarith [hx.1]
    have hinner : HasDerivAt (fun y : ℝ ↦ (q : ℝ) * y / (2 * Real.pi * Real.exp 1))
        ((q : ℝ) / (2 * Real.pi * Real.exp 1)) x := by
      simpa using ((hasDerivAt_id x).const_mul (q : ℝ)).div_const _
    have harg : (q : ℝ) * x / (2 * Real.pi * Real.exp 1) ≠ 0 := by positivity
    have hlog : HasDerivAt (fun y : ℝ ↦ Real.log ((q : ℝ) * y / (2 * Real.pi * Real.exp 1)))
        (((q : ℝ) / (2 * Real.pi * Real.exp 1)) / ((q : ℝ) * x / (2 * Real.pi * Real.exp 1))) x :=
      hinner.log harg
    have h1 : HasDerivAt (fun y : ℝ ↦ y / Real.pi) (1 / Real.pi) x := by
      simpa using (hasDerivAt_id x).div_const Real.pi
    have hm := h1.mul hlog
    refine hm.congr_deriv ?_
    have hlog_eq : Real.log ((q : ℝ) * x / (2 * Real.pi * Real.exp 1)) =
        Real.log ((q : ℝ) * x / (2 * Real.pi)) - 1 := by
      rw [show (q : ℝ) * x / (2 * Real.pi * Real.exp 1) =
          ((q : ℝ) * x / (2 * Real.pi)) / Real.exp 1 by ring,
        Real.log_div (by positivity) (Real.exp_ne_zero 1), Real.log_exp]
    rw [hlog_eq]
    field_simp [Real.pi_ne_zero, hx0.ne']
    ring
  by_cases hEq : T = T'
  · subst hEq
    simp
    have h1 : 0 ≤ Real.log ((q : ℝ) * T) := Real.log_nonneg (by nlinarith)
    have hpi := Real.pi_pos
    positivity
  · have hlt : T < T' := lt_of_le_of_ne hTT' hEq
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope F
      (fun x ↦ (1 / Real.pi) * Real.log ((q : ℝ) * x / (2 * Real.pi))) hlt hF_cont hF_deriv
    have hslope : F T' - F T = (1 / Real.pi) * Real.log ((q : ℝ) * c / (2 * Real.pi)) * (T' - T) := by
      rw [hc_eq]
      field_simp [show T' - T ≠ 0 by linarith]
    change |F T' - F T| ≤ _
    rw [hslope, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 1 / Real.pi),
      abs_of_nonneg (by linarith : 0 ≤ T' - T)]
    have hc_lo : 2 ≤ c := by linarith [hc_mem.1]
    have hc_hi : c ≤ T + 1 := by linarith [hc_mem.2]
    have hlogc : |Real.log ((q : ℝ) * c / (2 * Real.pi))| ≤
        Real.log ((q : ℝ) * T) + 2 + Real.log (2 * Real.pi) := by
      have hpos : 0 < (q : ℝ) * c / (2 * Real.pi) := by positivity
      rw [Real.log_div (by positivity) (by positivity)]
      have hup : Real.log ((q : ℝ) * c) ≤ Real.log ((q : ℝ) * T) + Real.log 2 := by
        have hqc : (q : ℝ) * c ≤ 2 * ((q : ℝ) * T) := by nlinarith
        calc Real.log ((q : ℝ) * c) ≤ Real.log (2 * ((q : ℝ) * T)) := Real.log_le_log (by positivity) hqc
          _ = Real.log 2 + Real.log ((q : ℝ) * T) := Real.log_mul (by norm_num) (by positivity)
          _ = Real.log ((q : ℝ) * T) + Real.log 2 := by ring
      have hlo : 0 ≤ Real.log ((q : ℝ) * c) := Real.log_nonneg (by nlinarith)
      have hlog2p : 0 ≤ Real.log (2 * Real.pi) := Real.log_nonneg (by linarith [Real.two_le_pi])
      have hl2 : Real.log 2 ≤ 2 := by linarith [Real.log_two_lt_d9]
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩
    have hlog2pi : Real.log (2 * Real.pi) ≤ 4 * Real.pi := by
      have : 2 * Real.pi ≤ 4 * Real.pi := by linarith [Real.pi_pos]
      linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 2 * Real.pi)]
    have hpi0 := Real.pi_pos
    have hlogqT : 0 ≤ Real.log ((q : ℝ) * T) := Real.log_nonneg (by nlinarith)
    have hlog2p : 0 ≤ Real.log (2 * Real.pi) := Real.log_nonneg (by linarith [Real.two_le_pi])
    calc (1 / Real.pi) * |Real.log ((q : ℝ) * c / (2 * Real.pi))| * (T' - T)
        ≤ (1 / Real.pi) * (Real.log ((q : ℝ) * T) + 2 + Real.log (2 * Real.pi)) * 1 := by
          have hmul1 : (1 / Real.pi) * |Real.log ((q : ℝ) * c / (2 * Real.pi))| ≤
              (1 / Real.pi) * (Real.log ((q : ℝ) * T) + 2 + Real.log (2 * Real.pi)) :=
            mul_le_mul_of_nonneg_left hlogc (by positivity)
          have hnn : 0 ≤ (1 / Real.pi) * (Real.log ((q : ℝ) * T) + 2 + Real.log (2 * Real.pi)) :=
            by positivity
          calc (1 / Real.pi) * |Real.log ((q : ℝ) * c / (2 * Real.pi))| * (T' - T)
              ≤ (1 / Real.pi) * (Real.log ((q : ℝ) * T) + 2 + Real.log (2 * Real.pi)) * (T' - T) :=
                mul_le_mul_of_nonneg_right hmul1 (by linarith)
            _ ≤ (1 / Real.pi) * (Real.log ((q : ℝ) * T) + 2 + Real.log (2 * Real.pi)) * 1 :=
                mul_le_mul_of_nonneg_left (by linarith) hnn
      _ = (1 / Real.pi) * Real.log ((q : ℝ) * T) + (2 + Real.log (2 * Real.pi)) / Real.pi := by ring
      _ ≤ (2 / Real.pi + 1) * Real.log ((q : ℝ) * T) + 4 := by
          have h1pi : (1 / Real.pi) * Real.log ((q : ℝ) * T) ≤
              (2 / Real.pi + 1) * Real.log ((q : ℝ) * T) := by
            have hcoeff : 1 / Real.pi ≤ 2 / Real.pi + 1 := by
              rw [show (2 : ℝ) / Real.pi = 2 * (1 / Real.pi) by ring]
              have : 0 ≤ 1 / Real.pi := by positivity
              linarith
            exact mul_le_mul_of_nonneg_right hcoeff hlogqT
          have h2pi : (2 + Real.log (2 * Real.pi)) / Real.pi ≤ 4 := by
            have hlt : Real.log (2 * Real.pi) ≤ 2 * Real.pi := by
              linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 2 * Real.pi)]
            have hp3 : 3 < Real.pi := Real.pi_gt_three
            rw [div_le_iff₀ Real.pi_pos]
            linarith
          linarith

theorem zeroCountL_asymptotic {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    (H : RiemannVonMangoldtContourHypothesis χ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 2 ≤ T →
      |(zeroCountL χ T : ℝ) -
          (T / Real.pi) * Real.log ((q : ℝ) * T / (2 * Real.pi * Real.exp 1))| ≤
        C * Real.log ((q : ℝ) * T) := by
  obtain ⟨C_zf, hC_zf0, hzf⟩ := zeroCountL_asymptotic_of_zeroFreeHeight H
  let C : ℝ := 2 * C_zf + 6 * jensenUnitZeroDensityConst + (2 / Real.pi + 1) + 10
  have hC0 : 0 ≤ C := by
    have := jensenUnitZeroDensityConst_pos.le
    have := Real.pi_pos.le
    positivity
  refine ⟨C, hC0, fun T hT ↦ ?_⟩
  let S_bad : Finset ℝ :=
    (criticalStripZeroFinset χ (-(T + 1)) (T + 1)).image Complex.im ∪
      (criticalStripZeroFinset χ (-(T + 1)) (T + 1)).image (fun ρ ↦ -ρ.im)
  have hinf : (Set.Icc T (T + 1) \ (S_bad : Set ℝ)).Nonempty := by
    have hIcc_inf : (Set.Icc T (T + 1)).Infinite := Set.Icc_infinite (by linarith)
    exact (hIcc_inf.sdiff S_bad.finite_toSet).nonempty
  obtain ⟨T', hT'_mem, hT'_not⟩ := hinf
  have hTT' : T ≤ T' := hT'_mem.1
  have hT'1 : T' ≤ T + 1 := hT'_mem.2
  have hT'2 : 2 ≤ T' := by linarith
  have hzfree : ∀ ρ ∈ CriticalStripZerosL χ, ρ.im ≠ T' ∧ ρ.im ≠ -T' := by
    intro ρ ⟨h0, h1, hL0⟩
    by_cases him : |ρ.im| ≤ T + 1
    · have hmem : ρ ∈ criticalStripZeroFinset χ (-(T + 1)) (T + 1) := by
        rw [mem_criticalStripZeroFinset]
        exact ⟨h0, h1, (abs_le.mp him).1, (abs_le.mp him).2, hL0⟩
      constructor
      · intro h
        apply hT'_not
        exact Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨ρ, hmem, h⟩))
      · intro h
        apply hT'_not
        refine Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨ρ, hmem, ?_⟩))
        linarith
    · have him_gt : T + 1 < |ρ.im| := not_le.mp him
      constructor
      · intro h
        rw [h, abs_of_nonneg (by linarith)] at him_gt
        linarith
      · intro h
        have hneg : ρ.im = -T' := h
        rw [hneg, abs_neg, abs_of_nonneg (by linarith)] at him_gt
        linarith
  have hN_T' := hzf T' hT'2 hzfree
  have hN_diff : |(zeroCountL χ T : ℝ) - (zeroCountL χ T' : ℝ)| ≤
      6 * jensenUnitZeroDensityConst * Real.log ((q : ℝ) * T) := by
    have hlo : zeroCountL χ T ≤ zeroCountL χ T' := zeroCountL_mono χ hTT'
    have hhi : zeroCountL χ T' ≤ zeroCountL χ (T + 1) := zeroCountL_mono χ hT'1
    have hjens := zeroCountL_add_one_sub_le hχ (by linarith : 0 ≤ T)
    rw [abs_of_nonneg (by linarith)] at hjens
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    have hlog_T2 : Real.log ((q : ℝ) * (T + 2)) ≤ 2 * Real.log ((q : ℝ) * T) := by
      have harg : (q : ℝ) * (T + 2) ≤ 2 * ((q : ℝ) * T) := by nlinarith
      have hge2 : 2 ≤ (q : ℝ) * T := by nlinarith
      calc Real.log ((q : ℝ) * (T + 2)) ≤ Real.log (2 * ((q : ℝ) * T)) :=
            Real.log_le_log (by positivity) harg
        _ = Real.log 2 + Real.log ((q : ℝ) * T) := Real.log_mul (by norm_num) (by positivity)
        _ ≤ 2 * Real.log ((q : ℝ) * T) := by linarith [Real.log_le_log (by norm_num) hge2]
    have habs_eq : |(zeroCountL χ T : ℝ) - (zeroCountL χ T' : ℝ)| =
        (zeroCountL χ T' : ℝ) - (zeroCountL χ T : ℝ) := by
      rw [abs_sub_comm, abs_of_nonneg]
      exact sub_nonneg.mpr (by exact_mod_cast hlo)
    rw [habs_eq]
    have hle1 : (zeroCountL χ T' : ℝ) ≤ (zeroCountL χ (T + 1) : ℝ) := by exact_mod_cast hhi
    have hc0 : 0 ≤ jensenUnitZeroDensityConst := jensenUnitZeroDensityConst_pos.le
    nlinarith
  have hM_diff := mainTerm_shift_le (q := q) hT hTT' hT'1
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hlog_T' : Real.log ((q : ℝ) * T') ≤ 2 * Real.log ((q : ℝ) * T) := by
    have harg : (q : ℝ) * T' ≤ 2 * ((q : ℝ) * T) := by nlinarith
    have hge2 : 2 ≤ (q : ℝ) * T := by nlinarith
    calc Real.log ((q : ℝ) * T') ≤ Real.log (2 * ((q : ℝ) * T)) :=
          Real.log_le_log (by positivity) harg
      _ = Real.log 2 + Real.log ((q : ℝ) * T) := Real.log_mul (by norm_num) (by positivity)
      _ ≤ 2 * Real.log ((q : ℝ) * T) := by linarith [Real.log_le_log (by norm_num) hge2]
  have hlog_qT_ge : 1 / 2 ≤ Real.log ((q : ℝ) * T) := by
    have hge2 : (2 : ℝ) ≤ (q : ℝ) * T := by nlinarith
    have hlt2 : 1 / 2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
    exact hlt2.le.trans (Real.log_le_log (by norm_num) hge2)
  have htri : |(zeroCountL χ T : ℝ) -
        (T / Real.pi) * Real.log ((q : ℝ) * T / (2 * Real.pi * Real.exp 1))| ≤
      |(zeroCountL χ T : ℝ) - (zeroCountL χ T' : ℝ)| +
        |(zeroCountL χ T' : ℝ) -
          (T' / Real.pi) * Real.log ((q : ℝ) * T' / (2 * Real.pi * Real.exp 1))| +
        |(T' / Real.pi) * Real.log ((q : ℝ) * T' / (2 * Real.pi * Real.exp 1)) -
          (T / Real.pi) * Real.log ((q : ℝ) * T / (2 * Real.pi * Real.exp 1))| := by
    have h0 := abs_add_le
      ((zeroCountL χ T : ℝ) - (zeroCountL χ T' : ℝ))
      (((zeroCountL χ T' : ℝ) -
          (T' / Real.pi) * Real.log ((q : ℝ) * T' / (2 * Real.pi * Real.exp 1))) +
       ((T' / Real.pi) * Real.log ((q : ℝ) * T' / (2 * Real.pi * Real.exp 1)) -
          (T / Real.pi) * Real.log ((q : ℝ) * T / (2 * Real.pi * Real.exp 1))))
    have h1 := abs_add_le
      ((zeroCountL χ T' : ℝ) -
          (T' / Real.pi) * Real.log ((q : ℝ) * T' / (2 * Real.pi * Real.exp 1)))
      ((T' / Real.pi) * Real.log ((q : ℝ) * T' / (2 * Real.pi * Real.exp 1)) -
          (T / Real.pi) * Real.log ((q : ℝ) * T / (2 * Real.pi * Real.exp 1)))
    have halg : (zeroCountL χ T : ℝ) - (zeroCountL χ T' : ℝ) +
        (((zeroCountL χ T' : ℝ) -
            (T' / Real.pi) * Real.log ((q : ℝ) * T' / (2 * Real.pi * Real.exp 1))) +
         ((T' / Real.pi) * Real.log ((q : ℝ) * T' / (2 * Real.pi * Real.exp 1)) -
            (T / Real.pi) * Real.log ((q : ℝ) * T / (2 * Real.pi * Real.exp 1)))) =
        (zeroCountL χ T : ℝ) -
          (T / Real.pi) * Real.log ((q : ℝ) * T / (2 * Real.pi * Real.exp 1)) := by ring
    rw [halg] at h0
    linarith
  have h4le : (4 : ℝ) ≤ 8 * Real.log ((q : ℝ) * T) := by linarith
  calc |(zeroCountL χ T : ℝ) -
          (T / Real.pi) * Real.log ((q : ℝ) * T / (2 * Real.pi * Real.exp 1))|
      ≤ 6 * jensenUnitZeroDensityConst * Real.log ((q : ℝ) * T) +
          C_zf * Real.log ((q : ℝ) * T') +
          ((2 / Real.pi + 1) * Real.log ((q : ℝ) * T) + 4) := htri.trans (add_le_add (add_le_add hN_diff hN_T') hM_diff)
    _ ≤ 6 * jensenUnitZeroDensityConst * Real.log ((q : ℝ) * T) +
          C_zf * (2 * Real.log ((q : ℝ) * T)) +
          ((2 / Real.pi + 1) * Real.log ((q : ℝ) * T) + 8 * Real.log ((q : ℝ) * T)) := by gcongr
    _ ≤ C * Real.log ((q : ℝ) * T) := by
        have : 0 ≤ Real.log ((q : ℝ) * T) := by linarith
        simp only [C]
        nlinarith

theorem zeroCountL_isBigO {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    (H : RiemannVonMangoldtContourHypothesis χ) :
    (fun T : ℝ ↦ (zeroCountL χ T : ℝ) -
        (T / Real.pi) * Real.log ((q : ℝ) * T / (2 * Real.pi * Real.exp 1))) =O[atTop]
      (fun T : ℝ ↦ Real.log ((q : ℝ) * T)) := by
  obtain ⟨C, _, hbd⟩ := zeroCountL_asymptotic hχ H
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with T hT
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hlog0 : 0 ≤ Real.log ((q : ℝ) * T) := Real.log_nonneg (by nlinarith)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hlog0]
  exact hbd T hT

end ZeroCountingAndRiemannVonMangoldt

end AnalyticNumberTheory.DirichletLFunctions
