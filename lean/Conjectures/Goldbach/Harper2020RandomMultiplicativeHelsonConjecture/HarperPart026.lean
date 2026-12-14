import Conjectures.Goldbach.Harper2020RandomMultiplicativeHelsonConjecture.HarperPart003
import Conjectures.Goldbach.Harper2020RandomMultiplicativeHelsonConjecture.HarperPart017
import Conjectures.Goldbach.Harper2020RandomMultiplicativeHelsonConjecture.HarperPart021
import Conjectures.Goldbach.Harper2020RandomMultiplicativeHelsonConjecture.HarperPart024
import Conjectures.Goldbach.Harper2020RandomMultiplicativeHelsonConjecture.HarperPart025

/- Copyright (c) 2026 Christopher Atherfold, Maxim Gerspach, Jad Hamdan.
Released under the Apache License, Version 2.0 (repository LICENSE).
Source: https://github.com/MaximGerspach/low-moments-extended-rademacher
Revision cc21674259519107483483117f4e7fc042c5ad7b. Adapted to the 4.36 library. -/

/- Source: RMF.Probability.RademacherPeriodisation -/
section HarperUnit111
open MeasureTheory ProbabilityTheory

namespace RMF

variable {Ω' : Type*} [MeasurableSpace Ω']

lemma integrable_setIntegral_normSq_shiftLine_rademacher
    {Y : ℕ → Ω' → ℂ} {ν : Measure Ω'} (hY : IsRademacherPrimeValues Y ν) (y : ℕ) {σ : ℝ}
    (hσ0 : 0 < 1 / 2 + σ) (n : ℝ) :
    Integrable (fun ω => ∫ t in Set.Ioc n (n + 1),
      ‖randomEulerProduct (fun ω => squarefreeExtension fun p => Y p ω) y
        (shiftLine σ t) ω‖ ^ 2) ν := by
  have hInt := integrable_uncurry_indicator_normSq_rademacher hY y hσ0
    (fun _ => Set.univ) (fun _ => MeasurableSet.univ) (by simp)
    (T := Set.Ioc n (n + 1)) (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  simp only [Set.indicator_univ] at hInt
  have hslice := hInt.integral_prod_left
  simpa only [Function.uncurry_apply_pair] using hslice

lemma integral_setIntegral_normSq_shiftLine_eq_rademacher
    {Y : ℕ → Ω' → ℂ} {ν : Measure Ω'} (hY : IsRademacherPrimeValues Y ν) (y : ℕ) {σ : ℝ}
    (hσ0 : 0 < 1 / 2 + σ) (n : ℝ) :
    (∫ ω, (∫ t in Set.Ioc n (n + 1),
        ‖randomEulerProduct (fun ω => squarefreeExtension fun p => Y p ω) y
          (shiftLine σ t) ω‖ ^ 2) ∂ν)
      = ∫ ω, ‖randomEulerProduct (fun ω => squarefreeExtension fun p => Y p ω) y
          (shiftLine σ 0) ω‖ ^ 2 ∂ν := by
  haveI : IsProbabilityMeasure ν := hY.isProbabilityMeasure
  have hf' : IsRademacherRMF (fun ω => squarefreeExtension fun p => Y p ω) ν := hY.isRademacherRMF
  have hInt := integrable_uncurry_indicator_normSq_rademacher hY y hσ0
    (fun _ => Set.univ) (fun _ => MeasurableSet.univ) (by simp)
    (T := Set.Ioc n (n + 1)) (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  simp only [Set.indicator_univ] at hInt
  have hpt : ∀ t ∈ Set.Ioc n (n + 1),
      (∫ ω, ‖randomEulerProduct (fun ω => squarefreeExtension fun p => Y p ω) y
          (shiftLine σ t) ω‖ ^ 2 ∂ν)
        = ∫ ω, ‖randomEulerProduct (fun ω => squarefreeExtension fun p => Y p ω) y
            (shiftLine σ 0) ω‖ ^ 2 ∂ν :=
    fun t _ => hf'.integral_normSq_shiftLine_eq y (σ := σ) t 0
  rw [integral_integral_swap hInt, setIntegral_congr_fun measurableSet_Ioc hpt,
    setIntegral_const, Real.volume_real_Ioc_of_le (by linarith)]
  simp

lemma integral_rpow_setIntegral_normSq_shiftLine_le_rademacher
    {Y : ℕ → Ω' → ℂ} {ν : Measure Ω'} (hY : IsRademacherPrimeValues Y ν) (y : ℕ) {σ : ℝ}
    (hσ0 : 0 < 1 / 2 + σ) (n : ℝ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (∫ ω, (∫ t in Set.Ioc n (n + 1),
        ‖randomEulerProduct (fun ω => squarefreeExtension fun p => Y p ω) y
          (shiftLine σ t) ω‖ ^ 2) ^ q ∂ν)
      ≤ (∫ ω, ‖randomEulerProduct (fun ω => squarefreeExtension fun p => Y p ω) y
          (shiftLine σ 0) ω‖ ^ 2 ∂ν) ^ q := by
  haveI : IsProbabilityMeasure ν := hY.isProbabilityMeasure
  have hg := integrable_setIntegral_normSq_shiftLine_rademacher hY y hσ0 n
  have hnn : ∀ᵐ ω ∂ν, (∫ t in Set.Ioc n (n + 1),
      ‖randomEulerProduct (fun ω => squarefreeExtension fun p => Y p ω) y
        (shiftLine σ t) ω‖ ^ 2) ∈ Set.Ici (0 : ℝ) :=
    Filter.Eventually.of_forall fun ω =>
      setIntegral_nonneg measurableSet_Ioc fun t _ => by positivity
  have hgq := integrable_rpow_of_integrable hg (hnn.mono fun ω h => h) hq0 hq1
  refine le_trans (integral_rpow_le_rpow_integral hq0 hq1 hnn hg hgq) (le_of_eq ?_)
  rw [integral_setIntegral_normSq_shiftLine_eq_rademacher hY y hσ0 n]

end RMF
end HarperUnit111

/- Source: RMF.Probability.MaximalBarrier -/
section HarperUnit112
open MeasureTheory ProbabilityTheory

namespace RMF

lemma four_le_floor_blockScale {ϑ : ℝ} (hϑ : 1 ≤ ϑ) (j : ℕ) : 4 ≤ ⌊blockScale ϑ j⌋₊ := by
  have he1 : (2 : ℝ) ≤ Real.exp 1 := by nlinarith [Real.exp_one_gt_d9]
  have h1 : (1 : ℝ) ≤ (j : ℝ) + ϑ := by
    have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    linarith
  have h2 : (2 : ℝ) ≤ Real.exp ((j : ℝ) + ϑ) := le_trans he1 (Real.exp_le_exp.2 h1)
  have h4 : (4 : ℝ) ≤ blockScale ϑ j := by
    rw [blockScale]
    calc (4 : ℝ) = 2 * 2 := by norm_num
      _ ≤ Real.exp 1 * Real.exp 1 := by nlinarith
      _ = Real.exp 2 := by rw [← Real.exp_add]; norm_num
      _ ≤ Real.exp (Real.exp ((j : ℝ) + ϑ)) := Real.exp_le_exp.2 h2
  exact Nat.le_floor (by exact_mod_cast h4)

lemma log_log_floor_blockScale_le {ϑ : ℝ} (hϑ : 1 ≤ ϑ) (j : ℕ) :
    Real.log (Real.log ((⌊blockScale ϑ j⌋₊ : ℕ) : ℝ)) ≤ (j : ℝ) + ϑ := by
  have hM4 := four_le_floor_blockScale hϑ j
  have h2 : (2 : ℝ) ≤ ((⌊blockScale ϑ j⌋₊ : ℕ) : ℝ) := by
    have h : (2 : ℕ) ≤ ⌊blockScale ϑ j⌋₊ := by omega
    exact_mod_cast h
  have hfl : ((⌊blockScale ϑ j⌋₊ : ℕ) : ℝ) ≤ blockScale ϑ j :=
    Nat.floor_le (blockScale_pos ϑ j).le
  have hl1 : (0 : ℝ) < Real.log ((⌊blockScale ϑ j⌋₊ : ℕ) : ℝ) := Real.log_pos (by linarith)
  have hstep : Real.log ((⌊blockScale ϑ j⌋₊ : ℕ) : ℝ) ≤ Real.log (blockScale ϑ j) :=
    Real.log_le_log (by linarith) hfl
  calc Real.log (Real.log ((⌊blockScale ϑ j⌋₊ : ℕ) : ℝ))
      ≤ Real.log (Real.log (blockScale ϑ j)) := Real.log_le_log hl1 hstep
    _ = (j : ℝ) + ϑ := log_log_blockScale ϑ j

lemma le_log_log_floor_blockScale {ϑ : ℝ} (hϑ : 1 ≤ ϑ) (j : ℕ) :
    (j : ℝ) + ϑ - 1 ≤ Real.log (Real.log ((⌊blockScale ϑ j⌋₊ : ℕ) : ℝ)) := by
  have hM4 := four_le_floor_blockScale hϑ j
  have hxpos : (0 : ℝ) < blockScale ϑ j := blockScale_pos ϑ j
  have hfl : ((⌊blockScale ϑ j⌋₊ : ℕ) : ℝ) ≤ blockScale ϑ j := Nat.floor_le hxpos.le
  have hx4 : (4 : ℝ) ≤ blockScale ϑ j := by
    have h : ((4 : ℕ) : ℝ) ≤ ((⌊blockScale ϑ j⌋₊ : ℕ) : ℝ) := by exact_mod_cast hM4
    push_cast at h
    linarith
  have hlt := Nat.lt_floor_add_one (blockScale ϑ j)
  have hhalf : blockScale ϑ j / 2 ≤ ((⌊blockScale ϑ j⌋₊ : ℕ) : ℝ) := by linarith
  have hu1 : (1 : ℝ) ≤ (j : ℝ) + ϑ := by
    have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    linarith
  have hlogx : Real.log (blockScale ϑ j) = Real.exp ((j : ℝ) + ϑ) := by
    rw [blockScale, Real.log_exp]
  have hlog2 : Real.log 2 ≤ 7 / 10 :=
    le_of_lt (lt_of_lt_of_le Real.log_two_lt_d9 (by norm_num))
  have hkey : Real.exp ((j : ℝ) + ϑ - 1) ≤ Real.log (blockScale ϑ j) - Real.log 2 := by
    rw [hlogx, Real.exp_sub]
    have he : (27 / 10 : ℝ) < Real.exp 1 :=
      lt_of_le_of_lt (by norm_num) Real.exp_one_gt_d9
    have h1 : Real.exp 1 ≤ Real.exp ((j : ℝ) + ϑ) := Real.exp_le_exp.2 hu1
    have hdiv : Real.exp ((j : ℝ) + ϑ) / Real.exp 1
        ≤ Real.exp ((j : ℝ) + ϑ) / (27 / 10) :=
      div_le_div_of_nonneg_left (Real.exp_pos _).le (by norm_num) he.le
    linarith
  have hstep : Real.log (blockScale ϑ j) - Real.log 2
      ≤ Real.log ((⌊blockScale ϑ j⌋₊ : ℕ) : ℝ) := by
    have h1 : Real.log (blockScale ϑ j / 2)
        ≤ Real.log ((⌊blockScale ϑ j⌋₊ : ℕ) : ℝ) :=
      Real.log_le_log (by positivity) hhalf
    rwa [Real.log_div (ne_of_gt hxpos) (by norm_num)] at h1
  have hpos2 : (0 : ℝ) < Real.log (blockScale ϑ j) - Real.log 2 :=
    lt_of_lt_of_le (Real.exp_pos _) hkey
  calc (j : ℝ) + ϑ - 1 = Real.log (Real.exp ((j : ℝ) + ϑ - 1)) := (Real.log_exp _).symm
    _ ≤ Real.log (Real.log (blockScale ϑ j) - Real.log 2) :=
        Real.log_le_log (Real.exp_pos _) hkey
    _ ≤ Real.log (Real.log ((⌊blockScale ϑ j⌋₊ : ℕ) : ℝ)) := Real.log_le_log hpos2 hstep

theorem exists_const_sum_primesBelow_blockScale_le :
    ∃ C > 0, ∀ ϑ : ℝ, 1 ≤ ϑ → ∀ j : ℕ,
      (∑ p ∈ Nat.primesBelow (⌊blockScale ϑ j⌋₊ + 1), (p : ℝ) ^ (-2 * (1 / 2 : ℝ)))
            ≤ (j : ℝ) + ϑ + C
        ∧ (j : ℝ) + ϑ - C
            ≤ ∑ p ∈ Nat.primesBelow (⌊blockScale ϑ j⌋₊ + 1),
                (p : ℝ) ^ (-2 * (1 / 2 : ℝ))
        ∧ (∑ p ∈ Nat.primesBelow (⌊blockScale ϑ j⌋₊ + 1),
              (p : ℝ) ^ (-2 * (1 / 2 : ℝ)) * Real.log p)
            ≤ Real.exp ((j : ℝ) + ϑ) + C := by
  obtain ⟨CM, hCM, hM⟩ := exists_abs_sum_primesBelow_inv_sub_log_log_le
  refine ⟨CM + Real.log 4 + Real.log 2 + 5, by positivity, fun ϑ hϑ j => ?_⟩
  have hlog4 : (0 : ℝ) ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hlog2 : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hM4 : 4 ≤ ⌊blockScale ϑ j⌋₊ := four_le_floor_blockScale hϑ j
  have hMer := abs_le.1 (hM ⌊blockScale ϑ j⌋₊ (by omega))
  refine ⟨?_, ?_, ?_⟩
  · rw [sum_primesBelow_rpow_half]
    have hup := log_log_floor_blockScale_le hϑ j
    linarith [hMer.2]
  · rw [sum_primesBelow_rpow_half]
    have hlow := le_log_log_floor_blockScale hϑ j
    linarith [hMer.1]
  · rw [sum_primesBelow_rpow_half_mul_log]
    have h := sum_primesBelow_log_div_le (y := ⌊blockScale ϑ j⌋₊ + 1) (by omega)
    have hxpos : (0 : ℝ) < blockScale ϑ j := blockScale_pos ϑ j
    have hfl : ((⌊blockScale ϑ j⌋₊ : ℕ) : ℝ) ≤ blockScale ϑ j := Nat.floor_le hxpos.le
    have hx4 : (4 : ℝ) ≤ blockScale ϑ j := by
      have h4 : ((4 : ℕ) : ℝ) ≤ ((⌊blockScale ϑ j⌋₊ : ℕ) : ℝ) := by exact_mod_cast hM4
      push_cast at h4
      linarith
    have hle2 : ((⌊blockScale ϑ j⌋₊ + 1 : ℕ) : ℝ) ≤ 2 * blockScale ϑ j := by
      push_cast
      linarith
    have hlogM : Real.log ((⌊blockScale ϑ j⌋₊ + 1 : ℕ) : ℝ)
        ≤ Real.log 2 + Real.exp ((j : ℝ) + ϑ) := by
      have hle := Real.log_le_log (by positivity) hle2
      rw [Real.log_mul (by norm_num) (ne_of_gt hxpos), blockScale, Real.log_exp] at hle
      exact hle
    linarith

theorem exists_const_sum_primesIco_blockScale_le :
    ∃ C > 0, ∀ ϑ : ℝ, 1 ≤ ϑ → ∀ j : ℕ,
      (∑ p ∈ primesIco (⌊blockScale ϑ 0⌋₊ + 1) (⌊blockScale ϑ j⌋₊ + 1),
            (p : ℝ) ^ (-2 * (1 / 2 : ℝ)))
            ≤ (j : ℝ) + C
        ∧ (j : ℝ) - C
            ≤ ∑ p ∈ primesIco (⌊blockScale ϑ 0⌋₊ + 1) (⌊blockScale ϑ j⌋₊ + 1),
                (p : ℝ) ^ (-2 * (1 / 2 : ℝ))
        ∧ (∑ p ∈ primesIco (⌊blockScale ϑ 0⌋₊ + 1) (⌊blockScale ϑ j⌋₊ + 1),
              (p : ℝ) ^ (-2 * (1 / 2 : ℝ)) * Real.log p)
            ≤ Real.exp ((j : ℝ) + ϑ) + C := by
  obtain ⟨C, hC, h⟩ := exists_const_sum_primesBelow_blockScale_le
  refine ⟨2 * C, by linarith, fun ϑ hϑ j => ?_⟩
  have hmono : ⌊blockScale ϑ 0⌋₊ + 1 ≤ ⌊blockScale ϑ j⌋₊ + 1 := by
    have := Nat.floor_le_floor (blockScale_mono ϑ (Nat.zero_le j))
    omega
  have hsub : Nat.primesBelow (⌊blockScale ϑ 0⌋₊ + 1) ⊆ Nat.primesBelow (⌊blockScale ϑ j⌋₊ + 1) :=
    primesBelow_mono hmono
  have hsplit : ∀ g : ℕ → ℝ,
      (∑ p ∈ primesIco (⌊blockScale ϑ 0⌋₊ + 1) (⌊blockScale ϑ j⌋₊ + 1), g p)
        = (∑ p ∈ Nat.primesBelow (⌊blockScale ϑ j⌋₊ + 1), g p)
          - ∑ p ∈ Nat.primesBelow (⌊blockScale ϑ 0⌋₊ + 1), g p := by
    intro g
    simp only [primesIco]
    rw [eq_sub_iff_add_eq]
    exact Finset.sum_sdiff hsub
  obtain ⟨hupj, hlowj, hPj⟩ := h ϑ hϑ j
  obtain ⟨hup0, hlow0, -⟩ := h ϑ hϑ 0
  push_cast at hup0 hlow0
  refine ⟨?_, ?_, ?_⟩
  · rw [hsplit]
    linarith
  · rw [hsplit]
    linarith
  · have hstep : (∑ p ∈ primesIco (⌊blockScale ϑ 0⌋₊ + 1) (⌊blockScale ϑ j⌋₊ + 1),
          (p : ℝ) ^ (-2 * (1 / 2 : ℝ)) * Real.log p)
        ≤ ∑ p ∈ Nat.primesBelow (⌊blockScale ϑ j⌋₊ + 1),
            (p : ℝ) ^ (-2 * (1 / 2 : ℝ)) * Real.log p := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
      · intro p hp
        rw [mem_primesIco] at hp
        exact Nat.mem_primesBelow.2 ⟨hp.2.2, hp.1⟩
      · intro p hp _
        have hpp := Nat.prime_of_mem_primesBelow hp
        have h1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.one_lt.le
        have hlog : (0 : ℝ) ≤ Real.log p := Real.log_nonneg h1
        have hpow : (0 : ℝ) ≤ (p : ℝ) ^ (-2 * (1 / 2 : ℝ)) :=
          Real.rpow_nonneg (by linarith) _
        positivity
    linarith

theorem exists_const_sum_primesIco_rpow_log_le :
    ∃ C > 0, ∀ (ϑ δ : ℝ), 1 ≤ ϑ → 0 ≤ δ → ∀ j : ℕ,
      (∑ p ∈ primesIco (⌊blockScale ϑ 0⌋₊ + 1) (⌊blockScale ϑ j⌋₊ + 1),
          (p : ℝ) ^ (-2 * (1 / 2 + δ)) * Real.log p)
        ≤ Real.exp ((j : ℝ) + ϑ) + C := by
  obtain ⟨C, hC, h⟩ := exists_const_sum_primesIco_blockScale_le
  refine ⟨C, hC, ?_⟩
  intro ϑ δ hϑ hδ j
  refine le_trans (Finset.sum_le_sum ?_) (h ϑ hϑ j).2.2
  intro p hp
  have hpp : Nat.Prime p := prime_of_mem_primesIco hp
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.two_le
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by linarith
  have hlog : (0 : ℝ) ≤ Real.log p := Real.log_nonneg hp1
  have hrp : ((p : ℝ)) ^ (-2 * (1 / 2 + δ)) ≤ ((p : ℝ)) ^ (-2 * (1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
  exact mul_le_mul_of_nonneg_right hrp hlog

theorem exists_const_sum_primesIco_rpow_log_le_signed :
    ∃ C > 0, ∀ (ϑ δ : ℝ), 1 ≤ ϑ → ∀ j : ℕ,
      (0 ≤ δ ∨ |δ| * Real.log (blockScale ϑ j) ≤ 1) →
      (∑ p ∈ primesIco (⌊blockScale ϑ 0⌋₊ + 1) (⌊blockScale ϑ j⌋₊ + 1),
          (p : ℝ) ^ (-2 * (1 / 2 + δ)) * Real.log p)
        ≤ Real.exp 2 * Real.exp ((j : ℝ) + ϑ) + Real.exp 2 * C := by
  obtain ⟨C, hC, h⟩ := exists_const_sum_primesIco_blockScale_le
  refine ⟨C, hC, ?_⟩
  intro ϑ δ hϑ j hδ
  have hsum := (h ϑ hϑ j).2.2
  have hbound : (∑ p ∈ primesIco (⌊blockScale ϑ 0⌋₊ + 1) (⌊blockScale ϑ j⌋₊ + 1),
        (p : ℝ) ^ (-2 * (1 / 2 + δ)) * Real.log p)
      ≤ Real.exp 2 * ∑ p ∈ primesIco (⌊blockScale ϑ 0⌋₊ + 1) (⌊blockScale ϑ j⌋₊ + 1),
        (p : ℝ) ^ (-2 * (1 / 2 : ℝ)) * Real.log p := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    have hpp : Nat.Prime p := prime_of_mem_primesIco hp
    have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpp.pos
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.one_lt.le
    have hlog : (0 : ℝ) ≤ Real.log p := Real.log_nonneg hp1
    
    have hfac : (p : ℝ) ^ (-2 * (1 / 2 + δ))
        = (p : ℝ) ^ (-2 * (1 / 2 : ℝ)) * Real.exp (-(2 * δ * Real.log p)) := by
      rw [Real.rpow_def_of_pos hp0, Real.rpow_def_of_pos hp0, ← Real.exp_add]
      congr 1
      ring
    have hexp : Real.exp (-(2 * δ * Real.log p)) ≤ Real.exp 2 := by
      refine Real.exp_le_exp.2 ?_
      rcases hδ with hδ0 | hδj
      · nlinarith [mul_nonneg hδ0 hlog]
      · have hpj : Real.log p ≤ Real.log (blockScale ϑ j) := by
          have hlt := (mem_primesIco.1 hp).2.2
          have h1 : p ≤ ⌊blockScale ϑ j⌋₊ := by omega
          have hpfl : (p : ℝ) ≤ blockScale ϑ j :=
            le_trans (by exact_mod_cast h1) (Nat.floor_le (blockScale_pos ϑ j).le)
          exact Real.log_le_log hp0 hpfl
        have h2 : |δ| * Real.log p ≤ 1 :=
          le_trans (mul_le_mul_of_nonneg_left hpj (abs_nonneg δ)) hδj
        nlinarith [mul_le_mul_of_nonneg_right (neg_abs_le δ) hlog]
    rw [hfac]
    have hq0 : (0 : ℝ) ≤ (p : ℝ) ^ (-2 * (1 / 2 : ℝ)) := Real.rpow_nonneg hp0.le _
    calc (p : ℝ) ^ (-2 * (1 / 2 : ℝ)) * Real.exp (-(2 * δ * Real.log p)) * Real.log p
        ≤ (p : ℝ) ^ (-2 * (1 / 2 : ℝ)) * Real.exp 2 * Real.log p :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp hq0) hlog
      _ = Real.exp 2 * ((p : ℝ) ^ (-2 * (1 / 2 : ℝ)) * Real.log p) := by ring
  calc _ ≤ Real.exp 2 * ∑ p ∈ primesIco (⌊blockScale ϑ 0⌋₊ + 1) (⌊blockScale ϑ j⌋₊ + 1),
        (p : ℝ) ^ (-2 * (1 / 2 : ℝ)) * Real.log p := hbound
    _ ≤ Real.exp 2 * (Real.exp ((j : ℝ) + ϑ) + C) :=
        mul_le_mul_of_nonneg_left hsum (Real.exp_pos 2).le
    _ = Real.exp 2 * Real.exp ((j : ℝ) + ϑ) + Real.exp 2 * C := by ring

lemma exists_lt_mem_Ico_of_lt {h ρ w : ℝ} {N : ℕ} (hρ : 0 < ρ) (h0 : 0 ≤ h) (h1 : h < w)
    (hN : w ≤ (N : ℝ) * ρ) :
    ∃ k : ℕ, k < N ∧ h ∈ Set.Ico ((k : ℝ) * ρ) ((k : ℝ) * ρ + ρ) := by
  have hfl : ((⌊h / ρ⌋₊ : ℕ) : ℝ) ≤ h / ρ := Nat.floor_le (by positivity)
  have hlt : h / ρ < ((⌊h / ρ⌋₊ : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one _
  have hlow : ((⌊h / ρ⌋₊ : ℕ) : ℝ) * ρ ≤ h := (le_div_iff₀ hρ).1 hfl
  have hhigh : h < ((⌊h / ρ⌋₊ : ℕ) : ℝ) * ρ + ρ := by
    have h := (div_lt_iff₀ hρ).1 hlt
    linarith
  refine ⟨⌊h / ρ⌋₊, ?_, hlow, hhigh⟩
  have hkN : ((⌊h / ρ⌋₊ : ℕ) : ℝ) * ρ < (N : ℝ) * ρ := by linarith
  exact_mod_cast lt_of_mul_lt_mul_right hkN hρ.le

lemma exists_lt_mem_Ico {h ρ : ℝ} {N : ℕ} (hρ : 0 < ρ) (h0 : 0 ≤ h) (h1 : h < 1)
    (hN : 1 ≤ (N : ℝ) * ρ) :
    ∃ k : ℕ, k < N ∧ h ∈ Set.Ico ((k : ℝ) * ρ) ((k : ℝ) * ρ + ρ) :=
  exists_lt_mem_Ico_of_lt hρ h0 h1 hN

lemma barrier_upper_exponent_le {τ A b a C₀ : ℝ} (ha : 0 < a) (hle : a ≤ τ + C₀)
    (hu : 0 < τ + C₀) :
    τ + 2 * A + 2 * b - C₀ ≤ (A + τ + b) ^ 2 / a := by
  have h1 : (A + τ + b) ^ 2 / (τ + C₀) ≤ (A + τ + b) ^ 2 / a :=
    div_le_div_of_nonneg_left (sq_nonneg _) ha hle
  have h2 := two_mul_add_le_sq_div (A := A + b - C₀) (j := τ + C₀) hu
  rw [show A + b - C₀ + (τ + C₀) = A + τ + b from by ring] at h2
  linarith

lemma barrier_lower_exponent_le {τ A b a C₀ : ℝ} (hC₀ : 1 ≤ C₀) (hτ : 8 * C₀ ≤ τ)
    (hA : A ≤ 4 * τ) (hb : b ≤ τ) (hle : a ≤ τ + C₀) (hge : τ - C₀ ≤ a) :
    τ + 2 * A + 2 * b ≤ (20 * τ - 4 * a) ^ 2 / a := by
  have hτ0 : (0 : ℝ) < τ := by linarith
  have hapos : (0 : ℝ) < a := by linarith
  have hW : 31 * τ / 2 ≤ 20 * τ - 4 * a := by linarith
  have haup : a ≤ 9 * τ / 8 := by linarith
  have hlhs : τ + 2 * A + 2 * b ≤ 11 * τ := by linarith
  rw [le_div_iff₀ hapos]
  calc (τ + 2 * A + 2 * b) * a ≤ 11 * τ * (9 * τ / 8) :=
        mul_le_mul hlhs haup hapos.le (by linarith)
    _ ≤ (31 * τ / 2) ^ 2 := by nlinarith [sq_nonneg τ]
    _ ≤ (20 * τ - 4 * a) ^ 2 := by nlinarith [hW, hτ0]

theorem IsSteinhausRMF.exists_const_measureReal_index_le_of_le {Ω : Type*} [MeasurableSpace Ω]
    (Δ : ℝ) (hΔ : 1 ≤ Δ) :
    ∃ C > 0, ∀ (f : Ω → ArithmeticFunction ℂ) (μ : Measure Ω), IsSteinhausRMF f μ →
      ∀ (ϑ A b c δ : ℝ) (j : ℕ), 1 ≤ ϑ → 0 ≤ A → 0 ≤ b → 20 ≤ c → 0 ≤ δ →
        (∑ p ∈ primesIco (⌊blockScale ϑ 0⌋₊ + 1) (⌊blockScale ϑ j⌋₊ + 1),
            (p : ℝ) ^ (-2 * (1 / 2 + δ))) ≤ (j : ℝ) + Δ →
        (j : ℝ) - Δ ≤ ∑ p ∈ primesIco (⌊blockScale ϑ 0⌋₊ + 1) (⌊blockScale ϑ j⌋₊ + 1),
            (p : ℝ) ^ (-2 * (1 / 2 + δ)) →
        (∑ p ∈ primesIco (⌊blockScale ϑ 0⌋₊ + 1) (⌊blockScale ϑ j⌋₊ + 1),
            (p : ℝ) ^ (-2 * (1 / 2 + δ)) * Real.log p) ≤ Real.exp ((j : ℝ) + ϑ) + Δ →
        C ≤ (j : ℝ) → A ≤ 4 * (j : ℝ) → b ≤ (j : ℝ) →
          μ.real {ω | ∃ h ∈ Set.Ico (0 : ℝ) 1,
              Real.log ‖randomEulerProductIco f (⌊blockScale ϑ 0⌋₊ + 1) (⌊blockScale ϑ j⌋₊ + 1)
                  (heightLine (1 / 2 + δ) h) ω‖
                ∉ Set.Icc (-A - c * (j : ℝ)) (A + (j : ℝ) + b)}
            ≤ C * Real.exp ϑ * Real.exp (-(2 * A)) * Real.exp (-(2 * b)) := by
  obtain ⟨Λ, hΛdef⟩ : ∃ Λ : ℝ, Λ = Δ + 40 := ⟨_, rfl⟩
  have hΛ1 : (1 : ℝ) ≤ Λ := by rw [hΛdef]; linarith
  obtain ⟨Cu, hCu, Hu⟩ := IsSteinhausRMF.exists_measure_exists_gt_le_shift
    (Ω := Ω) (σ₀ := 1 / 2) (Λ := Λ) (by norm_num) hΛ1
  obtain ⟨Cl, hCl, Hl⟩ := IsSteinhausRMF.exists_measure_exists_lt_le
    (Ω := Ω) (σ₀ := 1 / 2) (Λ := Λ) (by norm_num) hΛ1
  refine ⟨max (8 * Δ) (2 * (Cu + Cl) * Real.exp Δ), ?_, ?_⟩
  · exact lt_of_lt_of_le (by linarith : (0 : ℝ) < 8 * Δ) (le_max_left _ _)
  intro f μ hf ϑ A b c δ j hϑ hA0 hb0 hc hδ0 hupA hlowA hP hτC hA hb
  have hDone : (1 : ℝ) ≤ Δ := hΔ
  have hδσ : (1 : ℝ) / 2 ≤ 1 / 2 + δ := by linarith
  haveI := hf.isProbabilityMeasure
  set τ := (j : ℝ) with hτdef
  have hτ8 : 8 * Δ ≤ τ := le_trans (le_max_left _ _) hτC
  have hτ0 : (0 : ℝ) < τ := by linarith
  set a := ∑ p ∈ primesIco (⌊blockScale ϑ 0⌋₊ + 1) (⌊blockScale ϑ j⌋₊ + 1),
    (p : ℝ) ^ (-2 * (1 / 2 + δ)) with hadef
  clear_value τ a
  have hale : a ≤ τ + Δ := by linarith
  have hage : τ - Δ ≤ a := by linarith
  have ha1 : (1 : ℝ) ≤ a := by linarith
  have hapos : (0 : ℝ) < a := by linarith
  
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℝ, ρ = Real.exp (-(τ + ϑ)) := ⟨_, rfl⟩
  have hρ0 : (0 : ℝ) < ρ := by rw [hρdef]; exact Real.exp_pos _
  have hρ1 : ρ ≤ 1 := by
    rw [hρdef, Real.exp_le_one_iff]
    linarith
  have hρinv : Real.exp (τ + ϑ) * ρ = 1 := by
    rw [hρdef, ← Real.exp_add]
    simp
  obtain ⟨N, hNdef⟩ : ∃ N : ℕ, N = ⌈Real.exp (τ + ϑ)⌉₊ := ⟨_, rfl⟩
  have hNge : Real.exp (τ + ϑ) ≤ (N : ℝ) := by rw [hNdef]; exact Nat.le_ceil _
  have hNle : (N : ℝ) ≤ 2 * Real.exp (τ + ϑ) := by
    rw [hNdef]
    have hce := Nat.ceil_lt_add_one (Real.exp_pos (τ + ϑ)).le
    have hone : (1 : ℝ) ≤ Real.exp (τ + ϑ) := Real.one_le_exp (by linarith)
    linarith
  have hNρ : (1 : ℝ) ≤ (N : ℝ) * ρ := by
    have h := mul_le_mul_of_nonneg_right hNge hρ0.le
    linarith
  
  have hrP : ρ * (∑ p ∈ primesIco (⌊blockScale ϑ 0⌋₊ + 1) (⌊blockScale ϑ j⌋₊ + 1),
      (p : ℝ) ^ (-2 * (1 / 2 + δ)) * Real.log p) ≤ Λ := by
    have h1 := mul_le_mul_of_nonneg_left hP hρ0.le
    have h2 : ρ * (Real.exp (τ + ϑ) + Δ) = 1 + ρ * Δ := by
      rw [mul_add, mul_comm ρ (Real.exp (τ + ϑ)), hρinv]
    have h3 : ρ * Δ ≤ Δ := by nlinarith
    rw [hΛdef]
    linarith
  have h41 : (41 : ℝ) ≤ Λ := by rw [hΛdef]; linarith
  have h78 : 7 * τ / 8 ≤ a := by linarith
  have hbig : (41 : ℝ) * (7 * τ / 8) ≤ Λ * a :=
    mul_le_mul h41 h78 (by linarith) (by linarith)
  have hVΛ : A + τ + b ≤ Λ * a := by linarith
  have hWΛ : 20 * τ - 4 * a ≤ Λ * a := by linarith
  have hW0 : (0 : ℝ) ≤ 20 * τ - 4 * a := by linarith
  have hV0 : (0 : ℝ) ≤ A + τ + b := by linarith
  
  have ha1' : (1 : ℝ) ≤ ∑ p ∈ primesIco (⌊blockScale ϑ 0⌋₊ + 1) (⌊blockScale ϑ j⌋₊ + 1),
      (p : ℝ) ^ (-2 * (1 / 2 + δ)) := hadef ▸ ha1
  have hVΛ' : A + τ + b ≤ Λ * (∑ p ∈ primesIco (⌊blockScale ϑ 0⌋₊ + 1) (⌊blockScale ϑ j⌋₊ + 1),
      (p : ℝ) ^ (-2 * (1 / 2 + δ))) := hadef ▸ hVΛ
  have hWΛ' : 20 * τ - 4 * (∑ p ∈ primesIco (⌊blockScale ϑ 0⌋₊ + 1) (⌊blockScale ϑ j⌋₊ + 1),
        (p : ℝ) ^ (-2 * (1 / 2 + δ)))
      ≤ Λ * (∑ p ∈ primesIco (⌊blockScale ϑ 0⌋₊ + 1) (⌊blockScale ϑ j⌋₊ + 1),
        (p : ℝ) ^ (-2 * (1 / 2 + δ))) := hadef ▸ hWΛ
  have hW0' : (0 : ℝ) ≤ 20 * τ
      - 4 * (∑ p ∈ primesIco (⌊blockScale ϑ 0⌋₊ + 1) (⌊blockScale ϑ j⌋₊ + 1),
      (p : ℝ) ^ (-2 * (1 / 2 + δ))) := hadef ▸ hW0
  
  have hexpU : Real.exp (τ + ϑ) * Real.exp (-((A + τ + b) ^ 2 / a))
      ≤ Real.exp ϑ * (Real.exp Δ * (Real.exp (-(2 * A)) * Real.exp (-(2 * b)))) := by
    have hkey := barrier_upper_exponent_le (τ := τ) (A := A) (b := b) (a := a) (C₀ := Δ)
      hapos hale (by linarith)
    have e1 : Real.exp (τ + ϑ) * Real.exp (-((A + τ + b) ^ 2 / a))
        = Real.exp (τ + ϑ + -((A + τ + b) ^ 2 / a)) := (Real.exp_add _ _).symm
    have e2 : Real.exp ϑ * (Real.exp Δ * (Real.exp (-(2 * A)) * Real.exp (-(2 * b))))
        = Real.exp (ϑ + (Δ + (-(2 * A) + -(2 * b)))) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    rw [e1, e2]
    exact Real.exp_le_exp.2 (by linarith)
  have hexpL : Real.exp (τ + ϑ) * Real.exp (-((20 * τ - 4 * a) ^ 2 / a))
      ≤ Real.exp ϑ * (Real.exp Δ * (Real.exp (-(2 * A)) * Real.exp (-(2 * b)))) := by
    have hkey := barrier_lower_exponent_le (τ := τ) (A := A) (b := b) (a := a) (C₀ := Δ)
      hDone hτ8 hA hb hale hage
    have e1 : Real.exp (τ + ϑ) * Real.exp (-((20 * τ - 4 * a) ^ 2 / a))
        = Real.exp (τ + ϑ + -((20 * τ - 4 * a) ^ 2 / a)) := (Real.exp_add _ _).symm
    have e2 : Real.exp ϑ * (Real.exp Δ * (Real.exp (-(2 * A)) * Real.exp (-(2 * b))))
        = Real.exp (ϑ + (Δ + (-(2 * A) + -(2 * b)))) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    rw [e1, e2]
    exact Real.exp_le_exp.2 (by linarith)
  
  obtain ⟨Eup, hEup⟩ : ∃ E : ℕ → Set Ω, E = fun k : ℕ =>
      {ω | ∃ h ∈ Set.Ico ((k : ℝ) * ρ) ((k : ℝ) * ρ + ρ),
        A + τ + b < Real.log ‖randomEulerProductIco f (⌊blockScale ϑ 0⌋₊ + 1)
          (⌊blockScale ϑ j⌋₊ + 1) (heightLine (1 / 2 + δ) h) ω‖} := ⟨_, rfl⟩
  obtain ⟨Elo, hElo⟩ : ∃ E : ℕ → Set Ω, E = fun k : ℕ =>
      {ω | ∃ h ∈ Set.Ico ((k : ℝ) * ρ) ((k : ℝ) * ρ + ρ),
        20 * τ - 4 * a + 4 * a < -Real.log ‖randomEulerProductIco f (⌊blockScale ϑ 0⌋₊ + 1)
          (⌊blockScale ϑ j⌋₊ + 1) (heightLine (1 / 2 + δ) h) ω‖} := ⟨_, rfl⟩
  have hboundU : μ.real (⋃ k ∈ Finset.range N, Eup k)
      ≤ (N : ℝ) * (Cu * Real.exp (-((A + τ + b) ^ 2 / a))) := by
    refine le_trans (measureReal_biUnion_finset_le _ _) ?_
    have hterm : ∀ k ∈ Finset.range N,
        μ.real (Eup k) ≤ Cu * Real.exp (-((A + τ + b) ^ 2 / a)) := by
      intro k _
      have h := Hu f μ hf (1 / 2 + δ) (A + τ + b) ρ ((k : ℝ) * ρ) (⌊blockScale ϑ 0⌋₊ + 1)
        (⌊blockScale ϑ j⌋₊ + 1) hδσ hρ0 hV0 ha1' hVΛ' hrP
      rw [← hadef] at h
      simp only [hEup]
      exact h
    refine le_trans (Finset.sum_le_sum hterm) ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hboundL : μ.real (⋃ k ∈ Finset.range N, Elo k)
      ≤ (N : ℝ) * (Cl * Real.exp (-((20 * τ - 4 * a) ^ 2 / a))) := by
    refine le_trans (measureReal_biUnion_finset_le _ _) ?_
    have hterm : ∀ k ∈ Finset.range N,
        μ.real (Elo k) ≤ Cl * Real.exp (-((20 * τ - 4 * a) ^ 2 / a)) := by
      intro k _
      have h := Hl f μ hf (1 / 2 + δ)
        (20 * τ - 4 * (∑ p ∈ primesIco (⌊blockScale ϑ 0⌋₊ + 1) (⌊blockScale ϑ j⌋₊ + 1),
          (p : ℝ) ^ (-2 * (1 / 2 + δ)))) ρ ((k : ℝ) * ρ) (⌊blockScale ϑ 0⌋₊ + 1)
        (⌊blockScale ϑ j⌋₊ + 1) hδσ hρ0 hW0' ha1' hWΛ' hrP
      rw [← hadef] at h
      simp only [hElo]
      exact h
    refine le_trans (Finset.sum_le_sum hterm) ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  
  have hsub : {ω | ∃ h ∈ Set.Ico (0 : ℝ) 1,
      Real.log ‖randomEulerProductIco f (⌊blockScale ϑ 0⌋₊ + 1) (⌊blockScale ϑ j⌋₊ + 1)
          (heightLine (1 / 2 + δ) h) ω‖
        ∉ Set.Icc (-A - c * τ) (A + τ + b)}
      ⊆ (⋃ k ∈ Finset.range N, Eup k) ∪ (⋃ k ∈ Finset.range N, Elo k) := by
    rintro ω ⟨h, hh, hnot⟩
    obtain ⟨k, hkN, hk⟩ := exists_lt_mem_Ico hρ0 hh.1 hh.2 hNρ
    simp only [Set.mem_Icc, not_and_or, not_le] at hnot
    rcases hnot with hlt | hgt
    · refine Or.inr (Set.mem_biUnion (Finset.mem_range.2 hkN) ?_)
      simp only [hElo]
      have hct : 20 * τ ≤ c * τ := mul_le_mul_of_nonneg_right hc hτ0.le
      exact ⟨h, hk, by linarith⟩
    · refine Or.inl (Set.mem_biUnion (Finset.mem_range.2 hkN) ?_)
      simp only [hEup]
      exact ⟨h, hk, hgt⟩
  refine le_trans (measureReal_mono hsub (measure_ne_top _ _)) ?_
  refine le_trans (measureReal_union_le _ _) ?_
  have hU : (N : ℝ) * (Cu * Real.exp (-((A + τ + b) ^ 2 / a)))
      ≤ 2 * Cu * (Real.exp ϑ * (Real.exp Δ
        * (Real.exp (-(2 * A)) * Real.exp (-(2 * b))))) := by
    have h1 : (N : ℝ) * Real.exp (-((A + τ + b) ^ 2 / a))
        ≤ 2 * (Real.exp (τ + ϑ) * Real.exp (-((A + τ + b) ^ 2 / a))) := by
      have h := mul_le_mul_of_nonneg_right hNle
        (Real.exp_pos (-((A + τ + b) ^ 2 / a))).le
      linarith
    calc (N : ℝ) * (Cu * Real.exp (-((A + τ + b) ^ 2 / a)))
        = Cu * ((N : ℝ) * Real.exp (-((A + τ + b) ^ 2 / a))) := by ring
      _ ≤ Cu * (2 * (Real.exp (τ + ϑ) * Real.exp (-((A + τ + b) ^ 2 / a)))) :=
          mul_le_mul_of_nonneg_left h1 hCu.le
      _ ≤ Cu * (2 * (Real.exp ϑ * (Real.exp Δ
            * (Real.exp (-(2 * A)) * Real.exp (-(2 * b)))))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hexpU (by norm_num)) hCu.le
      _ = 2 * Cu * (Real.exp ϑ * (Real.exp Δ
            * (Real.exp (-(2 * A)) * Real.exp (-(2 * b))))) := by ring
  have hL : (N : ℝ) * (Cl * Real.exp (-((20 * τ - 4 * a) ^ 2 / a)))
      ≤ 2 * Cl * (Real.exp ϑ * (Real.exp Δ
        * (Real.exp (-(2 * A)) * Real.exp (-(2 * b))))) := by
    have h1 : (N : ℝ) * Real.exp (-((20 * τ - 4 * a) ^ 2 / a))
        ≤ 2 * (Real.exp (τ + ϑ) * Real.exp (-((20 * τ - 4 * a) ^ 2 / a))) := by
      have h := mul_le_mul_of_nonneg_right hNle
        (Real.exp_pos (-((20 * τ - 4 * a) ^ 2 / a))).le
      linarith
    calc (N : ℝ) * (Cl * Real.exp (-((20 * τ - 4 * a) ^ 2 / a)))
        = Cl * ((N : ℝ) * Real.exp (-((20 * τ - 4 * a) ^ 2 / a))) := by ring
      _ ≤ Cl * (2 * (Real.exp (τ + ϑ)
            * Real.exp (-((20 * τ - 4 * a) ^ 2 / a)))) :=
          mul_le_mul_of_nonneg_left h1 hCl.le
      _ ≤ Cl * (2 * (Real.exp ϑ * (Real.exp Δ
            * (Real.exp (-(2 * A)) * Real.exp (-(2 * b)))))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hexpL (by norm_num)) hCl.le
      _ = 2 * Cl * (Real.exp ϑ * (Real.exp Δ
            * (Real.exp (-(2 * A)) * Real.exp (-(2 * b))))) := by ring
  have hmax : 2 * (Cu + Cl) * Real.exp Δ
      ≤ max (8 * Δ) (2 * (Cu + Cl) * Real.exp Δ) := le_max_right _ _
  have hpos : (0 : ℝ) < Real.exp ϑ * (Real.exp (-(2 * A)) * Real.exp (-(2 * b))) := by
    positivity
  have hlast := mul_le_mul_of_nonneg_right hmax hpos.le
  linarith [hboundU, hboundL, hU, hL, hlast]

theorem IsSteinhausRMF.exists_const_measure_exists_barrier_le_of_le {Ω : Type*}
    [MeasurableSpace Ω] (Δ : ℝ) (hΔ : 1 ≤ Δ) :
    ∃ C > 0, ∀ (f : Ω → ArithmeticFunction ℂ) (μ : Measure Ω), IsSteinhausRMF f μ →
      ∀ (ϑ A c δ : ℝ) (r n : ℕ) (b : ℕ → ℝ), 1 ≤ ϑ → 0 ≤ A → 20 ≤ c → 0 ≤ δ → C ≤ (r : ℝ) →
        (∀ j, r ≤ j → j ≤ n → 0 ≤ b j) →
        (∀ j, r ≤ j → j ≤ n → b j ≤ (j : ℝ)) →
        (∀ j, r ≤ j → j ≤ n → A ≤ 4 * (j : ℝ)) →
        (∀ j, r ≤ j → j ≤ n →
          (∑ p ∈ primesIco (⌊blockScale ϑ 0⌋₊ + 1) (⌊blockScale ϑ j⌋₊ + 1),
            (p : ℝ) ^ (-2 * (1 / 2 + δ))) ≤ (j : ℝ) + Δ) →
        (∀ j, r ≤ j → j ≤ n → (j : ℝ) - Δ ≤
          ∑ p ∈ primesIco (⌊blockScale ϑ 0⌋₊ + 1) (⌊blockScale ϑ j⌋₊ + 1),
            (p : ℝ) ^ (-2 * (1 / 2 + δ))) →
        (∀ j, r ≤ j → j ≤ n →
          (∑ p ∈ primesIco (⌊blockScale ϑ 0⌋₊ + 1) (⌊blockScale ϑ j⌋₊ + 1),
            (p : ℝ) ^ (-2 * (1 / 2 + δ)) * Real.log p) ≤ Real.exp ((j : ℝ) + ϑ) + Δ) →
          μ.real {ω | ∃ h ∈ Set.Ico (0 : ℝ) 1, ¬ ∀ j, r ≤ j → j ≤ n →
              Real.log ‖randomEulerProductIco f (⌊blockScale ϑ 0⌋₊ + 1) (⌊blockScale ϑ j⌋₊ + 1)
                  (heightLine (1 / 2 + δ) h) ω‖
                ∈ Set.Icc (-A - c * (j : ℝ)) (A + (j : ℝ) + b j)}
            ≤ C * Real.exp ϑ * Real.exp (-(2 * A))
              * ∑ j ∈ Finset.Icc r n, Real.exp (-(2 * b j)) := by
  obtain ⟨C₂, hC₂, H⟩ := IsSteinhausRMF.exists_const_measureReal_index_le_of_le (Ω := Ω) Δ hΔ
  refine ⟨C₂, hC₂, ?_⟩
  intro f μ hf ϑ A c δ r n b hϑ hA0 hc hδ0 hC₂r hb0 hble h4 hup hlow hlogP
  haveI := hf.isProbabilityMeasure
  obtain ⟨E, hE⟩ : ∃ E : ℕ → Set Ω, E = fun j : ℕ =>
      {ω | ∃ h ∈ Set.Ico (0 : ℝ) 1,
        Real.log ‖randomEulerProductIco f (⌊blockScale ϑ 0⌋₊ + 1) (⌊blockScale ϑ j⌋₊ + 1)
            (heightLine (1 / 2 + δ) h) ω‖
          ∉ Set.Icc (-A - c * (j : ℝ)) (A + (j : ℝ) + b j)} := ⟨_, rfl⟩
  have hsub : {ω | ∃ h ∈ Set.Ico (0 : ℝ) 1, ¬ ∀ j, r ≤ j → j ≤ n →
      Real.log ‖randomEulerProductIco f (⌊blockScale ϑ 0⌋₊ + 1) (⌊blockScale ϑ j⌋₊ + 1)
          (heightLine (1 / 2 + δ) h) ω‖
        ∈ Set.Icc (-A - c * (j : ℝ)) (A + (j : ℝ) + b j)}
      ⊆ ⋃ j ∈ Finset.Icc r n, E j := by
    rintro ω ⟨h, hh, hnot⟩
    push Not at hnot
    obtain ⟨j, hjr, hjn, hj⟩ := hnot
    refine Set.mem_biUnion (Finset.mem_Icc.2 ⟨hjr, hjn⟩) ?_
    simp only [hE]
    exact ⟨h, hh, hj⟩
  have hlast : ∑ j ∈ Finset.Icc r n,
        C₂ * Real.exp ϑ * Real.exp (-(2 * A)) * Real.exp (-(2 * b j))
      = C₂ * Real.exp ϑ * Real.exp (-(2 * A))
        * ∑ j ∈ Finset.Icc r n, Real.exp (-(2 * b j)) := by
    rw [Finset.mul_sum]
  refine le_trans (measureReal_mono hsub (measure_ne_top _ _)) ?_
  refine le_trans (measureReal_biUnion_finset_le _ _) ?_
  refine le_trans (Finset.sum_le_sum fun j hj => ?_) (le_of_eq hlast)
  obtain ⟨hjr, hjn⟩ := Finset.mem_Icc.1 hj
  have hjR : (r : ℝ) ≤ (j : ℝ) := by exact_mod_cast hjr
  simp only [hE]
  exact H f μ hf ϑ A (b j) c δ j hϑ hA0 (hb0 j hjr hjn) hc hδ0
    (hup j hjr hjn) (hlow j hjr hjn) (hlogP j hjr hjn) (by linarith) (h4 j hjr hjn)
    (hble j hjr hjn)

lemma primesBelowSub_sdiff (y₀ y₁ : ℕ) :
    primesBelowSub y₁ \ primesBelowSub y₀ = primesIcoSub y₀ y₁ := by
  ext p
  simp only [Finset.mem_sdiff, mem_primesBelowSub, mem_primesIcoSub, Nat.mem_primesBelow]
  constructor
  · rintro ⟨⟨h1, -⟩, h2⟩
    refine ⟨?_, h1⟩
    by_contra hc
    exact h2 ⟨by omega, p.2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h2, p.2⟩, fun hc => absurd hc.1 (by omega)⟩

lemma sum_primesIco_eq_sum_blocks (θ : ℝ) (j : ℕ) (F : ℕ → ℝ) :
    (∑ p ∈ primesIco (⌊blockScale θ 0⌋₊ + 1) (⌊blockScale θ j⌋₊ + 1), F p)
      = ∑ m ∈ Finset.range j, ∑ p ∈ primeBlockSub θ m, F (p : ℕ) := by
  classical
  rw [← sum_primesIcoSub, ← primesBelowSub_sdiff, ← biUnion_primeBlockSub_eq_sdiff θ j]
  refine Finset.sum_biUnion ?_
  intro a _ b _ hab
  exact pairwise_disjoint_primeBlockSub θ hab

theorem abs_sum_primesIco_rpow_sub_le_of_le_signed {θ σ K : ℝ} {n j : ℕ}
    (hθ3 : (3 : ℝ) ≤ θ) (hj : j ≤ n + 1) (hK0 : 0 ≤ K) (hσK : 0 ≤ σ ∨ K ≤ 1)
    (hσ : |σ| * Real.log (blockScale θ (n + 1)) ≤ K) :
    |(∑ p ∈ primesIco (⌊blockScale θ 0⌋₊ + 1) (⌊blockScale θ j⌋₊ + 1),
        (p : ℝ) ^ (-1 - 2 * σ)) - (j : ℝ)|
      ≤ 45 * √K + 120 * Real.exp 2 * Real.exp (-(1 + θ)) := by
  have he2 : (1 : ℝ) ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
  have he2u : Real.exp 2 ≤ 7.4 := by
    have hrw : Real.exp 2 = Real.exp 1 ^ (2 : ℕ) := by rw [← Real.exp_nat_mul]; ring_nf
    rw [hrw]; nlinarith [Real.exp_one_lt_d9, Real.exp_pos (1 : ℝ)]
  have hblock : ∀ m ∈ Finset.range j,
      |(∑ p ∈ primeBlockSub θ m, ((p : ℕ) : ℝ) ^ (-1 - 2 * σ)) - 1|
        ≤ 15 * min (K * Real.exp ((m : ℝ) - n)) 1
          + Real.exp 2 * (60 * (Real.exp (-(1 + θ)) * Real.exp (-(m : ℝ)))) := by
    intro m hm
    have hmj : m < j := Finset.mem_range.1 hm
    have hmn : m ≤ n := by omega
    have hmθ : (3 : ℝ) ≤ (m : ℝ) + θ := by
      have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      linarith
    have hem0 : (0 : ℝ) < Real.exp ((m : ℝ) - n) := Real.exp_pos _
    have hη0 : (0 : ℝ) ≤ K * Real.exp ((m : ℝ) - n) := by positivity
    have hd0 : (0 : ℝ) ≤ 60 * (Real.exp (-(1 + θ)) * Real.exp (-(m : ℝ))) := by positivity
    rcases le_or_gt (K * Real.exp ((m : ℝ) - n)) 1 with hcase | hcase
    · 
      have hmain := abs_sum_rpow_primeBlockSub_sub_one_le θ σ (K * Real.exp ((m : ℝ) - n)) m
        hmθ hη0 (sigma_le_mul_exp_sub θ σ K hσ)
      rw [sixty_div_log_blockScale] at hmain
      have hle2 : Real.exp (2 * (K * Real.exp ((m : ℝ) - n))) ≤ Real.exp 2 :=
        Real.exp_le_exp.2 (by linarith)
      have hlin := exp_sub_one_le_mul_exp (2 * (K * Real.exp ((m : ℝ) - n)))
      rw [min_eq_left hcase]
      nlinarith [hmain, hle2, hlin, hη0, hd0, he2u]
    · 
      have hσ0 : 0 ≤ σ := by
        rcases hσK with h | h
        · exact h
        · exfalso
          have hmn' : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
          have hle1 : Real.exp ((m : ℝ) - n) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
          nlinarith [hcase, hK0, h, hle1, Real.exp_pos ((m : ℝ) - n)]
      have hup := sum_rpow_primeBlockSub_le_of_nonneg θ σ m hmθ hσ0
      rw [sixty_div_log_blockScale] at hup
      have hlow : (0 : ℝ) ≤ ∑ p ∈ primeBlockSub θ m, ((p : ℕ) : ℝ) ^ (-1 - 2 * σ) :=
        Finset.sum_nonneg fun p _ => Real.rpow_nonneg (Nat.cast_nonneg _) _
      rw [min_eq_right hcase.le, abs_le]
      constructor <;> nlinarith [hup, hlow, hd0, he2]
  rw [sum_primesIco_eq_sum_blocks]
  have hsplit : (∑ m ∈ Finset.range j, ∑ p ∈ primeBlockSub θ m,
        ((p : ℕ) : ℝ) ^ (-1 - 2 * σ)) - (j : ℝ)
      = ∑ m ∈ Finset.range j,
          ((∑ p ∈ primeBlockSub θ m, ((p : ℕ) : ℝ) ^ (-1 - 2 * σ)) - 1) := by
    rw [Finset.sum_sub_distrib]
    simp
  have hA : ∑ m ∈ Finset.range j, 15 * min (K * Real.exp ((m : ℝ) - n)) 1 ≤ 45 * √K := by
    have hterm : ∀ m ∈ Finset.range j,
        15 * min (K * Real.exp ((m : ℝ) - n)) 1
          ≤ 15 * √K * Real.exp (((m : ℝ) - n) / 2) := by
      intro m _
      have h := min_one_le_sqrt (show (0 : ℝ) ≤ K * Real.exp ((m : ℝ) - n) by positivity)
      rw [Real.sqrt_mul hK0, sqrt_exp] at h
      nlinarith [h]
    refine le_trans (Finset.sum_le_sum hterm) ?_
    rw [← Finset.mul_sum]
    calc 15 * √K * ∑ m ∈ Finset.range j, Real.exp (((m : ℝ) - n) / 2)
        ≤ 15 * √K * 3 :=
          mul_le_mul_of_nonneg_left (sum_exp_half_sub_le hj) (by positivity)
      _ = 45 * √K := by ring
  have hB : ∑ m ∈ Finset.range j,
        Real.exp 2 * (60 * (Real.exp (-(1 + θ)) * Real.exp (-(m : ℝ))))
      ≤ 120 * Real.exp 2 * Real.exp (-(1 + θ)) := by
    have hre : ∀ m : ℕ, Real.exp 2 * (60 * (Real.exp (-(1 + θ)) * Real.exp (-(m : ℝ))))
        = 60 * Real.exp 2 * Real.exp (-(1 + θ)) * Real.exp (-(m : ℝ)) := fun m => by ring
    rw [Finset.sum_congr rfl (fun m _ => hre m), ← Finset.mul_sum]
    calc 60 * Real.exp 2 * Real.exp (-(1 + θ)) * ∑ m ∈ Finset.range j, Real.exp (-(m : ℝ))
        ≤ 60 * Real.exp 2 * Real.exp (-(1 + θ)) * 2 :=
          mul_le_mul_of_nonneg_left (sum_exp_neg_nat_le j) (by positivity)
      _ = 120 * Real.exp 2 * Real.exp (-(1 + θ)) := by ring
  rw [hsplit]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  refine le_trans (Finset.sum_le_sum hblock) ?_
  rw [Finset.sum_add_distrib]
  linarith [hA, hB]

theorem abs_sum_primesIco_rpow_sub_le_of_le {θ σ K : ℝ} {n j : ℕ}
    (hθ3 : (3 : ℝ) ≤ θ) (hj : j ≤ n + 1) (hK0 : 0 ≤ K) (hσ0 : 0 ≤ σ)
    (hσ : |σ| * Real.log (blockScale θ (n + 1)) ≤ K) :
    |(∑ p ∈ primesIco (⌊blockScale θ 0⌋₊ + 1) (⌊blockScale θ j⌋₊ + 1),
        (p : ℝ) ^ (-1 - 2 * σ)) - (j : ℝ)|
      ≤ 45 * √K + 120 * Real.exp 2 * Real.exp (-(1 + θ)) := by
  exact abs_sum_primesIco_rpow_sub_le_of_le_signed hθ3 hj hK0 (Or.inl hσ0) hσ

lemma rpow_neg_two_half_add (p δ : ℝ) : p ^ (-2 * (1 / 2 + δ)) = p ^ (-1 - 2 * δ) := by
  congr 1
  ring

theorem abs_sum_primesIco_rpow_sub_le_of_le_signed' {θ δ K : ℝ} {n j : ℕ}
    (hθ3 : (3 : ℝ) ≤ θ) (hj : j ≤ n + 1) (hK0 : 0 ≤ K) (hδK : 0 ≤ δ ∨ K ≤ 1)
    (hδ : |δ| * Real.log (blockScale θ (n + 1)) ≤ K) :
    |(∑ p ∈ primesIco (⌊blockScale θ 0⌋₊ + 1) (⌊blockScale θ j⌋₊ + 1),
        (p : ℝ) ^ (-2 * (1 / 2 + δ))) - (j : ℝ)|
      ≤ 45 * √K + 120 * Real.exp 2 * Real.exp (-(1 + θ)) := by
  have h : ∀ p ∈ primesIco (⌊blockScale θ 0⌋₊ + 1) (⌊blockScale θ j⌋₊ + 1),
      ((p : ℝ)) ^ (-2 * (1 / 2 + δ)) = ((p : ℝ)) ^ (-1 - 2 * δ) :=
    fun p _ => rpow_neg_two_half_add (p : ℝ) δ
  rw [Finset.sum_congr rfl h]
  exact abs_sum_primesIco_rpow_sub_le_of_le_signed hθ3 hj hK0 hδK hδ

theorem abs_sum_primesIco_rpow_sub_le_of_le' {θ δ K : ℝ} {n j : ℕ}
    (hθ3 : (3 : ℝ) ≤ θ) (hj : j ≤ n + 1) (hK0 : 0 ≤ K) (hδ0 : 0 ≤ δ)
    (hδ : |δ| * Real.log (blockScale θ (n + 1)) ≤ K) :
    |(∑ p ∈ primesIco (⌊blockScale θ 0⌋₊ + 1) (⌊blockScale θ j⌋₊ + 1),
        (p : ℝ) ^ (-2 * (1 / 2 + δ))) - (j : ℝ)|
      ≤ 45 * √K + 120 * Real.exp 2 * Real.exp (-(1 + θ)) := by
  exact abs_sum_primesIco_rpow_sub_le_of_le_signed' hθ3 hj hK0 (Or.inl hδ0) hδ

theorem walk_blockSum_eq_sum_primesIco {Ω : Type*} {X : ℕ → Ω → ℂ} (ϑ : ℝ) (w : ℕ → ℂ)
    (j : ℕ) (ω : Ω) :
    walk (fun m ω => ∑ p ∈ primeBlockSub ϑ m, localLog (w (p : ℕ)) (X (p : ℕ) ω)) j ω
      = ∑ p ∈ primesIco (⌊blockScale ϑ 0⌋₊ + 1) (⌊blockScale ϑ j⌋₊ + 1),
          localLog (w p) (X p ω) := by
  rw [walk_blockSum_eq_sum_sdiff ϑ (fun p => w (p : ℕ)) j ω, primesBelowSub_sdiff]
  exact sum_primesIcoSub _ _ fun p => localLog (w p) (X p ω)

theorem IsSteinhausPrimeValues.exists_const_measure_exists_barrier_le_of_le
    {Ω : Type*} [MeasurableSpace Ω] (Δ : ℝ) (hΔ : 1 ≤ Δ) :
    ∃ C > 0, ∀ (X : ℕ → Ω → ℂ) (μ : Measure Ω), IsSteinhausPrimeValues X μ →
      ∀ (ϑ A c δ : ℝ) (r n : ℕ) (b : ℕ → ℝ), 1 ≤ ϑ → 0 ≤ A → 20 ≤ c → 0 ≤ δ → C ≤ (r : ℝ) →
        (∀ j, r ≤ j → j ≤ n → 0 ≤ b j) →
        (∀ j, r ≤ j → j ≤ n → b j ≤ (j : ℝ)) →
        (∀ j, r ≤ j → j ≤ n → A ≤ 4 * (j : ℝ)) →
        (∀ j, r ≤ j → j ≤ n →
          (∑ p ∈ primesIco (⌊blockScale ϑ 0⌋₊ + 1) (⌊blockScale ϑ j⌋₊ + 1),
            (p : ℝ) ^ (-2 * (1 / 2 + δ))) ≤ (j : ℝ) + Δ) →
        (∀ j, r ≤ j → j ≤ n → (j : ℝ) - Δ ≤
          ∑ p ∈ primesIco (⌊blockScale ϑ 0⌋₊ + 1) (⌊blockScale ϑ j⌋₊ + 1),
            (p : ℝ) ^ (-2 * (1 / 2 + δ))) →
        (∀ j, r ≤ j → j ≤ n →
          (∑ p ∈ primesIco (⌊blockScale ϑ 0⌋₊ + 1) (⌊blockScale ϑ j⌋₊ + 1),
            (p : ℝ) ^ (-2 * (1 / 2 + δ)) * Real.log p) ≤ Real.exp ((j : ℝ) + ϑ) + Δ) →
          μ.real {ω | ∃ h ∈ Set.Ico (0 : ℝ) 1, ¬ ∀ j, r ≤ j → j ≤ n →
              walk (fun m ω => ∑ p ∈ primeBlockSub ϑ m,
          localLog (((p : ℕ) : ℂ) ^ (-(heightLine (1 / 2 + δ) h))) (X (p : ℕ) ω)) j ω
                ∈ Set.Icc (-A - c * (j : ℝ)) (A + (j : ℝ) + b j)}
            ≤ C * Real.exp ϑ * Real.exp (-(2 * A))
              * ∑ j ∈ Finset.Icc r n, Real.exp (-(2 * b j)) := by
  obtain ⟨C, hC, H⟩ :=
    IsSteinhausRMF.exists_const_measure_exists_barrier_le_of_le (Ω := Ω) Δ hΔ
  refine ⟨C, hC, ?_⟩
  intro X μ hX ϑ A c δ r n b hϑ hA0 hc hδ0 hCr hb0 hble h4 hup hlow hlogP
  haveI := hX.isProbabilityMeasure
  have hf : IsSteinhausRMF (fun ω => compMultExtension fun p => X p ω) μ := hX.isSteinhausRMF
  obtain ⟨G, hGdef⟩ : ∃ G : Set Ω, G =
      {ω | ∀ p ∈ Nat.primesBelow (⌊blockScale ϑ n⌋₊ + 1), ‖X p ω‖ ≤ 1} := ⟨_, rfl⟩
  have hGnull : μ Gᶜ = 0 := by
    have h := ae_forall_norm_le_one hX norm_le_one_steinhausLaw (⌊blockScale ϑ n⌋₊ + 1)
    rw [ae_iff] at h
    rw [hGdef, Set.compl_setOf]
    exact h
  have hwalk : ∀ ω ∈ G, ∀ (h : ℝ) (j : ℕ), j ≤ n →
      walk (fun m ω => ∑ p ∈ primeBlockSub ϑ m,
          localLog (((p : ℕ) : ℂ) ^ (-(heightLine (1 / 2 + δ) h))) (X (p : ℕ) ω)) j ω
        = Real.log ‖randomEulerProductIco (fun ω => compMultExtension fun p => X p ω)
              (⌊blockScale ϑ 0⌋₊ + 1) (⌊blockScale ϑ j⌋₊ + 1) (heightLine (1 / 2 + δ) h) ω‖ := by
    intro ω hωG h j hjn
    rw [hGdef] at hωG
    have hjm : ⌊blockScale ϑ j⌋₊ ≤ ⌊blockScale ϑ n⌋₊ :=
      Nat.floor_le_floor (blockScale_mono ϑ hjn)
    have hsub : ∀ p ∈ primesIco (⌊blockScale ϑ 0⌋₊ + 1) (⌊blockScale ϑ j⌋₊ + 1),
        ‖X p ω‖ ≤ 1 := by
      intro p hp
      obtain ⟨hpp, -, hp2⟩ := mem_primesIco.1 hp
      exact hωG p (Nat.mem_primesBelow.2 ⟨by omega, hpp⟩)
    rw [walk_blockSum_eq_sum_primesIco ϑ
      (fun m => (m : ℂ) ^ (-(heightLine (1 / 2 + δ) h))) j ω]
    exact (log_norm_randomEulerProductIco_eq (by rw [re_heightLine]; linarith) hsub).symm
  have hset : G ∩ {ω | ∃ h ∈ Set.Ico (0 : ℝ) 1, ¬ ∀ j, r ≤ j → j ≤ n →
        walk (fun m ω => ∑ p ∈ primeBlockSub ϑ m,
          localLog (((p : ℕ) : ℂ) ^ (-(heightLine (1 / 2 + δ) h))) (X (p : ℕ) ω)) j ω
          ∈ Set.Icc (-A - c * (j : ℝ)) (A + (j : ℝ) + b j)}
      = G ∩ {ω | ∃ h ∈ Set.Ico (0 : ℝ) 1, ¬ ∀ j, r ≤ j → j ≤ n →
        Real.log ‖randomEulerProductIco (fun ω => compMultExtension fun p => X p ω)
              (⌊blockScale ϑ 0⌋₊ + 1) (⌊blockScale ϑ j⌋₊ + 1) (heightLine (1 / 2 + δ) h) ω‖
          ∈ Set.Icc (-A - c * (j : ℝ)) (A + (j : ℝ) + b j)} := by
    ext ω
    constructor
    · rintro ⟨hωG, h, hh, hnot⟩
      exact ⟨hωG, h, hh, fun hall => hnot fun j hjr hjn => by
        rw [hwalk ω hωG h j hjn]; exact hall j hjr hjn⟩
    · rintro ⟨hωG, h, hh, hnot⟩
      exact ⟨hωG, h, hh, fun hall => hnot fun j hjr hjn => by
        rw [← hwalk ω hωG h j hjn]; exact hall j hjr hjn⟩
  calc μ.real {ω | ∃ h ∈ Set.Ico (0 : ℝ) 1, ¬ ∀ j, r ≤ j → j ≤ n →
        walk (fun m ω => ∑ p ∈ primeBlockSub ϑ m,
          localLog (((p : ℕ) : ℂ) ^ (-(heightLine (1 / 2 + δ) h))) (X (p : ℕ) ω)) j ω
          ∈ Set.Icc (-A - c * (j : ℝ)) (A + (j : ℝ) + b j)}
      = μ.real {ω | ∃ h ∈ Set.Ico (0 : ℝ) 1, ¬ ∀ j, r ≤ j → j ≤ n →
          Real.log ‖randomEulerProductIco (fun ω => compMultExtension fun p => X p ω)
              (⌊blockScale ϑ 0⌋₊ + 1) (⌊blockScale ϑ j⌋₊ + 1) (heightLine (1 / 2 + δ) h) ω‖
            ∈ Set.Icc (-A - c * (j : ℝ)) (A + (j : ℝ) + b j)} := by
        unfold MeasureTheory.Measure.real
        rw [measure_eq_measure_inter_of_compl_null hGnull _, hset,
          ← measure_eq_measure_inter_of_compl_null hGnull _]
    _ ≤ C * Real.exp ϑ * Real.exp (-(2 * A))
          * ∑ j ∈ Finset.Icc r n, Real.exp (-(2 * b j)) :=
        H _ μ hf ϑ A c δ r n b hϑ hA0 hc hδ0 hCr hb0 hble h4 hup hlow hlogP

lemma twenty_le_blockSlope (ϑ : ℝ) : (20 : ℝ) ≤ blockSlope ϑ := by
  rw [blockSlope]
  have h20 := le_result2Slope (1 / 16 : ℝ) (9 / 2 : ℝ)
  have hd := driftConst_nonneg ϑ
  linarith

lemma heightLine_eq_shiftLine (δ h : ℝ) :
    heightLine (1 / 2 + δ) h = shiftLine δ h := by
  rw [heightLine, shiftLine]

end RMF
end HarperUnit112

/- Source: RMF.Probability.RademacherChaining -/
section HarperUnit113
open MeasureTheory

namespace RMF

lemma pairAbscissaAt_zero_heightLine (σ h₀ h₁ h₂ : ℝ) :
    pairAbscissaAt σ h₀ h₁ h₂ 0 = heightLine σ h₀ := by
  simp [pairAbscissaAt, heightLine]

lemma pairAbscissaAt_one_heightLine (σ h₀ h₁ h₂ : ℝ) :
    pairAbscissaAt σ h₀ h₁ h₂ 1 = heightLine σ h₁ := by
  simp [pairAbscissaAt, heightLine]

lemma pairAbscissaAt_two_heightLine (σ h₀ h₁ h₂ : ℝ) :
    pairAbscissaAt σ h₀ h₁ h₂ 2 = heightLine σ h₂ := by
  simp [pairAbscissaAt, heightLine]

lemma link_exponent_eq {l₁ V₂ B : ℝ} (hB : B ≠ 0) :
    (2 * (V₂ / (2 * B)) + l₁ * (V₂ / (2 * B)) + (V₂ / (2 * B)) ^ 2) * B
        - V₂ / (2 * B) * V₂
      = V₂ + l₁ * V₂ / 2 - V₂ ^ 2 / (4 * B) := by
  field_simp
  ring

theorem IsRademacherRMF.exists_measure_link_le {Ω : Type*} [MeasurableSpace Ω] {σ₀ Λ : ℝ}
    (hσ₀ : 1 / 3 < σ₀) (hΛ : 0 ≤ Λ) :
    ∃ C > 0, ∀ (f : Ω → ArithmeticFunction ℂ) (μ : Measure Ω), IsRademacherRMF f μ →
      ∀ (l₁ σ V₁ V₂ D h₀ h₁ h₂ : ℝ) (y₀ y : ℕ) (E : Set Ω),
        0 ≤ l₁ → l₁ ≤ Λ → σ₀ ≤ σ → |h₁ - h₂| ≤ D → 0 ≤ V₂ → 0 < D →
        0 < (∑ p ∈ primesIco y₀ y, (p : ℝ) ^ (-2 * σ) * Real.log p) →
        V₂ / (∑ p ∈ primesIco y₀ y, (p : ℝ) ^ (-2 * σ) * Real.log p) ≤ Λ →
        MeasurableSet E →
        (∀ ω ∈ E, V₁ ≤ Real.log ‖randomEulerProductIco f y₀ y (heightLine σ h₀) ω‖) →
        (∀ ω ∈ E, V₂ ≤ Real.log ‖randomEulerProductIco f y₀ y (heightLine σ h₁) ω‖
            - Real.log ‖randomEulerProductIco f y₀ y (heightLine σ h₂) ω‖) →
          μ.real E ≤ Real.exp ((l₁ ^ 2 / 2 + l₁ / 2)
              * (∑ p ∈ primesIco y₀ y, (p : ℝ) ^ (-2 * σ))
            - l₁ * V₁ + l₁ * V₂ / 2 + V₂
            - V₂ ^ 2 / (4 * (D * ∑ p ∈ primesIco y₀ y, (p : ℝ) ^ (-2 * σ) * Real.log p))
            + C) := by
  obtain ⟨C, hC, hbound⟩ :=
    IsRademacherRMF.exists_measure_le_exp_pair_at (Ω := Ω) (σ₀ := σ₀) (Λ := Λ) hσ₀ hΛ
  refine ⟨C, hC, ?_⟩
  intro f μ hf l₁ σ V₁ V₂ D h₀ h₁ h₂ y₀ y E hl₁ hl₁Λ hσ hD hV₂ hD0 hP₁ hV₂P hE hE₁ hE₂
  obtain ⟨A, hAdef⟩ : ∃ A : ℝ, A = ∑ p ∈ primesIco y₀ y, (p : ℝ) ^ (-2 * σ) := ⟨_, rfl⟩
  obtain ⟨Pr, hPdef⟩ : ∃ Pr : ℝ,
      Pr = ∑ p ∈ primesIco y₀ y, (p : ℝ) ^ (-2 * σ) * Real.log p := ⟨_, rfl⟩
  rw [← hPdef] at hP₁ hV₂P
  rw [← hAdef, ← hPdef]
  have hB : (0 : ℝ) < D * Pr := by positivity
  obtain ⟨l₂, hl₂def⟩ : ∃ l₂ : ℝ, l₂ = V₂ / (2 * (D * Pr)) := ⟨_, rfl⟩
  have hl₂ : (0 : ℝ) ≤ l₂ := by rw [hl₂def]; positivity
  have hl₂D : l₂ * D = V₂ / (2 * Pr) := by
    rw [hl₂def]
    field_simp
  have hV₂half : V₂ / (2 * Pr) ≤ Λ := by
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < 2 * Pr)]
    rw [div_le_iff₀ hP₁] at hV₂P
    linarith
  have hl₂Λ : l₂ * |h₁ - h₂| ≤ Λ := by
    have h1 : l₂ * |h₁ - h₂| ≤ l₂ * D := mul_le_mul_of_nonneg_left hD hl₂
    rw [hl₂D] at h1
    linarith
  have hbr₀ : pairAbscissaAt σ h₀ h₁ h₂ 0 = heightLine σ h₀ :=
    pairAbscissaAt_zero_heightLine σ h₀ h₁ h₂
  have hbr₁ : pairAbscissaAt σ h₀ h₁ h₂ 1 = heightLine σ h₁ :=
    pairAbscissaAt_one_heightLine σ h₀ h₁ h₂
  have hbr₂ : pairAbscissaAt σ h₀ h₁ h₂ 2 = heightLine σ h₂ :=
    pairAbscissaAt_two_heightLine σ h₀ h₁ h₂
  have hE₁' : ∀ ω ∈ E,
      V₁ ≤ Real.log ‖randomEulerProductIco f y₀ y (pairAbscissaAt σ h₀ h₁ h₂ 0) ω‖ := by
    intro ω hω
    rw [hbr₀]
    exact hE₁ ω hω
  have hE₂' : ∀ ω ∈ E,
      V₂ ≤ Real.log ‖randomEulerProductIco f y₀ y (pairAbscissaAt σ h₀ h₁ h₂ 1) ω‖
        - Real.log ‖randomEulerProductIco f y₀ y (pairAbscissaAt σ h₀ h₁ h₂ 2) ω‖ := by
    intro ω hω
    rw [hbr₁, hbr₂]
    exact hE₂ ω hω
  have h := hbound f μ hf l₁ l₂ σ h₀ h₁ h₂ V₁ V₂ y₀ y E hl₁ hl₂ hσ hl₁Λ hl₂Λ hE hE₁' hE₂'
  rw [← hAdef, ← hPdef] at h
  refine le_trans h (Real.exp_le_exp.2 ?_)
  have hnn : (0 : ℝ) ≤ 2 * l₂ + l₁ * l₂ + l₂ ^ 2 := by
    have := mul_nonneg hl₁ hl₂
    nlinarith [sq_nonneg l₂]
  have hcross : (2 * l₂ + l₁ * l₂ + l₂ ^ 2) * |h₁ - h₂| * Pr
      ≤ (2 * l₂ + l₁ * l₂ + l₂ ^ 2) * (D * Pr) := by
    have h1 : |h₁ - h₂| * Pr ≤ D * Pr := mul_le_mul_of_nonneg_right hD hP₁.le
    nlinarith
  have hid := link_exponent_eq (l₁ := l₁) (V₂ := V₂) (B := D * Pr) (ne_of_gt hB)
  rw [← hl₂def] at hid
  linarith

lemma eight_mul_le_chainWeight {r P Λ : ℝ} (hr : 0 < r) (hP : 0 < P) (hΛ : 0 < Λ)
    (hrP : r * P ≤ Λ) {q : ℕ} (hq : 48 * Λ ^ 2 ≤ (q : ℝ)) (ℓ : ℕ) :
    8 * Λ * (3 * r / 4 ^ (ℓ + 1) * P) ≤ (q : ℝ) / 2 * ((1 / 4) * (3 / 4) ^ ℓ) := by
  have hp4 : (0 : ℝ) < (4 : ℝ) ^ ℓ := by positivity
  have h3l : (1 : ℝ) ≤ (3 : ℝ) ^ ℓ := one_le_pow₀ (by norm_num)
  have hlhs : 8 * Λ * (3 * r / 4 ^ (ℓ + 1) * P) = 6 * Λ * (r * P) / 4 ^ ℓ := by
    rw [pow_succ]
    field_simp
    ring
  have hrhs : (q : ℝ) / 2 * ((1 / 4) * (3 / 4) ^ ℓ) = (q : ℝ) * 3 ^ ℓ / (8 * 4 ^ ℓ) := by
    rw [div_pow]
    field_simp
    ring
  rw [hlhs, hrhs, div_le_div_iff₀ hp4 (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hrP (by positivity : (0 : ℝ) ≤ 48 * Λ * 4 ^ ℓ),
    mul_le_mul_of_nonneg_left h3l (by positivity : (0 : ℝ) ≤ (q : ℝ) * 4 ^ ℓ),
    mul_le_mul_of_nonneg_right hq hp4.le, mul_nonneg hΛ.le hp4.le]

lemma chain_eighth_of_two_mul {r P Λ : ℝ} (hr : 0 < r) (hP : 0 < P) (hΛ : 0 < Λ)
    (hrP : r * P ≤ Λ) (q ℓ : ℕ) :
    1 / (384 * Λ) * (q : ℝ) ^ 2 * (9 / 4 : ℝ) ^ ℓ
      ≤ ((q : ℝ) / 2 * ((1 / 4) * (3 / 4) ^ ℓ)) ^ 2
        / (8 * (3 * r / 4 ^ (ℓ + 1) * P)) := by
  have hB : (0 : ℝ) < 3 * r / 4 ^ (ℓ + 1) * P := by positivity
  have h := two_mul_le_sq_div_two_mul hr hP hΛ hrP q ℓ
  have hsplit : ((q : ℝ) / 2 * ((1 / 4) * (3 / 4) ^ ℓ)) ^ 2
        / (8 * (3 * r / 4 ^ (ℓ + 1) * P))
      = ((q : ℝ) / 2 * ((1 / 4) * (3 / 4) ^ ℓ)) ^ 2
        / (2 * (3 * r / 4 ^ (ℓ + 1) * P)) / 4 := by
    rw [div_div]
    ring_nf
  have hc : 1 / (384 * Λ) * (q : ℝ) ^ 2 * (9 / 4 : ℝ) ^ ℓ
      = 2 * (1 / (192 * Λ)) * (q : ℝ) ^ 2 * (9 / 4 : ℝ) ^ ℓ / 4 := by
    field_simp
    ring
  rw [hsplit, hc]
  linarith

lemma abs_index_gap_le {r : ℝ} (hr : 0 < r) (i ℓ : ℕ) :
    |(i : ℝ) * (r / 4 ^ (ℓ + 1)) - ((4 * (i / 4) : ℕ) : ℝ) * (r / 4 ^ (ℓ + 1))|
      ≤ 3 * r / 4 ^ (ℓ + 1) := by
  have hdm : 4 * (i / 4) + i % 4 = i := Nat.div_add_mod i 4
  have hcast : (i : ℝ) - ((4 * (i / 4) : ℕ) : ℝ) = ((i % 4 : ℕ) : ℝ) := by
    have h := congrArg (fun n : ℕ => (n : ℝ)) hdm
    push_cast at h ⊢
    linarith
  have hmod3 : ((i % 4 : ℕ) : ℝ) ≤ 3 := by
    have h : i % 4 ≤ 3 := by omega
    exact_mod_cast h
  have hr4 : (0 : ℝ) < r / 4 ^ (ℓ + 1) := by positivity
  rw [← sub_mul, hcast, abs_of_nonneg (by positivity),
    show 3 * r / 4 ^ (ℓ + 1) = 3 * (r / 4 ^ (ℓ + 1)) from by ring]
  exact mul_le_mul_of_nonneg_right hmod3 hr4.le

lemma measurableSet_bracket {Ω : Type*} [MeasurableSpace Ω] {S : ℝ → Ω → ℝ}
    (hSmeas : ∀ t : ℝ, Measurable (S t)) (V : ℝ) (q Q : ℕ) :
    MeasurableSet {ω : Ω | (q < Q → V - (q : ℝ) - 1 < S 0 ω) ∧ S 0 ω ≤ V - (q : ℝ)} := by
  by_cases hqQ : q < Q
  · have hrw : {ω : Ω | (q < Q → V - (q : ℝ) - 1 < S 0 ω) ∧ S 0 ω ≤ V - (q : ℝ)}
        = {ω : Ω | V - (q : ℝ) - 1 < S 0 ω} ∩ {ω : Ω | S 0 ω ≤ V - (q : ℝ)} := by
      ext ω
      simp only [Set.mem_setOf_eq, Set.mem_inter_iff]
      exact ⟨fun h => ⟨h.1 hqQ, h.2⟩, fun h => ⟨fun _ => h.1, h.2⟩⟩
    rw [hrw]
    exact (measurableSet_lt measurable_const (hSmeas 0)).inter
      (measurableSet_le (hSmeas 0) measurable_const)
  · have hrw : {ω : Ω | (q < Q → V - (q : ℝ) - 1 < S 0 ω) ∧ S 0 ω ≤ V - (q : ℝ)}
        = {ω : Ω | S 0 ω ≤ V - (q : ℝ)} := by
      ext ω
      simp only [Set.mem_setOf_eq]
      exact ⟨fun h => h.2, fun h => ⟨fun hc => absurd hc hqQ, h⟩⟩
    rw [hrw]
    exact measurableSet_le (hSmeas 0) measurable_const

lemma sum_slices_le {Q q₀ L : ℕ} {W Λ c Cb Cl : ℝ} {a : ℕ → ℝ}
    (hc : 0 < c) (hq₀Q : q₀ < Q) (hCl : 0 ≤ Cl)
    (hT : ∀ q ∈ Finset.Ioc q₀ Q, 3 ≤ c * (q : ℝ) ^ 2)
    (hsmall : ∀ q ∈ Finset.Ioc 0 q₀, a q ≤ Cb * Real.exp (-W))
    (hbig : ∀ q ∈ Finset.Ioc q₀ Q, a q ≤ Cl * ∑ ℓ ∈ Finset.range L, (4 : ℝ) ^ (ℓ + 1)
        * Real.exp (-W + 2 * Λ * ((q : ℝ) + 1) - c * (q : ℝ) ^ 2 * (9 / 4) ^ ℓ)) :
    ∑ q ∈ Finset.Icc 1 Q, a q
      ≤ ((q₀ : ℝ) * Cb + Cl * (8 * Real.exp (2 * Λ)
          * (Real.exp ((2 * Λ) ^ 2 / (2 * c)) * (1 - Real.exp (-(c / 2)))⁻¹)))
        * Real.exp (-W) := by
  have hIcc : (Finset.Icc 1 Q : Finset ℕ) = Finset.Ioc 0 Q := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_Ioc]
    omega
  rw [hIcc, ← Finset.sum_Ioc_consecutive _ (Nat.zero_le q₀) hq₀Q.le]
  have hsum1 := Finset.sum_le_sum hsmall
  rw [Finset.sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul] at hsum1
  have hsum2 := Finset.sum_le_sum hbig
  rw [← Finset.mul_sum] at hsum2
  have hchain := sum_chaining_le (W := W) (Λ := Λ) (c := c) hc (Finset.Ioc q₀ Q) hT L
  have hfin := mul_le_mul_of_nonneg_left hchain hCl
  nlinarith only [hsum1, hsum2, hfin]

lemma log_norm_randomEulerProductIco_sqfree_eq {Ω : Type*} {X : ℕ → Ω → ℂ} {y₀ y : ℕ} {s : ℂ}
    (hs : 0 < s.re) {ω : Ω}
    (hω : ∀ p ∈ primesIco y₀ y, ‖X p ω‖ ≤ 1) :
    Real.log ‖randomEulerProductIco (fun ω => squarefreeExtension fun p => X p ω) y₀ y s ω‖
      = ∑ p ∈ primesIco y₀ y, localLogAdd ((p : ℂ) ^ (-s)) (X p ω) := by
  have hne : ∀ p ∈ primesIco y₀ y, ‖1 + X p ω * (p : ℂ) ^ (-s)‖ ≠ 0 := by
    intro p hp
    have hw : ‖-((p : ℂ) ^ (-s))‖ < 1 := by
      rw [norm_neg]
      exact norm_prime_cpow_neg_lt_one (prime_of_mem_primesIco hp) hs
    have hpos := norm_one_sub_mul_pos (hω p hp) hw
    rw [mul_neg, sub_neg_eq_add] at hpos
    exact ne_of_gt hpos
  rw [randomEulerProductIco_sqfree_eq, norm_prod, Real.log_prod hne]
  rfl

lemma le_log_norm_randomEulerProductIco_sqfree {Ω : Type*} {X : ℕ → Ω → ℂ} {y₀ y : ℕ} {s : ℂ}
    (hs : 0 < s.re) {ω : Ω}
    (hω : ∀ p ∈ primesIco y₀ y, ‖X p ω‖ ≤ 1) :
    ∑ p ∈ primesIco y₀ y, Real.log (1 - ((p : ℕ) : ℝ) ^ (-s.re))
      ≤ Real.log ‖randomEulerProductIco (fun ω => squarefreeExtension fun p => X p ω)
          y₀ y s ω‖ := by
  have hw : ∀ p ∈ primesIco y₀ y,
      ‖((p : ℕ) : ℂ) ^ (-s)‖ = ((p : ℕ) : ℝ) ^ (-s.re) := by
    intro p hp
    rw [Complex.norm_natCast_cpow_of_pos (prime_of_mem_primesIco hp).pos, Complex.neg_re]
  have hfac : ∀ p ∈ primesIco y₀ y, (0 : ℝ) < 1 - ‖((p : ℕ) : ℂ) ^ (-s)‖ := by
    intro p hp
    have := norm_prime_cpow_neg_lt_one (prime_of_mem_primesIco hp) hs
    linarith
  have hprod : (0 : ℝ) < ∏ p ∈ primesIco y₀ y, (1 - ‖((p : ℕ) : ℂ) ^ (-s)‖) :=
    Finset.prod_pos hfac
  have hsum : ∑ p ∈ primesIco y₀ y, Real.log (1 - ((p : ℕ) : ℝ) ^ (-s.re))
      = Real.log (∏ p ∈ primesIco y₀ y, (1 - ‖((p : ℕ) : ℂ) ^ (-s)‖)) := by
    rw [Real.log_prod fun p hp => ne_of_gt (hfac p hp)]
    exact (Finset.sum_congr rfl fun p hp => by rw [hw p hp]).symm
  rw [hsum]
  exact Real.log_le_log hprod (le_norm_randomEulerProductIco_sqfree y₀ y hs hω)

theorem integral_norm_randomEulerProductIco_sq_sqfree {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Ω → ℂ} {ν : Measure ℂ} {μ : Measure Ω} (hX : IsIIDPrimeValues X ν μ)
    (y₀ y₁ : ℕ) (s : ℂ) :
    (∫ ω, ‖randomEulerProductIco (fun ω => squarefreeExtension fun p => X p ω) y₀ y₁ s ω‖ ^ 2 ∂μ)
      = ∏ p ∈ primesIco y₀ y₁, ∫ z, ‖1 + z * (p : ℂ) ^ (-s)‖ ^ 2 ∂ν := by
  have hpt : ∀ ω : Ω,
      ‖randomEulerProductIco (fun ω => squarefreeExtension fun p => X p ω) y₀ y₁ s ω‖ ^ 2
        = ∏ p ∈ primesIco y₀ y₁, ‖1 + X p ω * (p : ℂ) ^ (-s)‖ ^ 2 := by
    intro ω
    rw [randomEulerProductIco_sqfree_eq, norm_prod, ← Finset.prod_pow]
  simp_rw [hpt]
  exact hX.integral_prod (fun _ hp => prime_of_mem_primesIco hp)
    (fun p z => ‖1 + z * (p : ℂ) ^ (-s)‖ ^ 2) fun _ _ => by fun_prop

theorem IsRademacherRMF.integral_norm_randomEulerProductIco_sq {Ω : Type*} [MeasurableSpace Ω]
    {f : Ω → ArithmeticFunction ℂ} {μ : Measure Ω} (hf : IsRademacherRMF f μ) (y₀ y₁ : ℕ)
    (s : ℂ) :
    (∫ ω, ‖randomEulerProductIco f y₀ y₁ s ω‖ ^ 2 ∂μ)
      = ∏ p ∈ primesIco y₀ y₁, (1 + ‖(p : ℂ) ^ (-s)‖ ^ 2) := by
  obtain ⟨X, hX, rfl⟩ := hf.exists_primeValues
  rw [integral_norm_randomEulerProductIco_sq_sqfree hX y₀ y₁ s]
  exact Finset.prod_congr rfl fun p _ => integral_norm_one_add_mul_sq_rademacherLaw _

theorem IsRademacherRMF.integral_norm_randomEulerProductIco_sq_le {Ω : Type*}
    [MeasurableSpace Ω] {f : Ω → ArithmeticFunction ℂ} {μ : Measure Ω}
    (hf : IsRademacherRMF f μ) (y₀ y₁ : ℕ) (s : ℂ) :
    (∫ ω, ‖randomEulerProductIco f y₀ y₁ s ω‖ ^ 2 ∂μ)
      ≤ Real.exp (∑ p ∈ primesIco y₀ y₁, ((p : ℕ) : ℝ) ^ (-2 * s.re)) := by
  have hnorm : ∀ p ∈ primesIco y₀ y₁,
      ‖((p : ℕ) : ℂ) ^ (-s)‖ ^ 2 = ((p : ℕ) : ℝ) ^ (-2 * s.re) := by
    intro p hp
    rw [Complex.norm_natCast_cpow_of_pos (prime_of_mem_primesIco hp).pos, Complex.neg_re,
      ← Real.rpow_natCast _ 2,
      ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ ((p : ℕ) : ℝ))]
    congr 1
    push_cast
    ring
  rw [hf.integral_norm_randomEulerProductIco_sq y₀ y₁ s, Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun p _ => by positivity) fun p hp => ?_
  rw [hnorm p hp]
  linarith [Real.add_one_le_exp (((p : ℕ) : ℝ) ^ (-2 * s.re))]

lemma norm_randomEulerProductIco_sqfree_pos {Ω : Type*} {X : ℕ → Ω → ℂ} {y₀ y : ℕ} {s : ℂ}
    (hs : 0 < s.re) {ω : Ω} (hω : ∀ p ∈ primesIco y₀ y, ‖X p ω‖ ≤ 1) :
    0 < ‖randomEulerProductIco (fun ω => squarefreeExtension fun p => X p ω) y₀ y s ω‖ := by
  rw [randomEulerProductIco_sqfree_eq, norm_prod]
  refine Finset.prod_pos fun p hp => ?_
  have hw : ‖-((p : ℂ) ^ (-s))‖ < 1 := by
    rw [norm_neg]
    exact norm_prime_cpow_neg_lt_one (prime_of_mem_primesIco hp) hs
  have hpos := norm_one_sub_mul_pos (hω p hp) hw
  rwa [mul_neg, sub_neg_eq_add] at hpos

theorem IsRademacherRMF.integrable_norm_randomEulerProductIco_sq {Ω : Type*}
    [MeasurableSpace Ω] {f : Ω → ArithmeticFunction ℂ} {μ : Measure Ω}
    (hf : IsRademacherRMF f μ) (y₀ y₁ : ℕ) (s : ℂ) :
    Integrable (fun ω => ‖randomEulerProductIco f y₀ y₁ s ω‖ ^ 2) μ := by
  obtain ⟨X, hX, rfl⟩ := hf.exists_primeValues
  haveI := hX.isProbabilityMeasure
  have hpt : ∀ ω,
      randomEulerProductIco (fun ω => squarefreeExtension fun p => X p ω) y₀ y₁ s ω
        = ∏ p ∈ primesIco y₀ y₁, (1 + X p ω * ((p : ℕ) : ℂ) ^ (-s)) :=
    fun ω => randomEulerProductIco_sqfree_eq y₀ y₁ s ω
  have hmeas : AEStronglyMeasurable
      (fun ω => ‖randomEulerProductIco (fun ω => squarefreeExtension fun p => X p ω)
        y₀ y₁ s ω‖ ^ 2) μ := by
    refine (Measurable.aestronglyMeasurable ?_)
    simp only [hpt]
    refine ((Finset.measurable_prod _ fun p hp => ?_).norm).pow_const 2
    exact ((hX.measurable p (prime_of_mem_primesIco hp)).mul_const _).const_add 1
  refine (memLp_top_of_bound hmeas
    ((∏ p ∈ primesIco y₀ y₁, (1 + ‖((p : ℕ) : ℂ) ^ (-s)‖)) ^ 2) ?_).integrable le_top
  filter_upwards [ae_forall_norm_le_one_primesIco hX norm_le_one_rademacherLaw y₀ y₁] with ω hω
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  rw [hpt ω, norm_prod]
  refine Finset.prod_le_prod₀ (fun p _ => norm_nonneg _) fun p hp => ?_
  refine le_trans (norm_add_le _ _) ?_
  rw [norm_one, norm_mul]
  have := mul_le_of_le_one_left (norm_nonneg (((p : ℕ) : ℂ) ^ (-s))) (hω p hp)
  linarith

theorem IsRademacherRMF.measure_ge_le_second_moment {Ω : Type*} [MeasurableSpace Ω]
    {f : Ω → ArithmeticFunction ℂ} {μ : Measure Ω} (hf : IsRademacherRMF f μ)
    {V : ℝ} {s : ℂ} {y₀ y₁ : ℕ} {E : Set Ω} (hE : MeasurableSet E)
    (hEpos : ∀ ω ∈ E, 0 < ‖randomEulerProductIco f y₀ y₁ s ω‖)
    (hEV : ∀ ω ∈ E, V ≤ Real.log ‖randomEulerProductIco f y₀ y₁ s ω‖) :
    μ.real E
      ≤ Real.exp ((∑ p ∈ primesIco y₀ y₁, ((p : ℕ) : ℝ) ^ (-2 * s.re)) - 2 * V) := by
  have hprob : IsProbabilityMeasure μ := by
    obtain ⟨X, hX, rfl⟩ := hf.exists_primeValues
    exact hX.isProbabilityMeasure
  have hint := hf.integrable_norm_randomEulerProductIco_sq y₀ y₁ s
  have hsq : Real.exp (2 * V) = Real.exp V ^ 2 := by
    rw [sq, ← Real.exp_add]
    ring_nf
  have hge : ∀ ω ∈ E,
      Real.exp (2 * V) ≤ ‖randomEulerProductIco f y₀ y₁ s ω‖ ^ 2 := by
    intro ω hω
    rw [hsq]
    refine pow_le_pow_left₀ (Real.exp_pos V).le ?_ 2
    calc Real.exp V ≤ Real.exp (Real.log ‖randomEulerProductIco f y₀ y₁ s ω‖) :=
          Real.exp_le_exp.2 (hEV ω hω)
      _ = ‖randomEulerProductIco f y₀ y₁ s ω‖ := Real.exp_log (hEpos ω hω)
  have h1 : μ.real E * Real.exp (2 * V)
      ≤ ∫ ω in E, ‖randomEulerProductIco f y₀ y₁ s ω‖ ^ 2 ∂μ := by
    rw [← smul_eq_mul, ← setIntegral_const]
    exact setIntegral_mono_on (integrableOn_const (by simp [measure_ne_top]))
      hint.integrableOn hE hge
  have h2 : (∫ ω in E, ‖randomEulerProductIco f y₀ y₁ s ω‖ ^ 2 ∂μ)
      ≤ ∫ ω, ‖randomEulerProductIco f y₀ y₁ s ω‖ ^ 2 ∂μ :=
    setIntegral_le_integral hint (Filter.Eventually.of_forall fun ω => by positivity)
  have h3 := hf.integral_norm_randomEulerProductIco_sq_le y₀ y₁ s
  rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _)]
  linarith

lemma pair_trig_at_one_le {B c₀ d E T : ℝ} (hB : 0 ≤ B) (hc₀ : |c₀| ≤ 1)
    (hd2 : |d| ≤ 2) (hdT : |d| ≤ T) (hE : |E| ≤ 2 * T) :
    2 * (c₀ + B * d) ^ 2 - ((2 * c₀ ^ 2 - 1) + B * E)
      ≤ 1 + (6 * B + 4 * B ^ 2) * T := by
  have hcd : c₀ * d ≤ T := by
    refine le_trans (le_abs_self _) ?_
    rw [abs_mul]
    calc |c₀| * |d| ≤ 1 * T := mul_le_mul hc₀ hdT (abs_nonneg _) zero_le_one
      _ = T := one_mul T
  have hdd : d ^ 2 ≤ 2 * T := by
    have h := mul_le_mul hd2 hdT (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)
    rw [← abs_mul, ← sq, abs_of_nonneg (sq_nonneg d)] at h
    exact h
  have hnegE : -E ≤ 2 * T := by linarith [(abs_le.1 hE).1]
  nlinarith [mul_le_mul_of_nonneg_left hcd hB,
    mul_le_mul_of_nonneg_left hdd (sq_nonneg B),
    mul_le_mul_of_nonneg_left hnegE hB]

lemma pair_main_term_pairAbscissaAt_two_le {p : ℕ} (hp : p.Prime) {l₂ σ h₀ h₁ h₂ : ℝ}
    (hl₂ : 0 ≤ l₂) :
    ((∑ a, pairWeight 2 l₂ a * ‖(p : ℂ) ^ (-pairAbscissaAt σ h₀ h₁ h₂ a)‖ ^ 2)
        - 2 * (∑ a, pairWeight 2 l₂ a
            * ((p : ℂ) ^ (-pairAbscissaAt σ h₀ h₁ h₂ a)).re ^ 2)
        + 2 * (∑ a, pairWeight 2 l₂ a
            * ((p : ℂ) ^ (-pairAbscissaAt σ h₀ h₁ h₂ a)).re) ^ 2)
      ≤ (p : ℝ) ^ (-2 * σ)
        + (3 * l₂ + l₂ ^ 2) * |h₁ - h₂| * ((p : ℝ) ^ (-2 * σ) * Real.log p) := by
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_lt.le
  have hpR : (0 : ℝ) < (p : ℝ) := lt_of_lt_of_le zero_lt_one hp1
  have hlog0 : (0 : ℝ) ≤ Real.log (p : ℝ) := Real.log_nonneg hp1
  have hpow : (0 : ℝ) ≤ (p : ℝ) ^ (-2 * σ) := Real.rpow_nonneg hpR.le _
  have hT : (0 : ℝ) ≤ |h₁ - h₂| * Real.log (p : ℝ) := mul_nonneg (abs_nonneg _) hlog0
  have hd2 : |Real.cos (h₁ * Real.log (p : ℝ)) - Real.cos (h₂ * Real.log (p : ℝ))| ≤ 2 :=
    le_trans (abs_sub _ _) (by
      linarith [Real.abs_cos_le_one (h₁ * Real.log (p : ℝ)),
        Real.abs_cos_le_one (h₂ * Real.log (p : ℝ))])
  have hdT : |Real.cos (h₁ * Real.log (p : ℝ)) - Real.cos (h₂ * Real.log (p : ℝ))|
      ≤ |h₁ - h₂| * Real.log (p : ℝ) := by
    refine le_trans (Real.abs_cos_sub_cos_le _ _) ?_
    rw [show h₁ * Real.log (p : ℝ) - h₂ * Real.log (p : ℝ) = (h₁ - h₂) * Real.log (p : ℝ) by
      ring, abs_mul, abs_of_nonneg hlog0]
  have hE : |Real.cos (2 * (h₁ * Real.log (p : ℝ))) - Real.cos (2 * (h₂ * Real.log (p : ℝ)))|
      ≤ 2 * (|h₁ - h₂| * Real.log (p : ℝ)) := by
    refine le_trans (Real.abs_cos_sub_cos_le _ _) ?_
    rw [show 2 * (h₁ * Real.log (p : ℝ)) - 2 * (h₂ * Real.log (p : ℝ))
        = (h₁ - h₂) * (2 * Real.log (p : ℝ)) by ring, abs_mul,
      abs_of_nonneg (by linarith : (0 : ℝ) ≤ 2 * Real.log (p : ℝ))]
    exact le_of_eq (by ring)
  rw [pair_local_poly_eq_at hp 2 l₂ σ h₀ h₁ h₂, Real.cos_two_mul (h₀ * Real.log (p : ℝ))]
  have hkey := pair_trig_at_one_le (B := l₂ / 2)
    (c₀ := Real.cos (h₀ * Real.log (p : ℝ)))
    (d := Real.cos (h₁ * Real.log (p : ℝ)) - Real.cos (h₂ * Real.log (p : ℝ)))
    (E := Real.cos (2 * (h₁ * Real.log (p : ℝ))) - Real.cos (2 * (h₂ * Real.log (p : ℝ))))
    (T := |h₁ - h₂| * Real.log (p : ℝ)) (by linarith)
    (Real.abs_cos_le_one _) hd2 hdT hE
  nlinarith [mul_le_mul_of_nonneg_left hkey hpow, hT]

theorem sum_pair_main_term_pairAbscissaAt_two_le {l₂ σ h₀ h₁ h₂ : ℝ} (hl₂ : 0 ≤ l₂)
    (y₀ y : ℕ) :
    (∑ p ∈ primesIco y₀ y,
        ((∑ a, pairWeight 2 l₂ a * ‖(p : ℂ) ^ (-pairAbscissaAt σ h₀ h₁ h₂ a)‖ ^ 2)
          - 2 * (∑ a, pairWeight 2 l₂ a
              * ((p : ℂ) ^ (-pairAbscissaAt σ h₀ h₁ h₂ a)).re ^ 2)
          + 2 * (∑ a, pairWeight 2 l₂ a
              * ((p : ℂ) ^ (-pairAbscissaAt σ h₀ h₁ h₂ a)).re) ^ 2))
      ≤ (∑ p ∈ primesIco y₀ y, (p : ℝ) ^ (-2 * σ))
        + (3 * l₂ + l₂ ^ 2) * |h₁ - h₂|
          * (∑ p ∈ primesIco y₀ y, (p : ℝ) ^ (-2 * σ) * Real.log p) := by
  refine le_trans (Finset.sum_le_sum fun p hp =>
    pair_main_term_pairAbscissaAt_two_le (prime_of_mem_primesIco hp) hl₂) ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]

theorem IsRademacherRMF.exists_log_joint_moment_pair_le_at_two {Ω : Type*} [MeasurableSpace Ω]
    {σ₀ Λ : ℝ} (hσ₀ : 1 / 3 < σ₀) (hΛ : 2 ≤ Λ) :
    ∃ C > 0, ∀ (f : Ω → ArithmeticFunction ℂ) (μ : Measure Ω), IsRademacherRMF f μ →
      ∀ (l₂ σ h₀ h₁ h₂ : ℝ) (y₀ y : ℕ), 0 ≤ l₂ → σ₀ ≤ σ → l₂ * |h₁ - h₂| ≤ Λ →
          Real.log (∫ ω, ∏ a, ‖randomEulerProductIco f y₀ y (pairAbscissaAt σ h₀ h₁ h₂ a) ω‖
                ^ (2 * pairWeight 2 l₂ a) ∂μ)
            ≤ (∑ p ∈ primesIco y₀ y, (p : ℝ) ^ (-2 * σ))
              + (3 * l₂ + l₂ ^ 2) * |h₁ - h₂|
                * (∑ p ∈ primesIco y₀ y, (p : ℝ) ^ (-2 * σ) * Real.log p)
              + C := by
  obtain ⟨C, hC, hbound⟩ :=
    exists_pair_prime_sum_bound_at_rademacherLaw (σ₀ := σ₀) (Λ := Λ) hσ₀ (by linarith)
  refine ⟨C, hC, ?_⟩
  intro f μ hf l₂ σ h₀ h₁ h₂ y₀ y hl₂ hσ hl₂Λ
  rw [hf.integral_prod_norm_randomEulerProductIco_rpow_pair_at y₀ y 2 l₂ σ h₀ h₁ h₂
    (by linarith)]
  have h1 := abs_le.1 (hbound 2 l₂ σ h₀ h₁ h₂ y₀ y (by norm_num) hl₂ hσ hΛ hl₂Λ)
  have h2 := sum_pair_main_term_pairAbscissaAt_two_le (l₂ := l₂) (σ := σ)
    (h₀ := h₀) (h₁ := h₁) (h₂ := h₂) hl₂ y₀ y
  linarith [h1.2]

theorem IsRademacherRMF.exists_measure_le_exp_pair_at_two {Ω : Type*} [MeasurableSpace Ω]
    {σ₀ Λ : ℝ} (hσ₀ : 1 / 3 < σ₀) (hΛ : 2 ≤ Λ) :
    ∃ C > 0, ∀ (f : Ω → ArithmeticFunction ℂ) (μ : Measure Ω), IsRademacherRMF f μ →
      ∀ (l₂ σ h₀ h₁ h₂ V₁ V₂ : ℝ) (y₀ y : ℕ) (E : Set Ω),
        0 ≤ l₂ → σ₀ ≤ σ → l₂ * |h₁ - h₂| ≤ Λ → MeasurableSet E →
        (∀ ω ∈ E, V₁ ≤ Real.log ‖randomEulerProductIco f y₀ y (pairAbscissaAt σ h₀ h₁ h₂ 0) ω‖) →
        (∀ ω ∈ E, V₂ ≤ Real.log ‖randomEulerProductIco f y₀ y (pairAbscissaAt σ h₀ h₁ h₂ 1) ω‖
            - Real.log ‖randomEulerProductIco f y₀ y (pairAbscissaAt σ h₀ h₁ h₂ 2) ω‖) →
          μ.real E ≤ Real.exp ((∑ p ∈ primesIco y₀ y, (p : ℝ) ^ (-2 * σ))
            + (3 * l₂ + l₂ ^ 2) * |h₁ - h₂|
              * (∑ p ∈ primesIco y₀ y, (p : ℝ) ^ (-2 * σ) * Real.log p)
            + C - (2 * V₁ + l₂ * V₂)) := by
  obtain ⟨C, hC, hbound⟩ :=
    IsRademacherRMF.exists_log_joint_moment_pair_le_at_two (Ω := Ω) (σ₀ := σ₀) (Λ := Λ) hσ₀ hΛ
  refine ⟨C, hC, ?_⟩
  intro f μ hf l₂ σ h₀ h₁ h₂ V₁ V₂ y₀ y E hl₂ hσ hl₂Λ hE hE₁ hE₂
  haveI : IsProbabilityMeasure μ := by
    obtain ⟨X, hX, rfl⟩ := hf.exists_primeValues
    exact hX.isProbabilityMeasure
  have hre : ∀ a ∈ (Finset.univ : Finset (Fin 3)), 0 < (pairAbscissaAt σ h₀ h₁ h₂ a).re := by
    intro a _
    rw [pairAbscissaAt_re]
    linarith
  have hq : ∀ a ∈ (Finset.univ : Finset (Fin 3)),
      |pairWeight 2 l₂ a| ≤ 2 / 2 + l₂ / 2 := fun a _ => abs_pairWeight_le (by norm_num) hl₂ a
  have hint := hf.integrable_prod_norm_rpow Finset.univ (pairWeight 2 l₂)
    (pairAbscissaAt σ h₀ h₁ h₂) y₀ y hq (by linarith) hre
  have hIpos := hf.integral_prod_norm_pair_pos_at hσ₀ 2 l₂ σ h₀ h₁ h₂ y₀ y hσ
  have hW : ∀ ω ∈ E, 2 * V₁ + l₂ * V₂
      ≤ ∑ a, 2 * pairWeight 2 l₂ a
        * Real.log ‖randomEulerProductIco f y₀ y (pairAbscissaAt σ h₀ h₁ h₂ a) ω‖ := by
    intro ω hω
    rw [sum_two_mul_pairWeight_mul]
    have hA := mul_le_mul_of_nonneg_left (hE₁ ω hω) (by norm_num : (0 : ℝ) ≤ 2)
    have hB := mul_le_mul_of_nonneg_left (hE₂ ω hω) hl₂
    linarith
  have hge : ∀ᵐ ω ∂(μ.restrict E), Real.exp (2 * V₁ + l₂ * V₂)
      ≤ ∏ a, ‖randomEulerProductIco f y₀ y (pairAbscissaAt σ h₀ h₁ h₂ a) ω‖
        ^ (2 * pairWeight 2 l₂ a) := by
    filter_upwards [ae_restrict_of_ae (hf.prod_norm_rpow_ae_eq Finset.univ
      (pairWeight 2 l₂) (pairAbscissaAt σ h₀ h₁ h₂) y₀ y hre), ae_restrict_mem hE] with ω h1 h2
    rw [h1]
    exact Real.exp_le_exp.2 (hW ω h2)
  have h1 : μ.real E * Real.exp (2 * V₁ + l₂ * V₂)
      ≤ ∫ ω in E, (∏ a, ‖randomEulerProductIco f y₀ y (pairAbscissaAt σ h₀ h₁ h₂ a) ω‖
          ^ (2 * pairWeight 2 l₂ a)) ∂μ := by
    have hc : (∫ _ω in E, Real.exp (2 * V₁ + l₂ * V₂) ∂μ)
        = μ.real E * Real.exp (2 * V₁ + l₂ * V₂) := by
      rw [setIntegral_const, smul_eq_mul]
    rw [← hc]
    exact integral_mono_ae (integrableOn_const (by simp [measure_ne_top]))
      hint.integrableOn hge
  have h2 : (∫ ω in E, (∏ a, ‖randomEulerProductIco f y₀ y (pairAbscissaAt σ h₀ h₁ h₂ a) ω‖
          ^ (2 * pairWeight 2 l₂ a)) ∂μ)
      ≤ ∫ ω, ∏ a, ‖randomEulerProductIco f y₀ y (pairAbscissaAt σ h₀ h₁ h₂ a) ω‖
          ^ (2 * pairWeight 2 l₂ a) ∂μ := by
    refine setIntegral_le_integral hint (Filter.Eventually.of_forall fun ω => ?_)
    exact Finset.prod_nonneg fun a _ => Real.rpow_nonneg (norm_nonneg _) _
  have h3 : (∫ ω, ∏ a, ‖randomEulerProductIco f y₀ y (pairAbscissaAt σ h₀ h₁ h₂ a) ω‖
        ^ (2 * pairWeight 2 l₂ a) ∂μ)
      ≤ Real.exp ((∑ p ∈ primesIco y₀ y, (p : ℝ) ^ (-2 * σ))
        + (3 * l₂ + l₂ ^ 2) * |h₁ - h₂|
          * (∑ p ∈ primesIco y₀ y, (p : ℝ) ^ (-2 * σ) * Real.log p) + C) := by
    have h := hbound f μ hf l₂ σ h₀ h₁ h₂ y₀ y hl₂ hσ hl₂Λ
    have h4 := Real.exp_le_exp.2 h
    rwa [Real.exp_log hIpos] at h4
  rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _)]
  linarith

lemma link_exponent_two_eq {V₂ B : ℝ} (hB : B ≠ 0) :
    (3 * (V₂ / (2 * B)) + (V₂ / (2 * B)) ^ 2) * B - V₂ / (2 * B) * V₂
      = 3 * V₂ / 2 - V₂ ^ 2 / (4 * B) := by
  field_simp
  ring

theorem IsRademacherRMF.exists_measure_link_le_two {Ω : Type*} [MeasurableSpace Ω] {σ₀ Λ : ℝ}
    (hσ₀ : 1 / 3 < σ₀) (hΛ : 2 ≤ Λ) :
    ∃ C > 0, ∀ (f : Ω → ArithmeticFunction ℂ) (μ : Measure Ω), IsRademacherRMF f μ →
      ∀ (σ V₁ V₂ D h₀ h₁ h₂ : ℝ) (y₀ y : ℕ) (E : Set Ω),
        σ₀ ≤ σ → |h₁ - h₂| ≤ D → 0 ≤ V₂ → 0 < D →
        0 < (∑ p ∈ primesIco y₀ y, (p : ℝ) ^ (-2 * σ) * Real.log p) →
        V₂ / (∑ p ∈ primesIco y₀ y, (p : ℝ) ^ (-2 * σ) * Real.log p) ≤ Λ →
        MeasurableSet E →
        (∀ ω ∈ E, V₁ ≤ Real.log ‖randomEulerProductIco f y₀ y (heightLine σ h₀) ω‖) →
        (∀ ω ∈ E, V₂ ≤ Real.log ‖randomEulerProductIco f y₀ y (heightLine σ h₁) ω‖
            - Real.log ‖randomEulerProductIco f y₀ y (heightLine σ h₂) ω‖) →
          μ.real E ≤ Real.exp ((∑ p ∈ primesIco y₀ y, (p : ℝ) ^ (-2 * σ))
            - 2 * V₁ + 3 * V₂ / 2
            - V₂ ^ 2 / (4 * (D * ∑ p ∈ primesIco y₀ y, (p : ℝ) ^ (-2 * σ) * Real.log p))
            + C) := by
  obtain ⟨C, hC, hbound⟩ :=
    IsRademacherRMF.exists_measure_le_exp_pair_at_two (Ω := Ω) (σ₀ := σ₀) (Λ := Λ) hσ₀ hΛ
  refine ⟨C, hC, ?_⟩
  intro f μ hf σ V₁ V₂ D h₀ h₁ h₂ y₀ y E hσ hD hV₂ hD0 hP₁ hV₂P hE hE₁ hE₂
  set Pr := ∑ p ∈ primesIco y₀ y, (p : ℝ) ^ (-2 * σ) * Real.log p with hPdef
  have hB : (0 : ℝ) < D * Pr := by positivity
  obtain ⟨l₂, hl₂def⟩ : ∃ l₂ : ℝ, l₂ = V₂ / (2 * (D * Pr)) := ⟨_, rfl⟩
  have hl₂ : (0 : ℝ) ≤ l₂ := by rw [hl₂def]; positivity
  have hl₂D : l₂ * D = V₂ / (2 * Pr) := by
    rw [hl₂def]
    field_simp
  have hV₂half : V₂ / (2 * Pr) ≤ Λ := by
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < 2 * Pr)]
    rw [div_le_iff₀ hP₁] at hV₂P
    linarith
  have hl₂Λ : l₂ * |h₁ - h₂| ≤ Λ := by
    have h := mul_le_mul_of_nonneg_left hD hl₂
    rw [hl₂D] at h
    linarith
  have h := hbound f μ hf l₂ σ h₀ h₁ h₂ V₁ V₂ y₀ y E hl₂ hσ hl₂Λ hE
    (fun ω hω => by rw [pairAbscissaAt_zero_heightLine]; exact hE₁ ω hω)
    (fun ω hω => by
      rw [pairAbscissaAt_one_heightLine, pairAbscissaAt_two_heightLine]
      exact hE₂ ω hω)
  refine le_trans h (Real.exp_le_exp.2 ?_)
  have hcoef : (3 * l₂ + l₂ ^ 2) * (D * Pr) - l₂ * V₂
      = 3 * V₂ / 2 - V₂ ^ 2 / (4 * (D * Pr)) := by
    rw [hl₂def]
    exact link_exponent_two_eq (ne_of_gt hB)
  have hmono : (3 * l₂ + l₂ ^ 2) * |h₁ - h₂| * Pr ≤ (3 * l₂ + l₂ ^ 2) * (D * Pr) := by
    have hc0 : (0 : ℝ) ≤ 3 * l₂ + l₂ ^ 2 := by positivity
    have := mul_le_mul_of_nonneg_right hD (le_of_lt hP₁)
    nlinarith [mul_le_mul_of_nonneg_left this hc0]
  linarith

lemma chain_absorb_three_halves {V₂ B : ℝ} (hB : 0 < B) (hV₂ : 8 * B ≤ V₂) :
    3 * V₂ / 2 - V₂ ^ 2 / (4 * B) ≤ -(V₂ ^ 2 / (16 * B)) := by
  have hV₂0 : (0 : ℝ) ≤ V₂ := by linarith
  have hsplit : V₂ ^ 2 / (4 * B) - V₂ ^ 2 / (16 * B) = 3 * V₂ ^ 2 / (16 * B) := by
    field_simp
    ring
  have hlin : 3 * V₂ / 2 ≤ 3 * V₂ ^ 2 / (16 * B) := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 16 * B)]
    nlinarith [mul_le_mul_of_nonneg_right hV₂ hV₂0]
  linarith

lemma chain_absorb_one {V₂ B : ℝ} (hB : 0 < B) (hV₂ : 8 * B ≤ V₂) :
    V₂ - V₂ ^ 2 / (4 * B) ≤ -(V₂ ^ 2 / (16 * B)) := by
  have h := chain_absorb_three_halves hB hV₂
  have hV₂0 : (0 : ℝ) ≤ V₂ := by linarith
  linarith

lemma chain_sixteenth_of_two_mul {r P Λ : ℝ} (hr : 0 < r) (hP : 0 < P) (hΛ : 0 < Λ)
    (hrP : r * P ≤ Λ) (q ℓ : ℕ) :
    1 / (768 * Λ) * (q : ℝ) ^ 2 * (9 / 4 : ℝ) ^ ℓ
      ≤ ((q : ℝ) / 2 * ((1 / 4) * (3 / 4) ^ ℓ)) ^ 2
        / (16 * (3 * r / 4 ^ (ℓ + 1) * P)) := by
  have h := chain_eighth_of_two_mul hr hP hΛ hrP q ℓ
  have hB : (0 : ℝ) < 3 * r / 4 ^ (ℓ + 1) * P := by positivity
  have e1 : 1 / (768 * Λ) * (q : ℝ) ^ 2 * (9 / 4 : ℝ) ^ ℓ * 2
      = 1 / (384 * Λ) * (q : ℝ) ^ 2 * (9 / 4 : ℝ) ^ ℓ := by
    field_simp
    ring
  have e2 : ((q : ℝ) / 2 * ((1 / 4) * (3 / 4) ^ ℓ)) ^ 2
        / (16 * (3 * r / 4 ^ (ℓ + 1) * P)) * 2
      = ((q : ℝ) / 2 * ((1 / 4) * (3 / 4) ^ ℓ)) ^ 2
        / (8 * (3 * r / 4 ^ (ℓ + 1) * P)) := by
    field_simp
    ring
  linarith

lemma chain_positive_exponent_two_le {AA PP c Λ V r V₂ B : ℝ} {q ℓ : ℕ}
    (hP : 0 < PP) (hr : 0 < r) (hΛ : 1 ≤ Λ) (hrP : r * PP ≤ Λ)
    (hcdef : c = 1 / (768 * Λ)) (hq : 48 * Λ ^ 2 ≤ (q : ℝ))
    (hV₂def : V₂ = (q : ℝ) / 2 * ((1 / 4) * (3 / 4) ^ ℓ))
    (hBdef : B = 3 * r / 4 ^ (ℓ + 1) * PP) :
    AA - 2 * (V - (q : ℝ) - 1) + 3 * V₂ / 2 - V₂ ^ 2 / (4 * B)
      ≤ AA - 2 * V + 2 * ((q : ℝ) + 1) - c * (q : ℝ) ^ 2 * (9 / 4) ^ ℓ := by
  have hΛ0 : (0 : ℝ) < Λ := by linarith
  have hBpos : (0 : ℝ) < B := by rw [hBdef]; positivity
  have h8 : 8 * B ≤ V₂ := by
    have h := eight_mul_le_chainWeight hr hP hΛ0 hrP hq ℓ
    rw [hBdef, hV₂def]
    have hB' : (0 : ℝ) < 3 * r / 4 ^ (ℓ + 1) * PP := by positivity
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ Λ - 1) hB'.le]
  have habs := chain_absorb_three_halves hBpos h8
  have hlevel : c * (q : ℝ) ^ 2 * (9 / 4) ^ ℓ ≤ V₂ ^ 2 / (16 * B) := by
    have h := chain_sixteenth_of_two_mul hr hP hΛ0 hrP q ℓ
    rw [hcdef, hV₂def, hBdef]
    exact h
  linarith

lemma chain_zero_exponent_two_le {AA PP c Λ V r V₂ B : ℝ} {q ℓ : ℕ}
    (hA : 0 < AA) (hP : 0 < PP) (hr : 0 < r) (hΛ : 1 ≤ Λ) (hrP : r * PP ≤ Λ)
    (hcdef : c = 1 / (768 * Λ)) (hq : 48 * Λ ^ 2 ≤ (q : ℝ)) (hV : V ≤ (q : ℝ) + 1)
    (hV₂def : V₂ = (q : ℝ) / 2 * ((1 / 4) * (3 / 4) ^ ℓ))
    (hBdef : B = 3 * r / 4 ^ (ℓ + 1) * PP) :
    V₂ - V₂ ^ 2 / (4 * B)
      ≤ AA - 2 * V + 2 * ((q : ℝ) + 1) - c * (q : ℝ) ^ 2 * (9 / 4) ^ ℓ := by
  have hΛ0 : (0 : ℝ) < Λ := by linarith
  have hBpos : (0 : ℝ) < B := by rw [hBdef]; positivity
  have h8 : 8 * B ≤ V₂ := by
    have h := eight_mul_le_chainWeight hr hP hΛ0 hrP hq ℓ
    rw [hBdef, hV₂def]
    have hB' : (0 : ℝ) < 3 * r / 4 ^ (ℓ + 1) * PP := by positivity
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ Λ - 1) hB'.le]
  have habs := chain_absorb_one hBpos h8
  have hlevel : c * (q : ℝ) ^ 2 * (9 / 4) ^ ℓ ≤ V₂ ^ 2 / (16 * B) := by
    have h := chain_sixteenth_of_two_mul hr hP hΛ0 hrP q ℓ
    rw [hcdef, hV₂def, hBdef]
    exact h
  linarith

theorem IsRademacherRMF.exists_measure_chain_term_two_le {Ω : Type*} [MeasurableSpace Ω]
    {σ₀ Λ Λ' : ℝ} (hσ₀ : 1 / 3 < σ₀) (hΛ : 1 ≤ Λ) (hΛ' : 2 ≤ Λ') :
    ∃ C > 0, ∀ (f : Ω → ArithmeticFunction ℂ) (μ : Measure Ω), IsRademacherRMF f μ →
      ∀ (σ V r c V₁ h₀ : ℝ) (q ℓ : ℕ) (h₁ h₂ : ℝ) (y₀ y : ℕ) (S : ℝ → Ω → ℝ)
        (G E : Set Ω),
        σ₀ ≤ σ → 0 < r →
        0 < (∑ p ∈ primesIco y₀ y, (p : ℝ) ^ (-2 * σ)) →
        0 < (∑ p ∈ primesIco y₀ y, (p : ℝ) ^ (-2 * σ) * Real.log p) →
        r * (∑ p ∈ primesIco y₀ y, (p : ℝ) ^ (-2 * σ) * Real.log p) ≤ Λ →
        c = 1 / (768 * Λ) → 48 * Λ ^ 2 ≤ (q : ℝ) →
        (q : ℝ) / 2 * ((1 / 4) * (3 / 4) ^ ℓ)
            / (∑ p ∈ primesIco y₀ y, (p : ℝ) ^ (-2 * σ) * Real.log p) ≤ Λ' →
        |h₁ - h₂| ≤ 3 * r / 4 ^ (ℓ + 1) → MeasurableSet E → E ⊆ G →
        (∀ (t : ℝ) (ω : Ω), ω ∈ G →
          S t ω = Real.log ‖randomEulerProductIco f y₀ y (heightLine σ (h₀ + t)) ω‖) →
        (∀ ω ∈ E, V₁ ≤ Real.log ‖randomEulerProductIco f y₀ y (heightLine σ h₀) ω‖) →
        ((q : ℝ) + 1 ≤ V → ∀ ω ∈ E, V - (q : ℝ) - 1 ≤ S 0 ω) →
        (∀ ω ∈ E, (q : ℝ) / 2 * ((1 / 4) * (3 / 4) ^ ℓ) ≤ S h₁ ω - S h₂ ω) →
          μ.real E ≤ Real.exp C
            * Real.exp ((∑ p ∈ primesIco y₀ y, (p : ℝ) ^ (-2 * σ))
              - 2 * V + 2 * ((q : ℝ) + 1) - c * (q : ℝ) ^ 2 * (9 / 4) ^ ℓ) := by
  obtain ⟨Ct, hCt, htwo⟩ :=
    IsRademacherRMF.exists_measure_link_le_two (Ω := Ω) (σ₀ := σ₀) (Λ := Λ') hσ₀ hΛ'
  obtain ⟨Cz, hCz, hzero⟩ :=
    IsRademacherRMF.exists_measure_link_le (Ω := Ω) (σ₀ := σ₀) (Λ := Λ') hσ₀ (by linarith)
  refine ⟨max Ct Cz, lt_of_lt_of_le hCt (le_max_left _ _), ?_⟩
  intro f μ hf σ V r c V₁ h₀ q ℓ h₁ h₂ y₀ y S G E hσ hr hA hP hrP hcdef hq hV₂P hgap hE hEG
    hSeq hV₁ hE₁ hE₂
  have hV₂0 : (0 : ℝ) ≤ (q : ℝ) / 2 * ((1 / 4) * (3 / 4) ^ ℓ) := by positivity
  have hD0 : (0 : ℝ) < 3 * r / 4 ^ (ℓ + 1) := by positivity
  have hgap' : |h₀ + h₁ - (h₀ + h₂)| ≤ 3 * r / 4 ^ (ℓ + 1) := by
    rw [show h₀ + h₁ - (h₀ + h₂) = h₁ - h₂ from by ring]
    exact hgap
  have hE₂' : ∀ ω ∈ E, (q : ℝ) / 2 * ((1 / 4) * (3 / 4) ^ ℓ)
      ≤ Real.log ‖randomEulerProductIco f y₀ y (heightLine σ (h₀ + h₁)) ω‖
        - Real.log ‖randomEulerProductIco f y₀ y (heightLine σ (h₀ + h₂)) ω‖ := by
    intro ω hω
    rw [← hSeq h₁ ω (hEG hω), ← hSeq h₂ ω (hEG hω)]
    exact hE₂ ω hω
  rcases lt_or_ge V ((q : ℝ) + 1) with hV | hV
  · have h := hzero f μ hf 0 σ V₁ ((q : ℝ) / 2 * ((1 / 4) * (3 / 4) ^ ℓ))
      (3 * r / 4 ^ (ℓ + 1)) h₀ (h₀ + h₁) (h₀ + h₂) y₀ y E le_rfl (by linarith) hσ hgap'
      hV₂0 hD0 hP hV₂P hE hV₁ hE₂'
    refine le_trans h ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have hexp := chain_zero_exponent_two_le (AA := ∑ p ∈ primesIco y₀ y, (p : ℝ) ^ (-2 * σ))
      (PP := ∑ p ∈ primesIco y₀ y, (p : ℝ) ^ (-2 * σ) * Real.log p) (c := c) (Λ := Λ) (V := V)
      (r := r) (V₂ := (q : ℝ) / 2 * ((1 / 4) * (3 / 4) ^ ℓ))
      (B := 3 * r / 4 ^ (ℓ + 1) * ∑ p ∈ primesIco y₀ y, (p : ℝ) ^ (-2 * σ) * Real.log p)
      (q := q) (ℓ := ℓ) hA hP hr hΛ hrP hcdef hq (le_of_lt hV) rfl rfl
    have hmax : Cz ≤ max Ct Cz := le_max_right _ _
    linarith
  · have hE₁' : ∀ ω ∈ E, V - (q : ℝ) - 1
        ≤ Real.log ‖randomEulerProductIco f y₀ y (heightLine σ h₀) ω‖ := by
      intro ω hω
      have h0 := hSeq 0 ω (hEG hω)
      rw [add_zero] at h0
      rw [← h0]
      exact hE₁ hV ω hω
    have h := htwo f μ hf σ (V - (q : ℝ) - 1) ((q : ℝ) / 2 * ((1 / 4) * (3 / 4) ^ ℓ))
      (3 * r / 4 ^ (ℓ + 1)) h₀ (h₀ + h₁) (h₀ + h₂) y₀ y E hσ hgap' hV₂0 hD0 hP hV₂P hE
      hE₁' hE₂'
    refine le_trans h ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have hexp := chain_positive_exponent_two_le
      (AA := ∑ p ∈ primesIco y₀ y, (p : ℝ) ^ (-2 * σ))
      (PP := ∑ p ∈ primesIco y₀ y, (p : ℝ) ^ (-2 * σ) * Real.log p) (c := c) (Λ := Λ) (V := V)
      (r := r) (V₂ := (q : ℝ) / 2 * ((1 / 4) * (3 / 4) ^ ℓ))
      (B := 3 * r / 4 ^ (ℓ + 1) * ∑ p ∈ primesIco y₀ y, (p : ℝ) ^ (-2 * σ) * Real.log p)
      (q := q) (ℓ := ℓ) hP hr hΛ hrP hcdef hq rfl rfl
    have hmax : Ct ≤ max Ct Cz := le_max_left _ _
    linarith

theorem IsRademacherRMF.exists_measure_chain_union_two_le {Ω : Type*} [MeasurableSpace Ω]
    {σ₀ Λ Λ' : ℝ} (hσ₀ : 1 / 3 < σ₀) (hΛ : 1 ≤ Λ) (hΛ' : 2 ≤ Λ') :
    ∃ C > 0, ∀ (f : Ω → ArithmeticFunction ℂ) (μ : Measure Ω), IsRademacherRMF f μ →
      ∀ (σ V r c V₁ h₀ : ℝ) (q Q L y₀ y : ℕ) (S : ℝ → Ω → ℝ) (G : Set Ω),
        σ₀ ≤ σ → 0 < r →
        0 < (∑ p ∈ primesIco y₀ y, (p : ℝ) ^ (-2 * σ)) →
        0 < (∑ p ∈ primesIco y₀ y, (p : ℝ) ^ (-2 * σ) * Real.log p) →
        r * (∑ p ∈ primesIco y₀ y, (p : ℝ) ^ (-2 * σ) * Real.log p) ≤ Λ →
        c = 1 / (768 * Λ) → 48 * Λ ^ 2 ≤ (q : ℝ) →
        (q : ℝ) / 8 / (∑ p ∈ primesIco y₀ y, (p : ℝ) ^ (-2 * σ) * Real.log p) ≤ Λ' →
        MeasurableSet G → (∀ t : ℝ, Measurable (S t)) →
        (∀ (t : ℝ) (ω : Ω), ω ∈ G →
          S t ω = Real.log ‖randomEulerProductIco f y₀ y (heightLine σ (h₀ + t)) ω‖) →
        (∀ ω ∈ G, V₁ ≤ Real.log ‖randomEulerProductIco f y₀ y (heightLine σ h₀) ω‖) →
        ((q : ℝ) + 1 ≤ V → q < Q) →
          μ.real (⋃ ℓ ∈ Finset.range L, ⋃ i ∈ Finset.range (4 ^ (ℓ + 1)),
            (G ∩ {ω | (q < Q → V - (q : ℝ) - 1 < S 0 ω) ∧ S 0 ω ≤ V - (q : ℝ)}
              ∩ {ω | (q : ℝ) / 2 * ((1 / 4) * (3 / 4) ^ ℓ)
                  ≤ S ((i : ℝ) * (r / 4 ^ (ℓ + 1))) ω
                    - S (((4 * (i / 4) : ℕ) : ℝ) * (r / 4 ^ (ℓ + 1))) ω}))
            ≤ Real.exp C * ∑ ℓ ∈ Finset.range L, (4 : ℝ) ^ (ℓ + 1)
                * Real.exp ((∑ p ∈ primesIco y₀ y, (p : ℝ) ^ (-2 * σ))
                  - 2 * V + 2 * ((q : ℝ) + 1) - c * (q : ℝ) ^ 2 * (9 / 4) ^ ℓ) := by
  obtain ⟨Cd, hCd, hterm⟩ := IsRademacherRMF.exists_measure_chain_term_two_le
    (Ω := Ω) (σ₀ := σ₀) (Λ := Λ) (Λ' := Λ') hσ₀ hΛ hΛ'
  refine ⟨Cd, hCd, ?_⟩
  intro f μ hf σ V r c V₁ h₀ q Q L y₀ y S G hσ hr hA hP hrP hcdef hq hqP
    hGmeas hSmeas hSeq hV₁ hQlt
  have hq0 : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
  rw [Finset.mul_sum]
  refine le_trans (measureReal_biUnion_finset_le _ _) (Finset.sum_le_sum fun ℓ _ => ?_)
  refine le_trans (measureReal_biUnion_finset_le _ _) ?_
  have hV2P : (q : ℝ) / 2 * ((1 / 4) * (3 / 4) ^ ℓ)
      / (∑ p ∈ primesIco y₀ y, (p : ℝ) ^ (-2 * σ) * Real.log p) ≤ Λ' := by
    have hw1 : ((3 : ℝ) / 4) ^ ℓ ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hmul := mul_le_mul_of_nonneg_left hw1 hq0
    rw [div_le_iff₀ hP]
    rw [div_le_iff₀ hP] at hqP
    linarith
  have hb : ∀ i ∈ Finset.range (4 ^ (ℓ + 1)),
      μ.real (G ∩ {ω | (q < Q → V - (q : ℝ) - 1 < S 0 ω) ∧ S 0 ω ≤ V - (q : ℝ)}
          ∩ {ω | (q : ℝ) / 2 * ((1 / 4) * (3 / 4) ^ ℓ)
              ≤ S ((i : ℝ) * (r / 4 ^ (ℓ + 1))) ω
                - S (((4 * (i / 4) : ℕ) : ℝ) * (r / 4 ^ (ℓ + 1))) ω})
        ≤ Real.exp Cd
          * Real.exp ((∑ p ∈ primesIco y₀ y, (p : ℝ) ^ (-2 * σ))
            - 2 * V + 2 * ((q : ℝ) + 1) - c * (q : ℝ) ^ 2 * (9 / 4) ^ ℓ) := by
    intro i _
    exact hterm f μ hf σ V r c V₁ h₀ q ℓ ((i : ℝ) * (r / 4 ^ (ℓ + 1)))
      (((4 * (i / 4) : ℕ) : ℝ) * (r / 4 ^ (ℓ + 1))) y₀ y S G _ hσ hr hA hP hrP
      hcdef hq hV2P (abs_index_gap_le hr i ℓ)
      ((hGmeas.inter (measurableSet_bracket hSmeas V q Q)).inter
        (measurableSet_le measurable_const ((hSmeas _).sub (hSmeas _))))
      (fun ω hω => hω.1.1) hSeq (fun ω hω => hV₁ ω hω.1.1)
      (fun hV ω hω => le_of_lt (hω.1.2.1 (hQlt hV))) (fun ω hω => hω.2)
  refine le_trans (Finset.sum_le_sum hb) ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  exact le_of_eq (by ring)

theorem IsRademacherRMF.measure_chain_small_two_le {Ω : Type*} [MeasurableSpace Ω]
    {f : Ω → ArithmeticFunction ℂ} {μ : Measure Ω} (hf : IsRademacherRMF f μ)
    (σ V r h₀ : ℝ) (q q₀ Q L y₀ y : ℕ) (S : ℝ → Ω → ℝ) (G : Set Ω)
    (hq₀ : q ≤ q₀) (hqQ : q < Q)
    (hGmeas : MeasurableSet G) (hSmeas : ∀ t : ℝ, Measurable (S t))
    (hSeq : ∀ (t : ℝ) (ω : Ω), ω ∈ G →
      S t ω = Real.log ‖randomEulerProductIco f y₀ y (heightLine σ (h₀ + t)) ω‖)
    (hGpos : ∀ ω ∈ G, 0 < ‖randomEulerProductIco f y₀ y (heightLine σ h₀) ω‖) :
    μ.real (⋃ ℓ ∈ Finset.range L, ⋃ i ∈ Finset.range (4 ^ (ℓ + 1)),
      (G ∩ {ω | (q < Q → V - (q : ℝ) - 1 < S 0 ω) ∧ S 0 ω ≤ V - (q : ℝ)}
        ∩ {ω | (q : ℝ) / 2 * ((1 / 4) * (3 / 4) ^ ℓ)
            ≤ S ((i : ℝ) * (r / 4 ^ (ℓ + 1))) ω
              - S (((4 * (i / 4) : ℕ) : ℝ) * (r / 4 ^ (ℓ + 1))) ω}))
      ≤ Real.exp ((∑ p ∈ primesIco y₀ y, (p : ℝ) ^ (-2 * σ))
          - 2 * V + 2 * ((q₀ : ℝ) + 1)) := by
  haveI : IsProbabilityMeasure μ := by
    obtain ⟨X, hX, rfl⟩ := hf.exists_primeValues
    exact hX.isProbabilityMeasure
  have hcast : (q : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast hq₀
  have hsub : (⋃ ℓ ∈ Finset.range L, ⋃ i ∈ Finset.range (4 ^ (ℓ + 1)),
      (G ∩ {ω | (q < Q → V - (q : ℝ) - 1 < S 0 ω) ∧ S 0 ω ≤ V - (q : ℝ)}
        ∩ {ω | (q : ℝ) / 2 * ((1 / 4) * (3 / 4) ^ ℓ)
            ≤ S ((i : ℝ) * (r / 4 ^ (ℓ + 1))) ω
              - S (((4 * (i / 4) : ℕ) : ℝ) * (r / 4 ^ (ℓ + 1))) ω}))
      ⊆ G ∩ {ω | (q < Q → V - (q : ℝ) - 1 < S 0 ω) ∧ S 0 ω ≤ V - (q : ℝ)} := by
    refine Set.iUnion₂_subset fun ℓ _ => Set.iUnion₂_subset fun i _ => ?_
    exact Set.inter_subset_left
  refine le_trans (measureReal_mono hsub (measure_ne_top _ _)) ?_
  have h := hf.measure_ge_le_second_moment (V := V - (q : ℝ) - 1) (s := heightLine σ h₀)
    (y₀ := y₀) (y₁ := y) (hGmeas.inter (measurableSet_bracket hSmeas V q Q))
    (fun ω hω => hGpos ω hω.1)
    (fun ω hω => by
      have h0 := hSeq 0 ω hω.1
      rw [add_zero] at h0
      rw [← h0]
      exact le_of_lt (hω.2.1 hqQ))
  refine le_trans h (Real.exp_le_exp.2 ?_)
  simp only [re_heightLine]
  linarith

lemma localLogAdd_eq_neg_localLog_neg (w z : ℂ) : localLogAdd w z = -localLog w (-z) := by
  simp [localLogAdd, localLog, neg_mul, sub_neg_eq_add]

lemma abs_sum_localLogAdd_sub_le {B : Finset ℕ} (hB : ∀ p ∈ B, Nat.Prime p) {Y : ℕ → ℂ}
    (hY : ∀ p ∈ B, ‖Y p‖ ≤ 1) {s s' : ℂ} {σ : ℝ} (hs : s.re = σ) (hs' : s'.re = σ)
    (hσ : 0 < σ) :
    |(∑ p ∈ B, localLogAdd ((p : ℂ) ^ (-s)) (Y p))
        - ∑ p ∈ B, localLogAdd ((p : ℂ) ^ (-s')) (Y p)|
      ≤ (1 - (2 : ℝ) ^ (-σ))⁻¹ * (∑ p ∈ B, (p : ℝ) ^ (-σ) * Real.log p)
        * |s.im - s'.im| := by
  have h := abs_sum_localLog_sub_le (B := B) hB (Y := fun p => -Y p)
    (fun p hp => by rw [norm_neg]; exact hY p hp) hs hs' hσ
  have key : ∀ u : ℂ, (∑ p ∈ B, localLogAdd ((p : ℂ) ^ (-u)) (Y p))
      = -∑ p ∈ B, localLog ((p : ℂ) ^ (-u)) (-Y p) := by
    intro u
    have h1 : (∑ p ∈ B, localLogAdd ((p : ℂ) ^ (-u)) (Y p))
        = ∑ p ∈ B, -localLog ((p : ℂ) ^ (-u)) (-Y p) :=
      Finset.sum_congr rfl fun p _ => localLogAdd_eq_neg_localLog_neg _ _
    rw [h1, Finset.sum_neg_distrib]
  rw [key s, key s',
    show -(∑ p ∈ B, localLog ((p : ℂ) ^ (-s)) (-Y p))
        - -(∑ p ∈ B, localLog ((p : ℂ) ^ (-s')) (-Y p))
      = -((∑ p ∈ B, localLog ((p : ℂ) ^ (-s)) (-Y p))
        - ∑ p ∈ B, localLog ((p : ℂ) ^ (-s')) (-Y p)) from by ring,
    abs_neg]
  exact h

lemma chain_weight_div_le_lambda' {AA PP V Λ q Q q₀ : ℝ}
    (hΛ : 1 ≤ Λ) (hq₀ : 0 ≤ q₀) (hA1 : 1 ≤ AA) (hP : 0 < PP)
    (hPlow : Real.log 2 * AA ≤ PP) (hVΛ : V ≤ Λ * AA)
    (hqQ : q ≤ Q) (hQ : Q ≤ V + q₀ + 3) :
    q / 8 / PP ≤ 3 * Λ + q₀ + 3 := by
  have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hA0 : (0 : ℝ) < AA := by linarith
  rw [div_div, div_le_iff₀ (by positivity : (0 : ℝ) < 8 * PP)]
  have h2 : V + q₀ + 3 ≤ (Λ + q₀ + 3) * AA := by
    nlinarith only [hVΛ, hA1, hq₀,
      mul_nonneg hq₀ (by linarith : (0 : ℝ) ≤ AA - 1)]
  have h3 : (3 * Λ + q₀ + 3) * (Real.log 2 * AA) ≤ (3 * Λ + q₀ + 3) * PP :=
    mul_le_mul_of_nonneg_left hPlow (by linarith)
  have hscal : Λ + q₀ + 3 ≤ 8 * ((3 * Λ + q₀ + 3) * Real.log 2) := by
    nlinarith only [hlog2, hq₀, hΛ,
      mul_nonneg (by linarith : (0 : ℝ) ≤ 3 * Λ + q₀ + 3)
        (by linarith : (0 : ℝ) ≤ Real.log 2 - 0.6931471803)]
  have h4 := mul_le_mul_of_nonneg_right hscal hA0.le
  linarith only [hqQ, hQ, h2, h3, h4]

lemma three_le_chain_threshold_two {Λ c q₀ q : ℝ} (hΛ : 1 ≤ Λ)
    (hcdef : c = 1 / (768 * Λ)) (hq₀ : 48 * Λ ^ 2 + 48 * Λ ≤ q₀) (hq : q₀ < q) :
    3 ≤ c * q ^ 2 := by
  have hΛ0 : (0 : ℝ) < Λ := by linarith
  have hsqΛ : Λ ≤ Λ ^ 2 := by nlinarith only [hΛ]
  have h96 : 96 * Λ ≤ q := by linarith only [hq₀, hq, hsqΛ]
  have hq0 : (0 : ℝ) < q := by linarith
  have hsq : 9216 * Λ ^ 2 ≤ q ^ 2 := by nlinarith only [h96, hΛ0.le, hq0]
  rw [hcdef, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
  nlinarith only [hsq, hsqΛ, hΛ0.le]

theorem IsRademacherRMF.exists_measure_exists_gt_le {Ω : Type*} [MeasurableSpace Ω] {σ₀ Λ : ℝ}
    (hσ₀ : 1 / 3 < σ₀) (hΛ : 1 ≤ Λ) :
    ∃ C > 0, ∀ (f : Ω → ArithmeticFunction ℂ) (μ : Measure Ω), IsRademacherRMF f μ →
      ∀ (σ V r h₀ : ℝ) (y₀ y : ℕ), σ₀ ≤ σ → 0 < r → 0 ≤ V →
        1 ≤ (∑ p ∈ primesIco y₀ y, (p : ℝ) ^ (-2 * σ)) →
        V ≤ Λ * (∑ p ∈ primesIco y₀ y, (p : ℝ) ^ (-2 * σ)) →
        r * (∑ p ∈ primesIco y₀ y, (p : ℝ) ^ (-2 * σ) * Real.log p) ≤ Λ →
          μ.real {ω | ∃ h ∈ Set.Ico h₀ (h₀ + r),
              V < Real.log ‖randomEulerProductIco f y₀ y (heightLine σ h) ω‖}
            ≤ C * Real.exp ((∑ p ∈ primesIco y₀ y, (p : ℝ) ^ (-2 * σ)) - 2 * V) := by
  have hΛ0 : (0 : ℝ) < Λ := by linarith
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = 1 / (768 * Λ) := ⟨_, rfl⟩
  have hc : (0 : ℝ) < c := by rw [hcdef]; positivity
  obtain ⟨q₀, hq₀def⟩ : ∃ q₀ : ℕ, q₀ = ⌈48 * Λ ^ 2 + 48 * Λ⌉₊ := ⟨_, rfl⟩
  have hq₀ge : (48 : ℝ) * Λ ^ 2 + 48 * Λ ≤ (q₀ : ℝ) := by rw [hq₀def]; exact Nat.le_ceil _
  have hq₀R : (0 : ℝ) ≤ (q₀ : ℝ) := Nat.cast_nonneg q₀
  obtain ⟨Λ', hΛ'def⟩ : ∃ Λ' : ℝ, Λ' = 3 * Λ + (q₀ : ℝ) + 3 := ⟨_, rfl⟩
  have hΛ'2 : (2 : ℝ) ≤ Λ' := by rw [hΛ'def]; linarith
  obtain ⟨Cb, hCbdef⟩ : ∃ Cb : ℝ, Cb = Real.exp (2 * ((q₀ : ℝ) + 1)) := ⟨_, rfl⟩
  have hCb0 : (0 : ℝ) < Cb := by rw [hCbdef]; exact Real.exp_pos _
  obtain ⟨Csum, hCsumdef⟩ : ∃ Csum : ℝ, Csum = 8 * Real.exp (2 * 1)
      * (Real.exp ((2 * 1) ^ 2 / (2 * c)) * (1 - Real.exp (-(c / 2)))⁻¹) := ⟨_, rfl⟩
  have hCsum0 : (0 : ℝ) ≤ Csum := by
    have h1 : Real.exp (-(c / 2)) < 1 := by
      rw [Real.exp_lt_one_iff]
      linarith
    have h2 : (0 : ℝ) < 1 - Real.exp (-(c / 2)) := by linarith
    rw [hCsumdef]
    positivity
  obtain ⟨Cd, hCd, hunion⟩ := IsRademacherRMF.exists_measure_chain_union_two_le
    (Ω := Ω) (σ₀ := σ₀) (Λ := Λ) (Λ' := Λ') hσ₀ hΛ hΛ'2
  refine ⟨Real.exp 2 + (q₀ : ℝ) * Cb + Real.exp Cd * Csum, ?_, ?_⟩
  · have h1 := Real.exp_pos (2 : ℝ)
    have h2 := Real.exp_pos Cd
    nlinarith only [h1, h2, hCb0, hCsum0, hq₀R]
  intro f μ hf σ V r h₀ y₀ y hσ hr hV hA1 hVΛ hrP
  obtain ⟨X, hX, rfl⟩ := hf.exists_primeValues
  have hf : IsRademacherRMF (fun ω => squarefreeExtension fun p => X p ω) μ := hX.isRademacherRMF
  haveI := hX.isProbabilityMeasure
  have hA : (0 : ℝ) < ∑ p ∈ primesIco y₀ y, (p : ℝ) ^ (-2 * σ) := by linarith
  have hP : (0 : ℝ) < ∑ p ∈ primesIco y₀ y, (p : ℝ) ^ (-2 * σ) * Real.log p := by
    have h := log_two_mul_sum_le_sum_mul_log σ y₀ y
    have hl2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    nlinarith only [h, hl2, hA]
  have hσ0 : (0 : ℝ) < σ := by linarith
  have hre0 : (0 : ℝ) < (heightLine σ h₀).re := by rw [re_heightLine]; exact hσ0
  
  obtain ⟨G, hGdef⟩ : ∃ G : Set Ω, G = {ω | ∀ p ∈ primesIco y₀ y, ‖X p ω‖ ≤ 1} := ⟨_, rfl⟩
  have hGmeas : MeasurableSet G := by
    have hrw : {ω : Ω | ∀ p ∈ primesIco y₀ y, ‖X p ω‖ ≤ 1}
        = ⋂ p ∈ primesIco y₀ y, {ω : Ω | ‖X p ω‖ ≤ 1} := by
      ext ω
      simp only [Set.mem_setOf_eq, Set.mem_iInter]
    rw [hGdef, hrw]
    exact (primesIco y₀ y).measurableSet_biInter fun p hp =>
      measurableSet_le ((hX.measurable p (prime_of_mem_primesIco hp)).norm) measurable_const
  have hGnull : μ Gᶜ = 0 := by
    have h := ae_forall_norm_le_one_primesIco hX norm_le_one_rademacherLaw y₀ y
    rw [ae_iff] at h
    rw [hGdef, Set.compl_setOf]
    exact h
  
  obtain ⟨S, hSdef⟩ : ∃ S : ℝ → Ω → ℝ, S = fun t ω =>
    ∑ p ∈ primesIco y₀ y, localLogAdd ((p : ℂ) ^ (-(heightLine σ (h₀ + t)))) (X p ω) := ⟨_, rfl⟩
  have hSmeas : ∀ t : ℝ, Measurable (S t) := by
    intro t
    simp only [hSdef]
    exact Finset.measurable_sum _ fun p hp =>
      (measurable_localLogAdd _).comp (hX.measurable p (prime_of_mem_primesIco hp))
  have hSeq : ∀ (t : ℝ) (ω : Ω), ω ∈ G →
      S t ω = Real.log ‖randomEulerProductIco (fun ω => squarefreeExtension fun p => X p ω) y₀ y
        (heightLine σ (h₀ + t)) ω‖ := by
    intro t ω hω
    rw [hGdef] at hω
    simp only [hSdef]
    exact (log_norm_randomEulerProductIco_sqfree_eq
      (by rw [re_heightLine]; exact hσ0) hω).symm
  
  obtain ⟨Lip, hLipdef⟩ : ∃ Lip : ℝ, Lip = (1 - (2 : ℝ) ^ (-σ))⁻¹
      * ∑ p ∈ primesIco y₀ y, (p : ℝ) ^ (-σ) * Real.log p := ⟨_, rfl⟩
  have hθ : (2 : ℝ) ^ (-σ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hLip0 : (0 : ℝ) ≤ Lip := by
    have h1 : (0 : ℝ) < 1 - (2 : ℝ) ^ (-σ) := by linarith
    have h2 : (0 : ℝ) ≤ ∑ p ∈ primesIco y₀ y, (p : ℝ) ^ (-σ) * Real.log p := by
      refine Finset.sum_nonneg fun p hp => ?_
      have hpp := prime_of_mem_primesIco hp
      have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.one_lt.le
      have hl := Real.log_nonneg hp1
      have hr0 : (0 : ℝ) ≤ (p : ℝ) ^ (-σ) := Real.rpow_nonneg (by linarith) _
      positivity
    rw [hLipdef]
    positivity
  have hLip : ∀ ω ∈ G, ∀ u v : ℝ, |S u ω - S v ω| ≤ Lip * |u - v| := by
    intro ω hω u v
    rw [hGdef] at hω
    have h := abs_sum_localLogAdd_sub_le (B := primesIco y₀ y)
      (fun p hp => prime_of_mem_primesIco hp) hω
      (re_heightLine σ (h₀ + u)) (re_heightLine σ (h₀ + v)) hσ0
    rw [im_heightLine, im_heightLine, show h₀ + u - (h₀ + v) = u - v from by ring] at h
    simp only [hSdef]
    rw [hLipdef]
    exact h
  obtain ⟨L, hL⟩ := exists_level_le (Lip := Lip) hr (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨Q, hQdef⟩ : ∃ Q : ℕ, Q = ⌈V⌉₊ + q₀ + 2 := ⟨_, rfl⟩
  have hQ1 : 1 ≤ Q := by rw [hQdef]; omega
  have hq₀Q : q₀ < Q := by rw [hQdef]; omega
  have hQupper : (Q : ℝ) ≤ V + (q₀ : ℝ) + 3 := by
    rw [hQdef]
    push_cast
    have := Nat.ceil_lt_add_one hV
    linarith
  have hQge : V + (q₀ : ℝ) + 2 ≤ (Q : ℝ) := by
    rw [hQdef]
    push_cast
    have := Nat.le_ceil V
    linarith
  
  have htarget : μ.real {ω | ∃ h ∈ Set.Ico h₀ (h₀ + r),
      V < Real.log ‖randomEulerProductIco (fun ω => squarefreeExtension fun p => X p ω) y₀ y
        (heightLine σ h) ω‖} = μ.real (G ∩ {ω | ∃ t ∈ Set.Ico 0 r, V < S t ω}) := by
    have hset : G ∩ {ω | ∃ h ∈ Set.Ico h₀ (h₀ + r),
        V < Real.log ‖randomEulerProductIco (fun ω => squarefreeExtension fun p => X p ω) y₀ y
          (heightLine σ h) ω‖} = G ∩ {ω | ∃ t ∈ Set.Ico 0 r, V < S t ω} := by
      ext ω
      constructor
      · rintro ⟨hωG, h, hh, hlt⟩
        simp only [Set.mem_Ico] at hh
        refine ⟨hωG, h - h₀, ?_, ?_⟩
        · simp only [Set.mem_Ico]
          constructor <;> linarith [hh.1, hh.2]
        · rw [hSeq (h - h₀) ω hωG, show h₀ + (h - h₀) = h from by ring]
          exact hlt
      · rintro ⟨hωG, t, ht, hlt⟩
        simp only [Set.mem_Ico] at ht
        refine ⟨hωG, h₀ + t, ?_, ?_⟩
        · simp only [Set.mem_Ico]
          constructor <;> linarith [ht.1, ht.2]
        · rw [← hSeq t ω hωG]
          exact hlt
    unfold MeasureTheory.Measure.real
    rw [measure_eq_measure_inter_of_compl_null hGnull, hset]
  rw [htarget]
  refine le_trans (measureReal_inter_exists_gt_le (μ := μ) (S := S) (G := G) (V := V)
    hr hQ1 hLip0 hLip hL) ?_
  
  have hbase0 : μ.real (G ∩ {ω | V - 1 < S 0 ω})
      ≤ Real.exp 2 * Real.exp ((∑ p ∈ primesIco y₀ y, (p : ℝ) ^ (-2 * σ)) - 2 * V) := by
    have h := hf.measure_ge_le_second_moment (V := V - 1) (s := heightLine σ h₀)
      (y₀ := y₀) (y₁ := y) (hGmeas.inter (measurableSet_lt measurable_const (hSmeas 0)))
      (fun ω hω => norm_randomEulerProductIco_sqfree_pos hre0 (by
        have := hω.1
        rwa [hGdef] at this))
      (fun ω hω => by
        have h0 := hSeq 0 ω hω.1
        rw [add_zero] at h0
        rw [← h0]
        exact le_of_lt hω.2)
    refine le_trans h (le_of_eq ?_)
    rw [← Real.exp_add]
    simp only [re_heightLine]
    ring_nf
  
  have hsmall : ∀ q ∈ Finset.Ioc 0 q₀,
      μ.real (⋃ ℓ ∈ Finset.range L, ⋃ i ∈ Finset.range (4 ^ (ℓ + 1)),
        (G ∩ {ω | (q < Q → V - (q : ℝ) - 1 < S 0 ω) ∧ S 0 ω ≤ V - (q : ℝ)}
          ∩ {ω | (q : ℝ) / 2 * ((1 / 4) * (3 / 4) ^ ℓ)
              ≤ S ((i : ℝ) * (r / 4 ^ (ℓ + 1))) ω
                - S (((4 * (i / 4) : ℕ) : ℝ) * (r / 4 ^ (ℓ + 1))) ω}))
      ≤ Cb * Real.exp (-(2 * V - (∑ p ∈ primesIco y₀ y, (p : ℝ) ^ (-2 * σ)))) := by
    intro q hq
    have hq₀' : q ≤ q₀ := (Finset.mem_Ioc.1 hq).2
    have h := hf.measure_chain_small_two_le σ V r h₀ q q₀ Q L y₀ y S G hq₀'
      (lt_of_le_of_lt hq₀' hq₀Q) hGmeas hSmeas hSeq
      (fun ω hω => norm_randomEulerProductIco_sqfree_pos hre0 (by rwa [hGdef] at hω))
    refine le_trans h (le_of_eq ?_)
    rw [hCbdef, ← Real.exp_add]
    ring_nf
  
  obtain ⟨V₁, hV₁def⟩ : ∃ V₁ : ℝ, V₁ = ∑ p ∈ primesIco y₀ y,
      Real.log (1 - ((p : ℕ) : ℝ) ^ (-(heightLine σ h₀).re)) := ⟨_, rfl⟩
  have hV₁ : ∀ ω ∈ G, V₁ ≤ Real.log ‖randomEulerProductIco
      (fun ω => squarefreeExtension fun p => X p ω) y₀ y (heightLine σ h₀) ω‖ := by
    intro ω hω
    rw [hV₁def]
    exact le_log_norm_randomEulerProductIco_sqfree hre0 (by rwa [hGdef] at hω)
  have hbig : ∀ q ∈ Finset.Ioc q₀ Q,
      μ.real (⋃ ℓ ∈ Finset.range L, ⋃ i ∈ Finset.range (4 ^ (ℓ + 1)),
        (G ∩ {ω | (q < Q → V - (q : ℝ) - 1 < S 0 ω) ∧ S 0 ω ≤ V - (q : ℝ)}
          ∩ {ω | (q : ℝ) / 2 * ((1 / 4) * (3 / 4) ^ ℓ)
              ≤ S ((i : ℝ) * (r / 4 ^ (ℓ + 1))) ω
                - S (((4 * (i / 4) : ℕ) : ℝ) * (r / 4 ^ (ℓ + 1))) ω}))
      ≤ Real.exp Cd * ∑ ℓ ∈ Finset.range L, (4 : ℝ) ^ (ℓ + 1)
          * Real.exp (-(2 * V - (∑ p ∈ primesIco y₀ y, (p : ℝ) ^ (-2 * σ)))
            + 2 * 1 * ((q : ℝ) + 1) - c * (q : ℝ) ^ 2 * (9 / 4) ^ ℓ) := by
    intro q hq
    have hq₀q : q₀ < q := (Finset.mem_Ioc.1 hq).1
    have hqQ' : q ≤ Q := (Finset.mem_Ioc.1 hq).2
    have hq₀qR : (q₀ : ℝ) < (q : ℝ) := by exact_mod_cast hq₀q
    have hqQR : (q : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hqQ'
    have hq48 : 48 * Λ ^ 2 ≤ (q : ℝ) := by linarith only [hq₀ge, hq₀qR, hΛ0.le]
    have hqP : (q : ℝ) / 8 / (∑ p ∈ primesIco y₀ y, (p : ℝ) ^ (-2 * σ) * Real.log p) ≤ Λ' := by
      rw [hΛ'def]
      exact chain_weight_div_le_lambda' hΛ hq₀R hA1 hP
        (log_two_mul_sum_le_sum_mul_log σ y₀ y) hVΛ hqQR hQupper
    have h := hunion _ μ hf σ V r c V₁ h₀ q Q L y₀ y S G hσ hr hA hP hrP hcdef hq48 hqP
      hGmeas hSmeas hSeq hV₁ (fun hqV => by
        have hlt : (q : ℝ) < (Q : ℝ) := by linarith only [hqV, hQge, hq₀R]
        exact_mod_cast hlt)
    refine le_trans h (le_of_eq ?_)
    refine congrArg (fun z => Real.exp Cd * z) (Finset.sum_congr rfl fun ℓ _ => ?_)
    congr 2
    ring
  
  have hT : ∀ q ∈ Finset.Ioc q₀ Q, 3 ≤ c * (q : ℝ) ^ 2 := by
    intro q hq
    have hq₀q : q₀ < q := (Finset.mem_Ioc.1 hq).1
    have hq₀qR : (q₀ : ℝ) < (q : ℝ) := by exact_mod_cast hq₀q
    exact three_le_chain_threshold_two hΛ hcdef hq₀ge hq₀qR
  have hslices := sum_slices_le (W := 2 * V - ∑ p ∈ primesIco y₀ y, (p : ℝ) ^ (-2 * σ))
    (Λ := 1) (Cb := Cb) (Cl := Real.exp Cd) hc hq₀Q (Real.exp_pos Cd).le hT hsmall hbig
  rw [← hCsumdef] at hslices
  have hEeq : Real.exp (-(2 * V - ∑ p ∈ primesIco y₀ y, (p : ℝ) ^ (-2 * σ)))
      = Real.exp ((∑ p ∈ primesIco y₀ y, (p : ℝ) ^ (-2 * σ)) - 2 * V) := by
    congr 1
    ring
  rw [hEeq] at hslices
  linarith only [hbase0, hslices]

theorem map_neg_rademacherLaw :
    rademacherLaw.map (fun z : ℂ => (-1 : ℂ) * z) = rademacherLaw := by
  have hm : Measurable (fun z : ℂ => (-1 : ℂ) * z) := by fun_prop
  conv_lhs => rw [rademacherLaw]
  rw [Measure.map_smul _ hm.aemeasurable, Measure.map_add _ _ hm, Measure.map_dirac' hm, Measure.map_dirac' hm,
    show ((-1 : ℂ) * 1) = -1 from by ring, show ((-1 : ℂ) * (-1)) = 1 from by ring, add_comm]
  rfl

theorem IsRademacherPrimeValues.neg {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℂ}
    {μ : Measure Ω} (hX : IsRademacherPrimeValues X μ) :
    IsRademacherPrimeValues (fun p ω => (-1 : ℂ) * X p ω) μ := by
  refine ⟨fun p hp => (hX.measurable p hp).const_mul _, ?_, fun p hp => ?_⟩
  · exact hX.iIndep.comp (fun _ : Nat.Primes => fun z : ℂ => (-1 : ℂ) * z)
      (fun _ => measurable_id.const_mul _)
  · refine ⟨((hX.measurable p hp).const_mul _).aemeasurable, ?_⟩
    have hcomp : (fun ω => (-1 : ℂ) * X p ω) = (fun z : ℂ => (-1 : ℂ) * z) ∘ X p := rfl
    rw [hcomp, ← Measure.map_map (by fun_prop) (hX.measurable p hp), (hX.hasLaw p hp).map_eq,
      map_neg_rademacherLaw]

lemma localLogAdd_add_localLogAdd_neg {w z : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ < 1) :
    localLogAdd w z + localLogAdd w ((-1 : ℂ) * z) = Real.log ‖1 - (z * w) ^ 2‖ := by
  have hz' : ‖(-1 : ℂ) * z‖ ≤ 1 := by rwa [norm_mul, norm_neg, norm_one, one_mul]
  have h1 := norm_one_sub_mul_pos hz' hw
  have h2 := norm_one_sub_mul_pos hz hw
  have hprod : (1 - ((-1 : ℂ) * z) * w) * (1 - z * w) = 1 - (z * w) ^ 2 := by ring
  rw [localLogAdd, localLogAdd, show (1 : ℂ) + z * w = 1 - ((-1 : ℂ) * z) * w from by ring,
    show (1 : ℂ) + ((-1 : ℂ) * z) * w = 1 - z * w from by ring, ← hprod, norm_mul,
    Real.log_mul (ne_of_gt h1) (ne_of_gt h2)]

lemma neg_log_norm_randomEulerProductIco_sqfree_le {Ω : Type*} {X : ℕ → Ω → ℂ} {y₀ y : ℕ}
    {s : ℂ} (hs : 1 / 3 ≤ s.re) {ω : Ω} (hω : ∀ p ∈ primesIco y₀ y, ‖X p ω‖ ≤ 1) :
    -Real.log ‖randomEulerProductIco (fun ω => squarefreeExtension fun p => X p ω) y₀ y s ω‖
      ≤ Real.log ‖randomEulerProductIco (fun ω => squarefreeExtension fun p =>
            (-1 : ℂ) * X p ω) y₀ y s ω‖
          + 4 * ∑ p ∈ primesIco y₀ y, (p : ℝ) ^ (-2 * s.re) := by
  have hs0 : (0 : ℝ) < s.re := by linarith
  have hω' : ∀ p ∈ primesIco y₀ y, ‖(-1 : ℂ) * X p ω‖ ≤ 1 := by
    intro p hp
    rw [norm_mul, norm_neg, norm_one, one_mul]
    exact hω p hp
  rw [log_norm_randomEulerProductIco_sqfree_eq hs0 hω,
    log_norm_randomEulerProductIco_sqfree_eq hs0 hω']
  have hterm : ∀ p ∈ primesIco y₀ y,
      -localLogAdd ((p : ℂ) ^ (-s)) (X p ω)
        ≤ localLogAdd ((p : ℂ) ^ (-s)) ((-1 : ℂ) * X p ω) + 4 * (p : ℝ) ^ (-2 * s.re) := by
    intro p hp
    have hpp := prime_of_mem_primesIco hp
    have hw : ‖(p : ℂ) ^ (-s)‖ = (p : ℝ) ^ (-s.re) := by
      rw [Complex.norm_natCast_cpow_of_pos hpp.pos, Complex.neg_re]
    have hwlt : ‖(p : ℂ) ^ (-s)‖ < 1 := norm_prime_cpow_neg_lt_one hpp hs0
    have hkey := localLogAdd_add_localLogAdd_neg (hω p hp) hwlt
    have hsq : ((p : ℝ) ^ (-s.re)) ^ 2 = (p : ℝ) ^ (-2 * s.re) := by
      rw [← Real.rpow_natCast ((p : ℝ) ^ (-s.re)) 2, ← Real.rpow_mul (by positivity)]
      norm_num
      ring_nf
    have hnv : ‖(X p ω * (p : ℂ) ^ (-s)) ^ 2‖ ≤ (p : ℝ) ^ (-2 * s.re) := by
      rw [norm_pow, norm_mul, hw, ← hsq]
      have h0 : (0 : ℝ) ≤ (p : ℝ) ^ (-s.re) := Real.rpow_nonneg (by positivity) _
      have ha : ‖X p ω‖ ≤ 1 := hω p hp
      have ha0 : (0 : ℝ) ≤ ‖X p ω‖ := norm_nonneg _
      calc (‖X p ω‖ * (p : ℝ) ^ (-s.re)) ^ 2
          = ‖X p ω‖ ^ 2 * ((p : ℝ) ^ (-s.re)) ^ 2 := by ring
        _ ≤ 1 * ((p : ℝ) ^ (-s.re)) ^ 2 :=
            mul_le_mul_of_nonneg_right (by nlinarith only [ha, ha0]) (by positivity)
        _ = ((p : ℝ) ^ (-s.re)) ^ 2 := one_mul _
    have h34 : ‖(X p ω * (p : ℂ) ^ (-s)) ^ 2‖ ≤ 3 / 4 :=
      le_trans hnv (rpow_prime_neg_two_mul_le (by linarith) hpp.two_le)
    have hvlt : ‖(X p ω * (p : ℂ) ^ (-s)) ^ 2‖ < 1 := by linarith
    have habs := abs_log_norm_one_sub_le hvlt
    have hfrac : ‖(X p ω * (p : ℂ) ^ (-s)) ^ 2‖ / (1 - ‖(X p ω * (p : ℂ) ^ (-s)) ^ 2‖)
        ≤ 4 * (p : ℝ) ^ (-2 * s.re) := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith only [hnv, h34, norm_nonneg ((X p ω * (p : ℂ) ^ (-s)) ^ 2)]
    rw [abs_le] at habs
    linarith only [hkey, habs.1, hfrac]
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  exact hsum

theorem IsRademacherRMF.exists_measure_exists_lt_le {Ω : Type*} [MeasurableSpace Ω] {σ₀ Λ : ℝ}
    (hσ₀ : 1 / 3 < σ₀) (hΛ : 1 ≤ Λ) :
    ∃ C > 0, ∀ (f : Ω → ArithmeticFunction ℂ) (μ : Measure Ω), IsRademacherRMF f μ →
      ∀ (σ W r h₀ : ℝ) (y₀ y : ℕ), σ₀ ≤ σ → 0 < r → 0 ≤ W →
        1 ≤ (∑ p ∈ primesIco y₀ y, (p : ℝ) ^ (-2 * σ)) →
        W ≤ Λ * (∑ p ∈ primesIco y₀ y, (p : ℝ) ^ (-2 * σ)) →
        r * (∑ p ∈ primesIco y₀ y, (p : ℝ) ^ (-2 * σ) * Real.log p) ≤ Λ →
          μ.real {ω | ∃ h ∈ Set.Ico h₀ (h₀ + r),
              W + 4 * (∑ p ∈ primesIco y₀ y, (p : ℝ) ^ (-2 * σ))
                < -Real.log ‖randomEulerProductIco f y₀ y (heightLine σ h) ω‖}
            ≤ C * Real.exp ((∑ p ∈ primesIco y₀ y, (p : ℝ) ^ (-2 * σ)) - 2 * W) := by
  obtain ⟨C, hC, H⟩ := IsRademacherRMF.exists_measure_exists_gt_le (Ω := Ω) hσ₀ hΛ
  refine ⟨C, hC, ?_⟩
  intro f μ hf σ W r h₀ y₀ y hσ hr hW hA1 hWΛ hrP
  obtain ⟨X, hX, rfl⟩ := hf.exists_primeValues
  haveI := hX.isProbabilityMeasure
  have hσ13 : (1 : ℝ) / 3 ≤ σ := by linarith
  have hX' := hX.neg
  obtain ⟨G, hGdef⟩ : ∃ G : Set Ω, G = {ω | ∀ p ∈ primesIco y₀ y, ‖X p ω‖ ≤ 1} := ⟨_, rfl⟩
  have hGnull : μ Gᶜ = 0 := by
    have h := ae_forall_norm_le_one_primesIco hX norm_le_one_rademacherLaw y₀ y
    rw [ae_iff] at h
    rw [hGdef, Set.compl_setOf]
    exact h
  have hsub : G ∩ {ω | ∃ h ∈ Set.Ico h₀ (h₀ + r),
        W + 4 * (∑ p ∈ primesIco y₀ y, (p : ℝ) ^ (-2 * σ))
          < -Real.log ‖randomEulerProductIco (fun ω => squarefreeExtension fun p => X p ω) y₀ y
            (heightLine σ h) ω‖}
      ⊆ {ω | ∃ h ∈ Set.Ico h₀ (h₀ + r),
          W < Real.log ‖randomEulerProductIco (fun ω => squarefreeExtension fun p =>
            (-1 : ℂ) * X p ω) y₀ y (heightLine σ h) ω‖} := by
    rintro ω ⟨hωG, h, hh, hlt⟩
    have hωu : ∀ p ∈ primesIco y₀ y, ‖X p ω‖ ≤ 1 := by rw [hGdef] at hωG; exact hωG
    have hre : (heightLine σ h).re = σ := re_heightLine σ h
    have hrefl := neg_log_norm_randomEulerProductIco_sqfree_le (X := X) (y := y)
      (s := heightLine σ h) (by rw [hre]; exact hσ13) hωu
    rw [hre] at hrefl
    exact ⟨h, hh, by linarith⟩
  calc μ.real {ω | ∃ h ∈ Set.Ico h₀ (h₀ + r),
        W + 4 * (∑ p ∈ primesIco y₀ y, (p : ℝ) ^ (-2 * σ))
          < -Real.log ‖randomEulerProductIco (fun ω => squarefreeExtension fun p => X p ω) y₀ y
            (heightLine σ h) ω‖}
      = μ.real (G ∩ {ω | ∃ h ∈ Set.Ico h₀ (h₀ + r),
          W + 4 * (∑ p ∈ primesIco y₀ y, (p : ℝ) ^ (-2 * σ))
            < -Real.log ‖randomEulerProductIco (fun ω => squarefreeExtension fun p => X p ω)
              y₀ y (heightLine σ h) ω‖}) := by
        unfold MeasureTheory.Measure.real
        rw [measure_eq_measure_inter_of_compl_null hGnull _]
    _ ≤ μ.real {ω | ∃ h ∈ Set.Ico h₀ (h₀ + r),
          W < Real.log ‖randomEulerProductIco (fun ω => squarefreeExtension fun p =>
            (-1 : ℂ) * X p ω) y₀ y (heightLine σ h) ω‖} :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ C * Real.exp ((∑ p ∈ primesIco y₀ y, (p : ℝ) ^ (-2 * σ)) - 2 * W) :=
        H _ μ hX'.isRademacherRMF σ W r h₀ y₀ y hσ hr hW hA1 hWΛ hrP

end RMF
end HarperUnit113

/- Source: RMF.Probability.RademacherRestrictedFirstMoment -/
section HarperUnit114
open MeasureTheory
open scoped ENNReal NNReal

namespace RMF

theorem exists_setIntegral_restricted_normSq_le_rademacher_of_offset_of_drop :
    ∃ (D₀ n₀ : ℕ) (x₀ a₀ A B Tsh : ℝ), 4 ≤ D₀ ∧ 0 < A ∧ 20 ≤ B ∧ 0 < Tsh ∧
      ∀ (Ω' : Type*) [MeasurableSpace Ω'] (Y : ℕ → Ω' → ℂ) (ν : Measure Ω'),
        IsRademacherPrimeValues Y ν →
        ∀ (x σ a η : ℝ) (D r d : ℕ) (s : ℂ) (hf : ℕ → ℝ),
          x₀ ≤ x → D₀ ≤ D → (D : ℝ) ≤ Real.log (Real.log x) →
          s.re = 1 / 2 + σ → 0 < s.re →
          |σ| * Real.log x ≤ η → 10 * η ≤ Real.exp d →
          0 < 2 * s.im → (2 * s.im) ^ 2 ≤ Real.exp (harperOffset D x) →
          Tsh ≤ 2 * s.im * Real.exp (harperOffset D x) →
          a₀ ≤ a → 1 ≤ a →
          1 ≤ r → r ≤ harperBlockCount D x - d → (r : ℝ) ≤ a / 4 + 1 →
          n₀ ≤ harperBlockCount D x - d - r →
          (∀ j, 1 ≤ j → j ≤ harperBlockCount D x - d → |hf j| ≤ 10 * Real.log j) →
            (∫ ω in {ω | ∀ j, r ≤ j → j ≤ harperBlockCount D x - d →
                  walk (fun m ω => ∑ p ∈ primeBlockSub (harperOffset D x) m,
                    localLogAdd (((p : ℕ) : ℂ) ^ (-s)) (Y (p : ℕ) ω)) j ω
                    ∈ Set.Icc (-a - B * (j : ℝ)) (a + (j : ℝ) + hf j)},
                ‖randomEulerProduct (fun ω => squarefreeExtension fun p => Y p ω)
                  (⌊x⌋₊ + 1) s ω‖ ^ 2 ∂ν)
              ≤ A * min 1 (a / Real.sqrt (((harperBlockCount D x - d : ℕ) : ℝ) - r))
                * ∫ ω, ‖randomEulerProduct (fun ω => squarefreeExtension fun p => Y p ω)
                    (⌊x⌋₊ + 1) s ω‖ ^ 2 ∂ν := by
  obtain ⟨D₀, n₀, x₀, a₀, A, B, Tsh, hD₀, hA, hB, hTsh, H⟩ :=
    exists_const_freeStart_barrier_harper_le_rademacher_of_offset_of_drop
  refine ⟨D₀, n₀, x₀, a₀, A, B, Tsh, hD₀, hA, hB, hTsh, ?_⟩
  intro Ω' _ Y ν hY x σ a η D r d s hf hx hDD hDlog hres hs hσ hη hτ0 hτsq hT ha ha1 hr1
    hrn hra hn₀ hhf
  have hf' : IsRademacherRMF (fun ω => squarefreeExtension fun p => Y p ω) ν := hY.isRademacherRMF
  have hXmeas : ∀ m, Measurable fun ω => ∑ p ∈ primeBlockSub (harperOffset D x) m,
      localLogAdd (((p : ℕ) : ℂ) ^ (-s)) (Y (p : ℕ) ω) := fun m =>
    Finset.measurable_sum _ fun p _ =>
      (measurable_localLogAdd _).comp (hY.measurable ((p : Nat.Primes) : ℕ) p.2)
  have hAm : MeasurableSet {ω | ∀ j, r ≤ j → j ≤ harperBlockCount D x - d →
      walk (fun m ω => ∑ p ∈ primeBlockSub (harperOffset D x) m,
        localLogAdd (((p : ℕ) : ℂ) ^ (-s)) (Y (p : ℕ) ω)) j ω
        ∈ Set.Icc (-a - B * (j : ℝ)) (a + (j : ℝ) + hf j)} :=
    measurableSet_freeStartBarrier hXmeas _ _ _ _
  have hprop := H Ω' Y ν hY x σ a η D r d s hf hx hDD hDlog hres hs hσ hη hτ0 hτsq hT ha ha1
    hr1 hrn hra hn₀ hhf
  have hZ0 : (0 : ℝ) ≤ ∫ ω, ‖randomEulerProduct (fun ω => squarefreeExtension fun p => Y p ω)
      (⌊x⌋₊ + 1) s ω‖ ^ 2 ∂ν := integral_nonneg fun ω => by positivity
  rw [hf'.setIntegral_normSq_eq (⌊x⌋₊ + 1) hs hAm]
  exact mul_le_mul_of_nonneg_right hprop hZ0

end RMF
end HarperUnit114
