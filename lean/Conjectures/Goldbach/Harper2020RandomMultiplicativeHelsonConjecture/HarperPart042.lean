import Conjectures.Goldbach.Harper2020RandomMultiplicativeHelsonConjecture.HarperPart029
import Conjectures.Goldbach.Harper2020RandomMultiplicativeHelsonConjecture.HarperPart030
import Conjectures.Goldbach.Harper2020RandomMultiplicativeHelsonConjecture.HarperPart040
import Conjectures.Goldbach.Harper2020RandomMultiplicativeHelsonConjecture.HarperPart041

/- Copyright (c) 2026 Christopher Atherfold, Maxim Gerspach, Jad Hamdan.
Released under the Apache License, Version 2.0 (repository LICENSE).
Source: https://github.com/MaximGerspach/low-moments-extended-rademacher
Revision cc21674259519107483483117f4e7fc042c5ad7b. Adapted to the 4.36 library. -/

/- Source: RMF.Probability.RademacherRestrictedSecondMoment -/
section HarperUnit139
open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace RMF

variable {Ω : Type*} [MeasurableSpace Ω] {f : Ω → ArithmeticFunction ℂ} {μ : Measure Ω}

lemma result1Threshold_le_shiftedHeight {a Bs : ℝ} (ha : 0 ≤ a)
    (hBs : blockSlope 125 ≤ Bs) {r : ℕ} (hr : harperShiftFloor ≤ r) :
    max 1 (result1Threshold (1 / 18) (9 / 2)) ≤ shiftedHeight a Bs harperHf r := by
  have hs : (0 : ℝ) < blockSlope 125 := blockSlope_pos 125
  have hden : (0 : ℝ) < 1 + blockSlope 125 := by linarith
  have hceil : max 1 (result1Threshold (1 / 18) (9 / 2)) / (1 + blockSlope 125) ≤ (r : ℝ) := by
    refine le_trans (Nat.le_ceil _) ?_
    exact_mod_cast hr
  rw [div_le_iff₀ hden] at hceil
  have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have h1 : (0 : ℝ) ≤ |harperHf r| := abs_nonneg _
  have h2 : (0 : ℝ) ≤ 10 * Real.log (1 + (r : ℝ)) := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 1 + (r : ℝ) by linarith)
    linarith
  rw [shiftedHeight]
  nlinarith [hceil, mul_nonneg (sub_nonneg.2 hBs) hr0]

theorem exists_setIntegral_normSq_pair_crude_split_harper_data_le_rademacher (Bs : ℝ)
    {Ω' : Type*} [MeasurableSpace Ω'] :
    ∃ KQ CP : ℝ, 0 < KQ ∧ 0 < CP ∧
      ∀ (Y : ℕ → Ω' → ℂ) (ν : Measure Ω'), IsRademacherPrimeValues Y ν →
      ∀ (B : ℕ) (V x σ a t u : ℝ),
      124 ≤ B → 1 ≤ V → 1 < x →
      (B : ℝ) + 2 ≤ Real.log (Real.log x) →
      ⌊Real.log V⌋₊ + 3 ≤ harperN B x →
      0 < σ → σ ≤ 1 / 2 → 1 ≤ σ * Real.log x → σ * Real.log x ≤ 4 * V →
      0 < |t - u| → |t - u| ≤ 1 →
      1 / 3 ≤ t → t ≤ 1 / 2 → 1 / 3 ≤ u → u ≤ 1 / 2 →
      Real.log 2 + 2 * harperTheta B x + 2 ≤ Real.log (1 / |t - u|) →
      Real.log (1 / |t - u|)
        ≤ ((harperBarrierTop B V x : ℕ) : ℝ) + harperTheta B x - 2 →
      Real.log 2 + harperTheta B x - 2 ≤ ((harperBarrierTop B V x : ℕ) : ℝ) →
      (B : ℝ) + Real.log V + 8 ≤ 2 / 3 * Real.log (Real.log x) →
      (∫ ω in barrierEventPair (blockPairAdd (harperTheta B x) (shiftLine σ t)
          (shiftLine σ u) Y) (harperBarrierTop B V x)
          (fun j => -a - Bs * j) (fun j => a + j + harperHf j)
          (fun j => -a - Bs * j) (fun j => a + j + harperHf j),
          ‖randomEulerProduct (fun ω => squarefreeExtension fun p => Y p ω)
              (blockCutoff (harperTheta B x) (harperN B x)) (shiftLine σ t) ω‖ ^ 2
            * ‖randomEulerProduct (fun ω => squarefreeExtension fun p => Y p ω)
                (blockCutoff (harperTheta B x) (harperN B x)) (shiftLine σ u) ω‖ ^ 2 ∂ν)
        ≤ (4 * Real.exp 1 ^ 2 * Real.exp (a - harperTheta B x)) ^ 2 * KQ * CP
            * bottomSupConst ((B : ℝ) + 2) / σ ^ 2
            * (1 / (|t - u| * Real.log (2 / |t - u|) ^ 4)) := by
  obtain ⟨KQ, CP, hKQ, hCP, hsrc⟩ :=
    exists_setIntegral_normSq_pair_crude_split_harper_le_rademacher Bs (Ω' := Ω')
  refine ⟨KQ, CP, hKQ, hCP, ?_⟩
  intro Y ν hY B V x σ a t u hB hV hx1 hx hle hσ0 hσhalf hσx hσ4 hτ0 hτ1 htl htu hul
    huu hsmall hreg hbθ hΛ1
  have hB0 : (0 : ℝ) ≤ (B : ℝ) := Nat.cast_nonneg B
  have hlogV : (0 : ℝ) ≤ Real.log V := Real.log_nonneg hV
  have hΛ0 : (0 : ℝ) ≤ Real.log (Real.log x) := by linarith
  have hθ125 : (125 : ℝ) ≤ harperTheta B x := harperTheta_ge hB hΛ0
  have hθ0 : (0 : ℝ) ≤ harperTheta B x := by linarith
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  
  have hb2R : (2 : ℝ) ≤ ((harperBarrierTop B V x : ℕ) : ℝ) := by linarith
  have hb2 : 2 ≤ harperBarrierTop B V x := by exact_mod_cast hb2R
  
  have hsp : ⌊Real.log (1 / |t - u|) - harperTheta B x⌋₊ + 2 ≤ harperBarrierTop B V x :=
    floor_log_one_div_sub_theta_add_two_le_of_le hb2 hreg
  have hfloor : ⌊Real.log (1 / |t - u|) - harperTheta B x⌋₊ ≤ harperBarrierTop B V x := by
    omega
  have hsplit : splitIndex (harperTheta B x) (harperBarrierTop B V x) (t - u)
      = ⌊Real.log (1 / |t - u|) - harperTheta B x⌋₊ := by
    rw [splitIndex, min_eq_right hfloor]
  have hb1 : 1 ≤ harperBarrierTop B V x := by omega
  have h1split : 1 ≤ splitIndex (harperTheta B x) (harperBarrierTop B V x) (t - u) :=
    one_le_splitIndex hθ0 hb1 hsmall
  have hspb : splitIndex (harperTheta B x) (harperBarrierTop B V x) (t - u) + 2
      ≤ harperBarrierTop B V x := by rw [hsplit]; exact hsp
  
  have hmb : Real.log (2 / |t - u|) ≤ 2 * ((harperBarrierTop B V x : ℕ) : ℝ) := by
    rw [log_two_div_eq hτ0]
    linarith
  
  have hdrop : σ * Real.log (blockScale (harperTheta B x) (harperBarrierTop B V x)) ≤ 1 := by
    have he3 : (4 : ℝ) ≤ Real.exp 3 := by
      have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by
        rw [← Real.exp_nat_mul]
        norm_num
      have he1 : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have hpow : (2.7 : ℝ) ^ 3 ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) he1.le 3
      rw [h3]
      linarith [hpow, (by norm_num : (4 : ℝ) ≤ (2.7 : ℝ) ^ 3)]
    refine le_trans (sigma_mul_log_blockScale_barrierTop_le hV hx1 hx hle hσ4) ?_
    rw [div_le_one (Real.exp_pos 3)]
    exact he3
  exact hsrc Y ν hY (harperTheta B x) σ a ((B : ℝ) + 2) t u (harperN B x)
    (harperBarrierTop B V x)
    hθ125 (harperTheta_lt B x).le hσ0 hσhalf (harperBarrierTop_le B V x)
    hspb h1split hfloor hτ0 hτ1 htl htu hul huu hsmall hmb
    (exp_splitIndex_add_two_le_of_le hσ0 hspb hdrop)
    (one_div_sigma_le_log_blockScale_harperN_succ hx1 hx hσ0 hσx)

theorem exists_setIntegral_normSq_pair_crude_top_harper_data_le_rademacher (Bs : ℝ)
    {Ω' : Type*} [MeasurableSpace Ω'] :
    ∃ KQ CP : ℝ, 0 < KQ ∧ 0 < CP ∧
      ∀ (Y : ℕ → Ω' → ℂ) (ν : Measure Ω'), IsRademacherPrimeValues Y ν →
      ∀ (B : ℕ) (V x σ a t u : ℝ),
      124 ≤ B → 1 ≤ V → 1 < x → 3 ≤ x →
      (B : ℝ) + 2 ≤ Real.log (Real.log x) →
      ⌊Real.log V⌋₊ + 3 ≤ harperN B x →
      1 ≤ harperBarrierTop B V x →
      0 < σ → σ * Real.log x ≤ 4 * V → 1 ≤ σ * Real.log x →
      1 / 3 ≤ t → t ≤ 1 / 2 → 1 / 3 ≤ u → u ≤ 1 / 2 →
      (∫ ω in barrierEventPair (blockPairAdd (harperTheta B x) (shiftLine σ t)
          (shiftLine σ u) Y) (harperBarrierTop B V x)
          (fun j => -a - Bs * j) (fun j => a + j + harperHf j)
          (fun j => -a - Bs * j) (fun j => a + j + harperHf j),
          ‖randomEulerProduct (fun ω => squarefreeExtension fun p => Y p ω)
              (blockCutoff (harperTheta B x) (harperN B x)) (shiftLine σ t) ω‖ ^ 2
            * ‖randomEulerProduct (fun ω => squarefreeExtension fun p => Y p ω)
                (blockCutoff (harperTheta B x) (harperN B x)) (shiftLine σ u) ω‖ ^ 2 ∂ν)
        ≤ Real.exp (2 * a) * Real.exp (-(2 * harperTheta B x))
            * (KQ * (Real.log ((harperTruncation σ : ℕ) : ℝ)
                / Real.log ((⌊blockScale (harperTheta B x) (harperBarrierTop B V x)⌋₊ : ℕ) : ℝ))
                  ^ 4)
            * CP * bottomSupConst ((B : ℝ) + 2)
            * Real.log (blockScale (harperTheta B x) (harperBarrierTop B V x)) ^ 3
            / ((harperBarrierTop B V x : ℕ) : ℝ) ^ 4 := by
  obtain ⟨KQ, CP, hKQ, hCP, hsrc⟩ :=
    exists_setIntegral_normSq_pair_crude_top_harper_le_rademacher Bs (Ω' := Ω')
  refine ⟨KQ, CP, hKQ, hCP, ?_⟩
  intro Y ν hY B V x σ a t u hB hV hx1 hx3 hx hle hb1 hσ0 hσ hσx htl htu hul huu
  have hB0 : (0 : ℝ) ≤ (B : ℝ) := Nat.cast_nonneg B
  have hΛ0 : (0 : ℝ) ≤ Real.log (Real.log x) := by linarith
  have hθ125 : (125 : ℝ) ≤ harperTheta B x := harperTheta_ge hB hΛ0
  have hθ0 : (0 : ℝ) ≤ harperTheta B x := by linarith
  have hsrc' := hsrc Y ν hY (harperTheta B x) σ a ((B : ℝ) + 2) t u (harperN B x)
    (harperBarrierTop B V x) (harperTruncation σ)
    hθ0 (harperTheta_lt B x).le hσ0.le hb1 (harperBarrierTop_le B V x)
    (four_hundred_le_floor_blockScale (by linarith) _)
    (floor_blockScale_barrierTop_le_harperTruncation hV hx1 hx hle hσ0 hσ)
    (harperTruncation_le_floor_blockScale_harperN_succ hx1 hx3 hx hσ0 hσx)
    (one_le_two_mul_sigma_mul_log_harperTruncation hσ0) htl htu hul huu
  refine le_trans hsrc' (le_of_eq ?_)
  rw [exp_barrier_top_sq_eq a (harperTheta B x) hb1]
  ring

theorem exists_abs_sum_cos_primeBlockSub_harper_le :
    ∃ Kd > 0, ∀ (t σ θ : ℝ) (m : ℕ), 1 / 3 ≤ t → t ≤ 1 / 2 → 0 ≤ θ →
      |σ| * Real.log (blockScale θ (m + 1)) ≤ 1 →
      |∑ p ∈ primeBlockSub θ m,
          Real.cos (2 * t * Real.log ((p : ℕ) : ℝ)) * ((p : ℕ) : ℝ) ^ (-1 - 2 * σ)|
        ≤ 2 / 3 * (Kd * Real.exp (-(m : ℝ))) := by
  obtain ⟨K, hK0, hK⟩ := exists_abs_sum_cos_primeBlockSub_rpow_le
  refine ⟨9 / 4 * K, by positivity, fun t σ θ m htl htu hθ hσ => ?_⟩
  have hτ0 : (0 : ℝ) < 2 * t := by linarith
  have hem0 : (0 : ℝ) < Real.exp (m : ℝ) := Real.exp_pos _
  have heθ0 : (0 : ℝ) < Real.exp θ := Real.exp_pos _
  have heθ : (1 : ℝ) ≤ Real.exp θ := Real.one_le_exp hθ
  
  have hτ2 : (2 * t) ^ 2 ≤ Real.exp ((m : ℝ) + θ) := by
    have h1 : (1 : ℝ) ≤ Real.exp ((m : ℝ) + θ) :=
      Real.one_le_exp (by positivity)
    nlinarith
  refine le_trans (hK (2 * t) σ θ m hτ0 hθ hτ2 hσ) ?_
  
  have h3teθ : (1 : ℝ) ≤ 3 * t * Real.exp θ := by nlinarith
  have hrw : (2 : ℝ) / 3 * (9 / 4 * K * Real.exp (-(m : ℝ)))
      = 3 / 2 * K / Real.exp (m : ℝ) := by
    rw [Real.exp_neg]
    field_simp
    ring
  rw [hrw, Real.exp_add, div_le_div_iff₀ (by positivity) hem0,
    show 3 / 2 * K * (2 * t * (Real.exp (m : ℝ) * Real.exp θ))
      = K * Real.exp (m : ℝ) * (3 * t * Real.exp θ) from by ring]
  exact le_mul_of_one_le_right (by positivity) h3teθ

lemma ten_le_exp_three : (10 : ℝ) ≤ Real.exp 3 := by
  have he1 : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by
    rw [← Real.exp_nat_mul]
    norm_num
  nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.7) he1.le 3]

lemma four_mul_le_one_div_ten_mul_exp_harperD_add_three (V : ℝ) :
    4 * V ≤ 1 / 10 * Real.exp (((harperD V + 3 : ℕ) : ℝ)) := by
  have hexp3 : (10 : ℝ) ≤ Real.exp 3 := ten_le_exp_three
  have h4V : 4 * V ≤ Real.exp ((harperD V : ℕ) : ℝ) :=
    le_trans (le_max_left _ _) (le_exp_harperD V)
  have hsplit : Real.exp (((harperD V + 3 : ℕ) : ℝ))
      = Real.exp ((harperD V : ℕ) : ℝ) * Real.exp 3 := by
    rw [← Real.exp_add]
    congr 1
    push_cast
    ring
  have hpos : (0 : ℝ) < Real.exp ((harperD V : ℕ) : ℝ) := Real.exp_pos _
  rw [hsplit]
  nlinarith

theorem exists_setIntegral_normSq_pair_far_harper_data_le_rademacher (κ Bs : ℝ) (hκ : 0 ≤ κ)
    (hBs : blockSlope 125 ≤ Bs) :
    ∃ Cst : ℝ, 0 < Cst ∧ ∃ B₀ : ℕ, ∀ B : ℕ, B₀ ≤ B →
      ∀ (Ω' : Type*) [MeasurableSpace Ω'],
        ∃ K > 0, ∀ V : ℝ, 1 ≤ V → ∃ Λ₀ : ℝ,
        ∀ (Y : ℕ → Ω' → ℂ) (ν : Measure Ω'), IsRademacherPrimeValues Y ν →
        ∀ (σ a q m x τ0 t u : ℝ),
          1 < x → Λ₀ ≤ Real.log (Real.log x) →
          0 < σ → σ ≤ 1 / 2 → σ * Real.log x ≤ 4 * V → 1 ≤ σ * Real.log x →
          0 < |t - u| → |t - u| ≤ 1 →
          1 / 3 ≤ t → t ≤ 1 / 2 → 1 / 3 ≤ u → u ≤ 1 / 2 →
          Real.log (1 / |t - u|) ≤ Real.log (Real.log x) / 3 →
          1 ≤ a → 0 ≤ q → q ≤ 1 →
          0 ≤ m → m ≤ Real.sqrt (Real.log (Real.log x)) → m * (1 - q) ≤ 1 →
          a ≤ m + κ * Real.log (2 / |t - u|) →
          1 / |t - u| ≤ τ0 → 2 * τ0 + 7 ≤ 1 / σ →
            (∫ ω in barrierEventPair (blockPairAdd (harperTheta B x) (shiftLine σ t)
                (shiftLine σ u) Y) (harperBarrierTop B V x)
                (fun j => -a - Bs * j) (fun j => a + j + harperHf j)
                (fun j => -a - Bs * j) (fun j => a + j + harperHf j),
                ‖randomEulerProduct (fun ω => squarefreeExtension fun p => Y p ω)
                    (blockCutoff (harperTheta B x) (harperN B x)) (shiftLine σ t) ω‖ ^ 2
                  * ‖randomEulerProduct (fun ω => squarefreeExtension fun p => Y p ω)
                      (blockCutoff (harperTheta B x) (harperN B x)) (shiftLine σ u) ω‖ ^ 2 ∂ν)
              ≤ Cst * K * (2 * τ0 + 7) ^ 2 * Real.log (2 * (2 * τ0 + 7)) ^ 4
                  * ((1 / σ) ^ 2
                      / (1 + (1 - q) * Real.sqrt (Real.log (Real.log x))) ^ 2)
                  * (1 / (|t - u| * Real.log (2 / |t - u|) ^ 2)) := by
  obtain ⟨Kd, hKd0, hoscsrc⟩ := exists_abs_sum_cos_primeBlockSub_harper_le
  obtain ⟨Cst, hCst, n₀, θ₀, hsrc⟩ :=
    exists_setIntegral_normSq_pair_far_harper_le_rademacher κ Kd Bs hκ hKd0.le hBs
  refine ⟨Cst, hCst, ⌈θ₀⌉₊ + 124, ?_⟩
  intro B hB Ω' _
  obtain ⟨K, hK, hfar⟩ := hsrc Ω'
  refine ⟨K, hK, ?_⟩
  intro V hV
  refine ⟨12 * harperSlack B V + 12 * Real.log V + 72 + 3 * (n₀ : ℝ) + ((B : ℝ) + 2), ?_⟩
  intro Y ν hY σ a q m x τ0 t u hx1 hΛ₀ hσ0 hσhalf hσ4 hσx hτ0 hτ1 htl htu hul huu hτL
    ha hq0 hq1 hm0 hmΛ hmq ham hτ0le hτ0σ
  
  have hS5 : (5 : ℝ) ≤ harperSlack B V := le_harperSlack (by linarith)
  have hlogV : (0 : ℝ) ≤ Real.log V := Real.log_nonneg hV
  have hn₀0 : (0 : ℝ) ≤ (n₀ : ℝ) := Nat.cast_nonneg n₀
  have hB0 : (0 : ℝ) ≤ (B : ℝ) := Nat.cast_nonneg B
  have hx : (B : ℝ) + 2 ≤ Real.log (Real.log x) := by linarith
  have hΛ12 : 12 * harperSlack B V ≤ Real.log (Real.log x) := by linarith
  have hΛ3 : 3 * harperSlack B V + 3 * Real.log V + 21 ≤ Real.log (Real.log x) := by linarith
  have hΛ6 : (B : ℝ) + Real.log V + 6 ≤ Real.log (Real.log x) := by
    have hBS : (B : ℝ) + 5 ≤ harperSlack B V := by
      have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
      have hlog4 : (0 : ℝ) ≤ Real.log (4 * V) := Real.log_nonneg (by linarith)
      rw [harperSlack]
      linarith
    linarith
  have hle := floor_log_add_three_le_harperN hV hx hΛ6
  
  obtain ⟨hnat, hcore⟩ := harper_block_count_barrierTop hV hτ0 hτ1 hτL hle hΛ12 hΛ3
  have hd : harperD V ≤ harperBarrierTop B V x := by omega
  have hr : harperR |t - u| ≤ harperBarrierTop B V x - harperD V := by omega
  have hcast : ((harperBarrierTop B V x - harperD V - harperR |t - u| : ℕ) : ℝ)
      = ((harperBarrierTop B V x : ℕ) : ℝ) - (harperD V : ℝ) - (harperR |t - u| : ℝ) := by
    rw [Nat.cast_sub hr, Nat.cast_sub hd]

  have hd3nat : harperR |t - u| + (harperD V + 3) + 4 ≤ harperBarrierTop B V x := by
    have hR : ((harperR |t - u| + harperD V + 7 : ℕ) : ℝ)
        ≤ ((harperBarrierTop B V x : ℕ) : ℝ) := by
      push_cast
      linarith
    have hR' : harperR |t - u| + harperD V + 7 ≤ harperBarrierTop B V x := by exact_mod_cast hR
    omega
  have hcast3 : ((harperBarrierTop B V x - (harperD V + 3) - harperR |t - u| : ℕ) : ℝ)
      = ((harperBarrierTop B V x : ℕ) : ℝ) - (harperD V : ℝ) - 3 - (harperR |t - u| : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast
    ring
  have hn₀le : n₀ ≤ harperBarrierTop B V x - (harperD V + 3) - harperR |t - u| := by
    have hR : ((n₀ : ℕ) : ℝ)
        ≤ ((harperBarrierTop B V x - (harperD V + 3) - harperR |t - u| : ℕ) : ℝ) := by
      rw [hcast3]
      linarith
    exact_mod_cast hR
  have hn4 : Real.log (Real.log x)
      ≤ 4 * ((harperBarrierTop B V x - (harperD V + 3) - harperR |t - u| : ℕ) : ℝ) := by
    rw [hcast3]
    linarith
  
  have h4V : 4 * V ≤ Real.exp ((harperD V : ℕ) : ℝ) :=
    le_trans (le_max_left _ _) (le_exp_harperD V)
  have hdrop : 4 * V ≤ 1 / 10 * Real.exp (((harperD V + 3 : ℕ) : ℝ)) :=
    four_mul_le_one_div_ten_mul_exp_harperD_add_three V
  
  have hσtop : |σ| * Real.log (blockScale (harperTheta B x) (harperBarrierTop B V x + 1))
      ≤ 4 * V := by
    refine le_trans
      (abs_sigma_mul_log_blockScale_barrierTop_succ_le_one hV hx1 hx hle hσ0.le hσ4) ?_
    linarith

  have hΛ0R : (0 : ℝ) ≤ Real.log (Real.log x) :=
    le_trans (add_nonneg hB0 (by norm_num)) hx
  have hθ0 : (0 : ℝ) ≤ harperTheta B x :=
    le_trans (add_nonneg hB0 zero_le_one) (le_harperTheta hΛ0R)
  have hosc : ∀ (w : ℝ), 1 / 3 ≤ w → w ≤ 1 / 2 →
      ∀ mm, mm < harperBarrierTop B V x - (harperD V + 3) →
        |∑ p ∈ primeBlockSub (harperTheta B x) mm,
            Real.cos (2 * w * Real.log ((p : ℕ) : ℝ)) * ((p : ℕ) : ℝ) ^ (-1 - 2 * σ)|
          ≤ 2 / 3 * (Kd * Real.exp (-(mm : ℝ))) := by
    intro w hwl hwu mm hmm
    refine hoscsrc w σ (harperTheta B x) mm hwl hwu hθ0 ?_
    have hDle : harperD V ≤ harperBarrierTop B V x - mm := by omega
    have hDleR : ((harperD V : ℕ) : ℝ)
        ≤ ((harperBarrierTop B V x - mm : ℕ) : ℝ) := by exact_mod_cast hDle
    have hK : 4 * V ≤ 1 * Real.exp (((harperBarrierTop B V x - mm : ℕ) : ℝ)) := by
      rw [one_mul]
      exact le_trans h4V (Real.exp_le_exp.2 hDleR)
    have h := sigma_le_of_drop (θ := harperTheta B x) (σ := σ) hK (by omega) hσtop
    rwa [show harperBarrierTop B V x - (harperBarrierTop B V x - mm) = mm from by omega] at h
  
  have hθ₀ : θ₀ ≤ harperTheta B x := by
    have hceil : θ₀ ≤ ((⌈θ₀⌉₊ : ℕ) : ℝ) := Nat.le_ceil θ₀
    have hBc : ((⌈θ₀⌉₊ : ℕ) : ℝ) + 124 ≤ (B : ℝ) := by exact_mod_cast hB
    have hΛ0 : (0 : ℝ) ≤ Real.log (Real.log x) := by linarith
    linarith [le_harperTheta (B := B) (x := x) hΛ0]
  have hΛ1 : (1 : ℝ) ≤ Real.log (Real.log x) := by linarith
  exact hfar Y ν hY (harperTheta B x) σ (1 / 10) a (Real.log (Real.log x)) q m V τ0
    (harperN B x) (harperBarrierTop B V x) (harperD V + 3) t u hθ₀ hσ0 hσhalf
    (harperBarrierTop_le B V x) hd3nat hn₀le (by norm_num) le_rfl hdrop hσtop
    htl htu hul huu hτ0 hτ1 (hosc t htl htu) (hosc u hul huu)
    ha hΛ1 hq0 hq1 hm0 hmΛ hmq ham hn4 hτ0le hτ0σ
    (one_div_sigma_le_log_blockScale_harperN_succ hx1 hx hσ0 hσx)

theorem exists_setIntegral_normSq_pair_middle_harper_data_le_rademacher (κ Bs : ℝ)
    (hκ : 0 ≤ κ) (hBs : blockSlope 125 ≤ Bs) :
    ∃ Cst : ℝ, 0 < Cst ∧ ∃ B₀ : ℕ, ∀ B : ℕ, B₀ ≤ B →
      ∀ (Ω' : Type*) [MeasurableSpace Ω'],
        ∃ KQ CP : ℝ, 0 < KQ ∧ 0 < CP ∧ ∀ V : ℝ, 1 ≤ V → ∃ Λ₀ : ℝ,
        ∀ (Y : ℕ → Ω' → ℂ) (ν : Measure Ω'), IsRademacherPrimeValues Y ν →
        ∀ (σ a q m x t u : ℝ),
          1 < x → Λ₀ ≤ Real.log (Real.log x) →
          0 < σ → σ ≤ 1 / 2 → σ * Real.log x ≤ 4 * V → 1 ≤ σ * Real.log x →
          0 < |t - u| → |t - u| ≤ 1 →
          1 / 3 ≤ t → t ≤ 1 / 2 → 1 / 3 ≤ u → u ≤ 1 / 2 →
          Real.log 2 + 2 * harperTheta B x + 2 ≤ Real.log (1 / |t - u|) →
          Real.log (1 / |t - u|) ≤ Real.log (Real.log x) / 3 →
          1 / |t - u| ≤ 1 / σ / Real.exp 2 →
          0 ≤ a → 0 ≤ m → m ≤ Real.sqrt (Real.log (Real.log x)) → m * (1 - q) ≤ 1 →
          a ≤ m + κ * Real.log (2 / |t - u|) → 0 ≤ q → q ≤ 1 →
            (∫ ω in barrierEventPair (blockPairAdd (harperTheta B x) (shiftLine σ t)
                (shiftLine σ u) Y) (harperBarrierTop B V x)
                (fun j => -a - Bs * j) (fun j => a + j + harperHf j)
                (fun j => -a - Bs * j) (fun j => a + j + harperHf j),
                ‖randomEulerProduct (fun ω => squarefreeExtension fun p => Y p ω)
                    (blockCutoff (harperTheta B x) (harperN B x)) (shiftLine σ t) ω‖ ^ 2
                  * ‖randomEulerProduct (fun ω => squarefreeExtension fun p => Y p ω)
                      (blockCutoff (harperTheta B x) (harperN B x)) (shiftLine σ u) ω‖ ^ 2 ∂ν)
              ≤ (4 * Real.exp 1 ^ 2 * Real.exp (a - harperTheta B x)) ^ 2 * Cst * KQ * CP
                  * bottomSupConst ((B : ℝ) + 2) * (1 / σ) ^ 2
                  / (1 + (1 - q) * Real.sqrt (Real.log (Real.log x))) ^ 2
                  * (1 / (|t - u| * Real.log (2 / |t - u|) ^ 2)) := by
  obtain ⟨Kd, hKd0, hoscsrc⟩ := exists_abs_sum_cos_primeBlockSub_harper_le
  obtain ⟨Cst, Tsh, hCst, hTsh, hsrc⟩ :=
    exists_setIntegral_normSq_pair_middle_harper_le_rademacher κ Kd Bs hκ hKd0.le hBs
  obtain ⟨n₁, hn₁1, hn₁⟩ := exists_forall_log_pow_le
  set c : ℕ := ⌈Real.log Tsh⌉₊ with hcdef
  refine ⟨Cst, hCst,
    124 + c + ⌈blockOffsetThresholdOf Bs⌉₊ + harperShiftFloor, ?_⟩
  intro B hB Ω' _
  obtain ⟨KQ, CP, hKQ, hCP, hmid⟩ := hsrc Ω'
  refine ⟨KQ, CP, hKQ, hCP, ?_⟩
  intro V hV
  refine ⟨5 * (B : ℝ) + 5 * Real.log V + 50 + 3 * (harperShiftFloor : ℝ) + 3 * (c : ℝ)
      + 3 * (n₁ : ℝ), ?_⟩
  intro Y ν hY σ a q m x t u hx1 hΛ₀ hσ0 hσhalf hσ4 hσx hτ0 hτ1 htl htu hul huu hsmall hτL hτσ
    ha0 hm0 hmΛ hmq ham hq0 hq1
  
  set θ : ℝ := harperTheta B x with hθdef
  set b : ℕ := harperBarrierTop B V x with hbdef
  set Λ : ℝ := Real.log (Real.log x) with hΛdef
  set r : ℕ := harperShift θ b (t - u) c with hrdef
  set n₂ : ℕ := max (max 4 n₁) ⌈Λ / 4⌉₊ with hn₂def
  
  have hB0 : (0 : ℝ) ≤ (B : ℝ) := Nat.cast_nonneg B
  have hlogV : (0 : ℝ) ≤ Real.log V := Real.log_nonneg hV
  have hSF0 : (0 : ℝ) ≤ (harperShiftFloor : ℝ) := Nat.cast_nonneg _
  have hc0 : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
  have hn₁0 : (0 : ℝ) ≤ (n₁ : ℝ) := Nat.cast_nonneg n₁
  have hx : (B : ℝ) + 2 ≤ Λ := by linarith
  have hΛ0 : (0 : ℝ) ≤ Λ := by linarith
  have hB124 : 124 ≤ B := by omega
  have hθ125 : (125 : ℝ) ≤ θ := harperTheta_ge hB124 hΛ0
  have hθ0 : (0 : ℝ) ≤ θ := by linarith
  have hθB : (B : ℝ) + 1 ≤ θ := le_harperTheta hΛ0
  
  have hcB : (c : ℝ) + 1 ≤ θ := by
    have : ((c : ℕ) : ℝ) ≤ (B : ℝ) := by exact_mod_cast (by omega : c ≤ B)
    linarith
  have hSFB : (harperShiftFloor : ℝ) ≤ 4 * θ := by
    have : ((harperShiftFloor : ℕ) : ℝ) ≤ (B : ℝ) := by
      exact_mod_cast (by omega : harperShiftFloor ≤ B)
    linarith
  have hbot : blockOffsetThresholdOf Bs ≤ θ + (r : ℝ) := by
    have hcl : blockOffsetThresholdOf Bs
        ≤ ((⌈blockOffsetThresholdOf Bs⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
    have hcb : ((⌈blockOffsetThresholdOf Bs⌉₊ : ℕ) : ℝ) ≤ (B : ℝ) := by
      exact_mod_cast (by omega : ⌈blockOffsetThresholdOf Bs⌉₊ ≤ B)
    have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    linarith
  
  have hΛ6 : (B : ℝ) + Real.log V + 6 ≤ Λ := by linarith
  have hle := floor_log_add_three_le_harperN hV hx hΛ6
  have hsp2 : ⌊Real.log (1 / |t - u|) - θ⌋₊ + 2 ≤ b :=
    floor_log_one_div_sub_theta_add_two_le_barrierTop hV hx hle hτL (by linarith)
  have hfloor : ⌊Real.log (1 / |t - u|) - θ⌋₊ ≤ b := by omega
  have hsplit : splitIndex θ b (t - u) = ⌊Real.log (1 / |t - u|) - θ⌋₊ := by
    rw [splitIndex, min_eq_right hfloor]
  have hb1 : 1 ≤ b := by omega
  have h1split : 1 ≤ splitIndex θ b (t - u) := one_le_splitIndex hθ0 hb1 hsmall
  
  have hn₂R : (n₂ : ℝ) ≤ (max 4 n₁ : ℕ) + Λ / 4 + 1 := by
    rw [hn₂def]
    rcases max_cases (max 4 n₁) ⌈Λ / 4⌉₊ with ⟨he, _⟩ | ⟨he, _⟩
    · rw [he]
      have : (0 : ℝ) ≤ Λ / 4 := by linarith
      linarith
    · rw [he]
      have hcl : (⌈Λ / 4⌉₊ : ℝ) ≤ Λ / 4 + 1 := (Nat.ceil_lt_add_one (by linarith)).le
      have : (0 : ℝ) ≤ ((max 4 n₁ : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
  have hmax4 : ((max 4 n₁ : ℕ) : ℝ) ≤ 4 + (n₁ : ℝ) := by
    rcases max_cases 4 n₁ with ⟨he, _⟩ | ⟨he, _⟩
    · rw [he]; norm_num
    · rw [he]; linarith
  have hcount : (B : ℝ) + Real.log V + 7 + (harperShiftFloor : ℝ) + (c : ℝ)
      + ((n₂ + 3 : ℕ) : ℝ) ≤ 2 / 3 * Λ := by
    push_cast
    linarith
  have hshift : r + (n₂ + 3) ≤ b := harperShift_add_le_barrierTop hV hx hle hτL hcount
  set n : ℕ := b - r - 3 with hndef
  have hrb : r ≤ b := by omega
  have hnbr : n ≤ b - r := by omega
  have hn₂le : n₂ ≤ n := by omega
  have hsr : splitIndex θ b (t - u) + 2 ≤ r := splitIndex_add_two_le_harperShift θ b (t - u) c
  have hn4b : 4 ≤ n := le_trans (le_trans (le_max_left 4 n₁) (le_max_left _ _)) hn₂le
  have hn₁b : n₁ ≤ n := le_trans (le_trans (le_max_right 4 n₁) (le_max_left _ _)) hn₂le
  obtain ⟨hbig, hbig2⟩ := hn₁ n hn₁b
  have hcnt4 : Λ ≤ 4 * (n : ℝ) := by
    have hceil : (⌈Λ / 4⌉₊ : ℕ) ≤ n := le_trans (le_max_right (max 4 n₁) ⌈Λ / 4⌉₊) hn₂le
    have hR : ((⌈Λ / 4⌉₊ : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hceil
    have hcl : Λ / 4 ≤ (⌈Λ / 4⌉₊ : ℝ) := Nat.le_ceil _
    linarith
  
  have habs1 : |σ| * Real.log (blockScale θ (b + 1)) ≤ 1 :=
    abs_sigma_mul_log_blockScale_barrierTop_succ_le_one hV hx1 hx hle hσ0.le hσ4
  have hσtop : |σ| * Real.log (blockScale θ (r + n + 1)) ≤ 1 / 10 := by
    have hK10 : (1 : ℝ) ≤ 1 / 10 * Real.exp (((3 : ℕ) : ℝ)) := by
      have h := ten_le_exp_three
      push_cast
      linarith
    have h := sigma_le_of_drop (θ := θ) (σ := σ) hK10 (by omega : 3 ≤ b) habs1
    rwa [show b - 3 + 1 = r + n + 1 from by omega] at h
  
  have hosc : ∀ (w : ℝ), 1 / 3 ≤ w → w ≤ 1 / 2 →
      ∀ mm, mm < r + n →
        |∑ p ∈ primeBlockSub θ mm,
            Real.cos (2 * w * Real.log ((p : ℕ) : ℝ)) * ((p : ℕ) : ℝ) ^ (-1 - 2 * σ)|
          ≤ 2 / 3 * (Kd * Real.exp (-(mm : ℝ))) := by
    intro w hwl hwu mm hmm
    refine hoscsrc w σ θ mm hwl hwu hθ0 ?_
    have hK1 : (1 : ℝ) ≤ 1 * Real.exp (((b - mm : ℕ) : ℝ)) := by
      rw [one_mul]
      exact Real.one_le_exp (Nat.cast_nonneg _)
    have h := sigma_le_of_drop (θ := θ) (σ := σ) hK1 (Nat.sub_le b mm) habs1
    rwa [show b - (b - mm) + 1 = mm + 1 from by omega] at h
  
  have hΛ1 : (1 : ℝ) ≤ Λ := by linarith
  exact hmid Y ν hY θ σ (1 / 10) a Λ q m ((B : ℝ) + 2) t u (harperN B x) b r n hθ125
    (harperTheta_lt B x).le hσ0 hσhalf (harperBarrierTop_le B V x) hsr hrb hnbr h1split
    hfloor hτ0 hτ1 htl htu hul huu hsmall
    (log_two_div_le_two_mul_barrierTop hV hτ0 hx hle hτL (by linarith))
    (by norm_num) le_rfl hσtop
    (le_mul_exp_harperShift hTsh hτ0 hfloor)
    (hosc t htl htu) (hosc u hul huu)
    (fun mm _ => boxEnvelope_pair_gen_le_thirtysix (twenty_le_of_blockSlope_le hBs) hbot mm)
    (result1Threshold_le_shiftedHeight ha0 hBs (harperShiftFloor_le_harperShift θ b (t - u) c))
    hn4b hbig hbig2 hΛ1 hq0 hq1 hm0 hmΛ hmq ham ha0
    (harperShift_le_two_mul_log hτ0 hτ1 hcB hSFB hsmall) hcnt4
    (le_trans (exp_splitIndex_add_two_add_theta_le hθ0 h1split)
      (exp_two_div_le_of_le_div hτσ))
    (one_div_sigma_le_log_blockScale_harperN_succ hx1 hx hσ0 hσx)

lemma measurableSet_prod_barrierEventAdd {Ω' : Type*} [MeasurableSpace Ω']
    {Y : ℕ → Ω' → ℂ} {ν : Measure Ω'} (hY : IsRademacherPrimeValues Y ν)
    (θ σ : ℝ) (b : ℕ) (u v : ℕ → ℝ) :
    MeasurableSet {q : Ω' × ℝ |
      q.1 ∈ barrierEvent (fun m ω => ∑ p ∈ primeBlockSub θ m,
        localLogAdd (((p : ℕ) : ℂ) ^ (-(shiftLine σ q.2))) (Y (p : ℕ) ω)) b u v} := by
  
  have hshift : Continuous fun t : ℝ => -(shiftLine σ t) := by
    simp only [shiftLine]
    exact (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).neg
  have hcpow : ∀ p : Nat.Primes,
      Continuous fun t : ℝ => ((p : ℕ) : ℂ) ^ (-(shiftLine σ t)) := by
    intro p
    have hp0 : ((p : ℕ) : ℂ) ≠ 0 := by
      have hpos : 0 < (p : ℕ) := p.2.pos
      exact_mod_cast Nat.cast_ne_zero.2 hpos.ne'
    exact continuous_iff_continuousAt.2 fun t =>
      (continuousAt_const_cpow hp0).comp hshift.continuousAt
  
  have hterm : ∀ p : Nat.Primes, Measurable
      (fun q : Ω' × ℝ => localLogAdd (((p : ℕ) : ℂ) ^ (-(shiftLine σ q.2))) (Y (p : ℕ) q.1)) := by
    intro p
    have h1 : Measurable fun q : Ω' × ℝ => Y (p : ℕ) q.1 :=
      (hY.measurable (p : ℕ) p.2).comp measurable_fst
    have h2 : Measurable fun q : Ω' × ℝ => ((p : ℕ) : ℂ) ^ (-(shiftLine σ q.2)) :=
      (hcpow p).measurable.comp measurable_snd
    have h3 : Measurable fun q : Ω' × ℝ =>
        (1 : ℂ) + Y (p : ℕ) q.1 * ((p : ℕ) : ℂ) ^ (-(shiftLine σ q.2)) :=
      measurable_const.add (h1.mul h2)
    simp only [localLogAdd]
    exact Real.measurable_log.comp h3.norm
  
  have hwalk : ∀ j : ℕ, Measurable fun q : Ω' × ℝ =>
      walk (fun m ω => ∑ p ∈ primeBlockSub θ m,
        localLogAdd (((p : ℕ) : ℂ) ^ (-(shiftLine σ q.2))) (Y (p : ℕ) ω)) j q.1 := by
    intro j
    simp only [walk_apply]
    exact Finset.measurable_sum _ fun m _ =>
      Finset.measurable_sum _ fun p _ => hterm p
  
  have hrw : {q : Ω' × ℝ |
        q.1 ∈ barrierEvent (fun m ω => ∑ p ∈ primeBlockSub θ m,
          localLogAdd (((p : ℕ) : ℂ) ^ (-(shiftLine σ q.2))) (Y (p : ℕ) ω)) b u v}
      = ⋂ j ∈ Set.Icc 1 b, {q : Ω' × ℝ |
          walk (fun m ω => ∑ p ∈ primeBlockSub θ m,
            localLogAdd (((p : ℕ) : ℂ) ^ (-(shiftLine σ q.2))) (Y (p : ℕ) ω)) j q.1
            ∈ Set.Icc (u j) (v j)} := by
    ext q
    simp only [barrierEvent, Set.mem_setOf_eq, Set.mem_iInter, Set.mem_Icc]
    exact ⟨fun h j hj => h j hj.1 hj.2, fun h j h1 h2 => h j ⟨h1, h2⟩⟩
  rw [hrw]
  exact MeasurableSet.biInter (Set.to_countable _) fun j _ => (hwalk j) measurableSet_Icc

lemma floor_log_exp_three_mul {V : ℝ} (hV : 1 ≤ V) :
    ⌊Real.log (Real.exp 3 * V)⌋₊ = ⌊Real.log V⌋₊ + 3 := by
  have hV0 : (0 : ℝ) < V := by linarith
  have hlog : Real.log (Real.exp 3 * V) = Real.log V + 3 := by
    rw [Real.log_mul (Real.exp_ne_zero 3) hV0.ne', Real.log_exp]
    ring
  rw [hlog, Nat.floor_add_ofNat (Real.log_nonneg hV)]

lemma harperBlockCount_sub_eq_harperBarrierTop_exp_three (B : ℕ) {V : ℝ} (hV : 1 ≤ V) (x : ℝ) :
    harperBlockCount (B + 2) x - (⌊Real.log V⌋₊ + 6)
      = harperBarrierTop B (Real.exp 3 * V) x := by
  rw [harperBlockCount, harperBarrierTop, harperN, floor_log_exp_three_mul hV]
  omega

lemma le_sigma_mul_log_blockScale_barrierTop_of_le {B : ℕ} {V W x σ : ℝ} (hV : 1 ≤ V)
    (hx1 : 1 < x) (hx : (B : ℝ) + 2 ≤ Real.log (Real.log x))
    (hle : ⌊Real.log W⌋₊ + 3 ≤ harperN B x) (hVW : V ≤ W) (hWV : W ≤ Real.exp 3 * V)
    (hσ : 4 * V ≤ σ * Real.log x) :
    4 / Real.exp 7 ≤ σ * Real.log (blockScale (harperTheta B x) (harperBarrierTop B W x)) := by
  have hV0 : (0 : ℝ) < V := by linarith
  have hW1 : (1 : ℝ) ≤ W := le_trans hV hVW
  have hW0 : (0 : ℝ) < W := by linarith
  have hlogW : (0 : ℝ) ≤ Real.log W := Real.log_nonneg hW1
  have hfl : ((⌊Real.log W⌋₊ : ℕ) : ℝ) ≤ Real.log W := Nat.floor_le hlogW
  have htop : Real.log (blockScale (harperTheta B x) (harperN B x + 1)) = Real.log x := by
    rw [blockScale_harperN_succ hx1 hx]
  rw [log_blockScale] at htop
  have hcast : ((harperBarrierTop B W x : ℕ) : ℝ)
      = ((harperN B x : ℕ) : ℝ) - ((⌊Real.log W⌋₊ : ℕ) : ℝ) - 3 := by
    have h1 : harperBarrierTop B W x + (⌊Real.log W⌋₊ + 3) = harperN B x := by
      rw [harperBarrierTop]
      omega
    have h2 : ((harperBarrierTop B W x + (⌊Real.log W⌋₊ + 3) : ℕ) : ℝ)
        = ((harperN B x : ℕ) : ℝ) := by rw [h1]
    push_cast at h2
    linarith
  have hsplit : Real.log (blockScale (harperTheta B x) (harperBarrierTop B W x))
      = Real.log x * Real.exp (-(((⌊Real.log W⌋₊ : ℕ) : ℝ) + 4)) := by
    rw [log_blockScale, ← htop, ← Real.exp_add]
    congr 1
    push_cast [hcast]
    ring
  rw [hsplit, ← mul_assoc]
  have hexp : Real.exp (-(Real.log W + 4))
      ≤ Real.exp (-(((⌊Real.log W⌋₊ : ℕ) : ℝ) + 4)) :=
    Real.exp_le_exp.2 (by linarith)
  have hval : Real.exp (-(Real.log W + 4)) = 1 / (W * Real.exp 4) := by
    rw [Real.exp_neg, Real.exp_add, Real.exp_log hW0]
    field_simp
  have he3 : (0 : ℝ) < Real.exp 3 := Real.exp_pos 3
  have he4 : (0 : ℝ) < Real.exp 4 := Real.exp_pos 4
  have he7 : Real.exp 7 = Real.exp 3 * Real.exp 4 := by
    rw [← Real.exp_add]
    norm_num
  have hstart : 4 / Real.exp 7 ≤ 4 * V * (1 / (W * Real.exp 4)) := by
    rw [he7, show 4 * V * (1 / (W * Real.exp 4)) = 4 * V / (W * Real.exp 4) from by ring,
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hWV (by positivity : (0 : ℝ) ≤ 4 * Real.exp 4)]
  calc (4 : ℝ) / Real.exp 7 ≤ 4 * V * (1 / (W * Real.exp 4)) := hstart
    _ = 4 * V * Real.exp (-(Real.log W + 4)) := by rw [hval]
    _ ≤ 4 * V * Real.exp (-(((⌊Real.log W⌋₊ : ℕ) : ℝ) + 4)) :=
        mul_le_mul_of_nonneg_left hexp (by linarith)
    _ ≤ σ * Real.log x * Real.exp (-(((⌊Real.log W⌋₊ : ℕ) : ℝ) + 4)) :=
        mul_le_mul_of_nonneg_right hσ (Real.exp_pos _).le

lemma log_harperTruncation_div_log_floor_le_of_le {B : ℕ} {V W x σ : ℝ} (hV : 1 ≤ V)
    (hx1 : 1 < x) (hB : 124 ≤ B) (hx : (B : ℝ) + 2 ≤ Real.log (Real.log x))
    (hle : ⌊Real.log W⌋₊ + 3 ≤ harperN B x) (hσ0 : 0 < σ) (hVW : V ≤ W)
    (hWV : W ≤ Real.exp 3 * V) (hσ : 4 * V ≤ σ * Real.log x) :
    Real.log ((harperTruncation σ : ℕ) : ℝ)
        / Real.log ((⌊blockScale (harperTheta B x) (harperBarrierTop B W x)⌋₊ : ℕ) : ℝ)
      ≤ Real.exp 7 := by
  set θ : ℝ := harperTheta B x with hθdef
  set b : ℕ := harperBarrierTop B W x with hbdef
  have hΛ0 : (0 : ℝ) ≤ Real.log (Real.log x) := by
    have : (0 : ℝ) ≤ (B : ℝ) := Nat.cast_nonneg B
    linarith
  have hθ125 : (125 : ℝ) ≤ θ := harperTheta_ge hB hΛ0
  have hθ0 : (0 : ℝ) ≤ θ := by linarith
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2le : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have he7 : (1 : ℝ) ≤ Real.exp 7 := by linarith [Real.add_one_le_exp (7 : ℝ)]
  
  set Lb : ℝ := Real.log (blockScale θ b) with hLbdef
  have hLbeq : Lb = Real.exp ((b : ℝ) + θ) := log_blockScale θ b
  have hb0 : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
  have hLb8 : (8 : ℝ) ≤ Lb := by
    rw [hLbeq]
    linarith [Real.add_one_le_exp ((b : ℝ) + θ)]
  
  have hXb2 : (2 : ℝ) ≤ blockScale θ b := two_le_blockScale hθ0 b
  have hfl : blockScale θ b / 2 ≤ ((⌊blockScale θ b⌋₊ : ℕ) : ℝ) := by
    have h1 := Nat.lt_floor_add_one (blockScale θ b)
    linarith
  have hflpos : (0 : ℝ) < ((⌊blockScale θ b⌋₊ : ℕ) : ℝ) := by linarith
  have hlogfl : Lb - Real.log 2 ≤ Real.log ((⌊blockScale θ b⌋₊ : ℕ) : ℝ) := by
    have h1 : Real.log (blockScale θ b / 2) ≤ Real.log ((⌊blockScale θ b⌋₊ : ℕ) : ℝ) :=
      Real.log_le_log (by linarith) hfl
    rwa [Real.log_div (by linarith) (by norm_num)] at h1
  have hlogflpos : (0 : ℝ) < Real.log ((⌊blockScale θ b⌋₊ : ℕ) : ℝ) := by linarith
  
  have hMle : Real.log ((harperTruncation σ : ℕ) : ℝ) ≤ 1 / (2 * σ) + Real.log 2 := by
    have hexp0 : (1 : ℝ) ≤ Real.exp (1 / (2 * σ)) := by
      have : (0 : ℝ) ≤ 1 / (2 * σ) := by positivity
      linarith [Real.add_one_le_exp (1 / (2 * σ))]
    have hceil : ((harperTruncation σ : ℕ) : ℝ) ≤ 2 * Real.exp (1 / (2 * σ)) := by
      rw [harperTruncation]
      have := (Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ Real.exp (1 / (2 * σ)))).le
      linarith
    have h1 : Real.log ((harperTruncation σ : ℕ) : ℝ)
        ≤ Real.log (2 * Real.exp (1 / (2 * σ))) := by
      refine Real.log_le_log ?_ hceil
      rw [harperTruncation]
      have : (0 : ℝ) < Real.exp (1 / (2 * σ)) := Real.exp_pos _
      have h2 := Nat.le_ceil (Real.exp (1 / (2 * σ)))
      linarith
    rwa [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp, add_comm] at h1
  
  have hlow : 4 / Real.exp 7 ≤ σ * Lb :=
    le_sigma_mul_log_blockScale_barrierTop_of_le hV hx1 hx hle hVW hWV hσ
  have h8 : (8 : ℝ) ≤ 2 * Real.exp 7 * (σ * Lb) := by
    have hpos : (0 : ℝ) < Real.exp 7 := Real.exp_pos 7
    have hmul := mul_le_mul_of_nonneg_left hlow (by positivity : (0 : ℝ) ≤ 2 * Real.exp 7)
    have heq : 2 * Real.exp 7 * (4 / Real.exp 7) = 8 := by
      field_simp
      norm_num
    linarith [hmul, heq.ge, heq.le]
  have hinv : 1 / (2 * σ) ≤ Real.exp 7 * Lb / 8 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num : (0 : ℝ) < 8)]
    nlinarith [h8]
  
  have hlog2Lb : Real.log 2 ≤ Lb / 8 := by linarith
  rw [div_le_iff₀ hlogflpos]
  nlinarith [hMle, hinv, hlog2Lb, hlogfl, he7, hLb8]

lemma one_div_sigma_le_K_mul_kappa_of_low {Lb sg : ℝ} (hs0 : 0 < sg)
    (hlow : 4 / Real.exp 7 ≤ sg * Lb) :
    1 / sg ≤ Real.exp 9 / 4 * (Lb / Real.exp 2) := by
  have hpos2 : (0 : ℝ) < Real.exp 2 := Real.exp_pos 2
  have hpos7 : (0 : ℝ) < Real.exp 7 := Real.exp_pos 7
  have h9 : Real.exp 9 = Real.exp 2 * Real.exp 7 := by
    rw [← Real.exp_add]
    norm_num
  have hkey : Real.exp 9 / 4 * (Lb / Real.exp 2) = Real.exp 7 * Lb / 4 := by
    rw [h9]; field_simp
  have h4 : (4 : ℝ) ≤ Real.exp 7 * (sg * Lb) := by
    have hm := mul_le_mul_of_nonneg_left hlow hpos7.le
    have heq : Real.exp 7 * (4 / Real.exp 7) = 4 := by field_simp
    linarith [hm, heq.ge, heq.le]
  rw [hkey, div_le_div_iff₀ hs0 (by norm_num : (0 : ℝ) < 4)]
  nlinarith [h4]

set_option maxHeartbeats 4000000 in

theorem integral_sq_setIntegral_indicator_normSq_harper_data_le_rademacher (κ Bs : ℝ) (hκ : 0 ≤ κ)
    (hBs : blockSlope 125 ≤ Bs) :
    ∃ B₀ : ℕ, ∀ B : ℕ, B₀ ≤ B →
      ∀ (Ω' : Type*) [MeasurableSpace Ω'],
        ∃ E : ℝ, 0 < E ∧ ∀ V V' : ℝ, 1 ≤ V → V ≤ V' → V' ≤ Real.exp 3 * V →
          ∃ Λ₀ : ℝ,
        ∀ (Y : ℕ → Ω' → ℂ) (ν : Measure Ω'), IsRademacherPrimeValues Y ν →
        ∀ (σ a q m x : ℝ) (T : Set ℝ),
          1 < x → 3 ≤ x → Λ₀ ≤ Real.log (Real.log x) →
          6 * (B : ℝ) + 3 * Real.log V' + 40 ≤ Real.log (Real.log x) →
          4 * V * (4 * Real.exp (2 * (B : ℝ) + 6) + 7) ≤ Real.log x →
          0 < σ → σ ≤ 1 / 2 → σ * Real.log x = 4 * V →
          MeasurableSet T → T ⊆ Set.Icc (1 / 3 : ℝ) (1 / 2) →
          1 ≤ a → 0 ≤ m → m ≤ Real.sqrt (Real.log (Real.log x)) → m * (1 - q) ≤ 1 →
          a ≤ m + κ * Real.log 2 →
          0 ≤ q → q ≤ 1 → 1 ≤ q * Real.sqrt (Real.log (Real.log x)) →
            (∫ ω, (∫ t in T, Set.indicator
                (barrierEvent (fun m ω => ∑ p ∈ primeBlockSub (harperTheta B x) m,
                    localLogAdd (((p : ℕ) : ℂ) ^ (-(shiftLine σ t))) (Y (p : ℕ) ω))
                  (harperBarrierTop B V' x)
                  (fun j => -a - Bs * j) (fun j => a + j + harperHf j))
                (fun ω => ‖randomEulerProduct (fun ω => squarefreeExtension fun p => Y p ω)
                    (blockCutoff (harperTheta B x) (harperN B x)) (shiftLine σ t) ω‖ ^ 2) ω)
                  ^ 2 ∂ν)
              ≤ (6 + 2 / Real.log 2) * (E * Real.exp (2 * a) * (1 / σ) ^ 2
                  / (1 + (1 - q) * Real.sqrt (Real.log (Real.log x))) ^ 2) := by
  obtain ⟨Cf, hCf, Bf, hfarsrc⟩ :=
    exists_setIntegral_normSq_pair_far_harper_data_le_rademacher κ Bs hκ hBs
  obtain ⟨Cm, hCm, Bm, hmidsrc⟩ :=
    exists_setIntegral_normSq_pair_middle_harper_data_le_rademacher κ Bs hκ hBs
  refine ⟨max (max 124 Bf) Bm, ?_⟩
  intro B hB
  have hB124 : 124 ≤ B := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hB
  intro Ω' _
  obtain ⟨Kf, hKf, hfar1⟩ :=
    hfarsrc B (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hB) Ω'
  obtain ⟨KQ3, CP3, hKQ3, hCP3, hmid1⟩ := hmidsrc B (le_trans (le_max_right _ _) hB) Ω'
  obtain ⟨KQ1, CP1, hKQ1, hCP1, hcs⟩ :=
    exists_setIntegral_normSq_pair_crude_split_harper_data_le_rademacher Bs (Ω' := Ω')
  obtain ⟨KQ2, CP2, hKQ2, hCP2, hct⟩ :=
    exists_setIntegral_normSq_pair_crude_top_harper_data_le_rademacher Bs (Ω' := Ω')
  set bc : ℝ := bottomSupConst ((B : ℝ) + 2) with hbcdef
  have hbc1 : (1 : ℝ) ≤ bc := one_le_bottomSupConst _
  set τ0 : ℝ := 2 * Real.exp (2 * (B : ℝ) + 6) with hτ0def
  have hτ0pos : (0 : ℝ) < τ0 := by positivity
  refine ⟨max (max (81 * (16 * Real.exp 4 * KQ1 * CP1 * bc))
        (16 * (Real.exp 9 / 4) * (4 / Real.exp 3) ^ 3 * (KQ2 * Real.exp 28 * CP2 * bc)))
      (max (16 * Real.exp 4 * Cm * KQ3 * CP3 * bc)
        (Cf * Kf * (2 * τ0 + 7) ^ 2 * Real.log (2 * (2 * τ0 + 7)) ^ 4)), ?_, ?_⟩
  · have h1 : (0 : ℝ) < 81 * (16 * Real.exp 4 * KQ1 * CP1 * bc) := by positivity
    exact lt_of_lt_of_le h1 (le_trans (le_max_left _ _) (le_max_left _ _))
  intro V V' hV hVV' hV'V
  have hV'1 : (1 : ℝ) ≤ V' := le_trans hV hVV'
  obtain ⟨Λf, hfar⟩ := hfar1 V' hV'1
  obtain ⟨Λm, hmid⟩ := hmid1 V' hV'1
  refine ⟨max (max Λf Λm) 1, ?_⟩
  intro Y ν hY σ a q m x T hx1 hx3 hΛ₀ hΛcnt hfarwin hσ0 hσhalf hσeq hTm hTsub ha1 hm0 hmΛ hmq ham
    hq0 hq1 hqΛ
  
  have hTsub' : T ⊆ Set.Icc (-(1 / 2) : ℝ) (1 / 2) := fun _ ht =>
    Set.Icc_subset_Icc (by norm_num) le_rfl (hTsub ht)
  
  set θ : ℝ := harperTheta B x with hθdef
  set b : ℕ := harperBarrierTop B V' x with hbdef
  set Λ : ℝ := Real.log (Real.log x) with hΛdef
  set Lb : ℝ := Real.log (blockScale θ b) with hLbdef
  
  have hB0 : (0 : ℝ) ≤ (B : ℝ) := Nat.cast_nonneg B
  have hlogV : (0 : ℝ) ≤ Real.log V := Real.log_nonneg hV
  have hlogVle : Real.log V ≤ Real.log V' := Real.log_le_log (by linarith) hVV'
  have hlogV' : (0 : ℝ) ≤ Real.log V' := by linarith
  have hlogx : 0 < Real.log x := Real.log_pos hx1
  have hΛ1 : (1 : ℝ) ≤ Λ := le_trans (le_max_right _ _) hΛ₀
  have hΛ0 : (0 : ℝ) ≤ Λ := by linarith
  have hΛf : Λf ≤ Λ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hΛ₀
  have hΛm : Λm ≤ Λ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hΛ₀
  have hx : (B : ℝ) + 2 ≤ Λ := by linarith
  have hσ4 : σ * Real.log x ≤ 4 * V := le_of_eq hσeq
  have hσ4' : 4 * V ≤ σ * Real.log x := ge_of_eq hσeq
  have hσ4V' : σ * Real.log x ≤ 4 * V' := by linarith
  have hσx : 1 ≤ σ * Real.log x := by rw [hσeq]; linarith
  have hΛ6 : (B : ℝ) + Real.log V' + 6 ≤ Λ := by linarith
  have hle : ⌊Real.log V'⌋₊ + 3 ≤ harperN B x :=
    floor_log_add_three_le_harperN hV'1 hx hΛ6
  have hbge : Λ - (B : ℝ) - Real.log V' - 6 ≤ (b : ℝ) :=
    barrierTop_ge_data hV'1 hx hle
  have hb1 : 1 ≤ b := by
    have h : (1 : ℝ) ≤ (b : ℝ) := by linarith
    exact_mod_cast h
  have hb0R : (0 : ℝ) < (b : ℝ) := by linarith
  have hθ125 : (125 : ℝ) ≤ θ := harperTheta_ge hB124 hΛ0
  have hθ0 : (0 : ℝ) ≤ θ := by linarith
  have hθlt : θ < (B : ℝ) + 2 := harperTheta_lt B x
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2le : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have he1 : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  
  have hLbeq : Lb = Real.exp ((b : ℝ) + θ) := log_blockScale θ b
  have hLb0 : (0 : ℝ) ≤ Lb := by rw [hLbeq]; positivity
  have hlogLb : Real.log Lb = (b : ℝ) + θ := by rw [hLbeq, Real.log_exp]
  have hLbpos : (0 : ℝ) < Lb := by rw [hLbeq]; positivity
  
  have hdropup : σ * Lb ≤ 4 / Real.exp 3 :=
    sigma_mul_log_blockScale_barrierTop_le hV'1 hx1 hx hle hσ4V'
  have hdroplow : 4 / Real.exp 7 ≤ σ * Lb :=
    le_sigma_mul_log_blockScale_barrierTop_of_le hV hx1 hx hle hVV' hV'V hσ4'
  
  set κc : ℝ := Lb / Real.exp 2 with hκcdef
  set Kc : ℝ := Real.exp 9 / 4 with hKcdef
  have hK1 : (1 : ℝ) ≤ Kc := by
    rw [hKcdef]
    have h69 : Real.exp 6 ≤ Real.exp 9 := Real.exp_le_exp.2 (by norm_num)
    linarith [one_le_exp_six_div_four]
  have hκLc : κc ≤ 1 / σ := kappa_le_one_div_sigma hσ0 hdropup
  have hLcκ : 1 / σ ≤ Kc * κc := one_div_sigma_le_K_mul_kappa_of_low hσ0 hdroplow
  
  set ε : ℝ := Real.exp (-(Λ / 3)) with hεdef
  set ε' : ℝ := Real.exp (-(2 * θ + 2)) / 2 with hε'def
  have hε0 : (0 : ℝ) < ε := Real.exp_pos _
  have hε1 : ε ≤ 1 := by
    rw [hεdef, Real.exp_le_one_iff]
    linarith
  have hcrudeτ : ∀ τ : ℝ, 0 < τ → τ ≤ ε → Λ / 3 ≤ Real.log (1 / τ) := by
    intro τ hτ0 hτε
    have h1 : Real.log τ ≤ -(Λ / 3) := by
      rw [← Real.log_exp (-(Λ / 3))]
      exact Real.log_le_log hτ0 hτε
    rw [one_div, Real.log_inv]
    linarith
  have houterτ : ∀ τ : ℝ, 0 < τ → ε < τ → Real.log (1 / τ) ≤ Λ / 3 := by
    intro τ hτ0 hτε
    have h1 : -(Λ / 3) ≤ Real.log τ := by
      rw [← Real.log_exp (-(Λ / 3))]
      exact Real.log_le_log (Real.exp_pos _) hτε.le
    rw [one_div, Real.log_inv]
    linarith
  
  have hsmallcr : Real.log 2 + 2 * θ + 2 ≤ Λ / 3 := by linarith
  have hbθ : Real.log 2 + θ - 2 ≤ (b : ℝ) := by linarith
  have hΛcs : (B : ℝ) + Real.log V' + 8 ≤ 2 / 3 * Λ := by linarith
  have hΛ4V : Real.log (4 * V) + 2 ≤ 2 / 3 * Λ := by
    have h4V : Real.log (4 * V) = Real.log 4 + Real.log V := Real.log_mul (by norm_num) (by
      linarith : V ≠ 0)
    have hlog4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      push_cast
      ring
    rw [h4V, hlog4]
    linarith
  
  have hinvσ : 1 / σ ≤ Real.log x := by
    rw [div_le_iff₀ hσ0, mul_comm]
    linarith
  have hlogL : 1 + Real.log (2 * (1 / σ)) ≤ 3 * Λ := by
    have hpos : (0 : ℝ) < 1 / σ := by positivity
    have h1 : Real.log (1 / σ) ≤ Λ := by
      rw [hΛdef]
      exact Real.log_le_log hpos hinvσ
    rw [Real.log_mul (by norm_num) hpos.ne']
    linarith
  
  have hXmeas : ∀ (t : ℝ) (m : ℕ), Measurable (fun ω => ∑ p ∈ primeBlockSub θ m,
      localLogAdd (((p : ℕ) : ℂ) ^ (-(shiftLine σ t))) (Y (p : ℕ) ω)) := fun t m =>
    Finset.measurable_sum _ fun p _ => (measurable_localLogAdd _).comp (hY.measurable (p : ℕ) p.2)
  refine le_trans (integral_sq_setIntegral_indicator_normSq_harper_of_ranges_rademacher hY
    (blockCutoff θ (harperN B x))
    (fun t => barrierEvent (fun m ω => ∑ p ∈ primeBlockSub θ m,
        localLogAdd (((p : ℕ) : ℂ) ^ (-(shiftLine σ t))) (Y (p : ℕ) ω)) b
      (fun j => -a - Bs * j) (fun j => a + j + harperHf j))
    (fun t => measurableSet_barrierEvent (hXmeas t) b _ _)
    (measurableSet_prod_barrierEventAdd hY θ σ b _ _) hTm hTsub'
    (C₁ := 16 * Real.exp 4 * Real.exp (2 * a) * KQ1 * CP1 * bc)
    (C₂ := Real.exp (2 * a) * (KQ2 * Real.exp 28) * CP2 * bc)
    (E₁ := 16 * Real.exp 4 * Real.exp (2 * a) * Cm * KQ3 * CP3 * bc)
    (E₂ := Real.exp (2 * a) * (Cf * Kf * (2 * τ0 + 7) ^ 2 * Real.log (2 * (2 * τ0 + 7)) ^ 4))
    (S := 4 / Real.exp 3) (Lb := Lb) (nb := (b : ℝ)) (Lc := 1 / σ)
    (W := 1 + (1 - q) * Real.sqrt Λ) (Λ := Λ) (ε := ε) (ε' := ε') (κ := κc) (K := Kc)
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    hLb0 hb0R hσ0 rfl (by rw [le_div_iff₀ hσ0]; linarith) hΛ1
    (by nlinarith only [Real.sqrt_nonneg Λ, hq1])
    (sq_one_add_one_sub_mul_sqrt_le hq1 hΛ1 hqΛ)
    hlogL hε0 hε1 hdropup (log_log_le_two_mul_barrierTop hV'1 hx hle (by linarith))
    hK1 hκLc hLcκ ?_ ?_ ?_ ?_ ?_) ?_
  · 
    intro τ hτ0 hτε
    have h := hcrudeτ τ hτ0 hτε
    rw [log_two_div_eq hτ0]
    linarith
  · 
    intro t ht u hu htu hτε hκτ
    obtain ⟨htl, htu'⟩ := hTsub ht
    obtain ⟨hul, huu⟩ := hTsub hu
    have hτ0 : (0 : ℝ) < |t - u| := abs_sub_pos.mpr htu
    have hτ1 : |t - u| ≤ 1 := abs_sub_le_one_of_mem_Icc hTsub' ht hu
    have hsmall : Real.log 2 + 2 * θ + 2 ≤ Real.log (1 / |t - u|) :=
      le_trans hsmallcr (hcrudeτ _ hτ0 hτε)
    have hreg : Real.log (1 / |t - u|) ≤ (b : ℝ) + θ - 2 := by
      have hlogκ : Real.log κc = (b : ℝ) + θ - 2 := by
        rw [hκcdef, Real.log_div hLbpos.ne' (Real.exp_pos 2).ne', Real.log_exp, hlogLb]
      have hpos : (0 : ℝ) < 1 / |t - u| := by positivity
      have := Real.log_le_log hpos hκτ
      rwa [hlogκ] at this
    have hsrc := hcs Y ν hY B V' x σ a t u hB124 hV'1 hx1 hx hle hσ0 hσhalf hσx hσ4V' hτ0
      hτ1 htl htu' hul huu hsmall hreg hbθ hΛcs
    rw [barrierEvent_inter_eq_blockPairAdd]
    exact le_trans hsrc (crude_split_reshape hθ0 hσ0 hKQ1.le hCP1.le (by linarith)
      (by positivity))
  · 
    intro t ht u hu htu hτε hτκ
    obtain ⟨htl, htu'⟩ := hTsub ht
    obtain ⟨hul, huu⟩ := hTsub hu
    have hτ0 : (0 : ℝ) < |t - u| := abs_sub_pos.mpr htu
    have hsrc := hct Y ν hY B V' x σ a t u hB124 hV'1 hx1 hx3 hx hle hb1 hσ0 hσ4V' hσx
      htl htu' hul huu
    rw [barrierEvent_inter_eq_blockPairAdd]
    refine le_trans hsrc ?_
    have hR : Real.log ((harperTruncation σ : ℕ) : ℝ)
        / Real.log ((⌊blockScale θ b⌋₊ : ℕ) : ℝ) ≤ Real.exp 7 :=
      log_harperTruncation_div_log_floor_le_of_le hV hx1 hB124 hx hle hσ0 hVV' hV'V hσ4'
    have hR0 : (0 : ℝ) ≤ Real.log ((harperTruncation σ : ℕ) : ℝ)
        / Real.log ((⌊blockScale θ b⌋₊ : ℕ) : ℝ) := by
      have h400 := four_hundred_le_floor_blockScale (θ := θ) (by linarith) b
      have hM := Nat.le_ceil (Real.exp (1 / (2 * σ)))
      have hMpos : (0 : ℝ) < ((harperTruncation σ : ℕ) : ℝ) := by
        rw [harperTruncation]
        have := Real.exp_pos (1 / (2 * σ))
        linarith
      have hnum : (0 : ℝ) ≤ Real.log ((harperTruncation σ : ℕ) : ℝ) := by
        refine Real.log_nonneg ?_
        rw [harperTruncation]
        have hexp1 : (1 : ℝ) ≤ Real.exp (1 / (2 * σ)) := by
          have : (0 : ℝ) ≤ 1 / (2 * σ) := by positivity
          linarith [Real.add_one_le_exp (1 / (2 * σ))]
        linarith
      have hden : (0 : ℝ) ≤ Real.log ((⌊blockScale θ b⌋₊ : ℕ) : ℝ) :=
        Real.log_nonneg (by linarith)
      positivity
    have hpow : (Real.log ((harperTruncation σ : ℕ) : ℝ)
        / Real.log ((⌊blockScale θ b⌋₊ : ℕ) : ℝ)) ^ 4 ≤ Real.exp 28 := by
      have h4 : Real.exp 28 = Real.exp 7 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h4]
      exact pow_le_pow_left₀ hR0 hR 4
    exact crude_top_reshape hθ0 hpow hKQ2.le hCP2.le (by linarith) hLb0 hb0R
  · 
    intro t ht u hu htu hτε hτε'
    obtain ⟨htl, htu'⟩ := hTsub ht
    obtain ⟨hul, huu⟩ := hTsub hu
    have hτ0 : (0 : ℝ) < |t - u| := abs_sub_pos.mpr htu
    have hτ1 : |t - u| ≤ 1 := abs_sub_le_one_of_mem_Icc hTsub' ht hu
    have hτL : Real.log (1 / |t - u|) ≤ Λ / 3 := houterτ _ hτ0 hτε
    have hsmall : Real.log 2 + 2 * θ + 2 ≤ Real.log (1 / |t - u|) :=
      log_two_add_two_theta_add_two_le hτ0 hτε'
    have hτσ : 1 / |t - u| ≤ 1 / σ / Real.exp 2 :=
      le_one_div_sigma_div_exp_two hV hx1 hσ0 hσ4 hτ0 hτL hΛ4V
    have hamτ : a ≤ m + κ * Real.log (2 / |t - u|) := by
      have hlog : Real.log 2 ≤ Real.log (2 / |t - u|) := by
        refine Real.log_le_log (by norm_num) ?_
        rw [le_div_iff₀ hτ0]
        linarith
      nlinarith only [hκ, hlog, ham]
    have hsrc := hmid Y ν hY σ a q m x t u hx1 hΛm hσ0 hσhalf hσ4V' hσx hτ0 hτ1 htl htu'
      hul huu hsmall hτL hτσ (by linarith) hm0 hmΛ hmq hamτ hq0 hq1
    have hWpos : (0 : ℝ) < 1 + (1 - q) * Real.sqrt Λ := by
      nlinarith only [Real.sqrt_nonneg Λ, hq1]
    rw [barrierEvent_inter_eq_blockPairAdd]
    exact le_trans hsrc (middle_reshape hθ0 hσ0 hWpos hCm.le hKQ3.le hCP3.le (by linarith)
      (by positivity))
  · 
    intro t ht u hu htu hτε hτε'
    obtain ⟨htl, htu'⟩ := hTsub ht
    obtain ⟨hul, huu⟩ := hTsub hu
    have hτ0 : (0 : ℝ) < |t - u| := abs_sub_pos.mpr htu
    have hτ1 : |t - u| ≤ 1 := abs_sub_le_one_of_mem_Icc hTsub' ht hu
    have hτL : Real.log (1 / |t - u|) ≤ Λ / 3 := houterτ _ hτ0 hτε
    have hτ0le : 1 / |t - u| ≤ τ0 := by
      rw [hτ0def, show 2 * (B : ℝ) + 6 = 2 * ((B : ℝ) + 2) + 2 by ring]
      exact one_div_abs_le_two_mul_exp (by linarith) hτ0 hτε'
    have hτ0σ : 2 * τ0 + 7 ≤ 1 / σ := by
      rw [hτ0def]
      exact two_mul_add_seven_le_one_div_sigma hσ0 hσeq hV hfarwin
    have hamτ : a ≤ m + κ * Real.log (2 / |t - u|) := by
      have hlog : Real.log 2 ≤ Real.log (2 / |t - u|) := by
        refine Real.log_le_log (by norm_num) ?_
        rw [le_div_iff₀ hτ0]
        linarith
      nlinarith only [hκ, hlog, ham]
    have hsrc := hfar Y ν hY σ a q m x τ0 t u hx1 hΛf hσ0 hσhalf hσ4V' hσx hτ0 hτ1 htl
      htu' hul huu hτL ha1 hq0 hq1 hm0 hmΛ hmq hamτ hτ0le hτ0σ
    rw [barrierEvent_inter_eq_blockPairAdd]
    refine le_trans hsrc ?_
    have hlogT : (0 : ℝ) ≤ Real.log (2 * (2 * τ0 + 7)) :=
      Real.log_nonneg (by nlinarith only [hτ0pos])
    have hlogpos : (0 : ℝ) < Real.log (2 / |t - u|) := log_two_div_pos hτ0 hτ1
    refine le_trans (far_reshape (a := a) (by linarith) hCf.le hKf.le
      (by positivity : (0 : ℝ) ≤ (2 * τ0 + 7) ^ 2)
      (by positivity : (0 : ℝ) ≤ Real.log (2 * (2 * τ0 + 7)) ^ 4)
      (by positivity : (0 : ℝ) ≤ (1 / σ) ^ 2 / (1 + (1 - q) * Real.sqrt Λ) ^ 2)
      (by positivity : (0 : ℝ) ≤ 1 / (|t - u| * Real.log (2 / |t - u|) ^ 2)))
      (le_of_eq (by ring))
  · 
    have hea : (1 : ℝ) ≤ Real.exp (2 * a) := by
      have : (0 : ℝ) ≤ 2 * a := by linarith
      linarith [Real.add_one_le_exp (2 * a)]
    have hW2 : (0 : ℝ) < (1 + (1 - q) * Real.sqrt Λ) ^ 2 := by
      have hs : (0 : ℝ) ≤ Real.sqrt Λ := Real.sqrt_nonneg Λ
      have : (0 : ℝ) < 1 + (1 - q) * Real.sqrt Λ := by nlinarith
      positivity
    have hE0 : (0 : ℝ) ≤ Real.exp (2 * a) := (Real.exp_pos _).le
    have hmaxle : max (max (81 * (16 * Real.exp 4 * Real.exp (2 * a) * KQ1 * CP1 * bc))
          (16 * Kc * (4 / Real.exp 3) ^ 3
            * (Real.exp (2 * a) * (KQ2 * Real.exp 28) * CP2 * bc)))
        (max (16 * Real.exp 4 * Real.exp (2 * a) * Cm * KQ3 * CP3 * bc)
          (Real.exp (2 * a)
            * (Cf * Kf * (2 * τ0 + 7) ^ 2 * Real.log (2 * (2 * τ0 + 7)) ^ 4)))
        ≤ max (max (81 * (16 * Real.exp 4 * KQ1 * CP1 * bc))
              (16 * (Real.exp 9 / 4) * (4 / Real.exp 3) ^ 3 * (KQ2 * Real.exp 28 * CP2 * bc)))
            (max (16 * Real.exp 4 * Cm * KQ3 * CP3 * bc)
              (Cf * Kf * (2 * τ0 + 7) ^ 2 * Real.log (2 * (2 * τ0 + 7)) ^ 4))
          * Real.exp (2 * a) := by
      refine max_le (max_le ?_ ?_) (max_le ?_ ?_)
      · refine le_trans (le_of_eq ?_)
          (mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_left _ _)) hE0)
        ring
      · refine le_trans (le_of_eq ?_)
          (mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) (le_max_left _ _)) hE0)
        rw [hKcdef]
        ring
      · refine le_trans (le_of_eq ?_)
          (mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_right _ _)) hE0)
        ring
      · refine le_trans (le_of_eq ?_)
          (mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) (le_max_right _ _)) hE0)
        ring
    have hcoef : (0 : ℝ) ≤ (6 + 2 / Real.log 2)
        * ((1 / σ) ^ 2 / (1 + (1 - q) * Real.sqrt Λ) ^ 2) := by positivity
    calc (6 + 2 / Real.log 2)
          * (max (max (81 * (16 * Real.exp 4 * Real.exp (2 * a) * KQ1 * CP1 * bc))
              (16 * Kc * (4 / Real.exp 3) ^ 3
                * (Real.exp (2 * a) * (KQ2 * Real.exp 28) * CP2 * bc)))
            (max (16 * Real.exp 4 * Real.exp (2 * a) * Cm * KQ3 * CP3 * bc)
              (Real.exp (2 * a)
                * (Cf * Kf * (2 * τ0 + 7) ^ 2 * Real.log (2 * (2 * τ0 + 7)) ^ 4)))
            * (1 / σ) ^ 2 / (1 + (1 - q) * Real.sqrt Λ) ^ 2)
        = (6 + 2 / Real.log 2) * ((1 / σ) ^ 2 / (1 + (1 - q) * Real.sqrt Λ) ^ 2)
            * max (max (81 * (16 * Real.exp 4 * Real.exp (2 * a) * KQ1 * CP1 * bc))
              (16 * Kc * (4 / Real.exp 3) ^ 3
                * (Real.exp (2 * a) * (KQ2 * Real.exp 28) * CP2 * bc)))
            (max (16 * Real.exp 4 * Real.exp (2 * a) * Cm * KQ3 * CP3 * bc)
              (Real.exp (2 * a)
                * (Cf * Kf * (2 * τ0 + 7) ^ 2
                  * Real.log (2 * (2 * τ0 + 7)) ^ 4))) := by ring
      _ ≤ (6 + 2 / Real.log 2) * ((1 / σ) ^ 2 / (1 + (1 - q) * Real.sqrt Λ) ^ 2)
            * (max (max (81 * (16 * Real.exp 4 * KQ1 * CP1 * bc))
                (16 * (Real.exp 9 / 4) * (4 / Real.exp 3) ^ 3
                  * (KQ2 * Real.exp 28 * CP2 * bc)))
              (max (16 * Real.exp 4 * Cm * KQ3 * CP3 * bc)
                (Cf * Kf * (2 * τ0 + 7) ^ 2 * Real.log (2 * (2 * τ0 + 7)) ^ 4))
              * Real.exp (2 * a)) := mul_le_mul_of_nonneg_left hmaxle hcoef
      _ = (6 + 2 / Real.log 2)
            * (max (max (81 * (16 * Real.exp 4 * KQ1 * CP1 * bc))
                (16 * (Real.exp 9 / 4) * (4 / Real.exp 3) ^ 3
                  * (KQ2 * Real.exp 28 * CP2 * bc)))
              (max (16 * Real.exp 4 * Cm * KQ3 * CP3 * bc)
                (Cf * Kf * (2 * τ0 + 7) ^ 2 * Real.log (2 * (2 * τ0 + 7)) ^ 4))
              * Real.exp (2 * a) * (1 / σ) ^ 2
              / (1 + (1 - q) * Real.sqrt Λ) ^ 2) := by ring

end RMF
end HarperUnit139

/- Source: RMF.Reduction.PaleyZygmund -/
section HarperUnit140
namespace RMF

open MeasureTheory

lemma four_mul_le_exp_floor_log_add_three {V : ℝ} (hV : 1 ≤ V) :
    4 * V ≤ Real.exp (((⌊Real.log V⌋₊ : ℕ) : ℝ) + 3) := by
  have hlogV : (0 : ℝ) ≤ Real.log V := Real.log_nonneg hV
  have hV0 : (0 : ℝ) < V := by linarith
  have hfl : Real.log V - 1 < ((⌊Real.log V⌋₊ : ℕ) : ℝ) := by
    linarith [Nat.lt_floor_add_one (Real.log V)]
  have he1 : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add]
    norm_num
  have he2 : (4 : ℝ) ≤ Real.exp 2 := by nlinarith [h2.ge, h2.le, he1]
  calc 4 * V ≤ Real.exp 2 * V := by nlinarith
    _ = Real.exp (Real.log V + 2) := by
        rw [Real.exp_add, Real.exp_log hV0]
        ring
    _ ≤ Real.exp (((⌊Real.log V⌋₊ : ℕ) : ℝ) + 3) := Real.exp_le_exp.2 (by linarith)

lemma blockCutoff_harperN {B : ℕ} {x : ℝ} (hx1 : 1 < x)
    (hx : (B : ℝ) + 2 ≤ Real.log (Real.log x)) :
    blockCutoff (harperTheta B x) (harperN B x) = ⌊x⌋₊ + 1 := by
  rw [blockCutoff, blockScale_harperN_succ hx1 hx]

theorem le_integral_restricted_normSq_harper_data_of_numerator.{u} {D₀ : ℕ} {a₀ α : ℝ}
    (H :
      ∀ D : ℕ, D₀ ≤ D → ∀ (d : ℕ) (E₀ : ℝ), 0 ≤ E₀ → E₀ ≤ Real.exp d → ∃ x₀ : ℝ,
      ∀ (Ω' : Type u) [MeasurableSpace Ω'] (Y : ℕ → Ω' → ℂ) (ν : Measure Ω'),
        IsSteinhausPrimeValues Y ν →
        ∀ (x σ η a : ℝ) (T : Set ℝ) (hf : ℕ → ℝ),
          x₀ ≤ x → 0 ≤ σ → 0 ≤ η → η ≤ E₀ → |σ| * Real.log x ≤ η → a₀ ≤ a →
          MeasurableSet T → volume T ≠ ⊤ →
          (∀ j, 1 ≤ j → j ≤ harperBlockCount D x - d → |hf j| ≤ 10 * Real.log j) →
            (volume T).toReal
                * (α * min 1 (a / Real.sqrt (((harperBlockCount D x - d : ℕ) : ℝ))))
                * Real.exp (((harperBlockCount D x - d : ℕ) : ℝ) - 63)
              ≤ ∫ ω, (∫ t in T, Set.indicator (barrierEvent
                    (fun m ω => ∑ p ∈ primeBlockSub (harperOffset D x) m,
                      localLog (((p : ℕ) : ℂ) ^ (-(shiftLine σ t))) (Y ((p : Nat.Primes) : ℕ) ω))
                    (harperBlockCount D x - d)
                    (fun j => -a - blockSlope 125 * j) (fun j => a + j + hf j))
                  (fun ω => ‖randomEulerProduct (fun ω => compMultExtension fun p => Y p ω)
                    (⌊x⌋₊ + 1) (shiftLine σ t) ω‖ ^ 2) ω) ∂ν) :
    ∀ B : ℕ, D₀ ≤ B → ∀ V : ℝ, 1 ≤ V → ∃ x₀ : ℝ,
    ∀ (Ω' : Type u) [MeasurableSpace Ω'] (Y : ℕ → Ω' → ℂ) (ν : Measure Ω'),
      IsSteinhausPrimeValues Y ν →
      ∀ (x σ a : ℝ) (T : Set ℝ),
        x₀ ≤ x → 1 < x → (B : ℝ) + 2 ≤ Real.log (Real.log x) →
        0 ≤ σ → σ * Real.log x ≤ 4 * V → a₀ ≤ a →
        MeasurableSet T → volume T ≠ ⊤ →
          (volume T).toReal
              * (α * min 1 (a / Real.sqrt (((harperBarrierTop B V x : ℕ) : ℝ))))
              * Real.exp (((harperBarrierTop B V x : ℕ) : ℝ) - 63)
            ≤ ∫ ω, (∫ t in T, Set.indicator (barrierEvent
                  (fun m ω => ∑ p ∈ primeBlockSub (harperTheta B x) m,
                    localLog (((p : ℕ) : ℂ) ^ (-(shiftLine σ t))) (Y ((p : Nat.Primes) : ℕ) ω))
                  (harperBarrierTop B V x)
                  (fun j => -a - blockSlope 125 * j) (fun j => a + j + harperHf j))
                (fun ω => ‖randomEulerProduct (fun ω => compMultExtension fun p => Y p ω)
                  (blockCutoff (harperTheta B x) (harperN B x)) (shiftLine σ t) ω‖ ^ 2) ω)
                ∂ν := by
  intro B hB V hV
  obtain ⟨x₀, H⟩ := H (B + 2) (by omega) (⌊Real.log V⌋₊ + 3) (4 * V)
    (by linarith) (by push_cast; exact four_mul_le_exp_floor_log_add_three hV)
  refine ⟨x₀, ?_⟩
  intro Ω' _ Y ν hY x σ a T hx hx1 hxΛ hσ0 hσ4 ha hT hTfin
  have hlogx : 0 < Real.log x := Real.log_pos hx1
  have hB0 : (0 : ℝ) ≤ (B : ℝ) := Nat.cast_nonneg B
  have hΛ0 : (0 : ℝ) ≤ Real.log (Real.log x) := by linarith
  have hsrc := H Ω' Y ν hY x σ (σ * Real.log x) a T harperHf hx hσ0
    (by positivity) hσ4 (by rw [abs_of_nonneg hσ0]) ha hT hTfin
    (fun j _ _ => abs_harperHf_le j)
  rw [harperOffset_eq_harperTheta B hΛ0, harperBlockCount_sub_eq_harperBarrierTop B V x] at hsrc
  rwa [blockCutoff_harperN hx1 hxΛ]

theorem exists_le_integral_restricted_normSq_harper_data :
    ∃ (B₀ : ℕ) (a₀ α : ℝ), 0 < α ∧
      ∀ B : ℕ, B₀ ≤ B → ∀ V : ℝ, 1 ≤ V → ∃ x₀ : ℝ,
      ∀ (Ω' : Type*) [MeasurableSpace Ω'] (Y : ℕ → Ω' → ℂ) (ν : Measure Ω'),
        IsSteinhausPrimeValues Y ν →
        ∀ (x σ a : ℝ) (T : Set ℝ),
          x₀ ≤ x → 1 < x → (B : ℝ) + 2 ≤ Real.log (Real.log x) →
          0 ≤ σ → σ * Real.log x ≤ 4 * V → a₀ ≤ a →
          MeasurableSet T → volume T ≠ ⊤ →
            (volume T).toReal
                * (α * min 1 (a / Real.sqrt (((harperBarrierTop B V x : ℕ) : ℝ))))
                * Real.exp (((harperBarrierTop B V x : ℕ) : ℝ) - 63)
              ≤ ∫ ω, (∫ t in T, Set.indicator (barrierEvent
                    (fun m ω => ∑ p ∈ primeBlockSub (harperTheta B x) m,
                      localLog (((p : ℕ) : ℂ) ^ (-(shiftLine σ t))) (Y ((p : Nat.Primes) : ℕ) ω))
                    (harperBarrierTop B V x)
                    (fun j => -a - blockSlope 125 * j) (fun j => a + j + harperHf j))
                  (fun ω => ‖randomEulerProduct (fun ω => compMultExtension fun p => Y p ω)
                    (blockCutoff (harperTheta B x) (harperN B x)) (shiftLine σ t) ω‖ ^ 2) ω)
                  ∂ν := by
  obtain ⟨D₀, a₀, α, hD₀, hα, H⟩ := exists_le_integral_restricted_normSq_numerator
  exact ⟨D₀, a₀, α, hα,
    le_integral_restricted_normSq_harper_data_of_numerator H⟩

theorem rpow_div_rpow_le_integral_rpow_of_bounds_of_integrable {Ω' : Type*} [MeasurableSpace Ω']
    {f : Ω' → ArithmeticFunction ℂ} {ν : Measure Ω'} [IsProbabilityMeasure ν] (y : ℕ) {σ : ℝ}
    (L : ℝ → Set Ω') {T : Set ℝ} (hTm : MeasurableSet T) (hTfin : volume T ≠ ⊤)
    (hbase : Integrable (Function.uncurry fun (ω : Ω') (t : ℝ) =>
        Set.indicator (L t) (fun ω => ‖randomEulerProduct f y (shiftLine σ t) ω‖ ^ 2) ω)
      (ν.prod (volume.restrict T)))
    (hbnd : ∀ᵐ ω ∂ν, ∀ t : ℝ, ‖Set.indicator (L t)
        (fun ω => ‖randomEulerProduct f y (shiftLine σ t) ω‖ ^ 2) ω‖ ≤ eulerBound y ^ 2)
    {q N Dn : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hN0 : 0 < N) (hDn0 : 0 < Dn)
    (hN : N ≤ ∫ ω, (∫ t in T, Set.indicator (L t)
        (fun ω => ‖randomEulerProduct f y (shiftLine σ t) ω‖ ^ 2) ω) ∂ν)
    (hD : (∫ ω, (∫ t in T, Set.indicator (L t)
        (fun ω => ‖randomEulerProduct f y (shiftLine σ t) ω‖ ^ 2) ω) ^ 2 ∂ν) ≤ Dn) :
    N ^ (2 - q) / Dn ^ (1 - q)
      ≤ ∫ ω, (∫ t in T, Set.indicator (L t)
          (fun ω => ‖randomEulerProduct f y (shiftLine σ t) ω‖ ^ 2) ω) ^ q ∂ν := by
  haveI : IsFiniteMeasure (volume.restrict T) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_of_le_of_ne le_top hTfin⟩
  set g : ℝ → Ω' → ℝ := fun t ω =>
    ‖randomEulerProduct f y (shiftLine σ t) ω‖ ^ 2
    with hgdef
  set X : Ω' → ℝ := fun ω => ∫ t in T, Set.indicator (L t) (g t) ω with hXdef
  
  have hXm : AEStronglyMeasurable X ν := hbase.integral_prod_left.aestronglyMeasurable
  have hXb : ∀ᵐ ω ∂ν, ‖X ω‖ ≤ eulerBound y ^ 2 * volume.real T := by
    filter_upwards [hbnd] with ω hω
    exact norm_setIntegral_le_of_norm_le_const (lt_of_le_of_ne le_top hTfin) fun t _ => hω t
  have hX0 : 0 ≤ᵐ[ν] X := by
    refine Filter.Eventually.of_forall fun ω => ?_
    refine setIntegral_nonneg hTm ?_
    intro t _
    exact Set.indicator_nonneg (fun _ _ => by positivity) ω
  
  have hXqm : AEStronglyMeasurable (fun ω => X ω ^ q) ν :=
    (Real.continuous_rpow_const hq0.le).comp_aestronglyMeasurable hXm
  have hX2m : AEStronglyMeasurable (fun ω => X ω ^ (2 : ℝ)) ν :=
    (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 2)).comp_aestronglyMeasurable hXm
  have hXle : ∀ᵐ ω ∂ν, X ω ≤ eulerBound y ^ 2 * volume.real T := by
    filter_upwards [hX0, hXb] with ω h0 hb
    rwa [Real.norm_eq_abs, abs_of_nonneg h0] at hb
  have hXq : Integrable (fun ω => X ω ^ q) ν := by
    refine Integrable.mono' (integrable_const ((eulerBound y ^ 2 * volume.real T) ^ q)) hXqm ?_
    filter_upwards [hX0, hXle] with ω h0 hb
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg h0 q)]
    exact Real.rpow_le_rpow h0 hb hq0.le
  have hX2 : Integrable (fun ω => X ω ^ (2 : ℝ)) ν := by
    refine Integrable.mono' (integrable_const ((eulerBound y ^ 2 * volume.real T) ^ (2 : ℝ)))
      hX2m ?_
    filter_upwards [hX0, hXle] with ω h0 hb
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg h0 _)]
    exact Real.rpow_le_rpow h0 hb (by norm_num)
  
  have hpos : 0 < ∫ ω, X ω ^ (2 : ℝ) ∂ν := by
    rcases lt_or_eq_of_le (integral_nonneg_of_ae (hX0.mono fun ω h => Real.rpow_nonneg h _))
      with h | h
    · exact h
    · exfalso
      have hzero := (integral_eq_zero_iff_of_nonneg_ae
        (hX0.mono fun ω hω => Real.rpow_nonneg hω _) hX2).1 h.symm
      have hX0' : X =ᵐ[ν] 0 := by
        filter_upwards [hzero, hX0] with ω hω h0
        have : X ω ^ (2 : ℝ) = 0 := hω
        by_contra hne
        exact hne (by
          have hp : 0 < X ω := lt_of_le_of_ne h0 (Ne.symm hne)
          exact absurd this (ne_of_gt (Real.rpow_pos_of_pos hp 2)))
      have : (∫ ω, X ω ∂ν) = 0 := by
        rw [integral_congr_ae hX0']
        simp
      linarith [hN, hN0]
  
  have hPZ := rpow_integral_div_rpow_integral_sq_le_integral_rpow hq0 hq1 hX0 hXq hX2 hpos
  refine le_trans ?_ hPZ
  have hsq : (∫ ω, X ω ^ (2 : ℝ) ∂ν) = ∫ ω, X ω ^ 2 ∂ν :=
    integral_congr_ae (Filter.Eventually.of_forall fun ω => Real.rpow_two (X ω))
  have hX0' : (0 : ℝ) ≤ ∫ ω, X ω ∂ν := integral_nonneg_of_ae hX0
  have hnum : N ^ (2 - q) ≤ (∫ ω, X ω ∂ν) ^ (2 - q) :=
    Real.rpow_le_rpow hN0.le hN (by linarith)
  have hden : (∫ ω, X ω ^ (2 : ℝ) ∂ν) ^ (1 - q) ≤ Dn ^ (1 - q) := by
    refine Real.rpow_le_rpow hpos.le ?_ (by linarith)
    rw [hsq]
    exact hD
  have hdpos : (0 : ℝ) < (∫ ω, X ω ^ (2 : ℝ) ∂ν) ^ (1 - q) := Real.rpow_pos_of_pos hpos _
  have hNp : (0 : ℝ) < N ^ (2 - q) := Real.rpow_pos_of_pos hN0 _
  calc N ^ (2 - q) / Dn ^ (1 - q)
      ≤ (∫ ω, X ω ∂ν) ^ (2 - q) / Dn ^ (1 - q) := by gcongr
    _ ≤ (∫ ω, X ω ∂ν) ^ (2 - q) / (∫ ω, X ω ^ (2 : ℝ) ∂ν) ^ (1 - q) := by gcongr

theorem rpow_div_rpow_le_integral_rpow_of_bounds {Ω' : Type*} [MeasurableSpace Ω']
    {Y : ℕ → Ω' → ℂ} {ν : Measure Ω'} (hY : IsSteinhausPrimeValues Y ν) (y : ℕ) {σ : ℝ}
    (hσ : 0 ≤ σ) (L : ℝ → Set Ω') (hLmeas : ∀ t, MeasurableSet (L t))
    (hSmeas : MeasurableSet {q : Ω' × ℝ | q.1 ∈ L q.2}) {T : Set ℝ} (hTm : MeasurableSet T)
    (hTfin : volume T ≠ ⊤)
    {q N Dn : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hN0 : 0 < N) (hDn0 : 0 < Dn)
    (hN : N ≤ ∫ ω, (∫ t in T, Set.indicator (L t)
        (fun ω => ‖randomEulerProduct (fun ω => compMultExtension fun p => Y p ω) y
          (shiftLine σ t) ω‖ ^ 2) ω) ∂ν)
    (hD : (∫ ω, (∫ t in T, Set.indicator (L t)
        (fun ω => ‖randomEulerProduct (fun ω => compMultExtension fun p => Y p ω) y
          (shiftLine σ t) ω‖ ^ 2) ω) ^ 2 ∂ν) ≤ Dn) :
    N ^ (2 - q) / Dn ^ (1 - q)
      ≤ ∫ ω, (∫ t in T, Set.indicator (L t)
          (fun ω => ‖randomEulerProduct (fun ω => compMultExtension fun p => Y p ω) y
            (shiftLine σ t) ω‖ ^ 2) ω) ^ q ∂ν := by
  haveI : IsProbabilityMeasure ν := hY.isProbabilityMeasure
  exact rpow_div_rpow_le_integral_rpow_of_bounds_of_integrable y L hTm hTfin
    (integrable_uncurry_indicator_normSq hY y (by linarith) L hLmeas hSmeas hTfin)
    (ae_forall_norm_indicator_normSq_shiftLine_le hY y hσ L)
    hq0 hq1 hN0 hDn0 hN hD

lemma one_div_one_add_mul_le_min {a s d : ℝ} (hs : 0 < s) (hd0 : 0 < d)
    (ha : min s (1 / d) ≤ a) :
    1 / (1 + d * s) ≤ min 1 (a / s) := by
  have hds : (0 : ℝ) < d * s := by positivity
  have hmin0 : (0 : ℝ) < min s (1 / d) := lt_min hs (by positivity)
  have ha0 : (0 : ℝ) < a := lt_of_lt_of_le hmin0 ha
  refine le_min ?_ ?_
  · rw [div_le_one (by linarith)]
    linarith
  · rw [div_le_div_iff₀ (by linarith) hs]
    have hkey : s ≤ min s (1 / d) * (1 + d * s) := by
      rcases le_total s (1 / d) with h | h
      · rw [min_eq_left h]
        nlinarith
      · rw [min_eq_right h]
        have hexp : (1 / d) * (1 + d * s) = 1 / d + s := by
          field_simp
        rw [hexp]
        have : (0 : ℝ) < 1 / d := by positivity
        linarith
    nlinarith [hkey, ha, hds]

noncomputable def harperLevel (a₀ n q : ℝ) : ℝ :=
  max a₀ (min (Real.sqrt n) (1 / (1 - q)))

lemma le_harperLevel (a₀ n q : ℝ) : a₀ ≤ harperLevel a₀ n q := le_max_left _ _

lemma one_div_W_le_min_one_div_sqrt {a₀ n Λ q : ℝ} (hn : 0 < n) (hnΛ : n ≤ Λ) (hq1 : q < 1) :
    1 / (1 + (1 - q) * Real.sqrt Λ) ≤ min 1 (harperLevel a₀ n q / Real.sqrt n) := by
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 hn
  have hd : (0 : ℝ) < 1 - q := by linarith
  have hsn : Real.sqrt n ≤ Real.sqrt Λ := Real.sqrt_le_sqrt hnΛ
  refine le_trans ?_ (one_div_one_add_mul_le_min hs hd (le_max_right _ _))
  gcongr

theorem le_integral_rpow_harper_data_of_numerator.{u} {B₁ : ℕ} {a₀ α : ℝ}
    (hα : 0 < α) (HN :
      ∀ B : ℕ, B₁ ≤ B → ∀ V : ℝ, 1 ≤ V → ∃ x₀ : ℝ,
      ∀ (Ω' : Type u) [MeasurableSpace Ω'] (Y : ℕ → Ω' → ℂ) (ν : Measure Ω'),
        IsSteinhausPrimeValues Y ν →
        ∀ (x σ a : ℝ) (T : Set ℝ),
          x₀ ≤ x → 1 < x → (B : ℝ) + 2 ≤ Real.log (Real.log x) →
          0 ≤ σ → σ * Real.log x ≤ 4 * V → a₀ ≤ a →
          MeasurableSet T → volume T ≠ ⊤ →
            (volume T).toReal
                * (α * min 1 (a / Real.sqrt (((harperBarrierTop B V x : ℕ) : ℝ))))
                * Real.exp (((harperBarrierTop B V x : ℕ) : ℝ) - 63)
              ≤ ∫ ω, (∫ t in T, Set.indicator (barrierEvent
                    (fun m ω => ∑ p ∈ primeBlockSub (harperTheta B x) m,
                      localLog (((p : ℕ) : ℂ) ^ (-(shiftLine σ t))) (Y ((p : Nat.Primes) : ℕ) ω))
                    (harperBarrierTop B V x)
                    (fun j => -a - blockSlope 125 * j) (fun j => a + j + harperHf j))
                  (fun ω => ‖randomEulerProduct (fun ω => compMultExtension fun p => Y p ω)
                    (blockCutoff (harperTheta B x) (harperN B x)) (shiftLine σ t) ω‖ ^ 2) ω)
                  ∂ν) :
    ∀ κ : ℝ, 0 ≤ κ → ∃ B₀ : ℕ,
    ∀ B : ℕ, B₀ ≤ B →
    ∀ (Ω' : Type u) [MeasurableSpace Ω'], ∃ E : ℝ, 0 < E ∧
      ∀ V : ℝ, 1 ≤ V → ∃ Λ₀ x₀ : ℝ,
      ∀ (Y : ℕ → Ω' → ℂ) (ν : Measure Ω'), IsSteinhausPrimeValues Y ν →
      ∀ (σ a q m x : ℝ) (T : Set ℝ),
        x₀ ≤ x → 1 < x → 3 ≤ x → Λ₀ ≤ Real.log (Real.log x) →
        (B : ℝ) + 2 ≤ Real.log (Real.log x) →
        6 * (B : ℝ) + 3 * Real.log V + 40 ≤ Real.log (Real.log x) →
        4 * V * (4 * Real.exp (2 * (B : ℝ) + 6) + 7) ≤ Real.log x →
        0 < σ → σ ≤ 1 / 2 → σ * Real.log x = 4 * V →
        MeasurableSet T → T ⊆ Set.Icc (-(1 / 2) : ℝ) (1 / 2) → volume T ≠ ⊤ →
        0 < (volume T).toReal →
        a₀ ≤ a → 1 ≤ a → 0 ≤ m → m ≤ Real.sqrt (Real.log (Real.log x)) →
        m * (1 - q) ≤ 1 → a ≤ m + κ * Real.log 2 →
        0 < q → q < 1 → 1 ≤ q * Real.sqrt (Real.log (Real.log x)) →
          ((volume T).toReal
                * (α * min 1 (a / Real.sqrt (((harperBarrierTop B V x : ℕ) : ℝ))))
                * Real.exp (((harperBarrierTop B V x : ℕ) : ℝ) - 63)) ^ (2 - q)
              / ((6 + 2 / Real.log 2) * (E * Real.exp (2 * a) * (1 / σ) ^ 2
                  / (1 + (1 - q) * Real.sqrt (Real.log (Real.log x))) ^ 2)) ^ (1 - q)
            ≤ ∫ ω, (∫ t in T, Set.indicator (barrierEvent
                  (fun m ω => ∑ p ∈ primeBlockSub (harperTheta B x) m,
                    localLog (((p : ℕ) : ℂ) ^ (-(shiftLine σ t))) (Y ((p : Nat.Primes) : ℕ) ω))
                  (harperBarrierTop B V x)
                  (fun j => -a - blockSlope 125 * j) (fun j => a + j + harperHf j))
                (fun ω => ‖randomEulerProduct (fun ω => compMultExtension fun p => Y p ω)
                  (blockCutoff (harperTheta B x) (harperN B x)) (shiftLine σ t) ω‖ ^ 2) ω)
                ^ q ∂ν := by
  intro κ hκ
  obtain ⟨B₂, HD⟩ := integral_sq_setIntegral_indicator_normSq_harper_data_le κ hκ
  refine ⟨max B₁ B₂, ?_⟩
  intro B hB Ω' _
  obtain ⟨E, hE, HD⟩ := HD B (le_trans (le_max_right _ _) hB) Ω'
  refine ⟨E, hE, ?_⟩
  intro V hV
  obtain ⟨x₀, HN⟩ := HN B (le_trans (le_max_left _ _) hB) V hV
  obtain ⟨Λ₀, HD⟩ := HD V hV
  refine ⟨Λ₀, x₀, ?_⟩
  intro Y ν hY σ a q m x T hx hx1 hx3 hΛ₀ hxΛ hΛcnt hfarwin hσ0 hσhalf hσeq hTm hTsub
    hTfin hT0
    ha₀ ha1 hm0 hmΛ hmq ham hq0 hq1 hqΛ
  have hlogx : 0 < Real.log x := Real.log_pos hx1
  have hB0 : (0 : ℝ) ≤ (B : ℝ) := Nat.cast_nonneg B
  have hlogV : (0 : ℝ) ≤ Real.log V := Real.log_nonneg hV
  have hΛ0 : (0 : ℝ) ≤ Real.log (Real.log x) := by linarith
  have hσ4 : σ * Real.log x ≤ 4 * V := le_of_eq hσeq
  
  have hΛ6 : (B : ℝ) + Real.log V + 6 ≤ Real.log (Real.log x) := by linarith
  have hle := floor_log_add_three_le_harperN hV hxΛ hΛ6
  have hbge := barrierTop_ge_data hV hxΛ hle
  have hb0R : (0 : ℝ) < ((harperBarrierTop B V x : ℕ) : ℝ) := by linarith
  have hsq0 : (0 : ℝ) < Real.sqrt (((harperBarrierTop B V x : ℕ) : ℝ)) := Real.sqrt_pos.2 hb0R
  
  have hnum := HN Ω' Y ν hY x σ a T hx hx1 hxΛ hσ0.le hσ4 ha₀ hTm hTfin
  have hden := HD Y ν hY σ a q m x T hx1 hx3 hΛ₀ hΛcnt hfarwin hσ0 hσhalf hσeq hTm hTsub
    ha1
    hm0 hmΛ hmq ham (by linarith) hq1.le hqΛ
  
  have hXmeas : ∀ (t : ℝ) (m : ℕ), Measurable (fun ω => ∑ p ∈ primeBlockSub (harperTheta B x) m,
      localLog (((p : ℕ) : ℂ) ^ (-(shiftLine σ t))) (Y (p : ℕ) ω)) := fun t m =>
    Finset.measurable_sum _ fun p _ => (measurable_localLog _).comp (hY.measurable (p : ℕ) p.2)
  
  have hminpos : (0 : ℝ) < min 1 (a / Real.sqrt (((harperBarrierTop B V x : ℕ) : ℝ))) :=
    lt_min one_pos (by positivity)
  have hNpos : (0 : ℝ) < (volume T).toReal
      * (α * min 1 (a / Real.sqrt (((harperBarrierTop B V x : ℕ) : ℝ))))
      * Real.exp (((harperBarrierTop B V x : ℕ) : ℝ) - 63) := by positivity
  have hWpos : (0 : ℝ) < 1 + (1 - q) * Real.sqrt (Real.log (Real.log x)) := by
    nlinarith [Real.sqrt_nonneg (Real.log (Real.log x))]
  have hDpos : (0 : ℝ) < (6 + 2 / Real.log 2) * (E * Real.exp (2 * a) * (1 / σ) ^ 2
      / (1 + (1 - q) * Real.sqrt (Real.log (Real.log x))) ^ 2) := by
    have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  exact rpow_div_rpow_le_integral_rpow_of_bounds hY (blockCutoff (harperTheta B x) (harperN B x))
    hσ0.le _ (fun t => measurableSet_barrierEvent (hXmeas t) _ _ _)
    (measurableSet_prod_barrierEvent hY (harperTheta B x) σ (harperBarrierTop B V x) _ _)
    hTm hTfin hq0 hq1 hNpos hDpos hnum hden

theorem exists_le_integral_rpow_harper_data :
    ∃ (a₀ α : ℝ), 0 < α ∧ ∀ κ : ℝ, 0 ≤ κ → ∃ B₀ : ℕ,
      ∀ B : ℕ, B₀ ≤ B →
      ∀ (Ω' : Type*) [MeasurableSpace Ω'], ∃ E : ℝ, 0 < E ∧
        ∀ V : ℝ, 1 ≤ V → ∃ Λ₀ x₀ : ℝ,
        ∀ (Y : ℕ → Ω' → ℂ) (ν : Measure Ω'), IsSteinhausPrimeValues Y ν →
        ∀ (σ a q m x : ℝ) (T : Set ℝ),
          x₀ ≤ x → 1 < x → 3 ≤ x → Λ₀ ≤ Real.log (Real.log x) →
          (B : ℝ) + 2 ≤ Real.log (Real.log x) →
          6 * (B : ℝ) + 3 * Real.log V + 40 ≤ Real.log (Real.log x) →
          4 * V * (4 * Real.exp (2 * (B : ℝ) + 6) + 7) ≤ Real.log x →
          0 < σ → σ ≤ 1 / 2 → σ * Real.log x = 4 * V →
          MeasurableSet T → T ⊆ Set.Icc (-(1 / 2) : ℝ) (1 / 2) → volume T ≠ ⊤ →
          0 < (volume T).toReal →
          a₀ ≤ a → 1 ≤ a → 0 ≤ m → m ≤ Real.sqrt (Real.log (Real.log x)) →
          m * (1 - q) ≤ 1 → a ≤ m + κ * Real.log 2 →
          0 < q → q < 1 → 1 ≤ q * Real.sqrt (Real.log (Real.log x)) →
            ((volume T).toReal
                  * (α * min 1 (a / Real.sqrt (((harperBarrierTop B V x : ℕ) : ℝ))))
                  * Real.exp (((harperBarrierTop B V x : ℕ) : ℝ) - 63)) ^ (2 - q)
                / ((6 + 2 / Real.log 2) * (E * Real.exp (2 * a) * (1 / σ) ^ 2
                    / (1 + (1 - q) * Real.sqrt (Real.log (Real.log x))) ^ 2)) ^ (1 - q)
              ≤ ∫ ω, (∫ t in T, Set.indicator (barrierEvent
                    (fun m ω => ∑ p ∈ primeBlockSub (harperTheta B x) m,
                      localLog (((p : ℕ) : ℂ) ^ (-(shiftLine σ t))) (Y ((p : Nat.Primes) : ℕ) ω))
                    (harperBarrierTop B V x)
                    (fun j => -a - blockSlope 125 * j) (fun j => a + j + harperHf j))
                  (fun ω => ‖randomEulerProduct (fun ω => compMultExtension fun p => Y p ω)
                    (blockCutoff (harperTheta B x) (harperN B x)) (shiftLine σ t) ω‖ ^ 2) ω)
                  ^ q ∂ν := by
  obtain ⟨B₁, a₀, α, hα, HN⟩ := exists_le_integral_restricted_normSq_harper_data
  exact ⟨a₀, α, hα, le_integral_rpow_harper_data_of_numerator hα HN⟩

lemma rpow_neg_le_rpow_mul_rpow {M W q : ℝ} (hW : 0 < W) (hM : 1 / W ≤ M) (hq1 : q < 1) :
    W ^ (-q) ≤ M ^ (2 - q) * W ^ (2 * (1 - q)) := by
  have h2q : (0 : ℝ) < 2 - q := by linarith
  have hkey : (1 / W) ^ (2 - q) ≤ M ^ (2 - q) :=
    Real.rpow_le_rpow (by positivity) hM h2q.le
  have hdiv : (1 / W) ^ (2 - q) = W ^ (-(2 - q)) := by
    rw [Real.div_rpow (by norm_num) hW.le, Real.one_rpow, Real.rpow_neg hW.le, one_div]
  rw [hdiv] at hkey
  calc W ^ (-q) = W ^ (-(2 - q)) * W ^ (2 * (1 - q)) := by
        rw [← Real.rpow_add hW]
        congr 1
        ring
    _ ≤ M ^ (2 - q) * W ^ (2 * (1 - q)) :=
        mul_le_mul_of_nonneg_right hkey (Real.rpow_nonneg hW.le _)

lemma rpow_log_V_identity {L V c q : ℝ} (hL : 0 < L) (hV : 0 < V) (hc : 0 < c) :
    (L / (V * c)) ^ (2 - q) * (4 * V / L) ^ (2 * (1 - q))
      = L ^ q * V ^ (-q) * c ^ (-(2 - q)) * 4 ^ (2 * (1 - q)) := by
  have hVc : (0 : ℝ) < V * c := by positivity
  have h4V : (0 : ℝ) < 4 * V := by positivity
  have hVs : (0 : ℝ) < V ^ (2 - q) := Real.rpow_pos_of_pos hV _
  have hcs : (0 : ℝ) < c ^ (2 - q) := Real.rpow_pos_of_pos hc _
  have hLt : (0 : ℝ) < L ^ (2 * (1 - q)) := Real.rpow_pos_of_pos hL _
  have hL2 : L ^ (2 - q) = L ^ q * L ^ (2 * (1 - q)) := by
    rw [← Real.rpow_add hL]
    congr 1
    ring
  have hV2 : V ^ (2 * (1 - q)) = V ^ (-q) * V ^ (2 - q) := by
    rw [← Real.rpow_add hV]
    congr 1
    ring
  rw [Real.div_rpow hL.le hVc.le, Real.div_rpow h4V.le hL.le,
    Real.mul_rpow hV.le hc.le, Real.mul_rpow (by norm_num) hV.le,
    hL2, hV2, Real.rpow_neg hc.le]
  field_simp

lemma exp_neg_le_exp_neg_two_mul {a m q κ : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hκ : 0 ≤ κ)
    (hmq : m * (1 - q) ≤ 1) (ham : a ≤ m + κ * Real.log 2) :
    Real.exp (-(2 * (1 + κ * Real.log 2))) ≤ Real.exp (-(2 * (a * (1 - q)))) := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hd0 : (0 : ℝ) ≤ 1 - q := by linarith
  have hd1 : (1 : ℝ) - q ≤ 1 := by linarith
  refine Real.exp_le_exp.2 ?_
  have hstep : a * (1 - q) ≤ 1 + κ * Real.log 2 := by
    nlinarith [hmq, ham, hd0, hd1, mul_nonneg hκ hlog2.le]
  linarith

lemma min_one_div_le_rpow_neg {y q : ℝ} (hy : 0 < y) (hq0 : 0 < q) (hq1 : q < 1) :
    min 1 (1 / y) ≤ y ^ (-(1 - q)) := by
  rcases le_total 1 y with h | h
  · have h1 : y ^ (-1 : ℝ) ≤ y ^ (-(1 - q)) :=
      Real.rpow_le_rpow_of_exponent_le h (by linarith)
    have h2 : y ^ (-1 : ℝ) = y⁻¹ := by
      rw [Real.rpow_neg hy.le, Real.rpow_one]
    rw [h2] at h1
    refine le_trans (min_le_right _ _) ?_
    rwa [one_div]
  · have h1 : y ^ (0 : ℝ) ≤ y ^ (-(1 - q)) :=
      Real.rpow_le_rpow_of_exponent_ge hy h (by linarith)
    rw [Real.rpow_zero] at h1
    exact le_trans (min_le_left _ _) h1

lemma min_le_rpow_two_sub {z q : ℝ} (hz : 0 < z) (hq0 : 0 < q) (hq1 : q < 1) :
    min z (z ^ (2 : ℝ)) ≤ z ^ (2 - q) := by
  rcases le_total 1 z with h | h
  · have h1 : z ^ (1 : ℝ) ≤ z ^ (2 - q) := Real.rpow_le_rpow_of_exponent_le h (by linarith)
    rw [Real.rpow_one] at h1
    exact le_trans (min_le_left _ _) h1
  · exact le_trans (min_le_right _ _)
      (Real.rpow_le_rpow_of_exponent_ge hz h (by linarith))

lemma log_div_le_exp_barrierTop_sub {B : ℕ} {V x : ℝ} (hV : 1 ≤ V) (hx1 : 1 < x)
    (hx : (B : ℝ) + 2 ≤ Real.log (Real.log x))
    (hle : ⌊Real.log V⌋₊ + 3 ≤ harperN B x) :
    Real.log x / (V * Real.exp ((B : ℝ) + 69))
      ≤ Real.exp (((harperBarrierTop B V x : ℕ) : ℝ) - 63) := by
  have hlogx : 0 < Real.log x := Real.log_pos hx1
  have hV0 : (0 : ℝ) < V := by linarith
  have hbge := barrierTop_ge_data hV hx hle
  have hkey : Real.exp (Real.log (Real.log x) - (((B : ℝ) + 69) + Real.log V))
      = Real.log x / (V * Real.exp ((B : ℝ) + 69)) := by
    rw [Real.exp_sub, Real.exp_add, Real.exp_log hV0, Real.exp_log hlogx]
    ring
  rw [← hkey]
  exact Real.exp_le_exp.2 (by linarith)

lemma pz_regroup {Tv α M E₁ C E ea Sg W q : ℝ}
    (hTv : 0 < Tv) (hα : 0 < α) (hM : 0 < M) (hE₁ : 0 < E₁)
    (hC : 0 < C) (hE : 0 < E) (hea : 0 < ea) (hSg : 0 < Sg) (hW : 0 < W) :
    (Tv * (α * M) * E₁) ^ (2 - q) / (C * (E * ea * Sg / W ^ 2)) ^ (1 - q)
      = (Tv * α) ^ (2 - q) * (C * E) ^ (-(1 - q)) * ea ^ (-(1 - q))
          * (M ^ (2 - q) * W ^ (2 * (1 - q))) * (E₁ ^ (2 - q) * Sg ^ (-(1 - q))) := by
  have hW2 : (0 : ℝ) < W ^ 2 := by positivity
  have hden : (0 : ℝ) < E * ea * Sg / W ^ 2 := by positivity
  have hWr : (W ^ 2) ^ (1 - q) = W ^ (2 * (1 - q)) := by
    rw [← Real.rpow_natCast W 2, ← Real.rpow_mul hW.le]
    norm_num
  rw [show Tv * (α * M) * E₁ = (Tv * α) * M * E₁ by ring,
    Real.mul_rpow (by positivity) hE₁.le, Real.mul_rpow (by positivity) hM.le,
    Real.mul_rpow hC.le hden.le, Real.div_rpow (by positivity) hW2.le,
    Real.mul_rpow (by positivity) hSg.le, Real.mul_rpow hE.le hea.le,
    Real.mul_rpow hC.le hE.le, hWr,
    Real.rpow_neg (by positivity), Real.rpow_neg hea.le, Real.rpow_neg hSg.le]
  field_simp
  rw [← Real.rpow_add hE, show (1 : ℝ) - q + -(1 - q) = 0 by ring, Real.rpow_zero]

lemma sigma_sq_rpow_neg (L V q : ℝ) (hL : 0 < L) (hV : 0 < V) :
    ((L / (4 * V)) ^ 2) ^ (-(1 - q)) = (4 * V / L) ^ (2 * (1 - q)) := by
  have h4V : (0 : ℝ) < 4 * V := by positivity
  have hdiv : (0 : ℝ) < L / (4 * V) := by positivity
  rw [← Real.rpow_natCast (L / (4 * V)) 2, ← Real.rpow_mul hdiv.le,
    show ((2 : ℕ) : ℝ) * -(1 - q) = -(2 * (1 - q)) by push_cast; ring,
    Real.rpow_neg hdiv.le, Real.div_rpow hL.le h4V.le, Real.div_rpow h4V.le hL.le]
  rw [inv_div]

lemma pz_shape_le {Tv α M E₁ C E a Sg W Lx V c₀ q κ m : ℝ}
    (hTv : 0 < Tv) (hα : 0 < α) (hM : 0 < M) (hE₁ : 0 < E₁)
    (hC : 0 < C) (hE : 0 < E) (hSg : 0 < Sg) (hW : 0 < W)
    (hLx : 0 < Lx) (hV : 0 < V) (hc₀ : 1 ≤ c₀)
    (hq0 : 0 < q) (hq1 : q < 1) (hκ : 0 ≤ κ)
    (hMW : 1 / W ≤ M) (hE₁ge : Lx / (V * c₀) ≤ E₁)
    (hSgeq : Sg = (Lx / (4 * V)) ^ 2)
    (hmq : m * (1 - q) ≤ 1) (ham : a ≤ m + κ * Real.log 2) :
    min (Tv * α) ((Tv * α) ^ (2 : ℝ)) * min 1 (1 / (C * E))
        * Real.exp (-(2 * (1 + κ * Real.log 2))) * W ^ (-q)
        * (c₀ ^ (-(2 : ℝ)) * Lx ^ q * V ^ (-q))
      ≤ (Tv * (α * M) * E₁) ^ (2 - q)
          / (C * (E * Real.exp (2 * a) * Sg / W ^ 2)) ^ (1 - q) := by
  have hCE : (0 : ℝ) < C * E := by positivity
  have hTα : (0 : ℝ) < Tv * α := by positivity
  
  have h1 : min (Tv * α) ((Tv * α) ^ (2 : ℝ)) ≤ (Tv * α) ^ (2 - q) :=
    min_le_rpow_two_sub hTα hq0 hq1
  have h2 : min 1 (1 / (C * E)) ≤ (C * E) ^ (-(1 - q)) := min_one_div_le_rpow_neg hCE hq0 hq1
  have h3 : Real.exp (-(2 * (1 + κ * Real.log 2))) ≤ Real.exp (2 * a) ^ (-(1 - q)) := by
    rw [← Real.exp_mul]
    refine le_trans (exp_neg_le_exp_neg_two_mul hq0.le hq1.le hκ hmq ham) ?_
    exact Real.exp_le_exp.2 (by ring_nf; linarith)
  have h4 : W ^ (-q) ≤ M ^ (2 - q) * W ^ (2 * (1 - q)) :=
    rpow_neg_le_rpow_mul_rpow hW hMW hq1
  have h5 : c₀ ^ (-(2 : ℝ)) * Lx ^ q * V ^ (-q) ≤ E₁ ^ (2 - q) * Sg ^ (-(1 - q)) := by
    have hVc : (0 : ℝ) < V * c₀ := by positivity
    have hE₁r : (Lx / (V * c₀)) ^ (2 - q) ≤ E₁ ^ (2 - q) :=
      Real.rpow_le_rpow (by positivity) hE₁ge (by linarith)
    have hSgr : Sg ^ (-(1 - q)) = (4 * V / Lx) ^ (2 * (1 - q)) := by
      rw [hSgeq]
      exact sigma_sq_rpow_neg Lx V q hLx hV
    have hc₀r : c₀ ^ (-(2 : ℝ)) ≤ c₀ ^ (-(2 - q)) :=
      Real.rpow_le_rpow_of_exponent_le hc₀ (by linarith)
    have h4r : (1 : ℝ) ≤ (4 : ℝ) ^ (2 * (1 - q)) := by
      have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 4)
        (show (0 : ℝ) ≤ 2 * (1 - q) by linarith)
      rwa [Real.rpow_zero] at this
    have hc₀0 : (0 : ℝ) < c₀ := by linarith
    have hb : (0 : ℝ) ≤ Lx ^ q * V ^ (-q) := by positivity
    have hp : (0 : ℝ) ≤ Lx ^ q * V ^ (-q) * c₀ ^ (-(2 - q)) := by positivity
    rw [hSgr]
    calc c₀ ^ (-(2 : ℝ)) * Lx ^ q * V ^ (-q)
        = Lx ^ q * V ^ (-q) * c₀ ^ (-(2 : ℝ)) := by ring
      _ ≤ Lx ^ q * V ^ (-q) * c₀ ^ (-(2 - q)) := mul_le_mul_of_nonneg_left hc₀r hb
      _ ≤ Lx ^ q * V ^ (-q) * c₀ ^ (-(2 - q)) * (4 : ℝ) ^ (2 * (1 - q)) := by
          nlinarith [h4r, hp]
      _ = (Lx / (V * c₀)) ^ (2 - q) * (4 * V / Lx) ^ (2 * (1 - q)) :=
          (rpow_log_V_identity hLx hV (by linarith)).symm
      _ ≤ E₁ ^ (2 - q) * (4 * V / Lx) ^ (2 * (1 - q)) :=
          mul_le_mul_of_nonneg_right hE₁r (Real.rpow_nonneg (by positivity) _)
  
  rw [pz_regroup hTv hα hM hE₁ hC hE (Real.exp_pos (2 * a)) hSg hW]
  gcongr

theorem le_integral_rpow_harper_shape_of_data.{u} {a₀ α : ℝ} (hα : 0 < α)
    (hcomp :
      ∀ κ : ℝ, 0 ≤ κ → ∃ B₀ : ℕ,
      ∀ B : ℕ, B₀ ≤ B →
      ∀ (Ω' : Type u) [MeasurableSpace Ω'], ∃ E : ℝ, 0 < E ∧
        ∀ V : ℝ, 1 ≤ V → ∃ Λ₀ x₀ : ℝ,
        ∀ (Y : ℕ → Ω' → ℂ) (ν : Measure Ω'), IsSteinhausPrimeValues Y ν →
        ∀ (σ a q m x : ℝ) (T : Set ℝ),
          x₀ ≤ x → 1 < x → 3 ≤ x → Λ₀ ≤ Real.log (Real.log x) →
          (B : ℝ) + 2 ≤ Real.log (Real.log x) →
          6 * (B : ℝ) + 3 * Real.log V + 40 ≤ Real.log (Real.log x) →
          4 * V * (4 * Real.exp (2 * (B : ℝ) + 6) + 7) ≤ Real.log x →
          0 < σ → σ ≤ 1 / 2 → σ * Real.log x = 4 * V →
          MeasurableSet T → T ⊆ Set.Icc (-(1 / 2) : ℝ) (1 / 2) → volume T ≠ ⊤ →
          0 < (volume T).toReal →
          a₀ ≤ a → 1 ≤ a → 0 ≤ m → m ≤ Real.sqrt (Real.log (Real.log x)) →
          m * (1 - q) ≤ 1 → a ≤ m + κ * Real.log 2 →
          0 < q → q < 1 → 1 ≤ q * Real.sqrt (Real.log (Real.log x)) →
            ((volume T).toReal
                  * (α * min 1 (a / Real.sqrt (((harperBarrierTop B V x : ℕ) : ℝ))))
                  * Real.exp (((harperBarrierTop B V x : ℕ) : ℝ) - 63)) ^ (2 - q)
                / ((6 + 2 / Real.log 2) * (E * Real.exp (2 * a) * (1 / σ) ^ 2
                    / (1 + (1 - q) * Real.sqrt (Real.log (Real.log x))) ^ 2)) ^ (1 - q)
              ≤ ∫ ω, (∫ t in T, Set.indicator (barrierEvent
                    (fun m ω => ∑ p ∈ primeBlockSub (harperTheta B x) m,
                      localLog (((p : ℕ) : ℂ) ^ (-(shiftLine σ t))) (Y ((p : Nat.Primes) : ℕ) ω))
                    (harperBarrierTop B V x)
                    (fun j => -a - blockSlope 125 * j) (fun j => a + j + harperHf j))
                  (fun ω => ‖randomEulerProduct (fun ω => compMultExtension fun p => Y p ω)
                    (blockCutoff (harperTheta B x) (harperN B x)) (shiftLine σ t) ω‖ ^ 2) ω)
                  ^ q ∂ν) :
    ∀ κ : ℝ, (max 1 a₀) ≤ κ * Real.log 2 → ∃ B₀ : ℕ,
    ∀ B : ℕ, B₀ ≤ B →
    ∀ (Ω' : Type u) [MeasurableSpace Ω'], ∃ E : ℝ, 0 < E ∧
      ∀ V : ℝ, 1 ≤ V → ∃ Λ₀ x₀ : ℝ,
      ∀ (Y : ℕ → Ω' → ℂ) (ν : Measure Ω'), IsSteinhausPrimeValues Y ν →
      ∀ (σ q x : ℝ) (T : Set ℝ),
        x₀ ≤ x → 1 < x → 3 ≤ x → Λ₀ ≤ Real.log (Real.log x) →
        (B : ℝ) + 2 ≤ Real.log (Real.log x) →
        6 * (B : ℝ) + 3 * Real.log V + 40 ≤ Real.log (Real.log x) →
        4 * V * (4 * Real.exp (2 * (B : ℝ) + 6) + 7) ≤ Real.log x →
        0 < σ → σ ≤ 1 / 2 → σ * Real.log x = 4 * V →
        MeasurableSet T → T ⊆ Set.Icc (-(1 / 2) : ℝ) (1 / 2) → volume T ≠ ⊤ →
        0 < (volume T).toReal →
        0 < q → q < 1 → 1 ≤ q * Real.sqrt (Real.log (Real.log x)) →
          min ((volume T).toReal * α) (((volume T).toReal * α) ^ (2 : ℝ))
              * min 1 (1 / ((6 + 2 / Real.log 2) * E))
              * Real.exp (-(2 * (1 + κ * Real.log 2)))
              * (1 + (1 - q) * Real.sqrt (Real.log (Real.log x))) ^ (-q)
              * (Real.exp ((B : ℝ) + 69) ^ (-(2 : ℝ)) * Real.log x ^ q * V ^ (-q))
            ≤ ∫ ω, (∫ t in T, Set.indicator (barrierEvent
                  (fun mm ω => ∑ p ∈ primeBlockSub (harperTheta B x) mm,
                    localLog (((p : ℕ) : ℂ) ^ (-(shiftLine σ t))) (Y ((p : Nat.Primes) : ℕ) ω))
                  (harperBarrierTop B V x)
                  (fun j => -harperLevel (max 1 a₀) ((harperBarrierTop B V x : ℕ) : ℝ) q
                    - blockSlope 125 * j)
                  (fun j => harperLevel (max 1 a₀) ((harperBarrierTop B V x : ℕ) : ℝ) q + j
                    + harperHf j))
                (fun ω => ‖randomEulerProduct (fun ω => compMultExtension fun p => Y p ω)
                  (blockCutoff (harperTheta B x) (harperN B x)) (shiftLine σ t) ω‖ ^ 2) ω)
                ^ q ∂ν := by
  intro κ hκa
  have hlog2' : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hκ : 0 ≤ κ := by
    by_contra hcon
    have hneg : κ < 0 := not_le.mp hcon
    nlinarith [le_max_left (1 : ℝ) a₀, hκa]
  obtain ⟨B₀, hcomp⟩ := hcomp κ hκ
  refine ⟨B₀, ?_⟩
  intro B hB Ω' _
  obtain ⟨E, hE, hcomp⟩ := hcomp B hB Ω'
  refine ⟨E, hE, ?_⟩
  intro V hV
  obtain ⟨Λ₀, x₀, hcomp⟩ := hcomp V hV
  refine ⟨Λ₀, x₀, ?_⟩
  intro Y ν hY σ q x T hx hx1 hx3 hΛ₀ hxΛ hΛcnt hfarwin hσ0 hσhalf hσeq hTm hTsub hTfin
    hT0
    hq0 hq1 hqΛ
  have hlog2 : (0 : ℝ) < Real.log 2 := hlog2'
  have hlogx : 0 < Real.log x := Real.log_pos hx1
  have hB0 : (0 : ℝ) ≤ (B : ℝ) := Nat.cast_nonneg B
  have hlogV : (0 : ℝ) ≤ Real.log V := Real.log_nonneg hV
  have hΛ0 : (0 : ℝ) ≤ Real.log (Real.log x) := by linarith
  have hσ4 : σ * Real.log x ≤ 4 * V := le_of_eq hσeq
  have hΛ6 : (B : ℝ) + Real.log V + 6 ≤ Real.log (Real.log x) := by linarith
  have hle := floor_log_add_three_le_harperN hV hxΛ hΛ6
  have hbge := barrierTop_ge_data hV hxΛ hle
  have hn0 : (0 : ℝ) < ((harperBarrierTop B V x : ℕ) : ℝ) := by linarith
  
  have hnΛ : ((harperBarrierTop B V x : ℕ) : ℝ) ≤ Real.log (Real.log x) := by
    have h1 : ((harperBarrierTop B V x : ℕ) : ℝ) ≤ ((harperN B x : ℕ) : ℝ) := by
      exact_mod_cast harperBarrierTop_le B V x
    have h2 : ((harperN B x : ℕ) : ℝ) ≤ ((⌊Real.log (Real.log x)⌋₊ : ℕ) : ℝ) := by
      have : harperN B x ≤ ⌊Real.log (Real.log x)⌋₊ := by
        rw [harperN]; omega
      exact_mod_cast this
    linarith [Nat.floor_le hΛ0, h1, h2]
  
  set a : ℝ := harperLevel (max 1 a₀) ((harperBarrierTop B V x : ℕ) : ℝ) q with hadef
  set m : ℝ := min (Real.sqrt (Real.log (Real.log x))) (1 / (1 - q)) with hmdef
  have hd0 : (0 : ℝ) < 1 - q := by linarith
  have hm0 : (0 : ℝ) ≤ m := le_min (Real.sqrt_nonneg _) (by positivity)
  have hmΛ : m ≤ Real.sqrt (Real.log (Real.log x)) := min_le_left _ _
  have hmq : m * (1 - q) ≤ 1 := by
    have h1 : m ≤ 1 / (1 - q) := min_le_right _ _
    rw [le_div_iff₀ hd0] at h1
    linarith
  have ha₀ : max 1 a₀ ≤ a := le_harperLevel _ _ _
  have hκa' : max 1 a₀ ≤ κ * Real.log 2 := hκa
  have ha1 : (1 : ℝ) ≤ a := le_trans (le_max_left _ _) ha₀
  have ham : a ≤ m + κ * Real.log 2 := by
    rw [hadef, harperLevel]
    refine max_le (le_trans hκa' (by linarith)) ?_
    refine le_trans ?_ (by linarith [mul_nonneg hκ hlog2.le] : m ≤ m + κ * Real.log 2)
    exact min_le_min (Real.sqrt_le_sqrt hnΛ) le_rfl
  
  have hcomp' := hcomp Y ν hY σ a q m x T hx hx1 hx3 hΛ₀ hxΛ hΛcnt hfarwin hσ0 hσhalf hσeq
    hTm hTsub
    hTfin hT0 (le_trans (le_max_right 1 a₀) ha₀) ha1 hm0 hmΛ hmq ham hq0 hq1 hqΛ
  refine le_trans ?_ hcomp'
  
  have hMW : 1 / (1 + (1 - q) * Real.sqrt (Real.log (Real.log x)))
      ≤ min 1 (a / Real.sqrt (((harperBarrierTop B V x : ℕ) : ℝ))) :=
    one_div_W_le_min_one_div_sqrt hn0 hnΛ hq1
  have hE₁ge : Real.log x / (V * Real.exp ((B : ℝ) + 69))
      ≤ Real.exp (((harperBarrierTop B V x : ℕ) : ℝ) - 63) :=
    log_div_le_exp_barrierTop_sub hV hx1 hxΛ hle
  have hSgeq : (1 / σ) ^ 2 = (Real.log x / (4 * V)) ^ 2 := by
    have : 1 / σ = Real.log x / (4 * V) := by
      rw [eq_div_iff (by linarith), ← hσeq]
      field_simp
    rw [this]
  have hWpos : (0 : ℝ) < 1 + (1 - q) * Real.sqrt (Real.log (Real.log x)) := by
    nlinarith [Real.sqrt_nonneg (Real.log (Real.log x))]
  have hminpos : (0 : ℝ) < min 1 (a / Real.sqrt (((harperBarrierTop B V x : ℕ) : ℝ))) :=
    lt_min one_pos (by positivity)
  have hclog : (1 : ℝ) ≤ Real.exp ((B : ℝ) + 69) := by
    have := Real.add_one_le_exp ((B : ℝ) + 69)
    linarith
  exact pz_shape_le hT0 hα hminpos (Real.exp_pos _) (by positivity) hE (by positivity) hWpos
    hlogx (by linarith) hclog hq0 hq1 hκ hMW hE₁ge hSgeq hmq ham

theorem exists_le_integral_rpow_harper_shape :
    ∃ (a₀ α : ℝ), 0 < α ∧ 1 ≤ a₀ ∧
      ∀ κ : ℝ, a₀ ≤ κ * Real.log 2 → ∃ B₀ : ℕ,
      ∀ B : ℕ, B₀ ≤ B →
      ∀ (Ω' : Type*) [MeasurableSpace Ω'], ∃ E : ℝ, 0 < E ∧
        ∀ V : ℝ, 1 ≤ V → ∃ Λ₀ x₀ : ℝ,
        ∀ (Y : ℕ → Ω' → ℂ) (ν : Measure Ω'), IsSteinhausPrimeValues Y ν →
        ∀ (σ q x : ℝ) (T : Set ℝ),
          x₀ ≤ x → 1 < x → 3 ≤ x → Λ₀ ≤ Real.log (Real.log x) →
          (B : ℝ) + 2 ≤ Real.log (Real.log x) →
          6 * (B : ℝ) + 3 * Real.log V + 40 ≤ Real.log (Real.log x) →
          4 * V * (4 * Real.exp (2 * (B : ℝ) + 6) + 7) ≤ Real.log x →
          0 < σ → σ ≤ 1 / 2 → σ * Real.log x = 4 * V →
          MeasurableSet T → T ⊆ Set.Icc (-(1 / 2) : ℝ) (1 / 2) → volume T ≠ ⊤ →
          0 < (volume T).toReal →
          0 < q → q < 1 → 1 ≤ q * Real.sqrt (Real.log (Real.log x)) →
            min ((volume T).toReal * α) (((volume T).toReal * α) ^ (2 : ℝ))
                * min 1 (1 / ((6 + 2 / Real.log 2) * E))
                * Real.exp (-(2 * (1 + κ * Real.log 2)))
                * (1 + (1 - q) * Real.sqrt (Real.log (Real.log x))) ^ (-q)
                * (Real.exp ((B : ℝ) + 69) ^ (-(2 : ℝ)) * Real.log x ^ q * V ^ (-q))
              ≤ ∫ ω, (∫ t in T, Set.indicator (barrierEvent
                    (fun mm ω => ∑ p ∈ primeBlockSub (harperTheta B x) mm,
                      localLog (((p : ℕ) : ℂ) ^ (-(shiftLine σ t))) (Y ((p : Nat.Primes) : ℕ) ω))
                    (harperBarrierTop B V x)
                    (fun j => -harperLevel a₀ ((harperBarrierTop B V x : ℕ) : ℝ) q
                      - blockSlope 125 * j)
                    (fun j => harperLevel a₀ ((harperBarrierTop B V x : ℕ) : ℝ) q + j
                      + harperHf j))
                  (fun ω => ‖randomEulerProduct (fun ω => compMultExtension fun p => Y p ω)
                    (blockCutoff (harperTheta B x) (harperN B x)) (shiftLine σ t) ω‖ ^ 2) ω)
                  ^ q ∂ν := by
  obtain ⟨a₀, α, hα, hcomp⟩ := exists_le_integral_rpow_harper_data
  exact ⟨max 1 a₀, α, hα, le_max_left _ _,
    le_integral_rpow_harper_shape_of_data hα hcomp⟩

end RMF
end HarperUnit140

/- Source: RMF.Probability.RademacherRestrictedFirstMomentLower -/
section HarperUnit141
open MeasureTheory

namespace RMF

theorem exists_const_proposition5_harper_rademacher_of_top :
    ∃ (D₀ : ℕ) (a₀ α A Bs Tsh c : ℝ),
      4 ≤ D₀ ∧ 0 < α ∧ 0 < A ∧ 20 ≤ Bs ∧ 0 < Tsh ∧ 0 < c ∧
      ∀ D : ℕ, D₀ ≤ D → ∀ d : ℕ, ∃ x₀ : ℝ,
      ∀ (Ω' : Type*) [MeasurableSpace Ω'] (Y : ℕ → Ω' → ℂ) (ν : Measure Ω'),
        IsRademacherPrimeValues Y ν →
        ∀ (x σ a η : ℝ) (s : ℂ) (hf : ℕ → ℝ),
          x₀ ≤ x → s.re = 1 / 2 + σ →
          |σ| * Real.log x ≤ η → 10 * η ≤ Real.exp d →
          0 < 2 * s.im →
          (2 * s.im) ^ 2 ≤ Real.exp (c / 2 * Real.exp (harperOffset D x / 10)) →
          Tsh ≤ 2 * s.im * Real.exp (harperOffset D x) →
          a₀ ≤ a →
          (∀ j, 1 ≤ j → j ≤ harperBlockCount D x - d → |hf j| ≤ 10 * Real.log j) →
            α * min 1 (a / Real.sqrt (((harperBlockCount D x - d : ℕ) : ℝ)))
                ≤ ((tiltedMeasure (fun ω => squarefreeExtension fun p => Y p ω)
                      (⌊x⌋₊ + 1) s ν)
                    (barrierEvent
                      (fun m ω => ∑ p ∈ primeBlockSub (harperOffset D x) m,
                        localLogAdd (((p : ℕ) : ℂ) ^ (-s)) (Y (p : ℕ) ω))
                      (harperBlockCount D x - d)
                      (fun j => -a - Bs * j) (fun j => a + j + hf j))).toReal
              ∧ ((tiltedMeasure (fun ω => squarefreeExtension fun p => Y p ω)
                      (⌊x⌋₊ + 1) s ν)
                    (barrierEvent
                      (fun m ω => ∑ p ∈ primeBlockSub (harperOffset D x) m,
                        localLogAdd (((p : ℕ) : ℂ) ^ (-s)) (Y (p : ℕ) ω))
                      (harperBlockCount D x - d)
                      (fun j => -a - Bs * j) (fun j => a + j + hf j))).toReal
                  ≤ A * min 1 (a / Real.sqrt (((harperBlockCount D x - d : ℕ) : ℝ))) := by
  obtain ⟨ϑ₀, n₀, a₀, α, A, Bs, Tsh, c, hα, hA, hBs, hTsh, hcpos, H⟩ :=
    exists_const_proposition5_rademacher_of_cutoff_wide
  refine ⟨⌈ϑ₀⌉₊ + 5, a₀, α, A, Bs, Tsh, c, by omega, hα, hA, hBs, hTsh, hcpos, ?_⟩
  intro D hD d
  obtain ⟨x₀, hx₀⟩ := exists_harperThreshold_of_blockCount D (max (2 * d) (n₀ + d))
  refine ⟨x₀, ?_⟩
  intro Ω' _ Y ν hY x σ a η s hf hx hres hσ hη hτ0 hτsq hT ha hhf
  obtain ⟨hx1, hDlog, hcount⟩ := hx₀ x hx
  have h2d : 2 * d ≤ harperBlockCount D x := le_trans (le_max_left _ _) hcount
  have hn₀ : n₀ ≤ harperBlockCount D x - d :=
    le_trans (by omega) (Nat.sub_le_sub_right (le_trans (le_max_right _ _) hcount) d)
  have hϑ : ϑ₀ ≤ harperOffset D x := by
    refine le_harperOffset_of_le x ?_
    have hD₀' : ((⌈ϑ₀⌉₊ + 5 : ℕ) : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
    have := le_ceil_add_sub_one ϑ₀ 5 (by norm_num)
    linarith
  have hσ' : |σ| * Real.log (blockScale (harperOffset D x)
      (harperBlockCount D x - d + 1)) ≤ 1 / 10 := by
    refine sigma_le_tenth_of_drop hη (by omega) ?_
    rw [log_blockScale_harperOffset_top hx1 hDlog]
    exact hσ
  have hcut : blockCutoff (harperOffset D x) (harperBlockCount D x) = ⌊x⌋₊ + 1 :=
    blockCutoff_harperOffset hx1 hDlog
  have hy : blockCutoff (harperOffset D x) (harperBlockCount D x - d) ≤ ⌊x⌋₊ + 1 :=
    le_of_le_of_eq (blockCutoff_mono _ (Nat.sub_le _ _)) hcut
  exact H Ω' Y ν hY (harperOffset D x) σ a (harperBlockCount D x - d) (⌊x⌋₊ + 1) s hf hϑ hy
    hres hσ' hτ0 hτsq hT ha hn₀ hhf

theorem exists_const_proposition5_harper_rademacher_of_top_slope :
    ∃ (D₀ : ℕ) (a₀ α Bs Tsh c : ℝ),
      4 ≤ D₀ ∧ 0 < α ∧ blockSlope 125 ≤ Bs ∧ 0 < Tsh ∧ 0 < c ∧
      ∀ D : ℕ, D₀ ≤ D → ∀ d : ℕ, ∃ x₀ : ℝ,
      ∀ (Ω' : Type*) [MeasurableSpace Ω'] (Y : ℕ → Ω' → ℂ) (ν : Measure Ω'),
        IsRademacherPrimeValues Y ν →
        ∀ (x σ a η : ℝ) (s : ℂ) (hf : ℕ → ℝ),
          x₀ ≤ x → s.re = 1 / 2 + σ → 0 < s.re →
          |σ| * Real.log x ≤ η → 10 * η ≤ Real.exp d →
          0 < 2 * s.im →
          (2 * s.im) ^ 2 ≤ Real.exp (c / 2 * Real.exp (harperOffset D x / 10)) →
          Tsh ≤ 2 * s.im * Real.exp (harperOffset D x) →
          a₀ ≤ a →
          (∀ j, 1 ≤ j → j ≤ harperBlockCount D x - d → |hf j| ≤ 10 * Real.log j) →
            α * min 1 (a / Real.sqrt (((harperBlockCount D x - d : ℕ) : ℝ)))
                ≤ ((tiltedMeasure (fun ω => squarefreeExtension fun p => Y p ω)
                      (⌊x⌋₊ + 1) s ν)
                    (barrierEvent
                      (fun m ω => ∑ p ∈ primeBlockSub (harperOffset D x) m,
                        localLogAdd (((p : ℕ) : ℂ) ^ (-s)) (Y (p : ℕ) ω))
                      (harperBlockCount D x - d)
                      (fun j => -a - Bs * j) (fun j => a + j + hf j))).toReal := by
  obtain ⟨D₀, a₀, α, A, Bs, Tsh, c, hD₀, hα, hA, hBs, hTsh, hcpos, H⟩ :=
    exists_const_proposition5_harper_rademacher_of_top
  refine ⟨D₀, a₀, α, max (blockSlope 125) Bs, Tsh, c, hD₀, hα, le_max_left _ _, hTsh, hcpos, ?_⟩
  intro D hDD d
  obtain ⟨x₀, H⟩ := H D hDD d
  refine ⟨x₀, ?_⟩
  intro Ω' _ Y ν hY x σ a η s hf hx hres hs hσ hη hτ0 hτsq hT ha hhf
  haveI := isProbabilityMeasure_tiltedMeasure_rademacher hY (⌊x⌋₊ + 1) hs
  refine le_trans (H Ω' Y ν hY x σ a η s hf hx hres hσ hη hτ0 hτsq hT ha hhf).1 ?_
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (barrierEvent_mono ?_ ?_))
  · intro j _ _
    have hmax : Bs ≤ max (blockSlope 125) Bs := le_max_right _ _
    have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    nlinarith
  · intro j _ _
    exact le_rfl

theorem exists_le_setIntegral_restricted_normSq_rademacher_of_top :
    ∃ (D₀ : ℕ) (a₀ α Bs Tsh c : ℝ),
      4 ≤ D₀ ∧ 0 < α ∧ blockSlope 125 ≤ Bs ∧ 0 < Tsh ∧ 0 < c ∧
      ∀ D : ℕ, D₀ ≤ D → ∀ d : ℕ, ∃ x₀ : ℝ,
      ∀ (Ω' : Type*) [MeasurableSpace Ω'] (Y : ℕ → Ω' → ℂ) (ν : Measure Ω'),
        IsRademacherPrimeValues Y ν →
        ∀ (x σ a η : ℝ) (s : ℂ) (hf : ℕ → ℝ),
          x₀ ≤ x → s.re = 1 / 2 + σ → 0 < s.re →
          |σ| * Real.log x ≤ η → 10 * η ≤ Real.exp d →
          0 < 2 * s.im →
          (2 * s.im) ^ 2 ≤ Real.exp (c / 2 * Real.exp (harperOffset D x / 10)) →
          Tsh ≤ 2 * s.im * Real.exp (harperOffset D x) →
          a₀ ≤ a →
          (∀ j, 1 ≤ j → j ≤ harperBlockCount D x - d → |hf j| ≤ 10 * Real.log j) →
            α * min 1 (a / Real.sqrt (((harperBlockCount D x - d : ℕ) : ℝ)))
                * ∫ ω, ‖randomEulerProduct (fun ω => squarefreeExtension fun p => Y p ω)
                    (⌊x⌋₊ + 1) s ω‖ ^ 2 ∂ν
              ≤ ∫ ω in barrierEvent
                    (fun m ω => ∑ p ∈ primeBlockSub (harperOffset D x) m,
                      localLogAdd (((p : ℕ) : ℂ) ^ (-s)) (Y (p : ℕ) ω))
                    (harperBlockCount D x - d)
                    (fun j => -a - Bs * j) (fun j => a + j + hf j),
                  ‖randomEulerProduct (fun ω => squarefreeExtension fun p => Y p ω)
                    (⌊x⌋₊ + 1) s ω‖ ^ 2 ∂ν := by
  obtain ⟨D₀, a₀, α, Bs, Tsh, c, hD₀, hα, hBs, hTsh, hcpos, H⟩ :=
    exists_const_proposition5_harper_rademacher_of_top_slope
  refine ⟨D₀, a₀, α, Bs, Tsh, c, hD₀, hα, hBs, hTsh, hcpos, ?_⟩
  intro D hDD d
  obtain ⟨x₀, H⟩ := H D hDD d
  refine ⟨x₀, ?_⟩
  intro Ω' _ Y ν hY x σ a η s hf hx hres hs hσ hη hτ0 hτsq hT ha hhf
  have hf' : IsRademacherRMF (fun ω => squarefreeExtension fun p => Y p ω) ν := hY.isRademacherRMF
  have hXmeas : ∀ m, Measurable fun ω => ∑ p ∈ primeBlockSub (harperOffset D x) m,
      localLogAdd (((p : ℕ) : ℂ) ^ (-s)) (Y (p : ℕ) ω) := fun m =>
    Finset.measurable_sum _ fun p _ =>
      (measurable_localLogAdd _).comp (hY.measurable ((p : Nat.Primes) : ℕ) p.2)
  have hAm : MeasurableSet (barrierEvent
      (fun m ω => ∑ p ∈ primeBlockSub (harperOffset D x) m,
        localLogAdd (((p : ℕ) : ℂ) ^ (-s)) (Y (p : ℕ) ω))
      (harperBlockCount D x - d)
      (fun j => -a - Bs * j) (fun j => a + j + hf j)) :=
    measurableSet_barrierEvent hXmeas _ _ _
  have hprop := H Ω' Y ν hY x σ a η s hf hx hres hs hσ hη hτ0 hτsq hT ha hhf
  have hZ0 : (0 : ℝ) ≤ ∫ ω, ‖randomEulerProduct (fun ω => squarefreeExtension fun p => Y p ω)
      (⌊x⌋₊ + 1) s ω‖ ^ 2 ∂ν := integral_nonneg fun ω => by positivity
  rw [hf'.setIntegral_normSq_eq (⌊x⌋₊ + 1) hs hAm]
  exact mul_le_mul_of_nonneg_right hprop hZ0

set_option maxHeartbeats 800000 in

theorem exists_le_integral_restricted_normSq_rademacher_of_top :
    ∃ (D₀ : ℕ) (a₀ α Bs Tsh c : ℝ),
      4 ≤ D₀ ∧ 0 < α ∧ blockSlope 125 ≤ Bs ∧ 0 < Tsh ∧ 0 < c ∧
      ∀ D : ℕ, D₀ ≤ D → ∀ d : ℕ, ∃ x₀ : ℝ,
      ∀ (Ω' : Type*) [MeasurableSpace Ω'] (Y : ℕ → Ω' → ℂ) (ν : Measure Ω'),
        IsRademacherPrimeValues Y ν →
        ∀ (x σ a η : ℝ) (T : Set ℝ) (hf : ℕ → ℝ),
          x₀ ≤ x → 0 < 1 / 2 + σ →
          |σ| * Real.log x ≤ η → 10 * η ≤ Real.exp d →
          a₀ ≤ a → MeasurableSet T → volume T ≠ ⊤ →
          (∀ t ∈ T, 0 < 2 * t
            ∧ (2 * t) ^ 2 ≤ Real.exp (c / 2 * Real.exp (harperOffset D x / 10))
            ∧ Tsh ≤ 2 * t * Real.exp (harperOffset D x)) →
          (∀ j, 1 ≤ j → j ≤ harperBlockCount D x - d → |hf j| ≤ 10 * Real.log j) →
            (volume T).toReal
                * (α * min 1 (a / Real.sqrt (((harperBlockCount D x - d : ℕ) : ℝ))))
                * ∫ ω, ‖randomEulerProduct (fun ω => squarefreeExtension fun p => Y p ω)
                    (⌊x⌋₊ + 1) (shiftLine σ 0) ω‖ ^ 2 ∂ν
              ≤ ∫ ω, (∫ t in T, Set.indicator (barrierEvent
                    (fun m ω => ∑ p ∈ primeBlockSub (harperOffset D x) m,
                      localLogAdd (((p : ℕ) : ℂ) ^ (-(shiftLine σ t))) (Y (p : ℕ) ω))
                    (harperBlockCount D x - d)
                    (fun j => -a - Bs * j) (fun j => a + j + hf j))
                  (fun ω => ‖randomEulerProduct (fun ω => squarefreeExtension fun p => Y p ω)
                    (⌊x⌋₊ + 1) (shiftLine σ t) ω‖ ^ 2) ω) ∂ν := by
  obtain ⟨D₀, a₀, α, Bs, Tsh, c, hD₀, hα, hBs, hTsh, hcpos, H⟩ :=
    exists_le_setIntegral_restricted_normSq_rademacher_of_top
  refine ⟨D₀, a₀, α, Bs, Tsh, c, hD₀, hα, hBs, hTsh, hcpos, ?_⟩
  intro D hDD d
  obtain ⟨x₀, H⟩ := H D hDD d
  refine ⟨x₀, ?_⟩
  intro Ω' _ Y ν hY x σ a η T hf hx hσ0 hσ hη ha hT hTfin hheight hhf
  have hf' : IsRademacherRMF (fun ω => squarefreeExtension fun p => Y p ω) ν := hY.isRademacherRMF
  haveI : IsProbabilityMeasure ν := hY.isProbabilityMeasure
  set y : ℕ := ⌊x⌋₊ + 1 with hydef
  set n : ℕ := harperBlockCount D x - d with hndef
  set L : ℝ → Set Ω' := fun t => barrierEvent
    (fun m ω => ∑ p ∈ primeBlockSub (harperOffset D x) m,
      localLogAdd (((p : ℕ) : ℂ) ^ (-(shiftLine σ t))) (Y (p : ℕ) ω)) n
    (fun j => -a - Bs * j) (fun j => a + j + hf j) with hLdef
  set g : ℝ → Ω' → ℝ := fun t ω =>
    ‖randomEulerProduct (fun ω => squarefreeExtension fun p => Y p ω) y (shiftLine σ t) ω‖ ^ 2
    with hgdef
  have hYm : ∀ p : Nat.Primes, Measurable (Y ((p : Nat.Primes) : ℕ)) :=
    fun p => hY.measurable _ (p : Nat.Primes).2
  have hLmeas : ∀ t, MeasurableSet (L t) := fun t =>
    measurableSet_barrierEvent (fun m => Finset.measurable_sum _ fun p _ =>
      (measurable_localLogAdd _).comp (hYm p)) _ _ _
  have hInt : Integrable
      (Function.uncurry fun (ω : Ω') (t : ℝ) => Set.indicator (L t) (g t) ω)
      (ν.prod (volume.restrict T)) := by
    rw [hLdef, hgdef]
    exact integrable_uncurry_indicator_normSq_rademacher hY y hσ0
      (fun t => barrierEvent
        (fun m ω => ∑ p ∈ primeBlockSub (harperOffset D x) m,
          localLogAdd (((p : ℕ) : ℂ) ^ (-(shiftLine σ t))) (Y (p : ℕ) ω)) n
        (fun j => -a - Bs * j) (fun j => a + j + hf j))
      (fun t => measurableSet_barrierEvent (fun m => Finset.measurable_sum _ fun p _ =>
        (measurable_localLogAdd _).comp (hYm p)) n
        (fun j => -a - Bs * j) (fun j => a + j + hf j))
      (measurableSet_prod_barrierEventAdd hY (harperOffset D x) σ n
        (fun j => -a - Bs * j) (fun j => a + j + hf j)) hTfin
  rw [integral_integral_swap hInt]
  have hsre : ∀ t : ℝ, (0 : ℝ) < (shiftLine σ t).re := by
    intro t
    rw [re_shiftLine]
    exact hσ0
  have hper : ∀ t ∈ T, α * min 1 (a / Real.sqrt (n : ℝ)) * (∫ ω, g 0 ω ∂ν)
      ≤ ∫ ω, Set.indicator (L t) (g t) ω ∂ν := by
    intro t ht
    obtain ⟨ht0, htsq, htT⟩ := hheight t ht
    have h := H Ω' Y ν hY x σ a η (shiftLine σ t) hf hx (re_shiftLine σ t) (hsre t) hσ hη
      (by simpa [shiftLine] using ht0) (by simpa [shiftLine] using htsq)
      (by simpa [shiftLine] using htT) ha hhf
    rw [hf'.integral_normSq_shiftLine_eq y (σ := σ) 0 t, integral_indicator (hLmeas t)]
    exact h
  exact le_integral_indicator_of_per_height hT hTfin hInt hper

end RMF
end HarperUnit141
