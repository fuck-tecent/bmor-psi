import Mathlib
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart041
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart042
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart043

-- Adapted from subfish-zhou/goldbach-lean, Apache-2.0.

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiClaim145CaseBUniform

open scoped Classical BigOperators

open Filter Finset Topology

open Asymptotics Real

namespace MathlibNt.SieveTheory

open SwitchingPrinciple

open SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 3600000 in

lemma bound_K (K : ℝ) (hK : 2 ≤ K) : 1 + K / log 2 ≤ K * (1 + 1 / log 2) := by
  have h1 : (1 : ℝ) ≤ K := by linarith
  have h2 : K * (1 + 1 / log 2) = K + K / log 2 := by ring
  rw [h2]
  linarith

set_option maxHeartbeats 3600000 in

lemma log_bound (K : ℝ) (hK : 2 ≤ K) : log (1 + K / log 2) ≤ log K + log (1 + 1 / log 2) := by
  have h_pos1 : 0 < K := by linarith
  have h_pos2 : 0 < 1 + 1 / log 2 := by
    have : 0 < log 2 := log_pos (by norm_num)
    positivity
  have h_le : 1 + K / log 2 ≤ K * (1 + 1 / log 2) := bound_K K hK
  have h_pos3 : 0 < 1 + K / log 2 := by
    have : 0 < log 2 := log_pos (by norm_num)
    positivity
  have h_log_le := log_le_log h_pos3 h_le
  rw [log_mul (ne_of_gt h_pos1) (ne_of_gt h_pos2)] at h_log_le
  exact h_log_le

set_option maxHeartbeats 3600000 in

lemma log_bound_lower (K : ℝ) (hK : 2 ≤ K) : log K - log (log 2) ≤ log (1 + K / log 2) := by
  have h_pos1 : 0 < K := by linarith
  have h_pos2 : 0 < log 2 := log_pos (by norm_num)
  have h_le : K / log 2 ≤ 1 + K / log 2 := by linarith
  have h_pos3 : 0 < K / log 2 := div_pos h_pos1 h_pos2
  have h_log_le := log_le_log h_pos3 h_le
  rw [log_div (ne_of_gt h_pos1) (ne_of_gt h_pos2)] at h_log_le
  exact h_log_le

set_option maxHeartbeats 3600000 in

lemma abs_B_bound (K : ℝ) (hK : 2 ≤ K) :
  let B := -log (log 2) + log (1 + K / log 2)
  |B| ≤ log K + |log (1 + 1 / log 2)| + 2 * |log (log 2)| := by
  intro B
  have h_logK_nonneg : 0 ≤ log K := log_nonneg (by linarith)
  have h_upper : B ≤ log K + |log (1 + 1 / log 2)| + 2 * |log (log 2)| := by
    dsimp [B]
    have h1 := log_bound K hK
    have h2 : log (1 + 1 / log 2) ≤ |log (1 + 1 / log 2)| := le_abs_self _
    have h3 : -log (log 2) ≤ |log (log 2)| := neg_le_abs _
    have h4 : |log (log 2)| ≤ 2 * |log (log 2)| := by linarith [abs_nonneg (log (log 2))]
    linarith
  have h_lower : -(log K + |log (1 + 1 / log 2)| + 2 * |log (log 2)|) ≤ B := by
    dsimp [B]
    have h1 := log_bound_lower K hK
    have h3 : -log (log 2) ≤ |log (log 2)| := neg_le_abs _
    have h4 : log (log 2) ≤ |log (log 2)| := le_abs_self _
    have h5 : 0 ≤ |log (1 + 1 / log 2)| := abs_nonneg _
    linarith
  exact abs_le.mpr ⟨h_lower, h_upper⟩

set_option maxHeartbeats 3600000 in

lemma abs_logQ_bound (K : ℝ) (hK : 2 ≤ K) :
  let Q := log 2 / (1 + K / log 2)
  |log Q| ≤ log K + |log (1 + 1 / log 2)| + 2 * |log (log 2)| := by
  intro Q
  have h_logK_nonneg : 0 ≤ log K := log_nonneg (by linarith)
  have h_pos1 : 0 < log 2 := log_pos (by norm_num)
  have h_pos2 : 0 < 1 + K / log 2 := by positivity
  have h_logQ : log Q = log (log 2) - log (1 + K / log 2) := by
    dsimp [Q]
    rw [log_div (ne_of_gt h_pos1) (ne_of_gt h_pos2)]
  have h_upper : log Q ≤ log K + |log (1 + 1 / log 2)| + 2 * |log (log 2)| := by
    rw [h_logQ]
    have h1 := log_bound_lower K hK
    have h3 : log (log 2) ≤ |log (log 2)| := le_abs_self _
    have h5 : 0 ≤ |log (1 + 1 / log 2)| := abs_nonneg _
    linarith
  have h_lower : -(log K + |log (1 + 1 / log 2)| + 2 * |log (log 2)|) ≤ log Q := by
    rw [h_logQ]
    have h1 := log_bound K hK
    have h2 : log (1 + 1 / log 2) ≤ |log (1 + 1 / log 2)| := le_abs_self _
    have h3 : -log (log 2) ≤ |log (log 2)| := neg_le_abs _
    have h4 : -|log (log 2)| ≤ log (log 2) := neg_abs_le _
    have h5 : 0 ≤ |log (log 2)| := abs_nonneg _
    linarith
  exact abs_le.mpr ⟨h_lower, h_upper⟩

set_option maxHeartbeats 3600000 in

lemma q0_bound (K : ℝ) (hK : 2 ≤ K) (Θ : ℝ) (hΘ : 1 ≤ Θ) (hB : |-log (log 2) + log (1 + K / log 2)| ≤ log K + (|log (1 + 1 / log 2)| + 2 * |log (log 2)|)) (hQ_pos : |log (1 / ((1 / log 2) * (1 + K / log 2)))| ≤ log K + (|log (1 + 1 / log 2)| + 2 * |log (log 2)|)) :
  let C := |log (1 + 1 / log 2)| + 2 * |log (log 2)|
  let C_q0 := max 6 (max (C + 2) (max (C + 9) (exp 1 + 2)))
  let B := -log (log 2) + log (1 + K / log 2)
  let Q := 1 / ((1 / log 2) * (1 + K / log 2))
  let q0 := max 6 (max (|B| + 2) (max (9 + |log Q|) (exp 1 + 2)))
  q0 ≤ Θ * log K + C_q0 := by
  intro C C_q0 B Q q0
  have h_logK_nonneg : 0 ≤ log K := log_nonneg (by linarith)
  have h_logK_le_Θ : log K ≤ Θ * log K := by
    calc log K = 1 * log K := by ring
      _ ≤ Θ * log K := mul_le_mul_of_nonneg_right hΘ h_logK_nonneg
  have h_pos : 0 ≤ Θ * log K := by positivity
  dsimp [q0, C_q0]
  apply max_le
  · linarith [le_max_left 6 (max (C + 2) (max (C + 9) (exp 1 + 2)))]
  · apply max_le
    · have h_max1 : C + 2 ≤ max (C + 2) (max (C + 9) (exp 1 + 2)) := le_max_left _ _
      have h_max2 : max (C + 2) (max (C + 9) (exp 1 + 2)) ≤ max 6 (max (C + 2) (max (C + 9) (exp 1 + 2))) := le_max_right _ _
      have hh1 : |B| + 2 ≤ log K + C + 2 := by linarith
      linarith
    · apply max_le
      · have h_max3 : C + 9 ≤ max (C + 9) (exp 1 + 2) := le_max_left _ _
        have h_max4 : max (C + 9) (exp 1 + 2) ≤ max (C + 2) (max (C + 9) (exp 1 + 2)) := le_max_right _ _
        have h_max5 : max (C + 2) (max (C + 9) (exp 1 + 2)) ≤ max 6 (max (C + 2) (max (C + 9) (exp 1 + 2))) := le_max_right _ _
        have hh2 : 9 + |log Q| ≤ log K + C + 9 := by linarith
        linarith
      · have h_max6 : exp 1 + 2 ≤ max (C + 9) (exp 1 + 2) := le_max_right _ _
        have h_max7 : max (C + 9) (exp 1 + 2) ≤ max (C + 2) (max (C + 9) (exp 1 + 2)) := le_max_right _ _
        have h_max8 : max (C + 2) (max (C + 9) (exp 1 + 2)) ≤ max 6 (max (C + 2) (max (C + 9) (exp 1 + 2))) := le_max_right _ _
        linarith

set_option maxHeartbeats 3600000 in

theorem claim145_caseB_uniform_in_S
    (H : Section13HatLayers)
    {d Δ Θ : ℝ}
    (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1)
    (hd : 7 / (1 - Δ) < d) (hTheta : 1 ≤ Θ)
    (hH : Section13HatSourceContract H) :
    ∃ C1min CB : ℝ, 0 < C1min ∧ 0 < CB ∧
      ∀ S : BoundingSieve,
        Claim145CaseBClosed S H d Δ Θ C1min CB := by
  rcases proposition131iiUniformQuantitativeLower_of_source hH with
    ⟨C, M, _hC, hM3, hprop⟩
  have hβ : 0 < 1 - Δ := sub_pos.mpr hΔ1
  have hd7 : 7 < d := by
    have hfrac : 7 ≤ 7 / (1 - Δ) := by
      rw [le_div_iff₀ hβ]
      nlinarith
    exact hfrac.trans_lt hd
  have hd0 : 0 < d := by linarith
  let a : ℝ := 1 / d
  have ha : 0 < a := by dsimp [a]; positivity
  have ha1 : a ≤ 1 := by
    dsimp [a]
    have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1)
      (show (1 : ℝ) ≤ d by linarith)
    simpa using h
  have hdom0 := (isLittleO_log_rpow_rpow_atTop 2 ha).bound (show (0 : ℝ) < 1 / 2 by norm_num)
  have hdom : ∀ᶠ x : ℝ in atTop, 2 * (Real.log x) ^ 2 ≤ x ^ a := by
    filter_upwards [hdom0, eventually_ge_atTop (1 : ℝ)] with x hxdom hx1
    have hxpow : 0 ≤ x ^ a := Real.rpow_nonneg (by linarith) _
    rw [Real.rpow_two] at hxdom
    change |(Real.log x) ^ 2| ≤ 1 / 2 * |x ^ a| at hxdom
    rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg hxpow] at hxdom
    nlinarith
  obtain ⟨X, hX⟩ := eventually_atTop.1 hdom
  let r0 : ℝ := (C + 2 + Real.log 2) / (d - 4)
  let C_bound := |Real.log (1 + 1 / Real.log 2)| + 2 * |Real.log (Real.log 2)|
  let C_q0 := max 6 (max (C_bound + 2) (max (C_bound + 9) (Real.exp 1 + 2)))
  let C1min := max (Real.exp (max M (max (Real.exp r0) C_q0))) (max X (max 2 (Real.log 27)))
  have hC1min_pos : 0 < C1min := by
    dsimp [C1min]
    have : 0 < Real.exp (max M (max (Real.exp r0) C_q0)) := Real.exp_pos _
    exact this.trans_le (le_max_left _ _)
  refine ⟨C1min, 1, hC1min_pos, zero_lt_one, ?_⟩
  intro S C1 K N D s hC1min_C1 hK hlocal hD hs hC1_K_Theta hsigma
  have hDreal : (2 : ℝ) ≤ D := by exact_mod_cast hD
  have hD1 : 1 < D := by omega
  have hKpos : 0 < K := by linarith
  have hC145 : 0 ≤ (1 : ℝ) := zero_le_one
  have hDpos : 0 < (D : ℝ) := by linarith
  let D_real : ℝ := D
  let C145 : ℝ := 1
  let x : ℝ := Real.log D_real
  let q : ℝ := Real.log x
  let ell : ℝ := Real.log (Real.log (27 * D_real))
  let σ : ℝ := sourceSigma D_real d
  let L : ℝ := suzukiSourceL D_real K
  let u : ℝ := s / σ
  let b : ℝ := 1 + s ^ d / x

  have h_x_lower : C1min ≤ x := by
    have h_K_pow : 1 ≤ K ^ Θ := by
      have : (1:ℝ) ≤ K := by linarith
      exact Real.one_le_rpow this (by linarith)
    calc C1min ≤ C1min * 1 := by rw [mul_one]
      _ ≤ C1 * 1 := mul_le_mul_of_nonneg_right hC1min_C1 zero_le_one
      _ ≤ C1 * K ^ Θ := mul_le_mul_of_nonneg_left h_K_pow (hC1min_pos.le.trans hC1min_C1)
      _ ≤ x := hC1_K_Theta.le

  have hxX : X ≤ x := (le_max_left _ _).trans ((le_max_right _ _).trans h_x_lower)
  have hxrest : max 2 (Real.log 27) ≤ x := (le_max_right _ _).trans ((le_max_right _ _).trans h_x_lower)
  have hx2 : 2 ≤ x := (le_max_left 2 _).trans hxrest
  have hx27 : Real.log 27 ≤ x := (le_max_right 2 _).trans hxrest
  have hx : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith

  have hq_lower : max M (max (Real.exp r0) C_q0) ≤ q := by
    have h_exp : Real.exp (max M (max (Real.exp r0) C_q0)) ≤ x := (le_max_left _ _).trans h_x_lower
    exact (Real.le_log_iff_exp_le hx).mpr h_exp

  have hMq : M ≤ q := (le_max_left _ _).trans hq_lower
  have hqM : max M 0 ≤ q := max_le hMq (by linarith [hM3])

  have hlog27D : Real.log (27 * D_real) = Real.log 27 + x := by
    dsimp [x, D_real]
    have : (27:ℝ) ≠ 0 := by norm_num
    have : (D_real:ℝ) ≠ 0 := by positivity
    rw [Real.log_mul (by norm_num) (by positivity)]

  have hinnerLower : x ≤ Real.log (27 * D_real) := by
    rw [hlog27D]
    exact le_add_of_nonneg_left (Real.log_nonneg (by norm_num))

  have hq_ell : q ≤ ell := by
    dsimp [q, ell]
    exact Real.log_le_log hx hinnerLower

  have hq : 0 < q := by
    exact (Real.exp_pos r0).trans_le
      ((le_max_left (Real.exp r0) C_q0).trans
        ((le_max_right M (max (Real.exp r0) C_q0)).trans hq_lower))
  have hr0_q : Real.exp r0 ≤ q := (le_max_left _ _).trans ((le_max_right _ _).trans hq_lower)
  have hr : r0 ≤ Real.log q := (Real.le_log_iff_exp_le hq).mpr hr0_q


  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let B : ℝ := -Real.log (Real.log 2) + Real.log (1 + K / Real.log 2)
  let A : ℝ := (1 / Real.log 2) * (1 + K / Real.log 2)
  let Q : ℝ := 1 / A
  have hQ_pos : 0 < Q := by positivity
  have hApos : 0 < A := by
    dsimp [A]
    positivity
  let q0 : ℝ := max 6 (max (|B| + 2) (max (9 + |Real.log Q|) (Real.exp 1 + 2)))

  have hB_bound : |B| ≤ Real.log K +
      (|Real.log (1 + 1 / Real.log 2)| + 2 * |Real.log (Real.log 2)|) := by
    simpa [B, add_assoc] using abs_B_bound K hK
  have hlogQ_bound : |Real.log Q| ≤ Real.log K +
      (|Real.log (1 + 1 / Real.log 2)| + 2 * |Real.log (Real.log 2)|) := by
    have hdenpos : 0 < 1 + K / Real.log 2 := by positivity
    change |Real.log (1 / ((1 / Real.log 2) *
      (1 + K / Real.log 2)))| ≤ _
    rw [show (1 / ((1 / Real.log 2) * (1 + K / Real.log 2)) : ℝ) =
      Real.log 2 / (1 + K / Real.log 2) by
        field_simp [ne_of_gt hlog2, ne_of_gt hdenpos]]
    simpa [add_assoc] using abs_logQ_bound K hK
  have h_q0_bound : q0 ≤ Θ * Real.log K + C_q0 :=
    q0_bound K hK Θ hTheta hB_bound hlogQ_bound
  have h_Cq0_q : C_q0 ≤ q := (le_max_right (Real.exp r0) C_q0).trans ((le_max_right M (max (Real.exp r0) C_q0)).trans hq_lower)

  have hq_q0 : q0 ≤ q := by
    calc q0 ≤ Θ * Real.log K + C_q0 := h_q0_bound
      _ = Real.log (K ^ Θ) + C_q0 := by rw [Real.log_rpow (by linarith) Θ]
      _ ≤ Real.log (K ^ Θ) + Real.log C1 := by
        have : C_q0 ≤ Real.log C1min := by
          have h_exp : Real.exp C_q0 ≤ C1min := by
            calc Real.exp C_q0 ≤ Real.exp (max M (max (Real.exp r0) C_q0)) := Real.exp_le_exp.mpr ((le_max_right _ _).trans (le_max_right _ _))
              _ ≤ C1min := le_max_left _ _
          exact (Real.le_log_iff_exp_le hC1min_pos).mpr h_exp
        have : C_q0 ≤ Real.log C1 := this.trans (Real.log_le_log hC1min_pos hC1min_C1)
        linarith
      _ = Real.log (C1 * K ^ Θ) := by
        have hC1pos : 0 < C1 := hC1min_pos.trans_le hC1min_C1
        have hKpowpos : 0 < K ^ Θ := Real.rpow_pos_of_pos hKpos Θ
        rw [Real.log_mul (ne_of_gt hC1pos) (ne_of_gt hKpowpos)]
        ring
      _ ≤ Real.log x := by
        have hC1pos : 0 < C1 := hC1min_pos.trans_le hC1min_C1
        have hKpowpos : 0 < K ^ Θ := Real.rpow_pos_of_pos hKpos Θ
        exact Real.log_le_log (mul_pos hC1pos hKpowpos) hC1_K_Theta.le
      _ = q := rfl

  have hq4 : 4 ≤ q := by
    dsimp [q0] at hq_q0
    exact (show (4:ℝ) ≤ 6 by norm_num).trans ((le_max_left 6 _).trans hq_q0)
  have hqB : |B| + 2 ≤ q := (le_max_left _ _).trans ((le_max_right 6 _).trans hq_q0)
  have hqQ : 9 + |Real.log Q| ≤ q := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right 6 _).trans hq_q0))
  have hqe : Real.exp 1 + 2 ≤ q := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right 6 _).trans hq_q0))
  have hMq : M ≤ q := by
    dsimp [q, x]
    exact (le_max_left M 0).trans hqM
  have hr : r0 ≤ Real.log q := by simpa [r0, q, x] using hr
  have hlog27D : Real.log (27 * D_real) = Real.log 27 + x := by
    dsimp [x]
    rw [Real.log_mul (by norm_num : (27 : ℝ) ≠ 0) (ne_of_gt hDpos)]
  have hinnerLower : x ≤ Real.log (27 * D_real) := by
    rw [hlog27D]
    exact le_add_of_nonneg_left (Real.log_nonneg (by norm_num))
  have hinnerUpper : Real.log (27 * D_real) ≤ 2 * x := by
    rw [hlog27D]
    linarith
  have hinnerPos : 0 < Real.log (27 * D_real) := hx.trans_le hinnerLower
  have hellLower : q ≤ ell := by
    dsimp [q, ell]
    exact Real.log_le_log hx hinnerLower
  have hellUpper : ell ≤ 2 * q := by
    have h := Real.log_le_log hinnerPos hinnerUpper
    have hlog2leq : Real.log 2 ≤ q := by
      exact Real.strictMonoOn_log.monotoneOn (by norm_num) hx hx2
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (ne_of_gt hx)] at h
    dsimp [q] at hlog2leq
    dsimp [ell, q]
    linarith
  have hell : 0 < ell := hq.trans_le hellLower
  have hxa1 : 1 ≤ x ^ a := by
    simpa only [Real.one_rpow] using Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1)
      hx1 ha.le
  have hxale : x ^ a ≤ x := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx1 ha1
  have hσdef : σ = x ^ a * ell := by rfl
  have hσLower : x ^ a * q ≤ σ := by
    rw [hσdef]
    exact mul_le_mul_of_nonneg_left hellLower (Real.rpow_nonneg hx.le _)
  have hσUpper : σ ≤ 2 * x * q := by
    rw [hσdef]
    nlinarith [mul_le_mul hxale hellUpper hell.le hx.le]
  have hσ4 : 4 ≤ σ := by
    calc 4 ≤ q := hq4
      _ ≤ x ^ a * q := by nlinarith
      _ ≤ σ := hσLower
  have hσpos : 0 < σ := by linarith
  have hsigma : σ ≤ s := by simpa [σ] using hsigma
  have hs4 : 4 ≤ s := hσ4.trans hsigma
  have hspos : 0 < s := by linarith
  have hu1 : 1 ≤ u := by
    dsimp [u]
    exact (le_div_iff₀ hσpos).2 (by simpa using hsigma)
  have hupos : 0 < u := zero_lt_one.trans_le hu1
  have hsu : s = σ * u := by
    dsimp [u]
    field_simp [ne_of_gt hσpos]
  have hlogu0 : 0 ≤ Real.log u := Real.log_nonneg hu1
  have hlogu_le : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos hupos
  have hlogsSplit : Real.log s = Real.log σ + Real.log u := by
    rw [hsu, Real.log_mul (ne_of_gt hσpos) (ne_of_gt hupos)]
  have hLdef : L = q + B := by
    dsimp [L, q, x, B, suzukiSourceL]
    rw [Real.log_div (ne_of_gt hx) (ne_of_gt hlog2)]
    ring
  have hL : 1 ≤ L := by
    rw [hLdef]
    have hnegB : -|B| ≤ B := neg_abs_le B
    linarith
  have hLsq : L ≤ q ^ 2 := by
    rw [hLdef]
    have hBabs : B ≤ |B| := le_abs_self B
    nlinarith [sq_nonneg (q - 2)]
  have hdomx : 2 * q ^ 2 ≤ x ^ a := by
    simpa [q] using hX x hxX
  have habsorbσ : q ^ 2 + 9 * q + |Real.log Q| ≤ σ := by
    have htail : 9 * q + |Real.log Q| ≤ q ^ 2 := by
      have habs : 0 ≤ |Real.log Q| := abs_nonneg _
      nlinarith
    have hxa_le_σ : x ^ a ≤ σ := by
      calc x ^ a ≤ x ^ a * q := by nlinarith [Real.rpow_nonneg hx.le a]
        _ ≤ σ := hσLower
    linarith
  have hsourceσ : Real.exp 1 * L ≤ σ - 2 := by
    have hsigStrong : Real.exp 1 * q ^ 2 + 2 ≤ 2 * q ^ 3 := by
      have hepos := Real.exp_pos 1
      nlinarith [sq_nonneg q, mul_nonneg (sq_nonneg q) (sub_nonneg.mpr hqe)]
    have htwoq3 : 2 * q ^ 3 ≤ σ := by
      have hmul := mul_le_mul_of_nonneg_right hdomx hq.le
      calc
        2 * q ^ 3 = (2 * q ^ 2) * q := by ring
        _ ≤ x ^ a * q := hmul
        _ ≤ σ := hσLower
    nlinarith [mul_le_mul_of_nonneg_left hLsq (Real.exp_pos 1).le]
  have hsource : Real.exp 1 * L ≤ s - 2 := by linarith
  have hlogsσ : Real.log σ ≤ 3 * q := by
    have hboundpos : 0 < 2 * x * q := by positivity
    have h := Real.log_le_log hσpos hσUpper
    rw [Real.log_mul (by positivity : (2 * x : ℝ) ≠ 0) (ne_of_gt hq),
      Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (ne_of_gt hx)] at h
    have hlog2le : Real.log 2 ≤ q := by
      exact Real.strictMonoOn_log.monotoneOn (by norm_num) hx hx2
    have hlogqle : Real.log q ≤ q := (Real.log_le_sub_one_of_pos hq).trans (by linarith)
    dsimp [q] at hlog2le
    linarith
  have hloglog3σ : Real.log (Real.log (3 * σ)) ≤ 2 * Real.log q := by
    have h3σ : 0 < 3 * σ := by positivity
    have h6xq : 3 * σ ≤ 6 * x * q := by nlinarith [hσUpper]
    have h6pos : 0 < 6 * x * q := by positivity
    have hlogfirst := Real.log_le_log h3σ h6xq
    rw [Real.log_mul (by positivity : (6 * x : ℝ) ≠ 0) (ne_of_gt hq),
      Real.log_mul (by norm_num : (6 : ℝ) ≠ 0) (ne_of_gt hx)] at hlogfirst
    have hlog6le : Real.log 6 ≤ q := by
      have hq6 : (6 : ℝ) ≤ q := by
        dsimp [q, x]
        exact (le_max_left _ _).trans hq_q0
      exact (Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 6)).trans (by linarith)
    have hlogqle : Real.log q ≤ q := (Real.log_le_sub_one_of_pos hq).trans (by linarith)
    have hinner : Real.log (3 * σ) ≤ 3 * q := by
      dsimp [q] at hlog6le
      linarith
    have hinnerpos : 0 < Real.log (3 * σ) := Real.log_pos (by nlinarith [hσ4])
    have h3qpos : 0 < 3 * q := by positivity
    have hsecond := Real.log_le_log hinnerpos hinner
    have hlog3le : Real.log 3 ≤ Real.log q :=
      Real.strictMonoOn_log.monotoneOn (by norm_num) hq (by linarith : (3 : ℝ) ≤ q)
    rw [Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) (ne_of_gt hq)] at hsecond
    linarith
  have hlogL : Real.log L ≤ 2 * Real.log q := by
    have hq2pos : 0 < q ^ 2 := sq_pos_of_pos hq
    have h := Real.log_le_log (by linarith : 0 < L) hLsq
    rw [Real.log_pow] at h
    simpa using h
  have hconst : C + 2 + Real.log 2 ≤ (d - 4) * Real.log q := by
    have hd4 : 0 < d - 4 := by linarith
    have ht := mul_le_mul_of_nonneg_left hr hd4.le
    dsimp [r0] at ht
    field_simp [ne_of_gt hd4] at ht
    linarith
  have habsorb : L + 2 * Real.log s + 3 * q + |Real.log Q| ≤ s := by
    have hbase : L + 2 * Real.log σ + 3 * q + |Real.log Q| ≤ σ := by
      linarith [hLsq, hlogsσ, habsorbσ]
    rw [hlogsSplit]
    have hlogtransport : 2 * Real.log u ≤ 2 * (u - 1) :=
      mul_le_mul_of_nonneg_left hlogu_le (by norm_num)
    have hscale : 2 * (u - 1) ≤ σ * (u - 1) :=
      mul_le_mul_of_nonneg_right (by linarith : (2 : ℝ) ≤ σ)
        (sub_nonneg.mpr hu1)
    have htransport : 2 * Real.log u ≤ s - σ := by
      calc
        2 * Real.log u ≤ 2 * (u - 1) := hlogtransport
        _ ≤ σ * (u - 1) := hscale
        _ = s - σ := by rw [hsu]; ring
    linarith
  have hqσ : q ≤ σ := by
    have hm := mul_le_mul_of_nonneg_right hxa1 hq.le
    have hm' : q ≤ x ^ a * q := by simpa [mul_comm] using hm
    exact hm'.trans hσLower
  have hAlog : 1 ≤ Real.log (3 * σ) := by
    apply (Real.le_log_iff_exp_le (by positivity : 0 < 3 * σ)).2
    calc
      Real.exp 1 ≤ q := by linarith [hqe]
      _ ≤ σ := hqσ
      _ ≤ 3 * σ := by linarith [hσpos]
  have hlog3s_mul : Real.log (3 * s) =
      Real.log (3 * σ) + Real.log u := by
    rw [hsu]
    rw [show 3 * (σ * u) = (3 * σ) * u by ring,
      Real.log_mul (by positivity : (3 * σ : ℝ) ≠ 0) (ne_of_gt hupos)]
  have hlog3s_le : Real.log (3 * s) ≤ u * Real.log (3 * σ) := by
    rw [hlog3s_mul]
    calc
      Real.log (3 * σ) + Real.log u ≤ Real.log (3 * σ) + (u - 1) :=
        by simpa [add_comm] using add_le_add_left hlogu_le (Real.log (3 * σ))
      _ ≤ Real.log (3 * σ) + (u - 1) * Real.log (3 * σ) := by
        have hm := mul_le_mul_of_nonneg_left hAlog (sub_nonneg.mpr hu1)
        simpa using hm
      _ = u * Real.log (3 * σ) := by ring
  have hloglog3s :
      Real.log (Real.log (3 * s)) ≤ 2 * Real.log q + Real.log u := by
    have hleftpos : 0 < Real.log (3 * s) := Real.log_pos (by nlinarith [hs4])
    have hrightpos : 0 < u * Real.log (3 * σ) := mul_pos hupos (lt_of_lt_of_le zero_lt_one hAlog)
    have hh := Real.log_le_log hleftpos hlog3s_le
    rw [Real.log_mul (ne_of_gt hupos)
      (ne_of_gt (lt_of_lt_of_le zero_lt_one hAlog))] at hh
    linarith
  have hσPow : σ ^ d = x * ell ^ d := by
    rw [hσdef, Real.mul_rpow (Real.rpow_nonneg hx.le _) hell.le]
    have hxad : (x ^ a) ^ d = x := by
      rw [← Real.rpow_mul hx.le]
      have : a * d = 1 := by dsimp [a]; field_simp
      rw [this, Real.rpow_one]
    rw [hxad]
  have hsPow : s ^ d = u ^ d * (x * ell ^ d) := by
    rw [hsu, Real.mul_rpow hσpos.le hupos.le, hσPow]
    ring
  have hquot : s ^ d / x = u ^ d * ell ^ d := by
    rw [hsPow]
    field_simp [ne_of_gt hx]
  have hbpos : 0 < b := by
    dsimp [b]
    have : 0 ≤ s ^ d / x := div_nonneg (Real.rpow_nonneg hspos.le _) hx.le
    linarith
  have hblog : d * Real.log q + d * Real.log u ≤ Real.log b := by
    have hqpow : q ^ d ≤ ell ^ d := Real.rpow_le_rpow hq.le hellLower hd0.le
    have hupow : 0 ≤ u ^ d := Real.rpow_nonneg hupos.le _
    have hy_le : u ^ d * q ^ d ≤ b := by
      dsimp [b]
      rw [hquot]
      calc
        u ^ d * q ^ d ≤ u ^ d * ell ^ d :=
          mul_le_mul_of_nonneg_left hqpow hupow
        _ ≤ 1 + u ^ d * ell ^ d := le_add_of_nonneg_left zero_le_one
    have hypos : 0 < u ^ d * q ^ d := mul_pos (Real.rpow_pos_of_pos hupos _)
      (Real.rpow_pos_of_pos hq _)
    have hh := Real.log_le_log hypos hy_le
    rw [Real.log_mul (ne_of_gt (Real.rpow_pos_of_pos hupos _))
      (ne_of_gt (Real.rpow_pos_of_pos hq _)),
      Real.log_rpow hupos d, Real.log_rpow hq d] at hh
    linarith
  have hgap : Real.log L + Real.log (Real.log (3 * s)) + C + 2 + Real.log 2 ≤
      Real.log b := by
    have hmid : Real.log L + Real.log (Real.log (3 * s)) + C + 2 + Real.log 2 ≤
        d * Real.log q + d * Real.log u := by
      have hlogu_d : Real.log u ≤ d * Real.log u := by
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) ≤ d) hlogu0
      calc
        Real.log L + Real.log (Real.log (3 * s)) + C + 2 + Real.log 2 =
            (Real.log L + Real.log (Real.log (3 * s))) +
              (C + 2 + Real.log 2) := by ring
        _ ≤ (2 * Real.log q + (2 * Real.log q + Real.log u)) +
              ((d - 4) * Real.log q) := by
          exact add_le_add (add_le_add hlogL hloglog3s) hconst
        _ = d * Real.log q + Real.log u := by ring
        _ ≤ d * Real.log q + d * Real.log u := by
          exact add_le_add (le_refl (d * Real.log q)) hlogu_d
    exact hmid.trans hblog
  have hcore := claim145_caseB_scalar_exponent_comparison hx hq hL hs4 hQ_pos rfl
    habsorb hgap
  have hVedge := claim14_5VProduct_lower_of_localProduct
    (S := S) (D := D_real) (K := K) hDreal hlocal
  have hAform : (Real.log D_real / Real.log 2) * (1 + K / Real.log 2) = A * x := by
    dsimp [A, x]
    ring
  rw [hAform] at hVedge
  have hpowDelta : x ^ (-1 : ℝ) ≤ x ^ (-Δ) := by
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hpref : Q / x ^ 3 ≤
      C145 * (claim14_5VProduct S D_real *
        (Real.exp (Real.sqrt K) / x)) * x ^ (-Δ) := by
    have hnonneg : 0 ≤ Q / x ^ 3 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hVedge hnonneg
    have hVpos : 0 < claim14_5VProduct S D_real := by
      unfold claim14_5VProduct
      apply Finset.prod_pos
      intro p hp
      have hpS : p ∈ S.prodPrimes.primeFactors := (Finset.mem_filter.mp hp).1
      have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hpS
      have hpdiv : p ∣ S.prodPrimes := (Nat.mem_primeFactors.mp hpS).2.1
      exact sub_pos.mpr (S.nu_lt_one_of_prime p hpprime hpdiv)
    calc
      Q / x ^ 3 ≤ (claim14_5VProduct S D_real * (A * x)) * (Q / x ^ 3) := by
        simpa [mul_comm, mul_left_comm, mul_assoc] using hmul
      _ = C145 * (claim14_5VProduct S D_real * (1 / x)) *
          x ^ (-1 : ℝ) := by
            dsimp [Q, C145]
            rw [Real.rpow_neg_one]
            field_simp [ne_of_gt hx, ne_of_gt hApos]
      _ ≤ C145 * (claim14_5VProduct S D_real * (Real.exp (Real.sqrt K) / x)) *
          x ^ (-1 : ℝ) := by
            have hexpK : 1 ≤ Real.exp (Real.sqrt K) :=
              Real.one_le_exp (Real.sqrt_nonneg K)
            gcongr
      _ ≤ C145 * (claim14_5VProduct S D_real * (Real.exp (Real.sqrt K) / x)) *
          x ^ (-Δ) := by gcongr
  have hscalarCore :
      Real.exp (L + (s - 2) * (1 + Real.log L - Real.log (s - 2))) ≤
        C145 * (claim14_5VProduct S D_real * (Real.exp (Real.sqrt K) / x)) *
          x ^ (-Δ) *
          Real.exp (s * Real.log b - s * Real.log s -
            s * Real.log (Real.log (3 * s)) - C * s) := by
    exact hcore.trans (mul_le_mul_of_nonneg_right hpref (Real.exp_pos _).le)
  have hprofile :
      b ^ s * proposition131iiLowerProfile C s =
        Real.exp (s * Real.log b - s * Real.log s -
          s * Real.log (Real.log (3 * s)) - C * s) := by
    unfold proposition131iiLowerProfile
    rw [Real.rpow_def_of_pos hbpos, ← Real.exp_add]
    congr 1
    ring
  have h_cond1 : 0 < σ := hσpos
  have h_cond2 : M ≤ s := hMq.trans (hqσ.trans hsigma)
  have h_cond3 : Real.exp 1 * suzukiSourceL D_real K ≤ s - 2 := hsource
  have h_cond4 : Real.exp (suzukiSourceL D_real K + (s - 2) * (1 + Real.log (suzukiSourceL D_real K) - Real.log (s - 2))) ≤ 1 * (claim14_5VProduct S D_real * (Real.exp (Real.sqrt K) / (Real.log D_real * σ)) * ((1 + s ^ d / Real.log D_real) ^ s * s * proposition131iiLowerProfile C s) * (Real.log D_real) ^ (-Δ)) := by
    rw [← hprofile] at hscalarCore
    have hVnonneg : 0 ≤ claim14_5VProduct S D_real := by
      unfold claim14_5VProduct
      apply Finset.prod_nonneg
      intro p hp
      have hpS : p ∈ S.prodPrimes.primeFactors := (Finset.mem_filter.mp hp).1
      have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hpS
      have hpdiv : p ∣ S.prodPrimes := (Nat.mem_primeFactors.mp hpS).2.1
      exact sub_nonneg.mpr (S.nu_lt_one_of_prime p hpprime hpdiv).le
    have hprofnonneg : 0 ≤ proposition131iiLowerProfile C s := by
      unfold proposition131iiLowerProfile
      exact (Real.exp_pos _).le
    have hbpow : 0 ≤ b ^ s := Real.rpow_nonneg hbpos.le _
    have holdnonneg : 0 ≤
        C145 * (claim14_5VProduct S D_real * (Real.exp (Real.sqrt K) / x)) *
          x ^ (-Δ) * (b ^ s * proposition131iiLowerProfile C s) := by
      positivity
    have hratio : 1 ≤ s / σ := by
      apply (le_div_iff₀ hσpos).2
      simpa using hsigma
    have hlift :
        C145 * (claim14_5VProduct S D_real * (Real.exp (Real.sqrt K) / x)) *
            x ^ (-Δ) * (b ^ s * proposition131iiLowerProfile C s) ≤
          C145 * (claim14_5VProduct S D_real *
            (Real.exp (Real.sqrt K) / (x * σ))) *
            (b ^ s * s * proposition131iiLowerProfile C s) * x ^ (-Δ) := by
      calc
        _ = (C145 * (claim14_5VProduct S D_real * (Real.exp (Real.sqrt K) / x)) *
            x ^ (-Δ) * (b ^ s * proposition131iiLowerProfile C s)) * 1 := by ring
        _ ≤ (C145 * (claim14_5VProduct S D_real * (Real.exp (Real.sqrt K) / x)) *
            x ^ (-Δ) * (b ^ s * proposition131iiLowerProfile C s)) * (s / σ) :=
          mul_le_mul_of_nonneg_left hratio holdnonneg
        _ = _ := by field_simp [ne_of_gt hx, ne_of_gt hσpos]
    have hdesired := hscalarCore.trans hlift
    simpa only [σ, L, b, x, mul_assoc] using hdesired
  exact suzukiLemma14_3_le_claim145Scale_of_scalar_at S H hlocal hD h_cond1 hs h_cond2 hKpos hC145 hprop h_cond3 h_cond4

end MathlibNt.SieveTheory

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma144Sigma0CaseBUniform

open scoped Classical BigOperators

open Finset

namespace MathlibNt.SieveTheory

open SwitchingPrinciple

open SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 1600000 in

theorem suzukiSigmaZero_eq_actualT_sourceSigma_strict
    (S : BoundingSieve) {N D z : ℕ} {d : ℝ}
    (hN : 2 ≤ N)
    (hz : (D : ℝ) ^ (1 / sourceSigma (D : ℝ) d) ≤ (z : ℝ))
    (hOddCarrier : Odd N → ∀ p < ⌈(D : ℝ) ^
      (1 / sourceSigma (D : ℝ) d)⌉₊, p ^ 3 < D) :
    suzukiSigmaZero S N D z
        ((D : ℝ) ^ (1 / sourceSigma (D : ℝ) d)) =
      suzukiActualT S N D
        ⌈(D : ℝ) ^ (1 / sourceSigma (D : ℝ) d)⌉₊ := by
  classical
  let a : ℝ := (D : ℝ) ^ (1 / sourceSigma (D : ℝ) d)
  let za : ℕ := ⌈a⌉₊
  have hcarrier :
      (suzukiSupportedBelow S z).filter (fun p : ℕ => (p : ℝ) < a) =
        suzukiSupportedBelow S za := by
    ext p
    simp only [suzukiSupportedBelow, Finset.mem_filter, za, Nat.lt_ceil]
    constructor
    · rintro ⟨⟨hpP, _⟩, hpa⟩
      exact ⟨hpP, hpa⟩
    · rintro ⟨hpP, hpa⟩
      have hpzR : (p : ℝ) < (z : ℝ) := hpa.trans_le (by simpa [a] using hz)
      have hpz : p < z := by exact_mod_cast hpzR
      exact ⟨⟨hpP, hpz⟩, hpa⟩
  have hrec := suzukiActualT_caseI_recurrence_strict
    (S := S) (N := N) (D := D) (z := za) hN (by
      intro hodd p hp
      exact hOddCarrier hodd p (by simpa [za, a] using hp))
  unfold suzukiSigmaZero
  change (∑ p ∈ (suzukiSupportedBelow S z).filter
      (fun p : ℕ => (p : ℝ) < a),
      S.nu p * suzukiActualT S (N - 1) (D ⌈/⌉ p) p) = _
  rw [hcarrier]
  exact hrec.symm

set_option maxHeartbeats 1600000 in

theorem claim145_caseB_sigmaZero_uniform_strict_in_S
    (H : Section13HatLayers)
    {d Δ Θ : ℝ}
    (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1)
    (hd : 7 / (1 - Δ) < d) (hTheta : 1 ≤ Θ)
    (hH : Section13HatSourceContract H) :
    ∃ C1min CB : ℝ, 0 < C1min ∧ 0 < CB ∧
      ∀ S : BoundingSieve, ∀ (C1 C K : ℝ) (N D z : ℕ),
        C1min ≤ C1 → CB ≤ C → 2 ≤ K →
        HasDimensionOneLocalProductBound S K → 2 ≤ D →
        C1 * K ^ Θ < Real.log (D : ℝ) → 2 ≤ N →
        (D : ℝ) ^ (1 / sourceSigma (D : ℝ) d) ≤ (z : ℝ) →
        suzukiSigmaZero S N D z
            ((D : ℝ) ^ (1 / sourceSigma (D : ℝ) d)) ≤
          (CB / C) * (C * claim14_5Scale S H N (D : ℝ) d Δ
            (sourceSigma (D : ℝ) d) K (sourceSigma (D : ℝ) d)) := by
  obtain ⟨C1B, CB, hC1B, hCB, hcaseB⟩ :=
    claim145_caseB_uniform_in_S H hΔ0 hΔ1 hd hTheta hH
  obtain ⟨D3, hD3, hsigma3⟩ :=
    exists_sourceSigma_three_threshold d (by
      have hden : 0 < 1 - Δ := sub_pos.mpr hΔ1
      have hfrac : 0 < 7 / (1 - Δ) := div_pos (by norm_num) hden
      linarith)
  let C1min : ℝ := max C1B (Real.log D3)
  have hC1min : 0 < C1min := hC1B.trans_le (le_max_left _ _)
  refine ⟨C1min, CB, hC1min, hCB, ?_⟩
  intro S C1 C K N D z hC1 hCBC hK hlocal hD hlarge hN hz
  have hC1B' : C1B ≤ C1 := (le_max_left _ _).trans hC1
  have hlogD3 : Real.log D3 ≤ Real.log (D : ℝ) := by
    calc
      Real.log D3 ≤ C1min := le_max_right _ _
      _ ≤ C1 := hC1
      _ ≤ C1 * K ^ Θ := by
        have hC10 : 0 ≤ C1 := hC1min.le.trans hC1
        have hKpow : 1 ≤ K ^ Θ :=
          Real.one_le_rpow (by linarith) (by linarith)
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hKpow hC10
      _ ≤ Real.log (D : ℝ) := hlarge.le
  have hD3D : D3 ≤ (D : ℝ) := by
    have hexp := Real.exp_le_exp.mpr hlogD3
    rw [Real.exp_log (by linarith : 0 < D3),
      Real.exp_log (by positivity : 0 < (D : ℝ))] at hexp
    exact hexp
  have hσ3 : 3 ≤ sourceSigma (D : ℝ) d := hsigma3 _ hD3D
  have hendpoint : ActualClaim145BoundAt S H N D d Δ K
      (sourceSigma (D : ℝ) d) CB :=
    hcaseB S C1 K N D (sourceSigma (D : ℝ) d)
      hC1B' hK hlocal hD (by linarith [hσ3]) hlarge le_rfl
  have hDpos : 0 < D := by omega
  have hEq := suzukiSigmaZero_eq_actualT_sourceSigma_strict
    (S := S) (N := N) (D := D) (z := z) (d := d) hN hz (by
      intro _ p hp
      exact cube_lt_of_lt_natCeil_rpow hDpos hσ3 rfl hp)
  rw [hEq]
  unfold ActualClaim145BoundAt at hendpoint
  have hCpos : 0 < C := hCB.trans_le hCBC
  calc
    suzukiActualT S N D ⌈(D : ℝ) ^
          (1 / sourceSigma (D : ℝ) d)⌉₊ ≤
        CB * claim14_5Scale S H N (D : ℝ) d Δ
          (sourceSigma (D : ℝ) d) K (sourceSigma (D : ℝ) d) := hendpoint
    _ = (CB / C) * (C * claim14_5Scale S H N (D : ℝ) d Δ
          (sourceSigma (D : ℝ) d) K (sourceSigma (D : ℝ) d)) := by
      field_simp [ne_of_gt hCpos]

set_option maxHeartbeats 1600000 in

theorem claim145_caseB_sigmaZero_uniform_even_in_S
    (H : Section13HatLayers)
    {d Δ Θ : ℝ}
    (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1)
    (hd : 7 / (1 - Δ) < d) (hTheta : 1 ≤ Θ)
    (hH : Section13HatSourceContract H) :
    ∃ C1min CB : ℝ, 0 < C1min ∧ 0 < CB ∧
      ∀ S : BoundingSieve, ∀ (C1 C K : ℝ) (N D z : ℕ),
        C1min ≤ C1 → CB ≤ C → 2 ≤ K →
        HasDimensionOneLocalProductBound S K → 2 ≤ D →
        C1 * K ^ Θ < Real.log (D : ℝ) → Even N → 2 ≤ N →
        (D : ℝ) ^ (1 / sourceSigma (D : ℝ) d) ≤ (z : ℝ) →
        suzukiSigmaZero S N D z
            ((D : ℝ) ^ (1 / sourceSigma (D : ℝ) d)) ≤
          (CB / C) * (C * claim14_5Scale S H N (D : ℝ) d Δ
            (sourceSigma (D : ℝ) d) K (sourceSigma (D : ℝ) d)) := by
  obtain ⟨C1min, CB, hC1min, hCB, hstrict⟩ :=
    claim145_caseB_sigmaZero_uniform_strict_in_S H hΔ0 hΔ1 hd hTheta hH
  refine ⟨C1min, CB, hC1min, hCB, ?_⟩
  intro S C1 C K N D z hC1 hCBC hK hlocal hD hlarge _hEven hN hz
  exact hstrict S C1 C K N D z hC1 hCBC hK hlocal hD hlarge hN hz

end MathlibNt.SieveTheory

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma144CaseIIBaseOneSameC

open scoped Classical BigOperators Interval

open Filter Finset MeasureTheory Set Topology

namespace MathlibNt.SieveTheory

open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers

open SwitchingPrinciple.SuzukiLemma144Equation1410

open SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 1200000 in

theorem finiteSourceLayer_one_eq_lowStrip {s : ℝ} (hs3 : s ≤ 3) :
    finiteSourceLayer 1 2 1 s = (3 - s) / s := by
  simp [finiteSourceLayer, suzukiLayer, baseLower, dPowDensity,
    intervalIntegral.integral_const]
  norm_num at hs3 ⊢
  rw [min_eq_left hs3]
  rw [div_eq_mul_inv, mul_comm]

set_option maxHeartbeats 1200000 in

theorem section13Hat_plus_initial_lowStrip
    {H : Section13HatLayers} (hH : Section13HatContract H 2)
    {s : ℝ} (hs : 0 < s) (hs3 : s ≤ 3) :
    H.Tplus s = 1 / s ^ 2 := by
  have hi := hH.initial_plus s hs (by norm_num at hs3 ⊢; exact hs3)
  simp only [weightedHat, Section13HatLayers.T] at hi
  norm_num at hi
  apply (mul_left_cancel₀ (sq_pos_of_pos hs).ne')
  calc
    s ^ 2 * H.Tplus s = 1 := hi
    _ = s ^ 2 * (1 / s ^ 2) := by field_simp

set_option maxHeartbeats 1200000 in

theorem one_div_le_errorEnvelope_one_lowStrip
    {H : Section13HatLayers} (hH : Section13HatContract H 2)
    {D d s : ℝ} (hD : 1 < D) (hs : 0 < s) (hs3 : s ≤ 3) :
    1 / s ≤ errorEnvelope H 1 D d s := by
  have hlog : 0 < Real.log D := Real.log_pos hD
  have hbase : 1 ≤ 1 + s ^ d / Real.log D := by
    have hp : 0 ≤ s ^ d / Real.log D :=
      div_nonneg (Real.rpow_nonneg hs.le _) hlog.le
    linarith
  have hrpow : 1 ≤ (1 + s ^ d / Real.log D) ^ s := by
    simpa only [Real.one_rpow] using
      Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1) hbase hs.le
  rw [errorEnvelope_odd (by decide : Odd 1),
    section13Hat_plus_initial_lowStrip hH hs hs3]
  calc
    1 / s = 1 * (1 / s) := by ring
    _ ≤ (1 + s ^ d / Real.log D) ^ s * (1 / s) :=
      mul_le_mul_of_nonneg_right hrpow (by positivity)
    _ = (1 + s ^ d / Real.log D) ^ s * s * (1 / s ^ 2) := by
      field_simp [hs.ne']

set_option maxHeartbeats 1200000 in

theorem suzukiVProduct_nonneg (S : BoundingSieve) (x : ℝ) :
    0 ≤ suzukiVProduct S x := by
  exact (suzukiVProduct_pos S x).le

end MathlibNt.SieveTheory

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma144EndpointSourceBoundsFinal

open scoped Classical BigOperators Interval

open Filter Finset MeasureTheory Set Topology

namespace MathlibNt.SieveTheory

open SuzukiFiniteContinuousLayers SwitchingPrinciple

open SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 2000000 in

private lemma wu379_endpoint_sigma11_front_rearrange
    (V K F logD σ : ℝ) (hlogD : 0 < logD) (hσ : 0 < σ) :
    V * (6 * K ^ 2 * F / (logD / σ)) =
      6 * V * (K ^ 2 * σ / logD) * F := by
  field_simp [ne_of_gt hlogD, ne_of_gt hσ]

set_option maxHeartbeats 2000000 in

private lemma wu379_endpoint_sigma11_collect
    (V K L R σ logσ E0 logD : ℝ) :
    6 * V * (K ^ 2 * σ / logD) *
        (L * R * (σ * logσ) * E0) =
      6 * L * R * V * E0 * (K ^ 2 * σ ^ 2 * logσ / logD) := by
  ring

set_option maxHeartbeats 2000000 in

private lemma wu379_endpoint_sigma11_budget_identity
    (L R C E V E0 logPow logLog σ : ℝ)
    (hC : 0 < C) (hE : 0 < E) (hLogLog : 0 < logLog)
    (hσ : 0 < σ) :
    6 * L * R * V * E0 * (logPow / (logLog * σ)) =
      (6 * L * R / (C * E)) *
        (C * E * V * logPow * E0 / (logLog * σ)) := by
  field_simp [ne_of_gt hC, ne_of_gt hE, ne_of_gt hLogLog, ne_of_gt hσ]

set_option maxHeartbeats 2000000 in

private lemma wu379_endpoint_sigma11_normalization
    (K σ logσ logD logLog Δ : ℝ)
    (hlog : 0 < logD) (hll : 0 < logLog) (hσ : 0 < σ)
    (hscalar : K ^ 2 * σ ^ 3 * logσ * logLog ≤ logD ^ (1 - Δ))
    (hpowe : logD ^ (-Δ) * logD = logD ^ (1 - Δ)) :
    K ^ 2 * σ ^ 2 * logσ / logD ≤
      logD ^ (-Δ) / (logLog * σ) := by
  apply (div_le_div_iff₀ hlog (mul_pos hll hσ)).2
  calc
    K ^ 2 * σ ^ 2 * logσ * (logLog * σ) =
      K ^ 2 * σ ^ 3 * logσ * logLog := by ring
    _ ≤ logD ^ (1 - Δ) := hscalar
    _ = logD ^ (-Δ) * logD := hpowe.symm

set_option maxHeartbeats 2000000 in

private lemma wu379_endpoint_sigma11_core
    (V K F logD σ L R logσ E0 logPow logLog C E : ℝ)
    (hlog : 0 < logD) (hσ : 0 < σ) (hC : 0 < C)
    (hE : 0 < E) (hll : 0 < logLog)
    (hV : 0 ≤ V) (hL : 0 ≤ L) (hR : 0 ≤ R) (hE0 : 0 ≤ E0)
    (htransport : F ≤ L * R * (σ * logσ) * E0)
    (hnorm : K ^ 2 * σ ^ 2 * logσ / logD ≤
      logPow / (logLog * σ)) :
    V * (6 * K ^ 2 * F / (logD / σ)) ≤
      (6 * L * R / (C * E)) *
        (C * E * V * logPow * E0 / (logLog * σ)) := by
  calc
    V * (6 * K ^ 2 * F / (logD / σ)) =
      6 * V * (K ^ 2 * σ / logD) * F :=
        wu379_endpoint_sigma11_front_rearrange _ _ _ _ _ hlog hσ
    _ ≤ 6 * V * (K ^ 2 * σ / logD) *
        (L * R * (σ * logσ) * E0) := by gcongr
    _ = 6 * L * R * V * E0 *
        (K ^ 2 * σ ^ 2 * logσ / logD) :=
          wu379_endpoint_sigma11_collect _ _ _ _ _ _ _ _
    _ ≤ 6 * L * R * V * E0 * (logPow / (logLog * σ)) := by gcongr
    _ = (6 * L * R / (C * E)) *
        (C * E * V * logPow * E0 / (logLog * σ)) :=
          wu379_endpoint_sigma11_budget_identity _ _ _ _ _ _ _ _ _ hC hE hll hσ

set_option maxHeartbeats 2000000 in

private theorem wu379_endpoint_sigma11_bound
    (S : BoundingSieve) (H : Section13HatLayers) (C K d Δ L R : ℝ)
    (N D : ℕ) (s : ℝ)
    (hC : 0 < C) (hD : 0 < (D : ℝ))
    (hlog : 0 < Real.log (D : ℝ))
    (hll : 0 < Real.log (Real.log (D : ℝ)))
    (hσ0 : 0 < sourceSigma (D : ℝ) d)
    (hL : 0 ≤ L) (hR : 0 ≤ R)
    (hE0 : 0 ≤ errorEnvelope H N (D : ℝ) d s)
    (htransport : finiteSourceLayer 1 2 (N - 1) (s - 1) ≤
      L * R * (sourceSigma (D : ℝ) d *
        Real.log (Real.exp 1 * sourceSigma (D : ℝ) d)) *
          errorEnvelope H N (D : ℝ) d s)
    (hscalarMul : K ^ 2 * sourceSigma (D : ℝ) d ^ 3 *
      Real.log (Real.exp 1 * sourceSigma (D : ℝ) d) *
        Real.log (Real.log (D : ℝ)) ≤ (Real.log (D : ℝ)) ^ (1 - Δ))
    (hpowe : (Real.log (D : ℝ)) ^ (-Δ) * Real.log (D : ℝ) =
      (Real.log (D : ℝ)) ^ (1 - Δ)) :
    caseI1423Sigma11Endpoint S N D ⌈(D : ℝ) ^ (1 / s)⌉₊ K s
        (sourceSigma (D : ℝ) d) ≤
      (6 * L * R / (C * Real.exp √K)) *
        caseI1423RemainderUnit
          (sigma12InheritedBudget S H N D ⌈(D : ℝ) ^ (1 / s)⌉₊ C K d Δ s)
          (D : ℝ) (sourceSigma (D : ℝ) d) := by
  unfold caseI1423Sigma11Endpoint caseI1423RemainderUnit sigma12InheritedBudget
  rw [log_rpow_one_div_sourceSigma (D := (D : ℝ)) (d := d) hD]
  have hnorm : K ^ 2 * sourceSigma (D : ℝ) d ^ 2 *
      Real.log (Real.exp 1 * sourceSigma (D : ℝ) d) / Real.log (D : ℝ) ≤
      (Real.log (D : ℝ)) ^ (-Δ) /
        (Real.log (Real.log (D : ℝ)) * sourceSigma (D : ℝ) d) := by
    exact wu379_endpoint_sigma11_normalization _ _ _ _ _ _ hlog hll hσ0
      hscalarMul hpowe
  exact wu379_endpoint_sigma11_core _ _ _ _ _ _ _ _ _ _ _ _ _
    hlog hσ0 hC (Real.exp_pos _) hll
    (suzukiVProduct_pos S (⌈(D : ℝ) ^ (1 / s)⌉₊ : ℝ)).le
    hL hR hE0 htransport hnorm

end MathlibNt.SieveTheory

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma144BaseFullUniform

open scoped Classical BigOperators Interval

open Filter Finset MeasureTheory Set Topology

namespace MathlibNt.SieveTheory

open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers

open SwitchingPrinciple.SuzukiLemma144Equation1410

open SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 1200000 in

theorem finiteSourceLayer_one_eq_zero_of_three_le
    {s : ℝ} (hs3 : 3 ≤ s) :
    finiteSourceLayer 1 2 1 s = 0 := by
  simp [finiteSourceLayer, suzukiLayer, baseLower, dPowDensity,
    intervalIntegral.integral_const]
  norm_num at hs3 ⊢
  rw [min_eq_right hs3]
  ring
  exact Or.inr trivial

set_option maxHeartbeats 1200000 in

theorem suzukiActualT_one_natCeil_eq_zero_of_three_lt
    (S : BoundingSieve) {D : ℕ} {s : ℝ}
    (hD : 1 ≤ D) (hs3 : 3 < s) :
    suzukiActualT S 1 D ⌈(D : ℝ) ^ (1 / s)⌉₊ = 0 := by
  rw [suzukiActualT_one]
  apply suzukiSourceV_one_eq_zero_of_cube_lt_below
  intro p hp
  have hDreal : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hs0 : 0 < (3 : ℝ) := by norm_num
  have hcut : (D : ℝ) ^ (1 / s) ≤ (D : ℝ) ^ (1 / 3 : ℝ) :=
    rpow_one_div_mono_of_le hDreal hs0 hs3.le
  have hroot0 : 0 < (D : ℝ) ^ (1 / s) := by positivity
  have hpRoot : (p : ℝ) < (D : ℝ) ^ (1 / s) := by
    rw [← Nat.lt_ceil]
    exact hp
  have hpCubeRoot : (p : ℝ) < (D : ℝ) ^ (1 / 3 : ℝ) :=
    hpRoot.trans_le hcut
  by_cases hp0 : p = 0
  · subst p
    simp
    omega
  have hpReal0 : 0 < (p : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hp0)
  have hDpos : 0 < (D : ℝ) := lt_of_lt_of_le zero_lt_one hDreal
  have hr := Real.lt_rpow_inv_iff_of_pos
    (x := (p : ℝ)) (y := (D : ℝ)) (z := (3 : ℝ))
    hpReal0.le hDpos.le (by norm_num)
  norm_num [one_div] at hr
  have hpCubeReal : (p : ℝ) ^ (3 : ℕ) < (D : ℝ) := hr.mp hpCubeRoot
  exact_mod_cast hpCubeReal

end MathlibNt.SieveTheory

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma144EndpointSourceBoundsUniform

open scoped Classical BigOperators Interval

open Filter Finset MeasureTheory Set Topology

namespace MathlibNt.SieveTheory

open SuzukiFiniteContinuousLayers SwitchingPrinciple

open SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 2000000 in

private lemma wu374_endpoint_sigma11_front_rearrange
    (V K F logD σ : ℝ) (hlogD : 0 < logD) (hσ : 0 < σ) :
    V * (6 * K ^ 2 * F / (logD / σ)) =
      6 * V * (K ^ 2 * σ / logD) * F := by
  field_simp [ne_of_gt hlogD, ne_of_gt hσ]

set_option maxHeartbeats 2000000 in

private lemma wu374_endpoint_sigma11_collect
    (V K L R σ logσ E0 logD : ℝ) :
    6 * V * (K ^ 2 * σ / logD) *
        (L * R * (σ * logσ) * E0) =
      6 * L * R * V * E0 * (K ^ 2 * σ ^ 2 * logσ / logD) := by
  ring

set_option maxHeartbeats 2000000 in

private lemma wu374_endpoint_sigma11_budget_identity
    (L R C E V E0 logPow logLog σ : ℝ)
    (hC : 0 < C) (hE : 0 < E) (hLogLog : 0 < logLog)
    (hσ : 0 < σ) :
    6 * L * R * V * E0 * (logPow / (logLog * σ)) =
      (6 * L * R / (C * E)) *
        (C * E * V * logPow * E0 / (logLog * σ)) := by
  field_simp [ne_of_gt hC, ne_of_gt hE, ne_of_gt hLogLog, ne_of_gt hσ]

set_option maxHeartbeats 2000000 in

private lemma wu374_endpoint_sigma11_normalization
    (K σ logσ logD logLog Δ : ℝ)
    (hlog : 0 < logD) (hll : 0 < logLog) (hσ : 0 < σ)
    (hscalar : K ^ 2 * σ ^ 3 * logσ * logLog ≤ logD ^ (1 - Δ))
    (hpowe : logD ^ (-Δ) * logD = logD ^ (1 - Δ)) :
    K ^ 2 * σ ^ 2 * logσ / logD ≤
      logD ^ (-Δ) / (logLog * σ) := by
  apply (div_le_div_iff₀ hlog (mul_pos hll hσ)).2
  calc
    K ^ 2 * σ ^ 2 * logσ * (logLog * σ) =
      K ^ 2 * σ ^ 3 * logσ * logLog := by ring
    _ ≤ logD ^ (1 - Δ) := hscalar
    _ = logD ^ (-Δ) * logD := hpowe.symm

set_option maxHeartbeats 2000000 in

private lemma wu374_endpoint_sigma11_core
    (V K F logD σ L R logσ E0 logPow logLog C E : ℝ)
    (hlog : 0 < logD) (hσ : 0 < σ) (hC : 0 < C)
    (hE : 0 < E) (hll : 0 < logLog)
    (hV : 0 ≤ V) (hL : 0 ≤ L) (hR : 0 ≤ R) (hE0 : 0 ≤ E0)
    (htransport : F ≤ L * R * (σ * logσ) * E0)
    (hnorm : K ^ 2 * σ ^ 2 * logσ / logD ≤
      logPow / (logLog * σ)) :
    V * (6 * K ^ 2 * F / (logD / σ)) ≤
      (6 * L * R / (C * E)) *
        (C * E * V * logPow * E0 / (logLog * σ)) := by
  calc
    V * (6 * K ^ 2 * F / (logD / σ)) =
      6 * V * (K ^ 2 * σ / logD) * F :=
        wu374_endpoint_sigma11_front_rearrange _ _ _ _ _ hlog hσ
    _ ≤ 6 * V * (K ^ 2 * σ / logD) *
        (L * R * (σ * logσ) * E0) := by gcongr
    _ = 6 * L * R * V * E0 *
        (K ^ 2 * σ ^ 2 * logσ / logD) :=
          wu374_endpoint_sigma11_collect _ _ _ _ _ _ _ _
    _ ≤ 6 * L * R * V * E0 * (logPow / (logLog * σ)) := by gcongr
    _ = (6 * L * R / (C * E)) *
        (C * E * V * logPow * E0 / (logLog * σ)) :=
          wu374_endpoint_sigma11_budget_identity _ _ _ _ _ _ _ _ _ hC hE hll hσ

set_option maxHeartbeats 2000000 in

private theorem wu374_endpoint_sigma11_bound
    (S : BoundingSieve) (H : Section13HatLayers) (C K d Δ L R : ℝ)
    (N D : ℕ) (s : ℝ)
    (hC : 0 < C) (hD : 0 < (D : ℝ))
    (hlog : 0 < Real.log (D : ℝ))
    (hll : 0 < Real.log (Real.log (D : ℝ)))
    (hσ0 : 0 < sourceSigma (D : ℝ) d)
    (hL : 0 ≤ L) (hR : 0 ≤ R)
    (hE0 : 0 ≤ errorEnvelope H N (D : ℝ) d s)
    (htransport : finiteSourceLayer 1 2 (N - 1) (s - 1) ≤
      L * R * (sourceSigma (D : ℝ) d *
        Real.log (Real.exp 1 * sourceSigma (D : ℝ) d)) *
          errorEnvelope H N (D : ℝ) d s)
    (hscalarMul : K ^ 2 * sourceSigma (D : ℝ) d ^ 3 *
      Real.log (Real.exp 1 * sourceSigma (D : ℝ) d) *
        Real.log (Real.log (D : ℝ)) ≤ (Real.log (D : ℝ)) ^ (1 - Δ))
    (hpowe : (Real.log (D : ℝ)) ^ (-Δ) * Real.log (D : ℝ) =
      (Real.log (D : ℝ)) ^ (1 - Δ)) :
    caseI1423Sigma11Endpoint S N D ⌈(D : ℝ) ^ (1 / s)⌉₊ K s
        (sourceSigma (D : ℝ) d) ≤
      (6 * L * R / (C * Real.exp √K)) *
        caseI1423RemainderUnit
          (sigma12InheritedBudget S H N D ⌈(D : ℝ) ^ (1 / s)⌉₊ C K d Δ s)
          (D : ℝ) (sourceSigma (D : ℝ) d) := by
  unfold caseI1423Sigma11Endpoint caseI1423RemainderUnit sigma12InheritedBudget
  rw [log_rpow_one_div_sourceSigma (D := (D : ℝ)) (d := d) hD]
  have hnorm : K ^ 2 * sourceSigma (D : ℝ) d ^ 2 *
      Real.log (Real.exp 1 * sourceSigma (D : ℝ) d) / Real.log (D : ℝ) ≤
      (Real.log (D : ℝ)) ^ (-Δ) /
        (Real.log (Real.log (D : ℝ)) * sourceSigma (D : ℝ) d) := by
    exact wu374_endpoint_sigma11_normalization _ _ _ _ _ _ hlog hll hσ0
      hscalarMul hpowe
  exact wu374_endpoint_sigma11_core _ _ _ _ _ _ _ _ _ _ _ _ _
    hlog hσ0 hC (Real.exp_pos _) hll
    (suzukiVProduct_pos S (⌈(D : ℝ) ^ (1 / s)⌉₊ : ℝ)).le
    hL hR hE0 htransport hnorm

end MathlibNt.SieveTheory

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma144CaseIFinalProducer

open scoped Classical BigOperators Interval

open Filter Finset MeasureTheory Set Topology

namespace MathlibNt.SieveTheory

open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers

open SwitchingPrinciple.SuzukiLemma144Equation1410

open SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 2000000 in

private theorem wu384_caseI_carrier_scale
    (S : BoundingSieve) {D Dmin : ℕ} {σ s : ℝ}
    (hDmin : 2 ≤ Dmin) (hD : Dmin ^ 2 ≤ D) (hs : 2 ≤ s) :
    CarrierQuotientThresholdGeometry S.prodPrimes.primeFactors D Dmin σ s := by
  exact MathlibNt.SieveTheory.caseI_carrier_quotient_scale S hDmin hD hs

set_option maxHeartbeats 2000000 in

theorem caseI_inheritedCoordinate_gt
    {D p : ℕ} {s : ℝ}
    (hp : 2 ≤ p) (hD : 1 < D) (hs : 0 < s)
    (hupper : (p : ℝ) < (D : ℝ) ^ (1 / s)) :
    s - 1 < inheritedCoordinate D p := by
  have hpR : (0 : ℝ) < (p : ℝ) := by positivity
  have hDR : (0 : ℝ) < (D : ℝ) := by positivity
  have hlogp : 0 < Real.log (p : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < p by omega))
  have hloglt := Real.strictMonoOn_log (show (p : ℝ) ∈ Set.Ioi 0 by exact hpR)
    (show (D : ℝ) ^ (1 / s) ∈ Set.Ioi 0 by exact Real.rpow_pos_of_pos hDR _)
    hupper
  rw [Real.log_rpow hDR] at hloglt
  unfold inheritedCoordinate
  have hsne : s ≠ 0 := ne_of_gt hs
  have : s < Real.log (D : ℝ) / Real.log (p : ℝ) := by
    rw [lt_div_iff₀ hlogp]
    field_simp [hsne] at hloglt ⊢
    nlinarith
  linarith

set_option maxHeartbeats 2000000 in

theorem eventually_caseI_strict_pointwise_packet_uniform_in_S
    (H : Section13HatLayers)
    {Dmin : ℕ} {d Δ : ℝ}
    (hH : Section13HatSourceContract H) (hd1 : 1 < d) (hΔ0 : 0 < Δ)
    (hDmin : 2 ≤ Dmin) :
    ∀ᶠ D : ℕ in atTop, ∀ (S : BoundingSieve) (N : ℕ) (s : ℝ),
      2 ≤ N → s - 1 ∈ KappaOneModel.parityDomain 2 (N - 1) → 2 ≤ s →
      let σ := sourceSigma (D : ℝ) d
      CaseIErrorEnvelopeTransport S H N D d σ s →
      (∀ p ∈ S.prodPrimes.primeFactors, p.Prime) ∧
      CarrierQuotientThresholdGeometry S.prodPrimes.primeFactors D Dmin σ s ∧
      (∀ p ∈ sigmaOneCarrier S.prodPrimes.primeFactors D σ s,
        inheritedCoordinate D p ∈ KappaOneModel.parityDomain 2 (N - 1)) ∧
      (∀ p ∈ sigmaOneCarrier S.prodPrimes.primeFactors D σ s,
        finiteSourceLayer 1 2 (N - 1) (recursiveCoordinate D p) ≤
          finiteSourceLayer 1 2 (N - 1) (inheritedCoordinate D p)) ∧
      CaseIErrorEnvelopeTransport S H N D d σ s ∧
      (∀ p ∈ S.prodPrimes.primeFactors,
        (D : ℝ) ^ (1 / σ) ≤ (p : ℝ) → (p : ℝ) < (D : ℝ) ^ (1 / s) →
        2 ≤ p ∧ 2 * p ≤ D) ∧
      (∀ p ∈ S.prodPrimes.primeFactors,
        (D : ℝ) ^ (1 / σ) ≤ (p : ℝ) → (p : ℝ) < (D : ℝ) ^ (1 / s) →
        0 ≤ H.T (ErrorSign.ofDepth (N - 1)) (inheritedCoordinate D p)) ∧
      (∀ p ∈ S.prodPrimes.primeFactors,
        (D : ℝ) ^ (1 / σ) ≤ (p : ℝ) → (p : ℝ) < (D : ℝ) ^ (1 / s) →
        Claim14_13PointwisePremise H N (D : ℝ) d Δ
          (Real.log (D : ℝ) / Real.log (p : ℝ)) ((D : ℝ) / (p : ℝ))) := by
  filter_upwards [eventually_ge_atTop (Dmin ^ 2)] with D hDsq
  intro S N s hN hspred hs
  dsimp only
  intro herror
  have hscale := wu384_caseI_carrier_scale S (σ := sourceSigma (D : ℝ) d)
    hDmin hDsq hs
  have hD1 : 1 < D := by
    have : 4 ≤ Dmin ^ 2 := by nlinarith
    omega
  have hprime : ∀ p ∈ S.prodPrimes.primeFactors, p.Prime := by
    intro p hp
    exact Nat.prime_of_mem_primeFactors hp
  have hceil : ∀ p ∈ S.prodPrimes.primeFactors,
      (D : ℝ) ^ (1 / sourceSigma (D : ℝ) d) ≤ (p : ℝ) →
      (p : ℝ) < (D : ℝ) ^ (1 / s) → 2 ≤ p ∧ 2 * p ≤ D := by
    intro p hp hpl hpu
    have hpCarrier : p ∈ sigmaOneCarrier S.prodPrimes.primeFactors D
        (sourceSigma (D : ℝ) d) s := by
      simp only [sigmaOneCarrier, Finset.mem_filter]
      exact ⟨hp, hpl, hpu⟩
    exact ⟨(hprime p hp).two_le,
      (Nat.mul_le_mul_right p hDmin).trans (hscale p hpCarrier)⟩
  have hinherited : ∀ p ∈ sigmaOneCarrier S.prodPrimes.primeFactors D
      (sourceSigma (D : ℝ) d) s,
      inheritedCoordinate D p ∈ KappaOneModel.parityDomain 2 (N - 1) := by
    intro p hp
    have hp' := hp
    simp only [sigmaOneCarrier, Finset.mem_filter] at hp'
    apply parityDomain_mono hspred
    exact (caseI_inheritedCoordinate_gt (hprime p hp'.1).two_le hD1
      (lt_of_lt_of_le (by norm_num) hs) hp'.2.2).le
  have hsource : ∀ p ∈ sigmaOneCarrier S.prodPrimes.primeFactors D
      (sourceSigma (D : ℝ) d) s,
      finiteSourceLayer 1 2 (N - 1) (recursiveCoordinate D p) ≤
        finiteSourceLayer 1 2 (N - 1) (inheritedCoordinate D p) := by
    intro p hp
    have hp' := hp
    simp only [sigmaOneCarrier, Finset.mem_filter] at hp'
    obtain ⟨hp2, h2p⟩ := hceil p hp'.1 hp'.2.1 hp'.2.2
    have hrec := parityDomain_mono (hinherited p hp) (coordinate_bounds hp2 h2p).1
    exact finiteSourceLayer_recursive_le_inherited (by norm_num) (N - 1) D p
      hp2 h2p (hinherited p hp) hrec
  have hT : ∀ p ∈ S.prodPrimes.primeFactors,
      (D : ℝ) ^ (1 / sourceSigma (D : ℝ) d) ≤ (p : ℝ) →
      (p : ℝ) < (D : ℝ) ^ (1 / s) →
      0 ≤ H.T (ErrorSign.ofDepth (N - 1)) (inheritedCoordinate D p) := by
    intro p hp _hpl hpu
    have hx0 : 0 < inheritedCoordinate D p :=
      lt_trans (by linarith : 0 < s - 1)
        (caseI_inheritedCoordinate_gt (hprime p hp).two_le hD1 (by linarith) hpu)
    exact (hH.positive _ _ hx0).le
  have h1413 : ∀ p ∈ S.prodPrimes.primeFactors,
      (D : ℝ) ^ (1 / sourceSigma (D : ℝ) d) ≤ (p : ℝ) →
      (p : ℝ) < (D : ℝ) ^ (1 / s) →
      Claim14_13PointwisePremise H N (D : ℝ) d Δ
        (Real.log (D : ℝ) / Real.log (p : ℝ)) ((D : ℝ) / (p : ℝ)) := by
    intro p hp hpl hpu
    obtain ⟨hp2, h2p⟩ := hceil p hp hpl hpu
    exact claim14_13_pointwise_carrier H (by omega) hp2 h2p hd1 hΔ0
      (by simpa [inheritedCoordinate] using hT p hp hpl hpu)
  exact ⟨hprime, hscale, hinherited, hsource, herror, hceil, hT, h1413⟩

end MathlibNt.SieveTheory

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma144EndpointSourceBoundsSourceLargeLogUniform

open scoped Classical BigOperators Interval

open Filter Finset MeasureTheory Set Topology

namespace MathlibNt.SieveTheory

open SuzukiFiniteContinuousLayers SwitchingPrinciple

open SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 2000000 in

private lemma wu367_endpoint_sigma11_front_rearrange
    (V K F logD σ : ℝ) (hlogD : 0 < logD) (hσ : 0 < σ) :
    V * (6 * K ^ 2 * F / (logD / σ)) =
      6 * V * (K ^ 2 * σ / logD) * F := by
  field_simp [ne_of_gt hlogD, ne_of_gt hσ]

set_option maxHeartbeats 2000000 in

private lemma wu367_endpoint_sigma11_collect
    (V K L R σ logσ E0 logD : ℝ) :
    6 * V * (K ^ 2 * σ / logD) *
        (L * R * (σ * logσ) * E0) =
      6 * L * R * V * E0 * (K ^ 2 * σ ^ 2 * logσ / logD) := by
  ring

set_option maxHeartbeats 2000000 in

private lemma wu367_endpoint_sigma11_budget_identity
    (L R C E V E0 logPow logLog σ : ℝ)
    (hC : 0 < C) (hE : 0 < E) (hLogLog : 0 < logLog)
    (hσ : 0 < σ) :
    6 * L * R * V * E0 * (logPow / (logLog * σ)) =
      (6 * L * R / (C * E)) *
        (C * E * V * logPow * E0 / (logLog * σ)) := by
  field_simp [ne_of_gt hC, ne_of_gt hE, ne_of_gt hLogLog, ne_of_gt hσ]

set_option maxHeartbeats 2000000 in

private lemma wu367_endpoint_sigma11_normalization
    (K σ logσ logD logLog Δ : ℝ)
    (hlog : 0 < logD) (hll : 0 < logLog) (hσ : 0 < σ)
    (hscalar : K ^ 2 * σ ^ 3 * logσ * logLog ≤ logD ^ (1 - Δ))
    (hpowe : logD ^ (-Δ) * logD = logD ^ (1 - Δ)) :
    K ^ 2 * σ ^ 2 * logσ / logD ≤
      logD ^ (-Δ) / (logLog * σ) := by
  apply (div_le_div_iff₀ hlog (mul_pos hll hσ)).2
  calc
    K ^ 2 * σ ^ 2 * logσ * (logLog * σ) =
      K ^ 2 * σ ^ 3 * logσ * logLog := by ring
    _ ≤ logD ^ (1 - Δ) := hscalar
    _ = logD ^ (-Δ) * logD := hpowe.symm

set_option maxHeartbeats 2000000 in

private lemma wu367_endpoint_sigma11_core
    (V K F logD σ L R logσ E0 logPow logLog C E : ℝ)
    (hlog : 0 < logD) (hσ : 0 < σ) (hC : 0 < C)
    (hE : 0 < E) (hll : 0 < logLog)
    (hV : 0 ≤ V) (hL : 0 ≤ L) (hR : 0 ≤ R) (hE0 : 0 ≤ E0)
    (htransport : F ≤ L * R * (σ * logσ) * E0)
    (hnorm : K ^ 2 * σ ^ 2 * logσ / logD ≤
      logPow / (logLog * σ)) :
    V * (6 * K ^ 2 * F / (logD / σ)) ≤
      (6 * L * R / (C * E)) *
        (C * E * V * logPow * E0 / (logLog * σ)) := by
  calc
    V * (6 * K ^ 2 * F / (logD / σ)) =
      6 * V * (K ^ 2 * σ / logD) * F :=
        wu367_endpoint_sigma11_front_rearrange _ _ _ _ _ hlog hσ
    _ ≤ 6 * V * (K ^ 2 * σ / logD) *
        (L * R * (σ * logσ) * E0) := by gcongr
    _ = 6 * L * R * V * E0 *
        (K ^ 2 * σ ^ 2 * logσ / logD) :=
          wu367_endpoint_sigma11_collect _ _ _ _ _ _ _ _
    _ ≤ 6 * L * R * V * E0 * (logPow / (logLog * σ)) := by gcongr
    _ = (6 * L * R / (C * E)) *
        (C * E * V * logPow * E0 / (logLog * σ)) :=
          wu367_endpoint_sigma11_budget_identity _ _ _ _ _ _ _ _ _ hC hE hll hσ

set_option maxHeartbeats 2000000 in

private theorem wu367_endpoint_sigma11_bound
    (S : BoundingSieve) (H : Section13HatLayers) (C K d Δ L R : ℝ)
    (N D : ℕ) (s : ℝ)
    (hC : 0 < C) (hD : 0 < (D : ℝ))
    (hlog : 0 < Real.log (D : ℝ))
    (hll : 0 < Real.log (Real.log (D : ℝ)))
    (hσ0 : 0 < sourceSigma (D : ℝ) d)
    (hL : 0 ≤ L) (hR : 0 ≤ R)
    (hE0 : 0 ≤ errorEnvelope H N (D : ℝ) d s)
    (htransport : finiteSourceLayer 1 2 (N - 1) (s - 1) ≤
      L * R * (sourceSigma (D : ℝ) d *
        Real.log (Real.exp 1 * sourceSigma (D : ℝ) d)) *
          errorEnvelope H N (D : ℝ) d s)
    (hscalarMul : K ^ 2 * sourceSigma (D : ℝ) d ^ 3 *
      Real.log (Real.exp 1 * sourceSigma (D : ℝ) d) *
        Real.log (Real.log (D : ℝ)) ≤ (Real.log (D : ℝ)) ^ (1 - Δ))
    (hpowe : (Real.log (D : ℝ)) ^ (-Δ) * Real.log (D : ℝ) =
      (Real.log (D : ℝ)) ^ (1 - Δ)) :
    caseI1423Sigma11Endpoint S N D ⌈(D : ℝ) ^ (1 / s)⌉₊ K s
        (sourceSigma (D : ℝ) d) ≤
      (6 * L * R / (C * Real.exp √K)) *
        caseI1423RemainderUnit
          (sigma12InheritedBudget S H N D ⌈(D : ℝ) ^ (1 / s)⌉₊ C K d Δ s)
          (D : ℝ) (sourceSigma (D : ℝ) d) := by
  unfold caseI1423Sigma11Endpoint caseI1423RemainderUnit sigma12InheritedBudget
  rw [log_rpow_one_div_sourceSigma (D := (D : ℝ)) (d := d) hD]
  have hnorm : K ^ 2 * sourceSigma (D : ℝ) d ^ 2 *
      Real.log (Real.exp 1 * sourceSigma (D : ℝ) d) / Real.log (D : ℝ) ≤
      (Real.log (D : ℝ)) ^ (-Δ) /
        (Real.log (Real.log (D : ℝ)) * sourceSigma (D : ℝ) d) := by
    exact wu367_endpoint_sigma11_normalization _ _ _ _ _ _ hlog hll hσ0
      hscalarMul hpowe
  exact wu367_endpoint_sigma11_core _ _ _ _ _ _ _ _ _ _ _ _ _
    hlog hσ0 hC (Real.exp_pos _) hll
    (suzukiVProduct_pos S (⌈(D : ℝ) ^ (1 / s)⌉₊ : ℝ)).le
    hL hR hE0 htransport hnorm

end MathlibNt.SieveTheory

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiClaim145OddLowStripSmallLogScalar

open Filter Topology Asymptotics

namespace MathlibNt.SieveTheory

open SwitchingPrinciple

open SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 1200000 in

def Claim145OddLowStripSmallLogScalarUniform
    (d Δ C1 Θ : ℝ) : Prop :=
  ∃ A : ℝ, 0 ≤ A ∧
    ∀ (K : ℝ) (D : ℕ), 2 ≤ K → 2 ≤ D →
      Real.log (D : ℝ) ≤ C1 * K ^ Θ →
      let R := (Real.log (D : ℝ) / Real.log 2) * (1 + K / Real.log 2)
      2 * R ^ 2 * Real.log (D : ℝ) * sourceSigma (D : ℝ) d *
          (Real.log (D : ℝ)) ^ Δ ≤
        A * Real.exp (Real.sqrt K)

set_option maxHeartbeats 1200000 in

private theorem wu351_oddLowStrip_eventually_two_mul_localRatio_le_exp_half
    {C1 Θ : ℝ} (hC1 : 0 ≤ C1) (hΘ : 0 ≤ Θ) :
    ∀ᶠ K : ℝ in atTop, 2 ≤ K ∧ ∀ D : ℝ, 2 ≤ D →
      Real.log D ≤ C1 * K ^ Θ →
      2 * ((Real.log D / Real.log 2) * (1 + K / Real.log 2)) ≤
        Real.exp (Real.sqrt K / 2) := by
  let p : ℝ := Θ + 1
  have hp : 0 < p := by dsimp [p]; linarith
  let B0 : ℝ := 2 * C1 / Real.log 2 * (1 + 1 / Real.log 2)
  let B : ℝ := max 1 B0
  have hB : 1 ≤ B := le_max_left _ _
  have hBpos : 0 < B := zero_lt_one.trans_le hB
  have hsmall := (isLittleO_log_rpow_rpow_atTop 1
    (show (0 : ℝ) < 1 / 2 by norm_num)).bound
      (show (0 : ℝ) < 1 / (4 * p) by positivity)
  filter_upwards [eventually_ge_atTop (2 : ℝ),
      Real.tendsto_log_atTop.eventually_ge_atTop 1,
      Real.tendsto_sqrt_atTop.eventually_ge_atTop (4 * Real.log B),
      hsmall] with K hK2 hlogK hrootB hsmallK
  have hK0 : 0 < K := by linarith
  have hK1 : 1 ≤ K := by linarith
  have hlogK0 : 0 ≤ Real.log K := Real.log_nonneg hK1
  have hsqrt0 : 0 ≤ Real.sqrt K := Real.sqrt_nonneg K
  have hpLog : p * Real.log K ≤ Real.sqrt K / 4 := by
    change |Real.log K ^ (1 : ℝ)| ≤
      1 / (4 * p) * |K ^ (1 / 2 : ℝ)| at hsmallK
    rw [Real.rpow_one, abs_of_nonneg hlogK0,
      abs_of_nonneg (Real.rpow_nonneg hK0.le _), ← Real.sqrt_eq_rpow] at hsmallK
    calc
      p * Real.log K ≤ p * (1 / (4 * p) * Real.sqrt K) :=
        mul_le_mul_of_nonneg_left hsmallK hp.le
      _ = Real.sqrt K / 4 := by field_simp
  have hlogB : Real.log B ≤ Real.sqrt K / 4 := by nlinarith
  refine ⟨hK2, ?_⟩
  intro D hD hsource
  have hD1 : 1 < D := by linarith
  have hlogD : 0 < Real.log D := Real.log_pos hD1
  have hpowK : 0 < K ^ Θ := Real.rpow_pos_of_pos hK0 Θ
  have hlin : 1 + K / Real.log 2 ≤ K * (1 + 1 / Real.log 2) := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    field_simp
    nlinarith
  have hraw :
      2 * ((Real.log D / Real.log 2) * (1 + K / Real.log 2)) ≤
        B * K ^ p := by
    have hnonneg : 0 ≤ 1 + K / Real.log 2 := by positivity
    calc
      2 * ((Real.log D / Real.log 2) * (1 + K / Real.log 2)) ≤
          2 * ((C1 * K ^ Θ / Real.log 2) * (1 + K / Real.log 2)) := by
            gcongr
      _ ≤ 2 * ((C1 * K ^ Θ / Real.log 2) *
          (K * (1 + 1 / Real.log 2))) := by gcongr
      _ = B0 * K ^ p := by
        dsimp [B0, p]
        rw [Real.rpow_add hK0, Real.rpow_one]
        ring
      _ ≤ B * K ^ p := by
        gcongr
        exact le_max_right _ _
  have hexp : B * K ^ p ≤ Real.exp (Real.sqrt K / 2) := by
    rw [Real.rpow_def_of_pos hK0]
    calc
      B * Real.exp (Real.log K * p) =
          Real.exp (Real.log B + p * Real.log K) := by
            rw [Real.exp_add, Real.exp_log hBpos]
            ring
      _ ≤ Real.exp (Real.sqrt K / 2) := by
        apply Real.exp_le_exp.mpr
        linarith
  exact hraw.trans hexp

set_option maxHeartbeats 1200000 in

private theorem wu351_oddLowStrip_eventually_two_le_sqrt_div_log :
    ∀ᶠ K : ℝ in atTop,
      2 ≤ K ∧ 2 ≤ Real.sqrt K / Real.log K := by
  have hsmall := (isLittleO_log_rpow_rpow_atTop 1
    (show (0 : ℝ) < 1 / 2 by norm_num)).bound
      (show (0 : ℝ) < 1 / 2 by norm_num)
  filter_upwards [eventually_ge_atTop (2 : ℝ),
      Real.tendsto_log_atTop.eventually_ge_atTop 1, hsmall]
      with K hK2 hlogK hsmallK
  have hK0 : 0 < K := by linarith
  have hlogK0 : 0 < Real.log K := zero_lt_one.trans_le hlogK
  have hsqrt0 : 0 ≤ Real.sqrt K := Real.sqrt_nonneg K
  have hlogle : Real.log K ≤ Real.sqrt K / 2 := by
    change |Real.log K ^ (1 : ℝ)| ≤
      (1 / 2 : ℝ) * |K ^ (1 / 2 : ℝ)| at hsmallK
    rw [Real.rpow_one, abs_of_nonneg hlogK0.le,
      abs_of_nonneg (Real.rpow_nonneg hK0.le _), ← Real.sqrt_eq_rpow] at hsmallK
    linarith
  refine ⟨hK2, ?_⟩
  apply (le_div_iff₀ hlogK0).2
  linarith

set_option maxHeartbeats 1200000 in

theorem claim145_odd_lowStrip_smallLog_scalarUniform_one
    {d Δ C1 Θ : ℝ}
    (hC1 : 0 ≤ C1) (hΘ : 0 < Θ) (hd : 0 < d)
    (hsource : 2 / d < 1 / Θ) (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1) :
    ∃ K0 : ℝ, 2 ≤ K0 ∧
      ∀ (K : ℝ) (D : ℕ), K0 ≤ K → 2 ≤ D →
        Real.log (D : ℝ) ≤ C1 * K ^ Θ →
        let R := (Real.log (D : ℝ) / Real.log 2) * (1 + K / Real.log 2)
        2 * R ^ 2 * Real.log (D : ℝ) * sourceSigma (D : ℝ) d *
            (Real.log (D : ℝ)) ^ Δ ≤ Real.exp (Real.sqrt K) := by
  have hpre := claim145_caseA_lowS_146_prefactor_eventually
    hC1 hΘ hd hsource hΔ0 hΔ1 (show (0 : ℝ) ≤ 0 by norm_num)
  have hratio := wu351_oddLowStrip_eventually_two_mul_localRatio_le_exp_half hC1 hΘ.le
  have hall : ∀ᶠ K : ℝ in atTop,
      (2 ≤ K ∧ ∀ D s : ℝ, 2 ≤ D → 2 ≤ s →
        s ≤ Real.sqrt K / Real.log K → Real.log D ≤ C1 * K ^ Θ →
        (Real.log D / Real.log 2) * (1 + K / Real.log 2) *
          (Real.log D) ^ (1 + Δ) * sourceSigma D d * Real.exp (0 * s) ≤
            Real.exp (Real.sqrt K / 2)) ∧
      (2 ≤ K ∧ ∀ D : ℝ, 2 ≤ D → Real.log D ≤ C1 * K ^ Θ →
        2 * ((Real.log D / Real.log 2) * (1 + K / Real.log 2)) ≤
          Real.exp (Real.sqrt K / 2)) ∧
      (2 ≤ K ∧ 2 ≤ Real.sqrt K / Real.log K) :=
    hpre.and (hratio.and wu351_oddLowStrip_eventually_two_le_sqrt_div_log)
  rcases eventually_atTop.1 hall with ⟨K0, hK0⟩
  refine ⟨K0, ?_, ?_⟩
  · exact (hK0 K0 le_rfl).1.1
  · intro K D hKK hD hsmall
    let L : ℝ := Real.log (D : ℝ)
    let R : ℝ := (L / Real.log 2) * (1 + K / Real.log 2)
    have hk := hK0 K hKK
    have hDreal : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
    have hpreK := hk.1.2 (D : ℝ) 2 hDreal (by norm_num)
      hk.2.2.2 hsmall
    have hratioK := hk.2.1.2 (D : ℝ) hDreal hsmall
    have hL : 0 < L := by
      dsimp [L]
      exact Real.log_pos (by exact_mod_cast (show 1 < D by omega))
    have hR0 : 0 ≤ R := by
      dsimp [R]
      have hKnonneg : 0 ≤ K := by linarith [hk.1.1]
      exact mul_nonneg (div_nonneg hL.le (Real.log_pos (by norm_num)).le)
        (by positivity)
    have hP0 : 0 ≤ R * L ^ (1 + Δ) * sourceSigma (D : ℝ) d := by
      exact mul_nonneg (mul_nonneg hR0
        (Real.rpow_nonneg hL.le _)) (sourceSigma_pos_of_nat_two_le hD).le
    have hmul := mul_le_mul hratioK (by simpa [L, R] using hpreK)
      hP0 (Real.exp_pos _).le
    have hpow : L ^ (1 + Δ) = L * L ^ Δ := by
      rw [Real.rpow_add hL]
      simp
    dsimp only
    rw [show Real.exp (Real.sqrt K / 2) * Real.exp (Real.sqrt K / 2) =
      Real.exp (Real.sqrt K) by rw [← Real.exp_add]; congr 1; ring] at hmul
    rw [hpow] at hmul
    dsimp [R, L] at hmul ⊢
    nlinarith

set_option maxHeartbeats 1200000 in

theorem claim145_odd_lowStrip_smallLog_scalarUniform
    {d Δ C1 Θ : ℝ}
    (hC1 : 0 ≤ C1) (hΘ : 0 < Θ) (hd : 0 < d)
    (hsource : 2 / d < 1 / Θ) (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1) :
    Claim145OddLowStripSmallLogScalarUniform d Δ C1 Θ := by
  rcases claim145_odd_lowStrip_smallLog_scalarUniform_one
      hC1 hΘ hd hsource hΔ0 hΔ1 with ⟨K0, hK0, hscalar⟩
  let A : ℝ := Real.exp (Real.sqrt K0)
  refine ⟨A, (Real.exp_pos _).le, ?_⟩
  intro K D hK hD hsmall
  by_cases hlarge : K0 ≤ K
  · have hs := hscalar K D hlarge hD hsmall
    have hA1 : 1 ≤ A := by
      dsimp [A]
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (Real.sqrt_nonneg K0)
    exact hs.trans (by
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right hA1 (Real.exp_pos (Real.sqrt K)).le)
  · have hKK0 : K ≤ K0 := le_of_not_ge hlarge
    have hpow : K ^ Θ ≤ K0 ^ Θ :=
      Real.rpow_le_rpow (by linarith) hKK0 hΘ.le
    have hsmall0 : Real.log (D : ℝ) ≤ C1 * K0 ^ Θ :=
      hsmall.trans (mul_le_mul_of_nonneg_left hpow hC1)
    have hs0 := hscalar K0 D le_rfl hD hsmall0
    let L : ℝ := Real.log (D : ℝ)
    let R : ℝ := (L / Real.log 2) * (1 + K / Real.log 2)
    let R0 : ℝ := (L / Real.log 2) * (1 + K0 / Real.log 2)
    have hL : 0 < L := by
      dsimp [L]
      exact Real.log_pos (by exact_mod_cast (show 1 < D by omega))
    have hR : R ≤ R0 := by
      dsimp [R, R0]
      gcongr
    have hRnonneg : 0 ≤ R := by dsimp [R]; positivity
    have hRsq : R ^ 2 ≤ R0 ^ 2 := by
      have hR0nonneg : 0 ≤ R0 := hRnonneg.trans hR
      nlinarith
    have hleft :
        2 * R ^ 2 * L * sourceSigma (D : ℝ) d * L ^ Δ ≤
          2 * R0 ^ 2 * L * sourceSigma (D : ℝ) d * L ^ Δ := by
      gcongr
      exact (sourceSigma_pos_of_nat_two_le hD).le
    have hs0' :
        2 * R0 ^ 2 * L * sourceSigma (D : ℝ) d * L ^ Δ ≤
          Real.exp (Real.sqrt K0) := by
      simpa [R0, L] using hs0
    have hexpK : 1 ≤ Real.exp (Real.sqrt K) := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (Real.sqrt_nonneg K)
    calc
      2 * R ^ 2 * L * sourceSigma (D : ℝ) d * L ^ Δ ≤
          2 * R0 ^ 2 * L * sourceSigma (D : ℝ) d * L ^ Δ := hleft
      _ ≤ Real.exp (Real.sqrt K0) := hs0'
      _ = A * 1 := by simp [A]
      _ ≤ A * Real.exp (Real.sqrt K) :=
        mul_le_mul_of_nonneg_left hexpK (Real.exp_pos _).le

end MathlibNt.SieveTheory

end

section

-- Source: MathlibNt.AnalyticNumberTheory.BombieriVinogradov.Bombieri1965Richert418

namespace AnalyticNumberTheory.LargeSieve

open Classical Finset Filter

open scoped BigOperators Topology

noncomputable section

namespace Bombieri1965Richert418

open MathlibNt.SieveTheory

noncomputable def logarithmicIntegral (x : ℝ) : ℝ :=
  LiuWeight.liuLogarithmicIntegral 0 x

noncomputable def primeAPError (x q l : ℕ) : ℝ :=
  (BombieriVinogradov.primesInAP x q l : ℝ) -
    logarithmicIntegral x / Nat.totient q

noncomputable def primeAPResidueMaxError (x q : ℕ) : ℝ :=
  (insert 0 ((AnalyticNumberTheory.Sieve.unitResidues q).image
    (fun l => |primeAPError x q l|))).max' (by simp)

noncomputable def primeAPPrefixMaxError (N q : ℕ) : ℝ :=
  (insert 0 ((Finset.Icc 2 N).image
    (fun x => primeAPResidueMaxError x q))).max'
    (by simp)

theorem abs_primeAPError_le_residueMax {x q l : ℕ}
    (hl : l ∈ AnalyticNumberTheory.Sieve.unitResidues q) :
    |primeAPError x q l| ≤ primeAPResidueMaxError x q := by
  unfold primeAPResidueMaxError
  apply Finset.le_max'
  simp only [Finset.mem_insert]
  right
  exact Finset.mem_image.mpr ⟨l, hl, rfl⟩

theorem primeAPResidueMaxError_le_prefixMax {N x q : ℕ}
    (hx : x ∈ Finset.Icc 2 N) :
    primeAPResidueMaxError x q ≤ primeAPPrefixMaxError N q := by
  unfold primeAPPrefixMaxError
  apply Finset.le_max'
  simp only [Finset.mem_insert]
  right
  exact Finset.mem_image.mpr ⟨x, hx, rfl⟩

theorem primeAPPrefixMaxError_nonneg (N q : ℕ) :
    0 ≤ primeAPPrefixMaxError N q := by
  unfold primeAPPrefixMaxError
  exact Finset.le_max' _ 0 (by simp)

theorem primeAPError_eq_standard_add (x q l : ℕ) :
    primeAPError x q l =
      BombieriVinogradov.standardPrimeAPError x q l +
        (2 / Real.log 2) / Nat.totient q := by
  simp only [primeAPError, BombieriVinogradov.standardPrimeAPError,
    logarithmicIntegral, BombieriVinogradov.trueLogarithmicIntegral,
    LiuWeight.liuLogarithmicIntegral]
  ring

private theorem wu189_standardPrimeAPMaxError_le_prefixMax_of_le
    {N x q : ℕ} (hx : x ≤ N) :
    BombieriVinogradov.standardPrimeAPMaxError x q ≤
      BombieriVinogradov.standardPrimeAPPrefixMaxError N q := by
  unfold BombieriVinogradov.standardPrimeAPPrefixMaxError
  apply Finset.le_max'
  exact Finset.mem_image.mpr
    ⟨x, Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hx), rfl⟩

theorem primeAPResidueMaxError_le_standard_add
    (x q : ℕ) (hq : 1 ≤ q) :
    primeAPResidueMaxError x q ≤
      BombieriVinogradov.standardPrimeAPMaxError x q +
        (2 / Real.log 2) / Nat.totient q := by
  unfold primeAPResidueMaxError
  apply Finset.max'_le
  intro z hz
  simp only [Finset.mem_insert, Finset.mem_image] at hz
  rcases hz with rfl | ⟨l, hl, rfl⟩
  · exact add_nonneg
      (BombieriVinogradov.standardPrimeAPMaxError_nonneg x q) (by positivity)
  · rw [primeAPError_eq_standard_add]
    have hqPos : 0 < q := lt_of_lt_of_le Nat.zero_lt_one hq
    have hshift : 0 ≤ (2 / Real.log 2) / (q.totient : ℝ) := by
      exact div_nonneg (by positivity)
        (by exact_mod_cast (Nat.totient_pos.mpr hqPos).le)
    calc
      |BombieriVinogradov.standardPrimeAPError x q l +
          (2 / Real.log 2) / Nat.totient q| ≤
          |BombieriVinogradov.standardPrimeAPError x q l| +
            |(2 / Real.log 2) / Nat.totient q| := abs_add_le _ _
      _ = |BombieriVinogradov.standardPrimeAPError x q l| +
            (2 / Real.log 2) / Nat.totient q := by
          rw [abs_of_nonneg hshift]
      _ ≤ BombieriVinogradov.standardPrimeAPMaxError x q +
            (2 / Real.log 2) / Nat.totient q := by
          exact add_le_add
            (BombieriVinogradov.abs_standardPrimeAPError_le_max hl) (le_refl _)

theorem primeAPPrefixMaxError_le_standard_add
    (N q : ℕ) (hq : 1 ≤ q) :
    primeAPPrefixMaxError N q ≤
      BombieriVinogradov.standardPrimeAPPrefixMaxError N q +
        (2 / Real.log 2) / Nat.totient q := by
  unfold primeAPPrefixMaxError
  apply Finset.max'_le
  intro z hz
  simp only [Finset.mem_insert, Finset.mem_image] at hz
  rcases hz with rfl | ⟨x, hx, rfl⟩
  · exact add_nonneg
      (BombieriVinogradov.standardPrimeAPPrefixMaxError_nonneg N q)
      (by positivity)
  · exact (primeAPResidueMaxError_le_standard_add x q hq).trans
      (add_le_add
        (wu189_standardPrimeAPMaxError_le_prefixMax_of_le
          (Finset.mem_Icc.mp hx).2) (le_refl _))

theorem sum_primeAPPrefixMaxError_le_standard_add (N Q : ℕ) :
    (∑ q ∈ Finset.Icc 1 Q, primeAPPrefixMaxError N q) ≤
      (∑ q ∈ Finset.Icc 1 Q,
        BombieriVinogradov.standardPrimeAPPrefixMaxError N q) +
        (Q : ℝ) * (2 / Real.log 2) := by
  calc
    (∑ q ∈ Finset.Icc 1 Q, primeAPPrefixMaxError N q) ≤
        ∑ q ∈ Finset.Icc 1 Q,
          (BombieriVinogradov.standardPrimeAPPrefixMaxError N q +
            (2 / Real.log 2) / Nat.totient q) := by
      exact Finset.sum_le_sum fun q hq =>
        primeAPPrefixMaxError_le_standard_add N q (Finset.mem_Icc.mp hq).1
    _ = (∑ q ∈ Finset.Icc 1 Q,
          BombieriVinogradov.standardPrimeAPPrefixMaxError N q) +
          ∑ q ∈ Finset.Icc 1 Q, (2 / Real.log 2) / Nat.totient q := by
      simp only [Finset.sum_add_distrib]
    _ ≤ (∑ q ∈ Finset.Icc 1 Q,
          BombieriVinogradov.standardPrimeAPPrefixMaxError N q) +
          ∑ _q ∈ Finset.Icc 1 Q, (2 / Real.log 2) := by
      apply add_le_add (le_refl _)
      exact Finset.sum_le_sum fun q hq => by
        have hqPos : 0 < q :=
          lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp hq).1
        have hphiNat : 1 ≤ q.totient :=
          Nat.succ_le_iff.mpr (Nat.totient_pos.mpr hqPos)
        have hphi : (1 : ℝ) ≤ q.totient := by exact_mod_cast hphiNat
        exact div_le_self (by positivity) hphi
    _ = (∑ q ∈ Finset.Icc 1 Q,
          BombieriVinogradov.standardPrimeAPPrefixMaxError N q) +
          (Q : ℝ) * (2 / Real.log 2) := by simp

private theorem wu189_one_le_log_of_three_le {N : ℕ} (hN : 3 ≤ N) :
    1 ≤ Real.log (N : ℝ) := by
  have he1 : Real.exp 1 < (3 : ℝ) :=
    Real.exp_one_lt_d9.trans (by norm_num)
  exact (Real.lt_log_iff_exp_lt (by positivity : (0 : ℝ) < N)).2
    (he1.trans_le (by exact_mod_cast hN)) |>.le

private theorem wu189_panModulusCutoff_add_one_le
    (N : ℕ) (B : ℝ) (hN : 3 ≤ N) :
    LiuWeight.panModulusCutoff N (B + 1) ≤
      LiuWeight.panModulusCutoff N B := by
  have hlog : 1 ≤ Real.log (N : ℝ) := wu189_one_le_log_of_three_le hN
  have hlogPos : 0 < Real.log (N : ℝ) := lt_of_lt_of_le zero_lt_one hlog
  have hpow :
      Real.log (N : ℝ) ^ B ≤ Real.log (N : ℝ) ^ (B + 1) :=
    Real.rpow_le_rpow_of_exponent_le hlog (by linarith)
  unfold LiuWeight.panModulusCutoff
  apply Nat.floor_mono
  exact div_le_div_of_nonneg_left (Real.rpow_nonneg (by positivity) _)
    (Real.rpow_pos_of_pos hlogPos B) hpow

private theorem wu189_panModulusCutoff_cast_le_sqrt
    (N : ℕ) (B : ℝ) (hN : 3 ≤ N) (hB : 0 ≤ B) :
    (LiuWeight.panModulusCutoff N B : ℝ) ≤ Real.sqrt N := by
  have hlog : 1 ≤ Real.log (N : ℝ) := wu189_one_le_log_of_three_le hN
  have hden : 1 ≤ Real.log (N : ℝ) ^ B :=
    Real.one_le_rpow hlog hB
  unfold LiuWeight.panModulusCutoff
  calc
    ((Nat.floor ((N : ℝ) ^ (1 / 2 : ℝ) /
        Real.log N ^ B) : ℕ) : ℝ) ≤
        (N : ℝ) ^ (1 / 2 : ℝ) / Real.log N ^ B :=
      Nat.floor_le (by positivity)
    _ ≤ (N : ℝ) ^ (1 / 2 : ℝ) :=
      div_le_self (Real.rpow_nonneg (by positivity) _) hden
    _ = Real.sqrt N := by rw [Real.sqrt_eq_rpow]

private theorem wu189_eventually_log_rpow_le_sqrt (U : ℝ) :
    ∀ᶠ N : ℕ in Filter.atTop,
      Real.log (N : ℝ) ^ U ≤ Real.sqrt N := by
  have hreal :
      ∀ᶠ x : ℝ in Filter.atTop, Real.log x ^ U ≤ Real.sqrt x := by
    have hbound :=
      (isLittleO_log_rpow_rpow_atTop U
        (show 0 < (1 / 2 : ℝ) by norm_num)).bound
        (show 0 < (1 : ℝ) by norm_num)
    filter_upwards [hbound, eventually_ge_atTop (1 : ℝ)] with x hx hx1
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (Real.log_nonneg hx1) U),
      Real.norm_of_nonneg (Real.rpow_nonneg (by positivity : 0 ≤ x) (1 / 2 : ℝ)),
      one_mul] at hx
    simpa [Real.sqrt_eq_rpow] using hx
  exact tendsto_natCast_atTop_atTop.eventually hreal

def Richert418BombieriVinogradov : Prop :=
  ∀ U : ℝ, 0 < U →
    ∃ C : ℝ, 0 < C ∧ ∃ K : ℝ, 0 < K ∧
      ∀ᶠ N : ℕ in Filter.atTop, 2 ≤ N →
        ∑ q ∈ Finset.Icc 1 (LiuWeight.panModulusCutoff N C),
          primeAPPrefixMaxError N q ≤
            K * (N : ℝ) / Real.log N ^ U

theorem richert418_of_standardBombieriVinogradov
    (hBV : BombieriVinogradov.StandardBombieriVinogradov) :
    Richert418BombieriVinogradov := by
  intro U hU
  obtain ⟨B, hB, K, hK, hstandard⟩ := hBV U hU
  let C : ℝ := B + 1
  let kappa : ℝ := 2 / Real.log 2
  refine ⟨C, by dsimp [C]; linarith, K + kappa, by
    dsimp [kappa]
    positivity, ?_⟩
  filter_upwards [hstandard, wu189_eventually_log_rpow_le_sqrt U,
    eventually_ge_atTop (3 : ℕ)] with N hstandardN hlogSqrt hN
  intro hN2
  let Qsmall := LiuWeight.panModulusCutoff N C
  let Qlarge := LiuWeight.panModulusCutoff N B
  have hQ : Qsmall ≤ Qlarge := by
    dsimp [Qsmall, Qlarge, C]
    exact wu189_panModulusCutoff_add_one_le N B hN
  have hstandardSmall :
      (∑ q ∈ Finset.Icc 1 Qsmall,
        BombieriVinogradov.standardPrimeAPPrefixMaxError N q) ≤
        ∑ q ∈ Finset.Icc 1 Qlarge,
          BombieriVinogradov.standardPrimeAPPrefixMaxError N q := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · exact Finset.Icc_subset_Icc_right hQ
    · intro q hq hnot
      exact BombieriVinogradov.standardPrimeAPPrefixMaxError_nonneg N q
  have hstandardBound :
      (∑ q ∈ Finset.Icc 1 Qlarge,
        BombieriVinogradov.standardPrimeAPPrefixMaxError N q) ≤
        K * (N : ℝ) / Real.log N ^ U := by
    exact hstandardN hN2
  have hcut :
      (Qsmall : ℝ) ≤ Real.sqrt N := by
    dsimp [Qsmall, C]
    exact wu189_panModulusCutoff_cast_le_sqrt N (B + 1) hN (by linarith)
  have hlogPos : 0 < Real.log (N : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hsqrtPay :
      Real.sqrt N ≤ (N : ℝ) / Real.log N ^ U := by
    apply (le_div_iff₀ (Real.rpow_pos_of_pos hlogPos U)).2
    calc
      Real.sqrt N * Real.log N ^ U ≤ Real.sqrt N * Real.sqrt N :=
        mul_le_mul_of_nonneg_left hlogSqrt (Real.sqrt_nonneg _)
      _ = (N : ℝ) := Real.mul_self_sqrt (by positivity)
  have hkappaNonneg : 0 ≤ kappa := by
    dsimp [kappa]
    positivity
  have hkappaPay :
      (Qsmall : ℝ) * kappa ≤
        kappa * (N : ℝ) / Real.log N ^ U := by
    calc
      (Qsmall : ℝ) * kappa ≤ Real.sqrt N * kappa := by gcongr
      _ ≤ ((N : ℝ) / Real.log N ^ U) * kappa := by gcongr
      _ = kappa * (N : ℝ) / Real.log N ^ U := by ring
  calc
    (∑ q ∈ Finset.Icc 1 (LiuWeight.panModulusCutoff N C),
        primeAPPrefixMaxError N q) ≤
        (∑ q ∈ Finset.Icc 1 Qsmall,
          BombieriVinogradov.standardPrimeAPPrefixMaxError N q) +
          (Qsmall : ℝ) * kappa := by
      simpa [Qsmall, kappa] using
        sum_primeAPPrefixMaxError_le_standard_add N Qsmall
    _ ≤ (∑ q ∈ Finset.Icc 1 Qlarge,
          BombieriVinogradov.standardPrimeAPPrefixMaxError N q) +
          (Qsmall : ℝ) * kappa := by
      exact add_le_add hstandardSmall (le_refl _)
    _ ≤ K * (N : ℝ) / Real.log N ^ U +
          kappa * (N : ℝ) / Real.log N ^ U := by
      exact add_le_add hstandardBound hkappaPay
    _ = (K + kappa) * (N : ℝ) / Real.log N ^ U := by ring

theorem richert418_of_nonprincipalPrimitivePsi
    (hSW : NonprincipalPrimitivePsiSiegelWalfiszSource) :
    Richert418BombieriVinogradov :=
  richert418_of_standardBombieriVinogradov
    (standardBombieriVinogradov_of_nonprincipalPrimitivePsi hSW)

end Bombieri1965Richert418

end

end AnalyticNumberTheory.LargeSieve

end

section

-- Source: MathlibNt.AnalyticNumberTheory.BombieriVinogradov.Bombieri1965Richert418Unconditional

namespace AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418

theorem rawLandauSiegelLowerBound : RawLandauSiegelLowerBound := by
  intro η hη
  obtain ⟨c, hc, hbound⟩ :=
    Bombieri1965Theorem4.exists_uniform_quadratic_LFunction_one_lower_bound η hη
  exact ⟨c, hc, fun q _ χ hprim hquad hχ => hbound q χ hprim hχ hquad⟩

theorem nonprincipalPrimitivePsiSiegelWalfiszSource :
    NonprincipalPrimitivePsiSiegelWalfiszSource :=
  nonprincipalPrimitivePsiSiegelWalfiszSource_of_rawLandauSiegelLowerBound
    rawLandauSiegelLowerBound standardBVCanonicalSmoothing_contDiff
    standardBVCanonicalSmoothing_nonneg standardBVCanonicalSmoothing_support
    standardBVCanonicalSmoothing_mass_one

theorem richert418 : Richert418BombieriVinogradov :=
  richert418_of_nonprincipalPrimitivePsi nonprincipalPrimitivePsiSiegelWalfiszSource

end AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.ConvolutionBV

namespace Wu2008DoubleSieve

open Finset Filter

open scoped Classical Topology

open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418

noncomputable def convolutionAPError {k : ℕ} (N Q : ℕ)
    (W : Fin k → Finset ℕ) : ℝ :=
  ∑ d ∈ Icc 1 Q, (convolutionCoeff W d : ℝ) *
    ∑ q ∈ (Icc 1 (Q / d)).filter (fun q => q.Coprime (d * N)),
      |primeAPError N (d * q) N|

theorem convolutionAPError_eq_support_sum {k : ℕ} (N Q : ℕ)
    (W : Fin k → Finset ℕ) :
    convolutionAPError N Q W =
      ∑ d ∈ (Fintype.piFinset W).image (fun t => ∏ j, t j),
        (convolutionCoeff W d : ℝ) *
          ∑ q ∈ (Icc 1 (Q / d)).filter (fun q => q.Coprime (d * N)),
            |primeAPError N (d * q) N| := by
  let S := (Fintype.piFinset W).image (fun t => ∏ j, t j)
  let r := fun d => (convolutionCoeff W d : ℝ) *
    ∑ q ∈ (Icc 1 (Q / d)).filter (fun q => q.Coprime (d * N)),
      |primeAPError N (d * q) N|
  change ∑ d ∈ Icc 1 Q, r d = ∑ d ∈ S, r d
  calc
    _ = ∑ d ∈ Icc 1 Q ∪ S, r d := by
      apply sum_subset subset_union_left
      intro d _ hd
      by_cases hd0 : d = 0
      · simp [r, hd0]
      have hQd : Q < d := by
        simp only [mem_Icc] at hd
        omega
      simp [r, Nat.div_eq_of_lt hQd]
    _ = ∑ d ∈ S, r d := by
      symm
      apply sum_subset subset_union_right
      intro d _ hd
      have hzero : convolutionCoeff W d = 0 := by
        apply Nat.eq_zero_of_not_pos
        intro hpos
        obtain ⟨t, ht, hprod⟩ := convolutionCoeff_pos_iff.mp hpos
        exact hd (mem_image.mpr ⟨t, Fintype.mem_piFinset.mpr ht, hprod⟩)
      simp [r, hzero]

theorem primeAPError_mod_residue (N m : ℕ) :
    primeAPError N m N = primeAPError N m (N % m) := by
  unfold primeAPError MathlibNt.SieveTheory.BombieriVinogradov.primesInAP
  simp only [Nat.ModEq, Nat.mod_mod]
  rfl

theorem abs_primeAPError_le_prefix (N m : ℕ) (hN : 2 ≤ N)
    (hm : 0 < m) (hcop : N.Coprime m) :
    |primeAPError N m N| ≤ primeAPPrefixMaxError N m := by
  rw [primeAPError_mod_residue]
  apply (abs_primeAPError_le_residueMax ?_).trans
    (primeAPResidueMaxError_le_prefixMax (mem_Icc.mpr ⟨hN, le_rfl⟩))
  simp only [AnalyticNumberTheory.Sieve.unitResidues, mem_filter, mem_range]
  exact ⟨Nat.mod_lt N hm, (ZMod.coprime_mod_iff_coprime N m).mpr hcop⟩

theorem sum_multiples_eq (Q d : ℕ) (hd : 0 < d) (E : ℕ → ℝ) :
    (∑ q ∈ Icc 1 (Q / d), E (d * q)) =
      ∑ m ∈ (Icc 1 Q).filter (fun m => d ∣ m), E m := by
  apply sum_bij (fun q _ => d * q)
  · intro q hq
    obtain ⟨hq1, hqQ⟩ := mem_Icc.mp hq
    exact mem_filter.mpr ⟨mem_Icc.mpr
      ⟨Nat.mul_pos hd hq1, by
        have := (Nat.le_div_iff_mul_le hd).mp hqQ
        simpa [Nat.mul_comm] using this⟩, dvd_mul_right d q⟩
  · intro a _ b _ hab
    exact Nat.eq_of_mul_eq_mul_left hd hab
  · intro m hm
    obtain ⟨hm, hdm⟩ := mem_filter.mp hm
    refine ⟨m / d, mem_Icc.mpr ⟨?_, Nat.div_le_div_right (mem_Icc.mp hm).2⟩,
      Nat.mul_div_cancel' hdm⟩
    exact Nat.div_pos (Nat.le_of_dvd (mem_Icc.mp hm).1 hdm) hd
  · intro _ _
    rfl

private theorem wu191_divisor_filter_eq {Q m : ℕ} (hm : m ∈ Icc 1 Q) :
    (Icc 1 Q).filter (fun d => d ∣ m) = m.divisors := by
  ext d
  simp only [mem_filter, mem_Icc, Nat.mem_divisors]
  constructor
  · rintro ⟨_, hdm⟩
    exact ⟨hdm, Nat.ne_of_gt (mem_Icc.mp hm).1⟩
  · rintro ⟨hdm, hmn⟩
    exact ⟨⟨Nat.pos_of_dvd_of_pos hdm (Nat.pos_of_ne_zero hmn),
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hmn) hdm).trans (mem_Icc.mp hm).2⟩, hdm⟩

theorem convolutionAPError_le_divisor_sum {k N Q : ℕ}
    (W : Fin k → Finset ℕ) (hN : 2 ≤ N)
    (hW : ∀ j p, p ∈ W j → p.Coprime N) :
    convolutionAPError N Q W ≤
      ∑ m ∈ Icc 1 Q,
        ((∑ d ∈ m.divisors, convolutionCoeff W d : ℕ) : ℝ) *
          primeAPPrefixMaxError N m := by
  let E := primeAPPrefixMaxError N
  have hmajor :
      convolutionAPError N Q W ≤
        ∑ d ∈ Icc 1 Q, (convolutionCoeff W d : ℝ) *
          ∑ m ∈ (Icc 1 Q).filter (fun m => d ∣ m), E m := by
    apply sum_le_sum
    intro d hd
    by_cases hσ : convolutionCoeff W d = 0
    · simp [hσ]
    have hdN := convolutionCoeff_coprime hW (Nat.pos_of_ne_zero hσ)
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    rw [← sum_multiples_eq Q d (mem_Icc.mp hd).1 E]
    calc
      _ ≤ ∑ q ∈ (Icc 1 (Q / d)).filter (fun q => q.Coprime (d * N)),
          E (d * q) := by
        apply sum_le_sum
        intro q hq
        obtain ⟨hq, hcop⟩ := mem_filter.mp hq
        apply abs_primeAPError_le_prefix N (d * q) hN
          (Nat.mul_pos (mem_Icc.mp hd).1 (mem_Icc.mp hq).1)
        exact hdN.symm.mul_right (hcop.of_dvd_right (dvd_mul_left N d)).symm
      _ ≤ ∑ q ∈ Icc 1 (Q / d), E (d * q) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          (fun q _ _ => primeAPPrefixMaxError_nonneg N (d * q))
  refine hmajor.trans_eq ?_
  simp_rw [sum_filter, mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  apply sum_congr rfl
  intro m hm
  rw [← sum_filter]
  rw [wu191_divisor_filter_eq hm, ← sum_mul, Nat.cast_sum]

theorem convolutionAPError_le_maximal_sum {i k N Q : ℕ} {α : ℝ}
    (W : Fin i → Finset ℕ) (hik : i ≤ k)
    (hN : 2 ≤ N) (hQN : Q ≤ N) (hα : 0 < α)
    (hW : ∀ j p, p ∈ W j →
      p.Prime ∧ p.Coprime N ∧ (N : ℝ) ^ α ≤ (p : ℝ)) :
    convolutionAPError N Q W ≤
      (max 1 (1 / α)) ^ k * ∑ m ∈ Icc 1 Q, primeAPPrefixMaxError N m := by
  apply (convolutionAPError_le_divisor_sum W hN (fun j p hp => (hW j p hp).2.1)).trans
  rw [mul_sum]
  apply sum_le_sum
  intro m hm
  apply mul_le_mul_of_nonneg_right _ (primeAPPrefixMaxError_nonneg N m)
  exact convolutionCoeff_divisor_mass_le_depth W hik (by omega)
    (mem_Icc.mp hm).1 ((mem_Icc.mp hm).2.trans hQN) hα
    (fun j p hp => ⟨(hW j p hp).1, (hW j p hp).2.2⟩)

noncomputable def convolutionModulusCutoff (N : ℕ) (δ : ℝ) : ℕ :=
  ⌊(N : ℝ) ^ (1 / 2 - δ)⌋₊

theorem eventually_log_rpow_le_rpow (B : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, Real.log (N : ℝ) ^ B ≤ (N : ℝ) ^ δ := by
  have hbound := (isLittleO_log_rpow_rpow_atTop B hδ).bound (show (0 : ℝ) < 1 by norm_num)
  have hreal : ∀ᶠ x : ℝ in atTop, Real.log x ^ B ≤ x ^ δ := by
    filter_upwards [hbound, eventually_ge_atTop (1 : ℝ)] with x hx hx1
    simpa only [Real.norm_of_nonneg (Real.rpow_nonneg (Real.log_nonneg hx1) B),
      Real.norm_of_nonneg (Real.rpow_nonneg (by positivity : 0 ≤ x) δ), one_mul] using hx
  exact tendsto_natCast_atTop_atTop.eventually hreal

theorem convolutionModulusCutoff_le_self {N : ℕ} {δ : ℝ}
    (hN : 1 ≤ N) (hδ : 0 < δ) : convolutionModulusCutoff N δ ≤ N := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hpow : (N : ℝ) ^ (1 / 2 - δ) ≤ (N : ℝ) := by
    calc
      _ ≤ (N : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hN' (by linarith)
      _ = _ := Real.rpow_one _
  exact_mod_cast (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg N) _)).trans hpow

theorem convolutionModulusCutoff_eventually_le_pan (B : ℝ) {δ : ℝ}
    (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, convolutionModulusCutoff N δ ≤
      MathlibNt.SieveTheory.LiuWeight.panModulusCutoff N B := by
  filter_upwards [eventually_log_rpow_le_rpow B hδ,
    eventually_ge_atTop (2 : ℕ)] with N hlog hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hl : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hN)
  unfold convolutionModulusCutoff MathlibNt.SieveTheory.LiuWeight.panModulusCutoff
  apply Nat.floor_mono
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hl B)).mpr
  calc
    (N : ℝ) ^ (1 / 2 - δ) * Real.log (N : ℝ) ^ B ≤
        (N : ℝ) ^ (1 / 2 - δ) * (N : ℝ) ^ δ :=
      mul_le_mul_of_nonneg_left hlog (Real.rpow_nonneg hN0.le _)
    _ = (N : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hN0]
      congr 1
      ring

theorem convolution_bombieri_vinogradov (k : ℕ) {α δ A : ℝ}
    (hα : 0 < α) (hδ : 0 < δ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ i : ℕ, i ≤ k → ∀ W : Fin i → Finset ℕ,
        (∀ j p, p ∈ W j →
          p.Prime ∧ p.Coprime N ∧ (N : ℝ) ^ α ≤ (p : ℝ)) →
        convolutionAPError N (convolutionModulusCutoff N δ) W ≤
          C * (N : ℝ) / Real.log N ^ A := by
  obtain ⟨B, _, K, hK, hBV⟩ := richert418 A hA
  let M : ℝ := (max 1 (1 / α)) ^ k
  have hM : 0 < M := pow_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) _
  refine ⟨M * K, mul_pos hM hK, ?_⟩
  apply eventually_atTop.mp
  filter_upwards [hBV, convolutionModulusCutoff_eventually_le_pan B hδ,
    eventually_ge_atTop (2 : ℕ)] with N hBVN hcut hN
  intro i hik W hW
  calc
    convolutionAPError N (convolutionModulusCutoff N δ) W ≤
        M * ∑ m ∈ Icc 1 (convolutionModulusCutoff N δ), primeAPPrefixMaxError N m :=
      convolutionAPError_le_maximal_sum W hik hN
        (convolutionModulusCutoff_le_self (by omega) hδ) hα hW
    _ ≤ M * ∑ m ∈ Icc 1 (MathlibNt.SieveTheory.LiuWeight.panModulusCutoff N B),
        primeAPPrefixMaxError N m := by
      apply mul_le_mul_of_nonneg_left _ hM.le
      exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl hcut)
        (fun m _ _ => primeAPPrefixMaxError_nonneg N m)
    _ ≤ M * (K * (N : ℝ) / Real.log N ^ A) :=
      mul_le_mul_of_nonneg_left (hBVN hN) hM.le
    _ = (M * K) * (N : ℝ) / Real.log N ^ A := by ring

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.ConvolutionWuBoxes

namespace Wu2008DoubleSieve

open Finset Filter

open scoped Classical Topology

noncomputable def convolutionWuWindows {i : ℕ} (N : ℕ) (Δ : ℝ)
    (V : Fin i → ℝ) : Fin i → Finset ℕ :=
  fun j => primeWindow N (V j / Δ) (V j)

theorem mem_convolutionWuWindows {i N p : ℕ} {Δ : ℝ} {V : Fin i → ℝ} {j : Fin i} :
    p ∈ convolutionWuWindows N Δ V j ↔
      p.Prime ∧ p.Coprime N ∧ V j / Δ ≤ (p : ℝ) ∧ (p : ℝ) < V j :=
  mem_primeWindow

theorem convolutionWuWindows_eventually_lower_cutoff {η : ℝ} (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, ∀ Δ : ℝ,
      1 + Real.log (N : ℝ) ^ (-4 : ℝ) ≤ Δ →
      Δ < 1 + 2 * Real.log (N : ℝ) ^ (-4 : ℝ) →
      ∀ V : ℝ, (N : ℝ) ^ η ≤ V →
        (N : ℝ) ^ (η / 2) ≤ V / Δ := by
  have hpow : ∀ᶠ N : ℕ in atTop, (3 : ℝ) ≤ (N : ℝ) ^ (η / 2) :=
    ((tendsto_rpow_atTop (show 0 < η / 2 by positivity)).comp
      tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 3)
  have hlog : ∀ᶠ N : ℕ in atTop, (1 : ℝ) ≤ Real.log (N : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop 1)
  filter_upwards [hpow, hlog, eventually_ge_atTop (1 : ℕ)] with N hpowN hlogN hN
  intro Δ hΔlo hΔhi V hV
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hlog0 : 0 ≤ Real.log (N : ℝ) := by linarith
  have hsmall : Real.log (N : ℝ) ^ (-4 : ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hlogN (by norm_num)
  have hΔ0 : 0 < Δ := by
    have := Real.rpow_nonneg hlog0 (-4)
    linarith
  have hΔpow : Δ ≤ (N : ℝ) ^ (η / 2) := by linarith
  apply (le_div_iff₀ hΔ0).mpr
  calc
    (N : ℝ) ^ (η / 2) * Δ ≤ (N : ℝ) ^ (η / 2) * (N : ℝ) ^ (η / 2) :=
      mul_le_mul_of_nonneg_left hΔpow (Real.rpow_nonneg hN0.le _)
    _ = (N : ℝ) ^ η := by
      rw [← Real.rpow_add hN0]
      congr 1
      ring
    _ ≤ V := hV

theorem wu_convolution_bombieri_vinogradov (k : ℕ) {δ A : ℝ}
    (hδ : 0 < δ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ i : ℕ, i ≤ k → ∀ Δ : ℝ,
        1 + Real.log (N : ℝ) ^ (-4 : ℝ) ≤ Δ →
        Δ < 1 + 2 * Real.log (N : ℝ) ^ (-4 : ℝ) →
        ∀ V : Fin i → ℝ, (∀ j, (N : ℝ) ^ (δ ^ (k + 1)) ≤ V j) →
          convolutionAPError N (convolutionModulusCutoff N δ)
            (convolutionWuWindows N Δ V) ≤ C * (N : ℝ) / Real.log N ^ A := by
  have hη : 0 < δ ^ (k + 1) := pow_pos hδ _
  obtain ⟨C, hC, N₁, hBV⟩ :=
    convolution_bombieri_vinogradov k (show 0 < δ ^ (k + 1) / 2 by positivity) hδ hA
  obtain ⟨N₂, hcut⟩ := eventually_atTop.mp (convolutionWuWindows_eventually_lower_cutoff hη)
  refine ⟨C, hC, max N₁ N₂, ?_⟩
  intro N hN i hik Δ hΔlo hΔhi V hV
  apply hBV N ((le_max_left _ _).trans hN) i hik
  intro j p hp
  obtain ⟨hp, hcop, hlow, _⟩ := mem_convolutionWuWindows.mp hp
  exact ⟨hp, hcop,
    (hcut N ((le_max_right _ _).trans hN) Δ hΔlo hΔhi (V j) (hV j)).trans hlow⟩

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.BoxMassPNT

namespace Wu2008DoubleSieve

open Finset Filter

open scoped Classical Topology

open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418

noncomputable def boxPrimePrefix (x : ℕ) : Finset ℕ :=
  (range (x + 1)).filter Nat.Prime

theorem mem_boxPrimePrefix {x p : ℕ} :
    p ∈ boxPrimePrefix x ↔ p.Prime ∧ p ≤ x := by
  simp only [boxPrimePrefix, mem_filter, mem_range, Nat.lt_succ_iff, and_comm]

theorem boxPrimePrefix_card_eq_primesInAP (x : ℕ) :
    (boxPrimePrefix x).card =
      MathlibNt.SieveTheory.BombieriVinogradov.primesInAP x 1 0 := by
  unfold boxPrimePrefix MathlibNt.SieveTheory.BombieriVinogradov.primesInAP
  congr 1
  ext p
  simp [Nat.ModEq]
  exact fun _ _ => Nat.mod_one p

theorem boxPrimePrefix_trueLi (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      ∀ x : ℕ, 2 ≤ x → x ≤ X →
        |((boxPrimePrefix x).card : ℝ) - logarithmicIntegral x| ≤
          C * (X : ℝ) / Real.log X ^ A := by
  obtain ⟨B, _, C, hC, hBV⟩ := richert418 A hA
  have hcut : ∀ᶠ X : ℕ in atTop,
      1 ≤ MathlibNt.SieveTheory.LiuWeight.panModulusCutoff X B := by
    filter_upwards [convolutionModulusCutoff_eventually_le_pan B
      (show (0 : ℝ) < 1 / 4 by norm_num),
      eventually_ge_atTop (1 : ℕ)] with X hX hX1
    apply le_trans _ hX
    unfold convolutionModulusCutoff
    apply (Nat.le_floor_iff (Real.rpow_nonneg (Nat.cast_nonneg X) _)).mpr
    simpa only [Nat.cast_one] using
      Real.one_le_rpow (show (1 : ℝ) ≤ X by exact_mod_cast hX1)
        (show (0 : ℝ) ≤ 1 / 2 - 1 / 4 by norm_num)
  refine ⟨C, hC, ?_⟩
  apply eventually_atTop.mp
  filter_upwards [hBV, hcut, eventually_ge_atTop (2 : ℕ)] with X hBVX hcutX hX
  intro x hx hxX
  have hres : 0 ∈ AnalyticNumberTheory.Sieve.unitResidues 1 := by
    simp [AnalyticNumberTheory.Sieve.unitResidues]
  calc
    _ = |primeAPError x 1 0| := by
      simp [primeAPError, boxPrimePrefix_card_eq_primesInAP]
    _ ≤ primeAPPrefixMaxError X 1 :=
      (abs_primeAPError_le_residueMax hres).trans
        (primeAPResidueMaxError_le_prefixMax (mem_Icc.mpr ⟨hx, hxX⟩))
    _ ≤ ∑ q ∈ Icc 1 (MathlibNt.SieveTheory.LiuWeight.panModulusCutoff X B),
        primeAPPrefixMaxError X q :=
      single_le_sum (fun q _ => primeAPPrefixMaxError_nonneg X q)
        (mem_Icc.mpr ⟨le_rfl, hcutX⟩)
    _ ≤ C * (X : ℝ) / Real.log X ^ A := hBVX hX

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SignedSieveRemainder

namespace Wu2008DoubleSieve

open Finset

open scoped Classical

open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418

open MathlibNt.SieveTheory.LinearSieve

noncomputable def goldbachDivisible (N d : ℕ) : Finset ℕ :=
  (range (N + 1)).filter (fun p => p.Prime ∧ d ∣ N - p)

noncomputable def sourceSequenceCount (N d q : ℕ) : ℕ :=
  ((goldbachDivisible N d).filter (fun p => q ∣ N - p)).card

theorem goldbachDivisible_card_eq_AP (N d : ℕ) :
    (goldbachDivisible N d).card =
      MathlibNt.SieveTheory.BombieriVinogradov.primesInAP N d N := by
  unfold goldbachDivisible MathlibNt.SieveTheory.BombieriVinogradov.primesInAP
  congr 1
  apply filter_congr
  intro p hp
  rw [Nat.modEq_iff_dvd' (by have := mem_range.mp hp; omega)]

theorem sourceSequenceCount_eq_AP (N : ℕ) {d q : ℕ} (hcop : d.Coprime q) :
    sourceSequenceCount N d q =
      MathlibNt.SieveTheory.BombieriVinogradov.primesInAP N (d * q) N := by
  rw [← goldbachDivisible_card_eq_AP]
  unfold sourceSequenceCount
  congr 1
  ext p
  simp only [goldbachDivisible, mem_filter]
  constructor
  · rintro ⟨⟨hp, hprime, hd⟩, hq⟩
    exact ⟨hp, hprime, hcop.mul_dvd_of_dvd_of_dvd hd hq⟩
  · rintro ⟨hp, hprime, hdq⟩
    exact ⟨⟨hp, hprime, (dvd_mul_right d q).trans hdq⟩,
      (dvd_mul_left q d).trans hdq⟩

noncomputable def sourceSequenceRemainder (N d q : ℕ) : ℝ :=
  (sourceSequenceCount N d q : ℝ) -
    logarithmicIntegral N / (Nat.totient (d * q) : ℝ)

theorem sourceSequenceRemainder_eq_AP (N : ℕ) {d q : ℕ} (hcop : d.Coprime q) :
    sourceSequenceRemainder N d q = primeAPError N (d * q) N := by
  simp only [sourceSequenceRemainder, sourceSequenceCount_eq_AP N hcop, primeAPError]

noncomputable def ordinarySievePrimeProduct (M : ℕ) (z : ℝ) : ℕ :=
  ∏ p ∈ primeWindow M 0 z, p

theorem ordinarySievePrimeProduct_pos (M : ℕ) (z : ℝ) :
    0 < ordinarySievePrimeProduct M z :=
  prod_pos (fun _p hp => (mem_primeWindow.mp hp).1.pos)

theorem ordinarySievePrimeProduct_coprime (M : ℕ) (z : ℝ) :
    (ordinarySievePrimeProduct M z).Coprime M :=
  Nat.Coprime.prod_left (fun _p hp => (mem_primeWindow.mp hp).2.1)

noncomputable def ordinaryRosserWeight (upper : Bool) (N d D : ℕ) (z : ℝ)
    (q : ℕ) : ℝ :=
  if upper then upperRosserWeight (ordinarySievePrimeProduct (d * N) z) D q
  else lowerRosserWeight (ordinarySievePrimeProduct (d * N) z) D q

theorem ordinaryRosserWeight_abs_le_one (upper : Bool) (N d D q : ℕ) (z : ℝ) :
    |ordinaryRosserWeight upper N d D z q| ≤ 1 := by
  cases upper
  · exact abs_lowerRosserWeight_le_one _ _ _
  · exact abs_upperRosserWeight_le_one _ _ _

theorem ordinaryRosserWeight_support {upper : Bool} {N d D Q q : ℕ} {z : ℝ}
    (hD : D ≤ Q / d + 1) (hq : ordinaryRosserWeight upper N d D z q ≠ 0) :
    q ∈ (Icc 1 (Q / d)).filter (fun q => q.Coprime (d * N)) := by
  have hdiv : q ∣ ordinarySievePrimeProduct (d * N) z := by
    cases upper
    · exact lowerRosserWeight_dvd hq
    · exact upperRosserWeight_dvd hq
  have hlevel : q < D := by
    cases upper
    · exact lowerRosserWeight_lt_level hq
    · exact upperRosserWeight_lt_level hq
  exact mem_filter.mpr ⟨mem_Icc.mpr
    ⟨Nat.pos_of_dvd_of_pos hdiv (ordinarySievePrimeProduct_pos _ _), by omega⟩,
    (ordinarySievePrimeProduct_coprime _ _).of_dvd_left hdiv⟩

noncomputable def ordinaryRosserRemainder (upper : Bool) (N d D : ℕ)
    (z : ℝ) : ℝ :=
  ∑ q ∈ (ordinarySievePrimeProduct (d * N) z).divisors,
    ordinaryRosserWeight upper N d D z q * sourceSequenceRemainder N d q

theorem ordinaryRosserRemainder_le_AP {upper : Bool} {N d D Q : ℕ} (z : ℝ)
    (hD : D ≤ Q / d + 1) :
    |ordinaryRosserRemainder upper N d D z| ≤
      ∑ q ∈ (Icc 1 (Q / d)).filter (fun q => q.Coprime (d * N)),
        |primeAPError N (d * q) N| := by
  let P := ordinarySievePrimeProduct (d * N) z
  let T := (Icc 1 (Q / d)).filter (fun q => q.Coprime (d * N))
  let f := fun q => ordinaryRosserWeight upper N d D z q *
    sourceSequenceRemainder N d q
  have hsum : (∑ q ∈ P.divisors, f q) = ∑ q ∈ T, f q := by
    calc
      _ = ∑ q ∈ P.divisors ∪ T, f q := by
        apply sum_subset subset_union_left
        intro q _ hq
        have hz : ordinaryRosserWeight upper N d D z q = 0 := by
          by_contra hn
          have hd : q ∣ P := by
            cases upper
            · exact lowerRosserWeight_dvd hn
            · exact upperRosserWeight_dvd hn
          exact hq (Nat.mem_divisors.mpr ⟨hd, (ordinarySievePrimeProduct_pos _ _).ne'⟩)
        simp [f, hz]
      _ = ∑ q ∈ T, f q := by
        symm
        apply sum_subset subset_union_right
        intro q _ hq
        have hz : ordinaryRosserWeight upper N d D z q = 0 := by
          by_contra hn
          exact hq (ordinaryRosserWeight_support hD hn)
        simp [f, hz]
  change |∑ q ∈ P.divisors, f q| ≤ _
  rw [hsum]
  apply (abs_sum_le_sum_abs f T).trans
  apply sum_le_sum
  intro q hq
  have hc := (mem_filter.mp hq).2
  have hdc : d.Coprime q :=
    (hc.of_dvd_right (dvd_mul_right d N)).symm
  change |ordinaryRosserWeight upper N d D z q * sourceSequenceRemainder N d q| ≤ _
  rw [abs_mul, sourceSequenceRemainder_eq_AP N hdc]
  exact (mul_le_mul_of_nonneg_right (ordinaryRosserWeight_abs_le_one upper N d D q z)
    (abs_nonneg _)).trans_eq (one_mul _)

noncomputable def convolutionRosserRemainder {i : ℕ} (N : ℕ)
    (W : Fin i → Finset ℕ) (upper : Bool) (D : ℕ → ℕ) (z : ℕ → ℝ) : ℝ :=
  ∑ d ∈ (Fintype.piFinset W).image (fun t => ∏ j, t j),
    (convolutionCoeff W d : ℝ) * ordinaryRosserRemainder upper N d (D d) (z d)

theorem convolutionRosserRemainder_le_AP {i N Q : ℕ} (W : Fin i → Finset ℕ)
    (upper : Bool) (D : ℕ → ℕ) (z : ℕ → ℝ)
    (hD : ∀ d ∈ (Fintype.piFinset W).image (fun t => ∏ j, t j),
      D d ≤ Q / d + 1) :
    |convolutionRosserRemainder N W upper D z| ≤ convolutionAPError N Q W := by
  rw [convolutionAPError_eq_support_sum]
  unfold convolutionRosserRemainder
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro d hd
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  exact mul_le_mul_of_nonneg_left (ordinaryRosserRemainder_le_AP (z d) (hD d hd))
    (Nat.cast_nonneg _)

theorem finite_rosser_family_remainder_le_AP {i N Q L : ℕ}
    (W : Fin i → Finset ℕ) (upper : Fin L → Bool)
    (D : Fin L → ℕ → ℕ) (z : Fin L → ℕ → ℝ)
    (hD : ∀ l, ∀ d ∈ (Fintype.piFinset W).image (fun t => ∏ j, t j),
      D l d ≤ Q / d + 1) :
    |∑ l, convolutionRosserRemainder N W (upper l) (D l) (z l)| ≤
      (L : ℝ) * convolutionAPError N Q W := by
  calc
    _ ≤ ∑ l, |convolutionRosserRemainder N W (upper l) (D l) (z l)| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ _l : Fin L, convolutionAPError N Q W :=
      sum_le_sum (fun l _ => convolutionRosserRemainder_le_AP W (upper l) (D l) (z l)
        (hD l))
    _ = _ := by simp

theorem wu_signed_rosser_bombieri_vinogradov (k L : ℕ) {δ A : ℝ}
    (hδ : 0 < δ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      ∀ i : ℕ, i ≤ k → ∀ Δ : ℝ,
        1 + Real.log (N : ℝ) ^ (-4 : ℝ) ≤ Δ →
        Δ < 1 + 2 * Real.log (N : ℝ) ^ (-4 : ℝ) →
        ∀ V : Fin i → ℝ, (∀ j, (N : ℝ) ^ (δ ^ (k + 1)) ≤ V j) →
        ∀ upper : Fin L → Bool, ∀ D : Fin L → ℕ → ℕ, ∀ z : Fin L → ℕ → ℝ,
        (∀ l, ∀ d ∈ (Fintype.piFinset (convolutionWuWindows N Δ V)).image
            (fun t => ∏ j, t j), D l d ≤ convolutionModulusCutoff N δ / d + 1) →
        |∑ l, convolutionRosserRemainder N (convolutionWuWindows N Δ V)
          (upper l) (D l) (z l)| ≤
            (L : ℝ) * (C * (N : ℝ) / Real.log N ^ A) := by
  obtain ⟨C, hC, N0, hBV⟩ := wu_convolution_bombieri_vinogradov k hδ hA
  refine ⟨C, hC, N0, ?_⟩
  intro N hN i hik Δ hlo hhi V hV upper D z hD
  exact (finite_rosser_family_remainder_le_AP _ upper D z hD).trans
    (mul_le_mul_of_nonneg_left (hBV N hN i hik Δ hlo hhi V hV) (Nat.cast_nonneg L))

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.BoxMassFinite

namespace Wu2008DoubleSieve

open Finset Filter

open scoped Classical Topology

open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418

theorem box_trueLi_sub_lower {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    (b - a) / Real.log b ≤ logarithmicIntegral b - logarithmicIntegral a := by
  have hia := MathlibNt.SieveTheory.LiuWeight.liuLogarithmicIntegrand_intervalIntegrable ha
  have hib := MathlibNt.SieveTheory.LiuWeight.liuLogarithmicIntegrand_intervalIntegrable
    (ha.trans hab)
  have hi := MathlibNt.SieveTheory.LiuWeight.liuLogarithmicIntegrand_intervalIntegrable_of_two_le
    ha hab
  have heq : logarithmicIntegral b - logarithmicIntegral a =
      ∫ t in a..b, 1 / Real.log t := by
    simp only [logarithmicIntegral,
      MathlibNt.SieveTheory.LiuWeight.liuLogarithmicIntegral, zero_add]
    exact intervalIntegral.integral_interval_sub_left hib hia
  rw [heq]
  calc
    _ = ∫ _t in a..b, 1 / Real.log b := by
      rw [intervalIntegral.integral_const]
      simp only [smul_eq_mul, div_eq_mul_inv, one_mul]
    _ ≤ _ := by
      apply intervalIntegral.integral_mono_on hab intervalIntegrable_const hi
      intro t ht
      exact one_div_le_one_div_of_le (Real.log_pos (by linarith [ht.1]))
        (Real.log_le_log (by linarith [ht.1]) ht.2)

theorem boxPrimePrefix_subset_window_union {N : ℕ} (hN : N ≠ 0)
    {Y V z : ℝ} (hzY : z ≤ Y) :
    boxPrimePrefix ⌈V⌉₊ ⊆
      boxPrimePrefix ⌈Y⌉₊ ∪ primeWindow N Y V ∪
        largePrimeDivisors N z ∪ {⌈V⌉₊} := by
  intro p hp
  obtain ⟨hp, hpV⟩ := mem_boxPrimePrefix.mp hp
  by_cases hpY : p ≤ ⌈Y⌉₊
  · exact mem_union_left _ (mem_union_left _ (mem_union_left _
      (mem_boxPrimePrefix.mpr ⟨hp, hpY⟩)))
  by_cases he : p = ⌈V⌉₊
  · exact mem_union_right _ (mem_singleton.mpr he)
  have hYp : Y ≤ (p : ℝ) :=
    (Nat.le_ceil Y).trans (by exact_mod_cast (show ⌈Y⌉₊ ≤ p by omega))
  have hpV' : (p : ℝ) < V := Nat.lt_ceil.mp (by omega)
  by_cases hcop : p.Coprime N
  · exact mem_union_left _ (mem_union_left _ (mem_union_right _
      (mem_primeWindow.mpr ⟨hp, hcop, hYp, hpV'⟩)))
  · have hd : p ∣ N := Classical.not_not.mp ((hp.coprime_iff_not_dvd).not.mp hcop)
    exact mem_union_left _ (mem_union_right _
      (mem_largePrimeDivisors.mpr ⟨hp, hd, hN, hzY.trans hYp⟩))

theorem boxPrimePrefix_card_le_window {N : ℕ} (hN : N ≠ 0)
    {Y V z : ℝ} (hzY : z ≤ Y) :
    ((boxPrimePrefix ⌈V⌉₊).card : ℝ) ≤
      (boxPrimePrefix ⌈Y⌉₊).card + (primeWindow N Y V).card +
        (largePrimeDivisors N z).card + 1 := by
  have h := card_le_card (boxPrimePrefix_subset_window_union hN hzY (V := V))
  have hu := card_union_le
    (boxPrimePrefix ⌈Y⌉₊ ∪ primeWindow N Y V ∪ largePrimeDivisors N z) {⌈V⌉₊}
  have hu' := card_union_le
    (boxPrimePrefix ⌈Y⌉₊ ∪ primeWindow N Y V) (largePrimeDivisors N z)
  have hu'' := card_union_le (boxPrimePrefix ⌈Y⌉₊) (primeWindow N Y V)
  simp only [card_singleton] at hu
  have hn : (boxPrimePrefix ⌈V⌉₊).card ≤
      (boxPrimePrefix ⌈Y⌉₊).card + (primeWindow N Y V).card +
        (largePrimeDivisors N z).card + 1 := by omega
  exact_mod_cast hn

theorem box_card_le_mul_reciprocal_mass (N : ℕ) (Y V : ℝ) :
    ((primeWindow N Y V).card : ℝ) ≤
      V * ∑ p ∈ primeWindow N Y V, (1 : ℝ) / p := by
  rw [mul_sum]
  calc
    _ = ∑ _p ∈ primeWindow N Y V, (1 : ℝ) := by simp
    _ ≤ _ := ?_
  apply sum_le_sum
  intro p hp
  obtain ⟨hp, _, _, hpV⟩ := mem_primeWindow.mp hp
  rw [mul_one_div]
  exact (le_div_iff₀ (by exact_mod_cast hp.pos)).mpr (by simpa using hpV.le)

theorem box_reciprocal_mass_trueLi_lower (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ N : ℕ, 1 < N →
      ∀ κ : ℝ, 0 < κ → ∀ Y V : ℝ,
        2 ≤ Y → Y ≤ V → (N : ℝ) ^ κ ≤ Y → X₀ ≤ ⌈V⌉₊ →
        (V - Y - 1) / Real.log (⌈V⌉₊ : ℝ) ≤
          V * (∑ p ∈ primeWindow N Y V, (1 : ℝ) / p) +
            1 / κ + 1 + 2 * (C * (⌈V⌉₊ : ℝ) / Real.log (⌈V⌉₊ : ℝ) ^ A) := by
  obtain ⟨C, hC, X₀, hPNT⟩ := boxPrimePrefix_trueLi A hA
  refine ⟨C, hC, X₀, ?_⟩
  intro N hN κ hκ Y V hY hYV hlow hX
  have hY0 : 0 ≤ Y := by linarith
  have hcY : (2 : ℝ) ≤ ⌈Y⌉₊ := hY.trans (Nat.le_ceil Y)
  have hcYV : (⌈Y⌉₊ : ℝ) ≤ ⌈V⌉₊ := by exact_mod_cast Nat.ceil_mono hYV
  have hcV : (2 : ℝ) ≤ ⌈V⌉₊ := hcY.trans hcYV
  have hP := hPNT ⌈V⌉₊ hX ⌈V⌉₊ (by exact_mod_cast hcV) le_rfl
  have hQ := hPNT ⌈V⌉₊ hX ⌈Y⌉₊ (by exact_mod_cast hcY) (Nat.ceil_mono hYV)
  have hcount := boxPrimePrefix_card_le_window (by omega : N ≠ 0) hlow (V := V)
  have hbad := largePrimeDivisors_card_le_inv hN (by omega : 0 < N) le_rfl hκ
  have hmass := box_card_le_mul_reciprocal_mass N Y V
  have hli := box_trueLi_sub_lower hcY hcYV
  have hlog : 0 < Real.log (⌈V⌉₊ : ℝ) := Real.log_pos (by linarith)
  have hend : V - Y - 1 ≤ (⌈V⌉₊ : ℝ) - ⌈Y⌉₊ := by
    have := Nat.ceil_lt_add_one hY0
    have := Nat.le_ceil V
    linarith
  have hlen := div_le_div_of_nonneg_right hend hlog.le
  have hP' := (abs_le.mp hP).1
  have hQ' := (abs_le.mp hQ).2
  linarith

end Wu2008DoubleSieve

end
