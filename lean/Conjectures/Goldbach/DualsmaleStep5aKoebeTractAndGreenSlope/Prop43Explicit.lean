import Conjectures.Goldbach.DualsmaleChebyshevMarkovAndSqrtCounting.FirstInv
import Conjectures.Goldbach.DualsmaleStep5aKoebeTractAndGreenSlope.Prop43Telescope2

noncomputable section

namespace DualSmale.Step5a

open DualSmale DualSmale.Proofs Polynomial Complex Filter Metric Set Topology MeasureTheory
open scoped Topology BigOperators Interval Classical

def normalizePoly (P : ℂ[X]) (a : ℂ) : ℂ[X] :=
  C (P.derivative.eval a)⁻¹ * (P.comp (X + C a) - C (P.eval a))

lemma derivative_normalizePoly (P : ℂ[X]) (a : ℂ) :
    (normalizePoly P a).derivative =
      C (P.derivative.eval a)⁻¹ * P.derivative.comp (X + C a) := by
  unfold normalizePoly
  rw [Polynomial.derivative_C_mul, Polynomial.derivative_sub, Polynomial.derivative_C, sub_zero,
    Polynomial.derivative_comp, Polynomial.derivative_add, Polynomial.derivative_X,
    Polynomial.derivative_C, add_zero, one_mul]

theorem affine_invariance_norm {d : ℕ} (hd : 2 ≤ d) {P : ℂ[X]} (hdeg : P.natDegree = d)
    (a : ℂ) (ha : P.derivative.eval a ≠ 0) :
    IsNormalized d (normalizePoly P a) := by
  set Q := normalizePoly P a
  have hinv_ne : (P.derivative.eval a)⁻¹ ≠ 0 := inv_ne_zero ha
  have hcomp_deg : (P.comp (X + C a)).natDegree = d := by
    rw [Polynomial.natDegree_comp, hdeg, Polynomial.natDegree_X_add_C, mul_one]
  have hsub_deg : (P.comp (X + C a) - C (P.eval a)).natDegree = d := by
    have hlt : (C (P.eval a)).natDegree < (P.comp (X + C a)).natDegree := by
      rw [Polynomial.natDegree_C, hcomp_deg]; omega
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, hcomp_deg]
  have hQdeg : Q.natDegree = d := by
    dsimp [Q, normalizePoly]
    rw [Polynomial.natDegree_C_mul hinv_ne, hsub_deg]
  have hQ0 : Q.eval 0 = 0 := by simp [Q, normalizePoly]
  have hQderiv : Q.derivative = C (P.derivative.eval a)⁻¹ * P.derivative.comp (X + C a) :=
    derivative_normalizePoly P a
  have hQ'0 : Q.derivative.eval 0 = 1 := by
    rw [hQderiv]; simp [inv_mul_cancel₀ ha]
  exact ⟨hQdeg, hQ0, hQ'0⟩

def prop43T (a δ B t_hi Q_hi : ℝ) : ℝ :=
  max (16 * t_hi / δ + 1) ((32 * t_hi ^ 2 * Q_hi * (2 * (B + t_hi) + δ) ^ 2) / a ^ 4 + 1)

def prop43R0 (a δ B t_hi Q_lo Q_hi : ℝ) : ℝ :=
  let m : ℝ := min a (min δ 1) / 1000
  let s_test : ℝ := 1 - 1 / (prop43T a δ B t_hi Q_hi + 2)
  max 1 (max (4 * (B + (t_hi / Q_lo) * (s_test / (1 - s_test) ^ 2)) + 1)
    (2 * m * (2 / a ^ 4) * (2 * (B + t_hi) + 1) ^ 2 + 1))

def prop43BTel (a δ B t_hi Q_lo Q_hi : ℝ) : ℝ :=
  let m : ℝ := min a (min δ 1) / 1000
  let c_min : ℝ := (1 / (8 * Real.pi)) * (Real.log 2 / 2) ^ 2
  let r₀ : ℝ := prop43R0 a δ B t_hi Q_lo Q_hi
  let L_const : ℝ := 11 + Real.sqrt (400 * t_hi / m) +
    Real.sqrt (4 * (4 * (48 * Real.pi / 7)) * 72 / c_min)
  let C_P_lin : ℝ := max 0 (Real.log (2 / a ^ 4)) + 4 * Real.log ((B + t_hi) + 2) + 20 * (1 + 40 * (14 : ℝ))
  let K_P : ℝ := (48 * Real.pi / 7) * C_P_lin ^ 2
  let K_F : ℝ := (48 * Real.pi / 7) * (50 * (14 : ℝ)) ^ 2
  let K_H : ℝ := 48 * Real.pi / 7
  let K_I : ℝ := 4 * (48 * Real.pi / 7)
  9 * Real.log (16 * (18 : ℝ) ^ 4 * r₀) +
    Real.log (K_P / c_min) + 2 * Real.log (max 1 (K_H / c_min)) +
    2 * Real.log (max 1 (K_I / c_min)) + 2 * Real.log (max 1 (K_F / c_min)) +
    28 * Real.log L_const + 1

def prop43CFinal (a δ B _t_lo t_hi Q_lo Q_hi : ℝ) : ℝ :=
  let r₀ := prop43R0 a δ B t_hi Q_lo Q_hi
  max (200 / a * (16 * r₀ + 1)) (8 * Real.exp (prop43BTel a δ B t_hi Q_lo Q_hi / 6) + 128 * r₀ + 1)

def prop43MinDeg (a δ B t_lo t_hi Q_lo Q_hi : ℝ) : ℝ :=
  let r₀ := prop43R0 a δ B t_hi Q_lo Q_hi
  max 3 (max (a / (50 * r₀) + 3) (max (200 * (16 * r₀ + 2) / a)
    ((200 * (20 : ℝ) ^ 5 * prop43CFinal a δ B t_lo t_hi Q_lo Q_hi / a + 2) ^ 4)))

lemma prop43CFinal_pos {a δ B t_lo t_hi Q_lo Q_hi : ℝ} :
    0 < prop43CFinal a δ B t_lo t_hi Q_lo Q_hi := by
  unfold prop43CFinal
  have hr0 : 1 ≤ prop43R0 a δ B t_hi Q_lo Q_hi := le_max_left _ _
  exact lt_of_lt_of_le (by positivity : 0 < 8 * Real.exp (prop43BTel a δ B t_hi Q_lo Q_hi / 6) + 128 * prop43R0 a δ B t_hi Q_lo Q_hi + 1)
    (le_max_right _ _)

lemma prop43MinDeg_ge_three (a δ B t_lo t_hi Q_lo Q_hi : ℝ) :
    (3 : ℝ) ≤ prop43MinDeg a δ B t_lo t_hi Q_lo Q_hi :=
  le_max_left 3 _

lemma prop43MinDeg_ge_r0_inv (a δ B t_lo t_hi Q_lo Q_hi : ℝ) :
    a / (50 * prop43R0 a δ B t_hi Q_lo Q_hi) + 3 ≤ prop43MinDeg a δ B t_lo t_hi Q_lo Q_hi :=
  (le_max_left _ _).trans (le_max_right 3 _)

lemma prop43MinDeg_ge_r0_lin (a δ B t_lo t_hi Q_lo Q_hi : ℝ) :
    200 * (16 * prop43R0 a δ B t_hi Q_lo Q_hi + 2) / a ≤ prop43MinDeg a δ B t_lo t_hi Q_lo Q_hi :=
  (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right 3 _))

lemma prop43MinDeg_ge_pow4 (a δ B t_lo t_hi Q_lo Q_hi : ℝ) :
    (200 * (20 : ℝ) ^ 5 * prop43CFinal a δ B t_lo t_hi Q_lo Q_hi / a + 2) ^ 4 ≤
      prop43MinDeg a δ B t_lo t_hi Q_lo Q_hi :=
  (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right 3 _))

set_option maxHeartbeats 1200000 in
theorem prop_4_3_explicit_bound
    {d : ℕ} {a δ B t_lo t_hi Q_lo Q_hi : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (_hB : 0 ≤ B)
    (ht_lo : 0 < t_lo) (ht_hi : t_lo ≤ t_hi) (hQ_lo : 0 < Q_lo) (hQ_hi : Q_lo ≤ Q_hi)
    (hd_min : prop43MinDeg a δ B t_lo t_hi Q_lo Q_hi ≤ (d : ℝ))
    {P_poly : ℂ[X]} (hP : IsNormalized d P_poly)
    (hweak_crit : ∀ z : ℂ, P_poly.derivative.eval z = 0 → ‖P_poly.eval z‖ ≤ ‖z‖ / (d : ℝ))
    (hcount : ∀ s : ℝ, 0 < s →
      (((criticalCopies P_poly).filter (fun z => ‖z‖ ≤ s)).card : ℝ) ≤ 14 * Real.sqrt ((d : ℝ) * s))
    {w₁ w₂ v₁ v₂ e₁ e₂ z₁ z₂ : ℂ} {t₁ t₂ : ℝ} {φ₁ φ₂ : ℂ → ℂ}
    (ht1_lo : t_lo ≤ t₁) (ht1_hi : t₁ ≤ t_hi) (ht2_lo : t_lo ≤ t₂) (ht2_hi : t₂ ≤ t_hi)
    (he1 : ‖e₁‖ = 1) (he2 : ‖e₂‖ = 1)
    (hv1 : v₁ = w₁ + (t₁ : ℂ) * e₁) (hv2 : v₂ = w₂ + (t₂ : ℂ) * e₂)
    (hv1_a : a ≤ ‖v₁‖) (hv2_a : a ≤ ‖v₂‖) (hv12_δ : δ ≤ ‖v₁ - v₂‖)
    (_hw1_B : ‖w₁‖ ≤ B) (_hw2_B : ‖w₂‖ ≤ B)
    (hφ1_B : ‖φ₁ 0‖ ≤ B) (hφ2_B : ‖φ₂ 0‖ ≤ B)
    (hQ1_lo : Q_lo ≤ ‖P_poly.derivative.eval (φ₁ 0)‖) (hQ1_hi : ‖P_poly.derivative.eval (φ₁ 0)‖ ≤ Q_hi)
    (hQ2_lo : Q_lo ≤ ‖P_poly.derivative.eval (φ₂ 0)‖) (hQ2_hi : ‖P_poly.derivative.eval (φ₂ 0)‖ ≤ Q_hi)
    (hφ1_diff : DifferentiableOn ℂ φ₁ (Metric.ball 0 1)) (hφ1_inj : InjOn φ₁ (Metric.ball 0 1))
    (hφ1_inv : ∀ ξ ∈ Metric.ball (0 : ℂ) 1, P_poly.eval (φ₁ ξ) = w₁ + (t₁ : ℂ) * ξ)
    (hφ1_end : Tendsto (fun s : ℝ => φ₁ ((s : ℂ) * e₁)) (𝓝[<] 1) (𝓝 z₁))
    (hφ2_diff : DifferentiableOn ℂ φ₂ (Metric.ball 0 1)) (hφ2_inj : InjOn φ₂ (Metric.ball 0 1))
    (hφ2_inv : ∀ ξ ∈ Metric.ball (0 : ℂ) 1, P_poly.eval (φ₂ ξ) = w₂ + (t₂ : ℂ) * ξ)
    (hφ2_end : Tendsto (fun s : ℝ => φ₂ ((s : ℂ) * e₂)) (𝓝[<] 1) (𝓝 z₂)) :
    min ‖z₁‖ ‖z₂‖ ≤ prop43CFinal a δ B t_lo t_hi Q_lo Q_hi * Real.sqrt (d : ℝ) * (Real.log (d : ℝ)) ^ 5 := by
  let C_cnt : ℝ := 14
  have hC_cnt_pos : 0 < C_cnt := by norm_num
  let m : ℝ := min a (min δ 1) / 1000
  have hm_pos : 0 < m := by dsimp [m]; positivity
  have hm_le_a : m ≤ a / 1000 := by dsimp [m]; linarith [min_le_left a (min δ 1)]
  have hm_le_δ : m ≤ δ / 1000 := by dsimp [m]; linarith [(min_le_right a (min δ 1)).trans (min_le_left δ 1)]
  have hm_le_1 : m ≤ 1 / 1000 := by dsimp [m]; linarith [(min_le_right a (min δ 1)).trans (min_le_right δ 1)]
  have ht_hi_pos : 0 < t_hi := lt_of_lt_of_le ht_lo ht_hi
  let Vmax : ℝ := B + t_hi
  have hVmax_pos : 0 < Vmax := by dsimp [Vmax]; linarith
  let T : ℝ := max (16 * t_hi / δ + 1)
    ((32 * t_hi ^ 2 * Q_hi * (2 * Vmax + δ) ^ 2) / a ^ 4 + 1)
  have hT_pos : 0 < T := lt_of_lt_of_le (by positivity : 0 < 16 * t_hi / δ + 1) (le_max_left _ _)
  let s_test : ℝ := 1 - 1 / (T + 2)
  have hs_test0 : 0 < s_test := by
    dsimp [s_test]
    have : 1 / (T + 2) < 1 / 2 := div_lt_div_of_pos_left one_pos (by norm_num) (by linarith)
    linarith
  have hs_test1 : s_test < 1 := by dsimp [s_test]; linarith [show (0 : ℝ) < 1 / (T + 2) by positivity]
  let c_min : ℝ := (1 / (8 * Real.pi)) * (Real.log 2 / 2) ^ 2
  have hcmin_pos : 0 < c_min := by
    dsimp [c_min]; have : 0 < Real.log 2 := Real.log_pos (by norm_num); positivity
  let L_const : ℝ := 11 + Real.sqrt (400 * t_hi / m) +
    Real.sqrt (4 * (4 * (48 * Real.pi / 7)) * 72 / c_min)
  have hLconst_ge11 : 11 ≤ L_const := by
    dsimp [L_const]; linarith [Real.sqrt_nonneg (400 * t_hi / m),
      Real.sqrt_nonneg (4 * (4 * (48 * Real.pi / 7)) * 72 / c_min)]
  let C_P_lin : ℝ := max 0 (Real.log (2 / a ^ 4)) + 4 * Real.log (Vmax + 2) + 20 * (1 + 40 * C_cnt)
  have hCP_pos : 0 < C_P_lin := by
    have h1 : 0 ≤ max 0 (Real.log (2 / a ^ 4)) := le_max_left _ _
    have h2 : 0 ≤ Real.log (Vmax + 2) := Real.log_nonneg (by linarith)
    dsimp [C_P_lin]; linarith
  let K_P : ℝ := (48 * Real.pi / 7) * C_P_lin ^ 2
  let K_F : ℝ := (48 * Real.pi / 7) * (50 * C_cnt) ^ 2
  have hKP_pos : 0 < K_P := by dsimp [K_P]; positivity
  have hKF_pos : 0 < K_F := by dsimp [K_F]; positivity
  let K_H : ℝ := 48 * Real.pi / 7
  let K_I : ℝ := 4 * (48 * Real.pi / 7)
  have hKH_pos : 0 < K_H := by dsimp [K_H]; positivity
  have hKI_pos : 0 < K_I := by dsimp [K_I]; positivity
  have hr₀_eq : prop43R0 a δ B t_hi Q_lo Q_hi =
      max 1 (max (4 * (B + (t_hi / Q_lo) * (s_test / (1 - s_test) ^ 2)) + 1)
        (2 * m * (2 / a ^ 4) * (2 * Vmax + 1) ^ 2 + 1)) := rfl
  have hBtel_eq : prop43BTel a δ B t_hi Q_lo Q_hi =
      9 * Real.log (16 * (18 : ℝ) ^ 4 * prop43R0 a δ B t_hi Q_lo Q_hi) +
        Real.log (K_P / c_min) + 2 * Real.log (max 1 (K_H / c_min)) +
        2 * Real.log (max 1 (K_I / c_min)) + 2 * Real.log (max 1 (K_F / c_min)) +
        28 * Real.log L_const + 1 := rfl
  have hCfinal_eq : prop43CFinal a δ B t_lo t_hi Q_lo Q_hi =
      max (200 / a * (16 * prop43R0 a δ B t_hi Q_lo Q_hi + 1))
        (8 * Real.exp (prop43BTel a δ B t_hi Q_lo Q_hi / 6) + 128 * prop43R0 a δ B t_hi Q_lo Q_hi + 1) := rfl
  have hCfinal_pos : 0 < prop43CFinal a δ B t_lo t_hi Q_lo Q_hi := prop43CFinal_pos
  have hd_ge3_r : (3 : ℝ) ≤ (d : ℝ) := (prop43MinDeg_ge_three a δ B t_lo t_hi Q_lo Q_hi).trans hd_min
  have hd_r0_inv : a / (50 * prop43R0 a δ B t_hi Q_lo Q_hi) + 3 ≤ (d : ℝ) :=
    (prop43MinDeg_ge_r0_inv a δ B t_lo t_hi Q_lo Q_hi).trans hd_min
  have hd_r0_lin : 200 * (16 * prop43R0 a δ B t_hi Q_lo Q_hi + 2) / a ≤ (d : ℝ) :=
    (prop43MinDeg_ge_r0_lin a δ B t_lo t_hi Q_lo Q_hi).trans hd_min
  have hpow4 : (200 * (20 : ℝ) ^ 5 * prop43CFinal a δ B t_lo t_hi Q_lo Q_hi / a + 2) ^ 4 ≤ (d : ℝ) :=
    (prop43MinDeg_ge_pow4 a δ B t_lo t_hi Q_lo Q_hi).trans hd_min
  clear hd_min
  generalize prop43CFinal a δ B t_lo t_hi Q_lo Q_hi = C_final at *
  generalize prop43BTel a δ B t_hi Q_lo Q_hi = B_tel at *
  generalize prop43R0 a δ B t_hi Q_lo Q_hi = r₀ at *
  have hr₀_ge1 : 1 ≤ r₀ := by rw [hr₀_eq]; exact le_max_left _ _
  have hr₀_ge_B : 4 * (B + (t_hi / Q_lo) * (s_test / (1 - s_test) ^ 2)) + 1 ≤ r₀ := by
    rw [hr₀_eq]; exact (le_max_left _ _).trans (le_max_right 1 _)
  have hr₀_ge_m : 2 * m * (2 / a ^ 4) * (2 * Vmax + 1) ^ 2 ≤ r₀ := by
    have h1 : 2 * m * (2 / a ^ 4) * (2 * Vmax + 1) ^ 2 + 1 ≤ r₀ := by
      rw [hr₀_eq]; exact (le_max_right _ _).trans (le_max_right 1 _)
    linarith only [h1]
  have hr₀_pos : 0 < r₀ := by linarith only [hr₀_ge1]
  have hd3 : 3 ≤ d := by exact_mod_cast hd_ge3_r
  have hd2 : 2 ≤ d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hL_ge1 : 1 ≤ Real.log (d : ℝ) := by
    rw [Real.le_log_iff_exp_le hd_pos]
    exact le_trans Real.exp_one_lt_d9.le (by linarith only [hd_ge3_r])
  have hd2_big : (m / 100) / ((d : ℝ) ^ 2) ≤ (m / (4 * (a * (d : ℝ) / 200))) * r₀ := by
    have hd_ge : a / (50 * r₀) ≤ (d : ℝ) := by linarith only [hd_r0_inv]
    have h1 := (div_le_iff₀ (by positivity : 0 < 50 * r₀)).mp hd_ge
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have hrew : m / 100 * (4 * (a * (d : ℝ) / 200)) = (m * (d : ℝ)) * (a / 5000) := by ring
    have hrew2 : m * r₀ * (d : ℝ) ^ 2 = (m * (d : ℝ)) * (r₀ * (d : ℝ)) := by ring
    rw [hrew, hrew2]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have h1' : a ≤ 50 * (r₀ * (d : ℝ)) := by linear_combination h1
    linarith only [h1', ha]
  have h16r0_lt_lin : 16 * r₀ + 1 < a * (d : ℝ) / 200 := by
    have h3 := (div_le_iff₀ ha).mp hd_r0_lin
    rw [lt_div_iff₀ (by norm_num)]
    linarith only [h3]
  have hR_lt_lin : Real.exp (B_tel / 6) * Real.sqrt (d : ℝ) * (Real.log (d : ℝ)) ^ 5 < a * (d : ℝ) / 200 := by
    have hlog_le : Real.log (d : ℝ) ≤ 20 * (d : ℝ) ^ (1 / 20 : ℝ) := by
      have h1 : Real.log ((d : ℝ) ^ (1 / 20 : ℝ)) ≤ (d : ℝ) ^ (1 / 20 : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hd_pos _)
      rw [Real.log_rpow hd_pos] at h1; linarith
    have hpow5 : (Real.log (d : ℝ)) ^ 5 ≤ (20 : ℝ) ^ 5 * (d : ℝ) ^ (1 / 4 : ℝ) := by
      have h1 := pow_le_pow_left₀ (by linarith) hlog_le 5
      rw [mul_pow, ← Real.rpow_natCast ((d : ℝ) ^ (1 / 20 : ℝ)) 5, ← Real.rpow_mul hd_pos.le] at h1
      norm_num at h1 ⊢; exact h1
    have hd14 : 200 * (20 : ℝ) ^ 5 * C_final / a + 2 ≤ (d : ℝ) ^ (1 / 4 : ℝ) := by
      calc 200 * (20 : ℝ) ^ 5 * C_final / a + 2
          = ((200 * (20 : ℝ) ^ 5 * C_final / a + 2) ^ 4) ^ (1 / 4 : ℝ) := by
            rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (by positivity)]; norm_num
        _ ≤ (d : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) hpow4 (by norm_num)
    have hexp_lt : Real.exp (B_tel / 6) ≤ C_final := by
      rw [hCfinal_eq]
      have := le_max_right (200 / a * (16 * r₀ + 1)) (8 * Real.exp (B_tel / 6) + 128 * r₀ + 1)
      linarith [Real.exp_pos (B_tel / 6)]
    have hK_lt : 200 * (20 : ℝ) ^ 5 * Real.exp (B_tel / 6) < a * (d : ℝ) ^ (1 / 4 : ℝ) := by
      have h1 : 200 * (20 : ℝ) ^ 5 * Real.exp (B_tel / 6) ≤ 200 * (20 : ℝ) ^ 5 * C_final :=
        mul_le_mul_of_nonneg_left hexp_lt (by norm_num)
      have h2 : 200 * (20 : ℝ) ^ 5 * C_final / a < (d : ℝ) ^ (1 / 4 : ℝ) := by linarith
      have h3 := (div_lt_iff₀ ha).mp h2; linarith only [h1, h3]
    have hprod_d : Real.sqrt (d : ℝ) * (d : ℝ) ^ (1 / 4 : ℝ) * (d : ℝ) ^ (1 / 4 : ℝ) = (d : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hd_pos, ← Real.rpow_add hd_pos]; norm_num
    rw [lt_div_iff₀ (by norm_num)]
    calc Real.exp (B_tel / 6) * Real.sqrt (d : ℝ) * (Real.log (d : ℝ)) ^ 5 * 200
        ≤ Real.exp (B_tel / 6) * Real.sqrt (d : ℝ) * ((20 : ℝ) ^ 5 * (d : ℝ) ^ (1 / 4 : ℝ)) * 200 := by
          gcongr
      _ = (200 * (20 : ℝ) ^ 5 * Real.exp (B_tel / 6)) * (Real.sqrt (d : ℝ) * (d : ℝ) ^ (1 / 4 : ℝ)) := by ring
      _ < (a * (d : ℝ) ^ (1 / 4 : ℝ)) * (Real.sqrt (d : ℝ) * (d : ℝ) ^ (1 / 4 : ℝ)) :=
          mul_lt_mul_of_pos_right hK_lt (by positivity)
      _ = a * (Real.sqrt (d : ℝ) * (d : ℝ) ^ (1 / 4 : ℝ) * (d : ℝ) ^ (1 / 4 : ℝ)) := by ring
      _ = a * (d : ℝ) := by rw [hprod_d]
  have hC_ge_128 : 128 * r₀ ≤ C_final := by
    rw [hCfinal_eq]
    have h1 := le_max_right (200 / a * (16 * r₀ + 1)) (8 * Real.exp (B_tel / 6) + 128 * r₀ + 1)
    have h2 := Real.exp_pos (B_tel / 6)
    linarith only [h1, h2]
  have hC_ge_exp : 8 * Real.exp (B_tel / 6) ≤ C_final := by
    rw [hCfinal_eq]
    have h1 := le_max_right (200 / a * (16 * r₀ + 1)) (8 * Real.exp (B_tel / 6) + 128 * r₀ + 1)
    linarith only [h1, hr₀_pos]
  clear hr₀_eq hCfinal_eq hd_r0_inv hd_r0_lin hpow4
  set R : ℝ := min (a * (d : ℝ) / 200) (min (‖z₁‖ / 8) (‖z₂‖ / 8))
  by_cases hR_small : R ≤ 16 * r₀
  · have hmin_eq : min (‖z₁‖ / 8) (‖z₂‖ / 8) = min ‖z₁‖ ‖z₂‖ / 8 := by
      rcases le_total ‖z₁‖ ‖z₂‖ with h | h
      · rw [min_eq_left h, min_eq_left (div_le_div_of_nonneg_right h (by norm_num))]
      · rw [min_eq_right h, min_eq_right (div_le_div_of_nonneg_right h (by norm_num))]
    have hmin_le : min ‖z₁‖ ‖z₂‖ / 8 ≤ 16 * r₀ := by
      dsimp [R] at hR_small
      rw [min_le_iff] at hR_small
      rcases hR_small with h1 | h2
      · exfalso; linarith
      · rwa [← hmin_eq]
    have h1 : min ‖z₁‖ ‖z₂‖ ≤ 128 * r₀ := by linarith
    have hC_ge : 128 * r₀ ≤ C_final := hC_ge_128
    have hsqrt_ge1 : 1 ≤ Real.sqrt (d : ℝ) := by rw [Real.le_sqrt (by norm_num) hd_pos.le]; norm_num; exact_mod_cast (show 1 ≤ d by omega)
    have hpow5_ge1 : 1 ≤ (Real.log (d : ℝ)) ^ 5 := one_le_pow₀ hL_ge1
    calc min ‖z₁‖ ‖z₂‖ ≤ 128 * r₀ := h1
      _ ≤ C_final := hC_ge
      _ = C_final * 1 * 1 := by ring
      _ ≤ C_final * Real.sqrt (d : ℝ) * (Real.log (d : ℝ)) ^ 5 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hsqrt_ge1 hCfinal_pos.le) hpow5_ge1 zero_le_one (by positivity)
  push Not at hR_small
  have hR_ge1 : 1 ≤ R := by linarith
  have hR_pos : 0 < R := by linarith
  have hR_le_lin : R ≤ a * (d : ℝ) / 200 := min_le_left _ _
  have h8R_z1 : 8 * R ≤ ‖z₁‖ := by
    have : R ≤ ‖z₁‖ / 8 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have h8R_z2 : 8 * R ≤ ‖z₂‖ := by
    have : R ≤ ‖z₂‖ / 8 := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  have hcrit_small : ∀ c ∈ Metric.ball (0 : ℂ) (2 * R), P_poly.derivative.eval c = 0 → ‖P_poly.eval c‖ ≤ a / 50 := by
    intro c hcB hcQ
    have h1 := hweak_crit c hcQ
    have h2 : ‖c‖ < 2 * R := mem_ball_zero_iff.mp hcB
    have h3 : 2 * R / (d : ℝ) ≤ a / 100 := by
      rw [div_le_iff₀ hd_pos]
      have : 2 * R ≤ a * (d : ℝ) / 100 := by linarith
      linarith
    have h4 : ‖c‖ / (d : ℝ) ≤ 2 * R / (d : ℝ) := div_le_div_of_nonneg_right h2.le hd_pos.le
    linarith
  have hlog32_lt : 5 * Real.sqrt 2 * Real.log 32 + 1 < 30 := by
    have hrt2 : Real.sqrt 2 ≤ 3 / 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hlog32 : Real.log 32 ≤ 7 / 2 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have he1 : (271 / 100 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      have he7 : (32 : ℝ) ^ 2 < Real.exp 7 := by
        have hp : (271 / 100 : ℝ) ^ 7 < (Real.exp 1) ^ 7 := pow_lt_pow_left₀ he1 (by norm_num) (by norm_num)
        have hnum : (32 : ℝ) ^ 2 < (271 / 100 : ℝ) ^ 7 := by norm_num
        rw [← Real.exp_nat_mul] at hp
        simpa using hnum.trans hp
      have hsq : Real.exp 7 = (Real.exp (7 / 2 : ℝ)) ^ 2 := by rw [sq, ← Real.exp_add]; norm_num
      rw [hsq] at he7
      exact le_of_lt ((sq_lt_sq₀ (by norm_num) (Real.exp_pos _).le).mp he7)
    have hmul : 5 * Real.sqrt 2 * Real.log 32 ≤ 5 * (3 / 2) * (7 / 2) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hrt2 (by norm_num)) hlog32 (Real.log_nonneg (by norm_num)) (by norm_num)
    linarith
  have hcrit_sep : ∀ (v : ℂ), a ≤ ‖v‖ → ∀ c ∈ Metric.ball (0 : ℂ) (2 * R), P_poly.derivative.eval c = 0 →
      (5 * Real.sqrt 2 * Real.log 32 + 1) * m < ‖P_poly.eval c - v‖ := by
    intro v hva c hcB hcQ
    have htri := norm_sub_norm_le v (P_poly.eval c)
    rw [norm_sub_rev] at htri
    have hPc := hcrit_small c hcB hcQ
    have h1 : 49 * a / 50 ≤ ‖P_poly.eval c - v‖ := by linarith
    have hm_pos' : 0 < m := by dsimp [m]; positivity
    have h2 : (5 * Real.sqrt 2 * Real.log 32 + 1) * m < 30 * (a / 1000) :=
      lt_of_lt_of_le (mul_lt_mul_of_pos_right hlog32_lt hm_pos') (mul_le_mul_of_nonneg_left hm_le_a (by norm_num))
    linarith
  let F_P : ℂ → ℂ := fun z =>
    ((2 / a ^ 4 : ℝ) : ℂ) * P_poly.derivative.eval z * (P_poly.eval z - v₁) ^ 2 * (P_poly.eval z - v₂) ^ 2
  let P_ph : ℂ → ℝ := fun z => max (Real.log ‖F_P z‖) 0
  have hFP_diff : DifferentiableOn ℂ F_P (Metric.ball 0 (2 * R)) :=
    ((((differentiable_const _).mul P_poly.derivative.differentiable).mul
      ((P_poly.differentiable.sub (differentiable_const v₁)).pow 2)).mul
      ((P_poly.differentiable.sub (differentiable_const v₂)).pow 2)).differentiableOn
  have hP_ph : IsSubharmonicPhase P_ph 0 (2 * R) := isSubharmonicPhase_log_norm_pos hFP_diff
  have hP_at0 : Real.log 2 ≤ P_ph 0 := by
    refine le_max_left _ _ |> le_trans ?_
    apply Real.log_le_log (by norm_num)
    dsimp [F_P]
    rw [hP.2.1, hP.2.2, mul_one, zero_sub, zero_sub, norm_mul, norm_mul, norm_pow, norm_pow,
      norm_neg, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have h1 : a ^ 2 ≤ ‖v₁‖ ^ 2 := pow_le_pow_left₀ ha.le hv1_a 2
    have h2 : a ^ 2 ≤ ‖v₂‖ ^ 2 := pow_le_pow_left₀ ha.le hv2_a 2
    have h3 : a ^ 4 ≤ ‖v₁‖ ^ 2 * ‖v₂‖ ^ 2 := by
      rw [show a ^ 4 = a ^ 2 * a ^ 2 by ring]
      exact mul_le_mul h1 h2 (sq_nonneg a) (sq_nonneg _)
    have h4 : (2 / a ^ 4) * a ^ 4 = 2 := by field_simp [ha.ne']
    have h5 := mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ 2 / a ^ 4 by positivity)
    linarith
  have hP_pos0 : 0 < P_ph 0 := lt_of_lt_of_le (Real.log_pos (by norm_num)) hP_at0
  have hv1_le_V : ‖v₁‖ ≤ Vmax := by
    rw [hv1]; calc ‖w₁ + (t₁ : ℂ) * e₁‖ ≤ ‖w₁‖ + ‖(t₁ : ℂ) * e₁‖ := norm_add_le _ _
      _ = ‖w₁‖ + t₁ := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), he1, mul_one]
      _ ≤ B + t_hi := by linarith
  have hv2_le_V : ‖v₂‖ ≤ Vmax := by
    rw [hv2]; calc ‖w₂ + (t₂ : ℂ) * e₂‖ ≤ ‖w₂‖ + ‖(t₂ : ℂ) * e₂‖ := norm_add_le _ _
      _ = ‖w₂‖ + t₂ := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), he2, mul_one]
      _ ≤ B + t_hi := by linarith
  have hv12_le : ‖v₁ - v₂‖ ≤ 2 * Vmax := (norm_sub_le v₁ v₂).trans (by linarith)
  have hH1_disj_P : ∀ z ∈ Metric.ball (0 : ℂ) (2 * R), P_ph z * coalescenceH P_poly w₁ e₁ t₁ T φ₁ z = 0 := by
    intro z _
    by_cases hHpos : 0 < coalescenceH P_poly w₁ e₁ t₁ T φ₁ z
    · dsimp [coalescenceH] at hHpos
      split_ifs at hHpos with hzU
      · rcases hzU with ⟨ξ, hξ, rfl⟩
        have hξ_eq : (P_poly.eval (φ₁ ξ) - w₁) / (t₁ : ℂ) = ξ := by
          rw [hφ1_inv ξ hξ, add_sub_cancel_left, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr (by linarith))]
        rw [hξ_eq] at hHpos
        have hgt : T < ((e₁ + ξ) / (e₁ - ξ)).re := by linarith [(lt_max_iff.mp hHpos).resolve_right (lt_irrefl 0)]
        have hT1 : 16 * t₁ / δ < T := by
          have : 16 * t₁ / δ ≤ 16 * t_hi / δ := div_le_div_of_nonneg_right (by linarith) hδ.le
          exact lt_of_le_of_lt this (lt_of_lt_of_le (by linarith) (le_max_left _ _))
        have hT2 : (32 * t₁ ^ 2 * ‖P_poly.derivative.eval (φ₁ 0)‖ * (‖v₁ - v₂‖ + δ) ^ 2) / a ^ 4 < T := by
          have hnum : 32 * t₁ ^ 2 * ‖P_poly.derivative.eval (φ₁ 0)‖ * (‖v₁ - v₂‖ + δ) ^ 2 ≤
              32 * t_hi ^ 2 * Q_hi * (2 * Vmax + δ) ^ 2 := by
            have ht2 : t₁ ^ 2 ≤ t_hi ^ 2 := pow_le_pow_left₀ (by linarith) ht1_hi 2
            have hv2' : (‖v₁ - v₂‖ + δ) ^ 2 ≤ (2 * Vmax + δ) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
            have hQhi_nn : 0 ≤ Q_hi := (lt_of_lt_of_le hQ_lo hQ_hi).le
            exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left ht2 (by norm_num)) hQ1_hi (norm_nonneg _) (by positivity))
              hv2' (by positivity) (by positivity)
          have hdiv := div_le_div_of_nonneg_right hnum (by positivity : 0 ≤ a ^ 4)
          exact lt_of_le_of_lt hdiv (lt_of_lt_of_le (by linarith) (le_max_right _ _))
        have hbd := (coalescence_H_disjoint_P (by linarith) ha hδ he1 hv1 hφ1_diff hφ1_inj hφ1_inv hT_pos hT1 hT2 hξ hgt).2
        have hP0 : P_ph (φ₁ ξ) = 0 := by
          dsimp [P_ph, F_P]
          by_cases h0 : ‖((2 / a ^ 4 : ℝ) : ℂ) * P_poly.derivative.eval (φ₁ ξ) *
              (P_poly.eval (φ₁ ξ) - v₁) ^ 2 * (P_poly.eval (φ₁ ξ) - v₂) ^ 2‖ = 0
          · simp only [h0, Real.log_zero, max_self]
          · exact max_eq_right (Real.log_nonpos (norm_nonneg _) hbd)
        rw [hP0, zero_mul]
      · exact (lt_irrefl 0 hHpos).elim
    · have hH0 : coalescenceH P_poly w₁ e₁ t₁ T φ₁ z = 0 := le_antisymm (not_lt.mp hHpos)
        (by dsimp [coalescenceH]; split_ifs <;> [exact le_max_right _ _; exact le_rfl])
      rw [hH0, mul_zero]
  have hH2_disj_P : ∀ z ∈ Metric.ball (0 : ℂ) (2 * R), P_ph z * coalescenceH P_poly w₂ e₂ t₂ T φ₂ z = 0 := by
    intro z _
    by_cases hHpos : 0 < coalescenceH P_poly w₂ e₂ t₂ T φ₂ z
    · dsimp [coalescenceH] at hHpos
      split_ifs at hHpos with hzU
      · rcases hzU with ⟨ξ, hξ, rfl⟩
        have hξ_eq : (P_poly.eval (φ₂ ξ) - w₂) / (t₂ : ℂ) = ξ := by
          rw [hφ2_inv ξ hξ, add_sub_cancel_left, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr (by linarith))]
        rw [hξ_eq] at hHpos
        have hgt : T < ((e₂ + ξ) / (e₂ - ξ)).re := by linarith [(lt_max_iff.mp hHpos).resolve_right (lt_irrefl 0)]
        have hT1 : 16 * t₂ / δ < T := by
          have : 16 * t₂ / δ ≤ 16 * t_hi / δ := div_le_div_of_nonneg_right (by linarith) hδ.le
          exact lt_of_le_of_lt this (lt_of_lt_of_le (by linarith) (le_max_left _ _))
        have hT2 : (32 * t₂ ^ 2 * ‖P_poly.derivative.eval (φ₂ 0)‖ * (‖v₂ - v₁‖ + δ) ^ 2) / a ^ 4 < T := by
          rw [norm_sub_rev]
          have hnum : 32 * t₂ ^ 2 * ‖P_poly.derivative.eval (φ₂ 0)‖ * (‖v₁ - v₂‖ + δ) ^ 2 ≤
              32 * t_hi ^ 2 * Q_hi * (2 * Vmax + δ) ^ 2 := by
            have ht2 : t₂ ^ 2 ≤ t_hi ^ 2 := pow_le_pow_left₀ (by linarith) ht2_hi 2
            have hv2' : (‖v₁ - v₂‖ + δ) ^ 2 ≤ (2 * Vmax + δ) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
            have hQhi_nn : 0 ≤ Q_hi := (lt_of_lt_of_le hQ_lo hQ_hi).le
            exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left ht2 (by norm_num)) hQ2_hi (norm_nonneg _) (by positivity))
              hv2' (by positivity) (by positivity)
          have hdiv := div_le_div_of_nonneg_right hnum (by positivity : 0 ≤ a ^ 4)
          exact lt_of_le_of_lt hdiv (lt_of_lt_of_le (by linarith) (le_max_right _ _))
        have hbd := (coalescence_H_disjoint_P (by linarith) ha hδ he2 hv2 hφ2_diff hφ2_inj hφ2_inv hT_pos hT1 hT2 hξ hgt).2
        have hP0 : P_ph (φ₂ ξ) = 0 := by
          dsimp [P_ph, F_P]
          have hcomm : ((2 / a ^ 4 : ℝ) : ℂ) * P_poly.derivative.eval (φ₂ ξ) *
              (P_poly.eval (φ₂ ξ) - v₁) ^ 2 * (P_poly.eval (φ₂ ξ) - v₂) ^ 2 =
              ((2 / a ^ 4 : ℝ) : ℂ) * P_poly.derivative.eval (φ₂ ξ) *
              (P_poly.eval (φ₂ ξ) - v₂) ^ 2 * (P_poly.eval (φ₂ ξ) - v₁) ^ 2 := by ring
          rw [hcomm]
          by_cases h0 : ‖((2 / a ^ 4 : ℝ) : ℂ) * P_poly.derivative.eval (φ₂ ξ) *
              (P_poly.eval (φ₂ ξ) - v₂) ^ 2 * (P_poly.eval (φ₂ ξ) - v₁) ^ 2‖ = 0
          · simp only [h0, Real.log_zero, max_self]
          · exact max_eq_right (Real.log_nonpos (norm_nonneg _) hbd)
        rw [hP0, zero_mul]
      · exact (lt_irrefl 0 hHpos).elim
    · have hH0 : coalescenceH P_poly w₂ e₂ t₂ T φ₂ z = 0 := le_antisymm (not_lt.mp hHpos)
        (by dsimp [coalescenceH]; split_ifs <;> [exact le_max_right _ _; exact le_rfl])
      rw [hH0, mul_zero]
  have hN_disj_P_gen : ∀ (vi vj : ℂ), (vi = v₁ ∧ vj = v₂) ∨ (vi = v₂ ∧ vj = v₁) →
      ∀ (h' M' : ℝ), 0 < h' → h' ≤ m / r₀ → 0 < M' → M' ≤ m →
      ∀ z : ℂ, ‖z‖ * h' ≤ M' → P_ph z * switchingPhaseN P_poly vi h' M' z = 0 := by
    intro vi vj hpair h' M' hh' hh'_le hM' hM'_le z hzh
    by_cases hNpos : 0 < switchingPhaseN P_poly vi h' M' z
    · have hbd := (switching_phase_N_bounds hh' hM' hzh rfl).1 hNpos
      have hFvi : ‖P_poly.eval z - vi‖ ≤ 1 := by
        have h1 : (5 * Real.sqrt 2 * Real.log 32 + 1) * M' ≤ 30 * (1 / 1000) :=
          mul_le_mul hlog32_lt.le (hM'_le.trans hm_le_1) hM'.le (by norm_num)
        linarith only [hbd.2.2, h1]
      have hFvj : ‖P_poly.eval z - vj‖ ≤ 2 * Vmax + 1 := by
        have htri : ‖P_poly.eval z - vj‖ ≤ ‖P_poly.eval z - vi‖ + ‖vi - vj‖ := by
          calc ‖P_poly.eval z - vj‖ = ‖(P_poly.eval z - vi) + (vi - vj)‖ := by ring_nf
            _ ≤ _ := norm_add_le _ _
        have hvij : ‖vi - vj‖ ≤ 2 * Vmax := by
          rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hv12_le
          · rw [norm_sub_rev]; exact hv12_le
        linarith
      have hFP_le1 : ‖F_P z‖ ≤ 1 := by
        have hFP_eq : ‖F_P z‖ = (2 / a ^ 4) * ‖P_poly.derivative.eval z‖ * ‖P_poly.eval z - vi‖ ^ 2 * ‖P_poly.eval z - vj‖ ^ 2 := by
          dsimp [F_P]
          rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          · rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; ring
        rw [hFP_eq]
        have h1 : (2 / a ^ 4) * ‖P_poly.derivative.eval z‖ * ‖P_poly.eval z - vi‖ ^ 2 * ‖P_poly.eval z - vj‖ ^ 2 ≤
            (2 / a ^ 4) * (m / r₀) * 1 ^ 2 * (2 * Vmax + 1) ^ 2 := by
          have hsq1 : ‖P_poly.eval z - vi‖ ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hFvi 2
          have hsq2 : ‖P_poly.eval z - vj‖ ^ 2 ≤ (2 * Vmax + 1) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hFvj 2
          have hQle : ‖P_poly.derivative.eval z‖ ≤ m / r₀ := hbd.1.le.trans hh'_le
          gcongr
        have hr0_ge : 2 * m * (2 / a ^ 4) * (2 * Vmax + 1) ^ 2 ≤ r₀ := hr₀_ge_m
        have h2 : (2 / a ^ 4) * (m / r₀) * 1 ^ 2 * (2 * Vmax + 1) ^ 2 ≤ 1 := by
          have hrew : (2 / a ^ 4) * (m / r₀) * 1 ^ 2 * (2 * Vmax + 1) ^ 2 =
              (m * (2 / a ^ 4) * (2 * Vmax + 1) ^ 2) / r₀ := by ring
          rw [hrew, div_le_one hr₀_pos]
          have hpos_m : 0 < m * (2 / a ^ 4) * (2 * Vmax + 1) ^ 2 := by positivity
          linarith [hr0_ge]
        exact h1.trans h2
      have hP0 : P_ph z = 0 := by
        dsimp [P_ph]; by_cases h0 : ‖F_P z‖ = 0
        · simp only [h0, Real.log_zero, max_self]
        · exact max_eq_right (Real.log_nonpos (norm_nonneg _) hFP_le1)
      rw [hP0, zero_mul]
    · have hN0 : switchingPhaseN P_poly vi h' M' z = 0 := le_antisymm (not_lt.mp hNpos)
        (by dsimp [switchingPhaseN]; split_ifs <;> [exact le_max_right _ _; exact le_rfl])
      rw [hN0, mul_zero]
  have htest_pt : ∀ (w e : ℂ) (t : ℝ) (φ : ℂ → ℂ),
      t_lo ≤ t → t ≤ t_hi → ‖e‖ = 1 → ‖φ 0‖ ≤ B → Q_lo ≤ ‖P_poly.derivative.eval (φ 0)‖ →
      DifferentiableOn ℂ φ (Metric.ball 0 1) → InjOn φ (Metric.ball 0 1) →
      (∀ ξ ∈ Metric.ball (0 : ℂ) 1, P_poly.eval (φ ξ) = w + (t : ℂ) * ξ) →
      φ ((s_test : ℂ) * e) ∈ Metric.ball (0 : ℂ) (r₀ / 4) ∧
      Real.log 2 / 2 ≤ coalescenceH P_poly w e t T φ (φ ((s_test : ℂ) * e)) := by
    intro w e t φ htlo hthi he hφB hQlo hφd hφi hφinv
    have hξ_mem : (s_test : ℂ) * e ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs_test0.le, he, mul_one]; exact hs_test1
    have hd0_ne : deriv φ 0 ≠ 0 := deriv_ne_zero_of_injOn isOpen_ball hφd hφi 0 (mem_ball_self zero_lt_one)
    have hchain0 : P_poly.derivative.eval (φ 0) * deriv φ 0 = (t : ℂ) := by
      have h1 := (P_poly.hasDerivAt (φ 0)).comp 0 (hφd.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).hasDerivAt
      have h2 : HasDerivAt (fun u : ℂ => w + (t : ℂ) * u) (t : ℂ) 0 := by simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (t : ℂ)).const_add w
      have hev : (fun u => P_poly.eval (φ u)) =ᶠ[𝓝 (0 : ℂ)] fun u => w + (t : ℂ) * u :=
        Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)) hφinv
      simpa [Function.comp_def] using (h1.congr_of_eventuallyEq hev.symm).unique h2
    have hd0_le : ‖deriv φ 0‖ ≤ t_hi / Q_lo := by
      have ht_nn : 0 ≤ t := (lt_of_lt_of_le ht_lo htlo).le
      have h1 : ‖P_poly.derivative.eval (φ 0)‖ * ‖deriv φ 0‖ = t := by
        have := congrArg norm hchain0
        simpa [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_nn] using this
      rw [le_div_iff₀ hQ_lo]
      calc ‖deriv φ 0‖ * Q_lo ≤ ‖deriv φ 0‖ * ‖P_poly.derivative.eval (φ 0)‖ := mul_le_mul_of_nonneg_left hQlo (norm_nonneg _)
        _ = t := by rw [mul_comm]; exact h1
        _ ≤ t_hi := hthi
    let g : ℂ → ℂ := fun ξ => (φ ξ - φ 0) / deriv φ 0
    have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1) := (hφd.sub (differentiableOn_const _)).div_const _
    have hg_inj : InjOn g (Metric.ball 0 1) := fun z₁ hz₁ z₂ hz₂ heq =>
      hφi hz₁ hz₂ (sub_left_inj.mp ((div_left_inj' hd0_ne).mp heq))
    have hg0 : g 0 = 0 := by simp [g]
    have hdg0 : deriv g 0 = 1 := by
      have h1 := (((hφd.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).hasDerivAt.sub_const (φ 0)).div_const (deriv φ 0)).deriv
      change deriv g 0 = 1; rw [h1, div_self hd0_ne]
    have hgr := (koebe_growth hg_diff hg_inj hg0 hdg0 hξ_mem).2
    have hξ_norm : ‖(s_test : ℂ) * e‖ = s_test := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs_test0.le, he, mul_one]
    rw [hξ_norm] at hgr
    have hφ_norm : ‖φ ((s_test : ℂ) * e)‖ ≤ B + (t_hi / Q_lo) * (s_test / (1 - s_test) ^ 2) := by
      have hsub : ‖φ ((s_test : ℂ) * e) - φ 0‖ ≤ (t_hi / Q_lo) * (s_test / (1 - s_test) ^ 2) := by
        dsimp [g] at hgr; rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hd0_ne)] at hgr
        have := mul_le_mul_of_nonneg_left hd0_le (show (0 : ℝ) ≤ s_test / (1 - s_test) ^ 2 by positivity)
        linarith
      have htri : ‖φ ((s_test : ℂ) * e)‖ ≤ ‖φ 0‖ + ‖φ ((s_test : ℂ) * e) - φ 0‖ := by
        calc ‖φ ((s_test : ℂ) * e)‖ = ‖φ 0 + (φ ((s_test : ℂ) * e) - φ 0)‖ := by ring_nf
          _ ≤ _ := norm_add_le _ _
      linarith
    constructor
    · rw [mem_ball_zero_iff]
      have hr0_big : 4 * (B + (t_hi / Q_lo) * (s_test / (1 - s_test) ^ 2)) + 1 ≤ r₀ := hr₀_ge_B
      linarith
    · dsimp [coalescenceH]
      rw [if_pos ⟨(s_test : ℂ) * e, hξ_mem, rfl⟩, hφinv _ hξ_mem, add_sub_cancel_left,
        mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr (by linarith))]
      refine le_trans ?_ (le_max_left _ _)
      have hne : e - (s_test : ℂ) * e ≠ 0 := by
        intro h0
        have h1 : ((1 - s_test : ℝ) : ℂ) * e = 0 := by push_cast; linear_combination h0
        have h2 := congrArg norm h1
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), he, mul_one, norm_zero] at h2
        linarith
      rw [cayley_poisson_re_eq he hne, hξ_norm]
      have hden : ‖e - (s_test : ℂ) * e‖ = 1 - s_test := by
        have h1 : e - (s_test : ℂ) * e = ((1 - s_test : ℝ) : ℂ) * e := by push_cast; ring
        rw [h1, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), he, mul_one]
      rw [hden]
      have hval : (1 - s_test ^ 2) / (1 - s_test) ^ 2 = 2 * T + 3 := by
        dsimp [s_test]; field_simp [show T + 2 ≠ 0 by linarith]; ring
      rw [hval]
      have hlog2 : Real.log 2 ≤ 1 := by
        rw [Real.log_le_iff_le_exp (by norm_num)]; linarith [Real.add_one_le_exp (1 : ℝ)]
      linarith
  obtain ⟨hy1_ball, hH1_y1⟩ := htest_pt w₁ e₁ t₁ φ₁ ht1_lo ht1_hi he1 hφ1_B hQ1_lo hφ1_diff hφ1_inj hφ1_inv
  obtain ⟨hy2_ball, hH2_y2⟩ := htest_pt w₂ e₂ t₂ φ₂ ht2_lo ht2_hi he2 hφ2_B hQ2_lo hφ2_diff hφ2_inj hφ2_inv
  have hH1_phase : IsSubharmonicPhase (coalescenceH P_poly w₁ e₁ t₁ T φ₁) 0 (2 * R) :=
    isSubharmonicPhase_coalescenceH (by linarith) hR_pos hT_pos he1 hv1 hφ1_diff hφ1_inj hφ1_inv hφ1_end h8R_z1
      (fun c hc hQc hPv => by
        have := hcrit_sep v₁ hv1_a c hc hQc
        rw [hPv, sub_self, norm_zero] at this
        have hlog32 : 0 < Real.log 32 := Real.log_pos (by norm_num)
        have hpos : 0 < (5 * Real.sqrt 2 * Real.log 32 + 1) * m := by positivity
        linarith)
  have hH2_phase : IsSubharmonicPhase (coalescenceH P_poly w₂ e₂ t₂ T φ₂) 0 (2 * R) :=
    isSubharmonicPhase_coalescenceH (by linarith) hR_pos hT_pos he2 hv2 hφ2_diff hφ2_inj hφ2_inv hφ2_end h8R_z2
      (fun c hc hQc hPv => by
        have := hcrit_sep v₂ hv2_a c hc hQc
        rw [hPv, sub_self, norm_zero] at this
        have hlog32 : 0 < Real.log 32 := Real.log_pos (by norm_num)
        have hpos : 0 < (5 * Real.sqrt 2 * Real.log 32 + 1) * m := by positivity
        linarith)
  have hP_lo : c_min ≤ dirichletEnergy P_ph 0 r₀ :=
    lemma_4_1_a_pos_support_lower hP_ph hH1_phase hH1_disj_P hr₀_pos (by linarith)
      (mem_ball_self (by positivity)) (by have : 0 < Real.log 2 := Real.log_pos (by norm_num); positivity)
      (by linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]) hy1_ball
      (lt_of_lt_of_le (by have : 0 < Real.log 2 := Real.log_pos (by norm_num); positivity) hH1_y1)
  have hH1_lo : c_min ≤ dirichletEnergy (coalescenceH P_poly w₁ e₁ t₁ T φ₁) 0 r₀ :=
    lemma_4_1_a_pos_support_lower hH1_phase hP_ph (fun z hz => by rw [mul_comm]; exact hH1_disj_P z hz)
      hr₀_pos (by linarith) hy1_ball (by have : 0 < Real.log 2 := Real.log_pos (by norm_num); positivity) hH1_y1
      (mem_ball_self (by positivity)) hP_pos0
  have hH2_lo : c_min ≤ dirichletEnergy (coalescenceH P_poly w₂ e₂ t₂ T φ₂) 0 r₀ :=
    lemma_4_1_a_pos_support_lower hH2_phase hP_ph (fun z hz => by rw [mul_comm]; exact hH2_disj_P z hz)
      hr₀_pos (by linarith) hy2_ball (by have : 0 < Real.log 2 := Real.log_pos (by norm_num); positivity) hH2_y2
      (mem_ball_self (by positivity)) hP_pos0
  obtain ⟨hlog_pt, hlog_L2⟩ := poly_and_deriv_log_L2_bounds_of_sqrt_counting hd2 hP hC_cnt_pos.le hR_ge1 hcount
  have hP_hi : dirichletEnergy P_ph 0 (R / 16) ≤ K_P * (d : ℝ) * R := by
    have hcut := lemma_4_1_a_cutoff_upper hP_ph (by positivity : 0 < R / 16) (by linarith)
    have hpt : ∀ z ∈ Metric.ball (0 : ℂ) (2 * (R / 16)), P_ph z ≤ C_P_lin * Real.sqrt ((d : ℝ) * R) := by
      intro z hz
      have hz2R : z ∈ Metric.closedBall (0 : ℂ) (2 * R) :=
        Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hz)
      obtain ⟨hQlog, hPlog⟩ := hlog_pt z hz2R
      have hrt_ge1 : 1 ≤ Real.sqrt ((d : ℝ) * R) := by
        rw [Real.le_sqrt (by norm_num) (by positivity)]; norm_num
        exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast (show 1 ≤ d by omega)) hR_ge1
      have hlog2R_le : Real.log (2 * R) ≤ 2 * Real.sqrt ((d : ℝ) * R) := by
        have h1 : Real.log (Real.sqrt (2 * R)) ≤ Real.sqrt (2 * R) - 1 :=
          Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by positivity))
        have h2 : Real.log (2 * R) = 2 * Real.log (Real.sqrt (2 * R)) := by
          rw [show (2 : ℝ) * Real.log (Real.sqrt (2 * R)) = ((2 : ℕ) : ℝ) * Real.log (Real.sqrt (2 * R)) by norm_num,
            ← Real.log_pow, Real.sq_sqrt (by positivity)]
        have h3 : Real.sqrt (2 * R) ≤ Real.sqrt ((d : ℝ) * R) :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (by exact_mod_cast hd2) hR_pos.le)
        linarith
      have hPv_le : ∀ v : ℂ, ‖v‖ ≤ Vmax → Real.log ‖P_poly.eval z - v‖ ≤ Real.log (Vmax + 2) + 2 * Real.sqrt ((d : ℝ) * R) + 40 * C_cnt * Real.sqrt ((d : ℝ) * R) := by
        intro v hvV
        by_cases h0 : ‖P_poly.eval z - v‖ = 0
        · rw [h0, Real.log_zero]; linarith [Real.log_nonneg (show 1 ≤ Vmax + 2 by linarith),
            show 0 ≤ 2 * Real.sqrt ((d : ℝ) * R) + 40 * C_cnt * Real.sqrt ((d : ℝ) * R) by positivity]
        · have htri : ‖P_poly.eval z - v‖ ≤ ‖P_poly.eval z‖ + Vmax := (norm_sub_le _ _).trans (by linarith)
          have hPnorm : ‖P_poly.eval z‖ ≤ 2 * R * Real.exp (40 * C_cnt * Real.sqrt ((d : ℝ) * R)) := by
            by_cases hP0 : ‖P_poly.eval z‖ = 0
            · rw [hP0]; positivity
            · rw [← Real.log_le_log_iff (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hP0)) (by positivity),
                Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
              exact hPlog
          have hsum_le : ‖P_poly.eval z‖ + Vmax ≤ (Vmax + 2) * (2 * R) * Real.exp (40 * C_cnt * Real.sqrt ((d : ℝ) * R)) := by
            set E_exp : ℝ := Real.exp (40 * C_cnt * Real.sqrt ((d : ℝ) * R))
            have he1 : 1 ≤ E_exp := Real.one_le_exp (by positivity)
            have h2RE : 1 ≤ (2 * R) * E_exp := one_le_mul_of_one_le_of_one_le (by linarith) he1
            have hVle : Vmax ≤ Vmax * ((2 * R) * E_exp) := by
              simpa using mul_le_mul_of_nonneg_left h2RE hVmax_pos.le
            have hadd : ‖P_poly.eval z‖ + Vmax ≤ (Vmax + 1) * (2 * R) * E_exp := by linarith
            have hstep : (Vmax + 1) * (2 * R) * E_exp ≤ (Vmax + 2) * (2 * R) * E_exp :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (by positivity)
            exact hadd.trans hstep
          have hlog := Real.log_le_log (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)) (htri.trans hsum_le)
          rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_mul (by positivity) (by positivity), Real.log_exp] at hlog
          linarith
      dsimp [P_ph]
      apply max_le _ (by positivity)
      by_cases hF0 : ‖F_P z‖ = 0
      · rw [hF0, Real.log_zero]; positivity
      · dsimp [F_P] at hF0 ⊢
        rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hF0 ⊢
        have hnz1 : ‖P_poly.derivative.eval z‖ ≠ 0 := fun h => hF0 (by simp [h])
        have hnz2 : ‖P_poly.eval z - v₁‖ ≠ 0 := fun h => hF0 (by simp [h])
        have hnz3 : ‖P_poly.eval z - v₂‖ ≠ 0 := fun h => hF0 (by simp [h])
        rw [Real.log_mul (by positivity) (pow_ne_zero 2 hnz3),
          Real.log_mul (by positivity) (pow_ne_zero 2 hnz2),
          Real.log_mul (by positivity) hnz1, Real.log_pow, Real.log_pow]
        push_cast
        have hb1 := hPv_le v₁ hv1_le_V
        have hb2 := hPv_le v₂ hv2_le_V
        have ha4 : Real.log (2 / a ^ 4) ≤ max 0 (Real.log (2 / a ^ 4)) := le_max_right _ _
        have hlin_sum : max 0 (Real.log (2 / a ^ 4)) + 4 * Real.log (Vmax + 2) + (8 + 200 * C_cnt) * Real.sqrt ((d : ℝ) * R) ≤
            C_P_lin * Real.sqrt ((d : ℝ) * R) := by
          dsimp [C_P_lin]
          have hlogV_nn : 0 ≤ Real.log (Vmax + 2) := Real.log_nonneg (by linarith)
          have hA_nn : 0 ≤ max 0 (Real.log (2 / a ^ 4)) + 4 * Real.log (Vmax + 2) :=
            (add_nonneg (le_max_left _ _) (mul_nonneg (by norm_num) hlogV_nn))
          have hA_mul : max 0 (Real.log (2 / a ^ 4)) + 4 * Real.log (Vmax + 2) ≤
              (max 0 (Real.log (2 / a ^ 4)) + 4 * Real.log (Vmax + 2)) * Real.sqrt ((d : ℝ) * R) := by
            simpa using mul_le_mul_of_nonneg_left hrt_ge1 hA_nn
          have hB_mul : (8 + 200 * C_cnt) * Real.sqrt ((d : ℝ) * R) ≤ 20 * (1 + 40 * C_cnt) * Real.sqrt ((d : ℝ) * R) :=
            mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
          linarith
        linarith
    have havg := discAvgSq_le_sq_of_bound hP_ph (by positivity : 0 < 2 * (R / 16)) (by linarith) (by positivity) hpt
    have hsq : (C_P_lin * Real.sqrt ((d : ℝ) * R)) ^ 2 = C_P_lin ^ 2 * ((d : ℝ) * R) := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
    rw [hsq] at havg
    have h1 := hcut.trans (mul_le_mul_of_nonneg_left havg (by positivity))
    dsimp [K_P]; linarith
  have hNfin_hi : ∀ v : ℂ, a ≤ ‖v‖ → dirichletEnergy (switchingPhaseN P_poly v (m / (2 * R)) m) 0 (R / 16) ≤ K_F * (d : ℝ) * R := by
    intro v hva
    have hN_ph : IsSubharmonicPhase (switchingPhaseN P_poly v (m / (2 * R)) m) 0 (2 * R) :=
      isSubharmonicPhase_switchingN (by positivity) hm_pos (by positivity)
        (by field_simp [hR_pos.ne']; linarith) (hcrit_sep v hva)
    have hcut := lemma_4_1_a_cutoff_upper hN_ph (by positivity : 0 < R / 16) (by linarith)
    rw [discAvgSq_eq_setIntegral hN_ph (by positivity : 0 < 2 * (R / 16)) (by linarith)] at hcut
    have hpt_le : ∀ z ∈ Metric.ball (0 : ℂ) (2 * (R / 16)),
        (switchingPhaseN P_poly v (m / (2 * R)) m z) ^ 2 ≤ (logNeg ‖P_poly.derivative.eval z‖) ^ 2 := by
      intro z hz
      have hN_nn : 0 ≤ switchingPhaseN P_poly v (m / (2 * R)) m z := hN_ph.nonneg z (Metric.ball_subset_ball (by linarith) hz)
      refine pow_le_pow_left₀ hN_nn ?_ 2
      by_cases hNpos : 0 < switchingPhaseN P_poly v (m / (2 * R)) m z
      · have hQ_nz : P_poly.derivative.eval z ≠ 0 := by
          intro h0; have h1 := hcrit_sep v hva z (Metric.ball_subset_ball (by linarith) hz) h0
          have h2 := (switching_phase_N_bounds (by positivity : 0 < m / (2 * R)) hm_pos
            (by
              have hz_lt : ‖z‖ < 2 * (R / 16) := mem_ball_zero_iff.mp hz
              rw [mul_div_assoc', div_le_iff₀ (by positivity)]
              exact (mul_le_mul_of_nonneg_right (show ‖z‖ ≤ 2 * R by linarith) hm_pos.le).trans (le_of_eq (mul_comm _ _))) rfl).1 hNpos
          linarith [h2.2.2]
        have hQ_pos : 0 < ‖P_poly.derivative.eval z‖ := norm_pos_iff.mpr hQ_nz
        dsimp [switchingPhaseN] at hNpos ⊢
        split_ifs at hNpos ⊢ with hZ1
        · have hZ_norm : ‖P_poly.derivative.eval z / ((m / (2 * R) : ℝ) : ℂ)‖ = ‖P_poly.derivative.eval z‖ / (m / (2 * R)) := by
            rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          rw [hZ_norm] at hZ1 ⊢
          have hPsi_nn : 0 ≤ -Real.log (‖P_poly.derivative.eval z‖ / (m / (2 * R))) + 1 - ‖P_poly.derivative.eval z‖ / (m / (2 * R)) :=
            (switchingPsi_subharmonic_bounds (div_pos hQ_pos (by positivity)) hZ1.le).1
          set S_exp : ℝ := Real.exp ((P_poly.eval z - z * P_poly.derivative.eval z - v).re / (5 * m)) +
              Real.exp (-(P_poly.eval z - z * P_poly.derivative.eval z - v).re / (5 * m)) +
              Real.exp ((P_poly.eval z - z * P_poly.derivative.eval z - v).im / (5 * m)) +
              Real.exp (-(P_poly.eval z - z * P_poly.derivative.eval z - v).im / (5 * m))
          have hsub_le : -Real.log (‖P_poly.derivative.eval z‖ / (m / (2 * R))) -
              (-Real.log (‖P_poly.derivative.eval z‖ / (m / (2 * R))) + 1 - ‖P_poly.derivative.eval z‖ / (m / (2 * R))) / 32 * S_exp ≤
              -Real.log (‖P_poly.derivative.eval z‖ / (m / (2 * R))) := by
            have hS_nn : 0 ≤ S_exp := by dsimp [S_exp]; positivity
            have hterm_nn : 0 ≤ (-Real.log (‖P_poly.derivative.eval z‖ / (m / (2 * R))) + 1 - ‖P_poly.derivative.eval z‖ / (m / (2 * R))) / 32 * S_exp :=
              mul_nonneg (div_nonneg hPsi_nn (by norm_num)) hS_nn
            linarith
          have hlog_le : -Real.log (‖P_poly.derivative.eval z‖ / (m / (2 * R))) ≤ -Real.log ‖P_poly.derivative.eval z‖ := by
            rw [Real.log_div hQ_pos.ne' (by positivity)]
            have hm_lt1 : m / (2 * R) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith only [hm_le_1, hR_ge1])
            linarith [Real.log_nonpos (by positivity) hm_lt1]
          dsimp only [logNeg]
          change max (-Real.log (‖P_poly.derivative.eval z‖ / (m / (2 * R))) -
              (-Real.log (‖P_poly.derivative.eval z‖ / (m / (2 * R))) + 1 - ‖P_poly.derivative.eval z‖ / (m / (2 * R))) / 32 * S_exp) 0 ≤
              max 0 (-Real.log ‖P_poly.derivative.eval z‖)
          exact max_le ((hsub_le.trans hlog_le).trans (le_max_right 0 _)) (le_max_left _ _)
        · exact (lt_irrefl 0 hNpos).elim
      · dsimp only [logNeg]; linarith [le_max_left 0 (-Real.log ‖P_poly.derivative.eval z‖)]
    have hL2 := hlog_L2 (2 * (R / 16)) (by linarith) (by linarith)
    have hint_N : IntegrableOn (fun z => (switchingPhaseN P_poly v (m / (2 * R)) m z) ^ 2)
        (Metric.ball (0 : ℂ) (2 * (R / 16))) volume :=
      ((hN_ph.continuousOn.mono (closedBall_subset_ball (by linarith))).pow 2).integrableOn_compact
        (isCompact_closedBall 0 _) |>.mono_set ball_subset_closedBall
    have hint_logNeg : IntegrableOn (fun z => (logNeg ‖P_poly.derivative.eval z‖) ^ 2)
        (Metric.ball (0 : ℂ) (2 * (R / 16))) volume := by
      have hP'_ne : P_poly.derivative ≠ 0 := by
        intro hz; have := congrArg (fun q : ℂ[X] => q.eval 0) hz; simp [hP.2.2] at this
      have hsp : P_poly.derivative.Splits := IsAlgClosed.splits _
      let a_lead : ℂ := P_poly.derivative.leadingCoeff
      have ha_ne : a_lead ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP'_ne
      have hmeas : AEStronglyMeasurable (fun z => (logNeg ‖P_poly.derivative.eval z‖) ^ 2)
          (volume.restrict (Metric.ball (0 : ℂ) (2 * (R / 16)))) := by
        unfold logNeg
        exact ((measurable_const.max (Real.measurable_log.comp
          (continuous_norm.comp P_poly.derivative.continuous).measurable).neg).pow_const 2).aestronglyMeasurable
      have hpt_dom : ∀ z : ℂ, logNeg ‖P_poly.derivative.eval z‖ ≤
          logNeg ‖a_lead‖ + ((criticalCopies P_poly).map (fun c => logPos (1 / ‖z - c‖))).sum := by
        intro z
        by_cases hQz0 : P_poly.derivative.eval z = 0
        · simp [hQz0, logNeg]; exact add_nonneg (le_max_left _ _) (Multiset.sum_nonneg fun x hx => by
            rcases Multiset.mem_map.mp hx with ⟨_, _, rfl⟩; exact le_max_left _ _)
        · have heval : P_poly.derivative.eval z = a_lead * ((criticalCopies P_poly).map (fun c => z - c)).prod := by
            have h := congr_arg (fun q : ℂ[X] => q.eval z) hsp.eq_prod_roots
            simpa [a_lead, criticalCopies, Polynomial.eval_mul, Polynomial.eval_multiset_prod,
              Multiset.map_map, Function.comp_def] using h
          have hprod_ne : ((criticalCopies P_poly).map (fun c => z - c)).prod ≠ 0 := by
            intro h0; apply hQz0; rw [heval]; simp [criticalCopies] at h0 ⊢; exact Or.inr h0
          have hind : ∀ M : Multiset ℂ, (M.map (fun c => z - c)).prod ≠ 0 →
              -Real.log ‖(M.map (fun c => z - c)).prod‖ ≤ (M.map (fun c => logPos (1 / ‖z - c‖))).sum := by
            intro M; induction M using Multiset.induction_on with
            | empty => intro _; simp
            | cons b M ih =>
              intro hne; simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, norm_mul] at hne ⊢
              have hb : z - b ≠ 0 := left_ne_zero_of_mul hne
              have hM : (M.map (fun c => z - c)).prod ≠ 0 := right_ne_zero_of_mul hne
              rw [Real.log_mul (norm_pos_iff.mpr hb).ne' (norm_pos_iff.mpr hM).ne']
              have h1 : -Real.log ‖z - b‖ = Real.log (1 / ‖z - b‖) := by
                rw [Real.log_div one_ne_zero (norm_pos_iff.mpr hb).ne', Real.log_one, zero_sub]
              have hle_pos : Real.log (1 / ‖z - b‖) ≤ logPos (1 / ‖z - b‖) := le_max_right 0 _
              linarith [h1, ih hM, hle_pos]
          have hsum := hind (criticalCopies P_poly) hprod_ne
          have hlog : -Real.log ‖P_poly.derivative.eval z‖ = -Real.log ‖a_lead‖ + -Real.log ‖((criticalCopies P_poly).map (fun c => z - c)).prod‖ := by
            rw [heval, norm_mul, Real.log_mul (norm_pos_iff.mpr ha_ne).ne' (norm_pos_iff.mpr hprod_ne).ne']; ring
          dsimp only [logNeg]
          exact max_le (add_nonneg (le_max_left _ _) (Multiset.sum_nonneg fun x hx => by
            rcases Multiset.mem_map.mp hx with ⟨_, _, rfl⟩; exact le_max_left _ _))
            (by linarith [le_max_right 0 (-Real.log ‖a_lead‖)])
      have hlp_single : ∀ c : ℂ, MemLp (fun z => logPos (1 / ‖z - c‖)) 2
          (volume.restrict (Metric.ball (0 : ℂ) (2 * (R / 16)))) := by
        intro c
        have hmeas_c : Measurable (fun z : ℂ => logPos (1 / ‖z - c‖)) := by
          unfold logPos
          exact measurable_const.max (Real.measurable_log.comp
            (measurable_const.div (continuous_norm.comp (continuous_id.sub continuous_const)).measurable))
        rw [memLp_two_iff_integrable_sq hmeas_c.aestronglyMeasurable]
        have hdom : ∀ z : ℂ, (logPos (1 / ‖z - c‖)) ^ 2 ≤ 16 * (Metric.ball c 1).indicator (fun w => ‖w - c‖ ^ (-(1 / 2 : ℝ))) z := by
          intro z; by_cases hz : z ∈ Metric.ball c 1
          · rw [Set.indicator_of_mem hz]
            by_cases hzc : z = c
            · simp [hzc, logPos]
            · have hpos : 0 < ‖z - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzc)
              have hlt : ‖z - c‖ < 1 := by simpa [mem_ball, dist_eq_norm] using hz
              have hu1 : 1 ≤ 1 / ‖z - c‖ := (one_le_div hpos).mpr hlt.le
              have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (div_pos one_pos hpos) (1 / 4 : ℝ))
              rw [Real.log_rpow (div_pos one_pos hpos)] at h1
              have hsq := pow_le_pow_left₀ (Real.log_nonneg hu1) (show Real.log (1 / ‖z - c‖) ≤ 4 * (1 / ‖z - c‖) ^ (1 / 4 : ℝ) by linarith) 2
              rw [mul_pow, ← Real.rpow_natCast ((1 / ‖z - c‖) ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul (by positivity)] at hsq
              have hexp : (1 / 4 : ℝ) * (2 : ℕ) = 1 / 2 := by norm_num
              rw [hexp, show (4 : ℝ) ^ 2 = 16 by norm_num, one_div, Real.inv_rpow hpos.le, ← Real.rpow_neg hpos.le] at hsq
              dsimp only [logPos]; rw [max_eq_right (Real.log_nonneg hu1), one_div]; exact hsq
          · rw [Set.indicator_of_notMem hz, mul_zero]
            have hge : 1 ≤ ‖z - c‖ := not_lt.mp (by simpa [mem_ball, dist_eq_norm] using hz)
            dsimp only [logPos]
            rw [max_eq_left (Real.log_nonpos (by positivity) ((div_le_one (by linarith)).mpr hge))]
            norm_num
        have hc_ind : Integrable (fun w : ℂ => (Metric.ball c 1).indicator (fun z : ℂ => ‖z - c‖ ^ (-(1 / 2 : ℝ))) w) volume := by
          have h0 : IntegrableOn (fun w : ℂ => ‖w‖ ^ (-(1 / 2 : ℝ))) (Metric.ball (0 : ℂ) 1) volume := by
            refine ⟨(continuous_norm.measurable.pow_const _).aestronglyMeasurable, ?_⟩
            rw [HasFiniteIntegral, ← lintegral_indicator isOpen_ball.measurableSet, ← Complex.lintegral_comp_polarCoord_symm]
            have hle : (∫⁻ p in polarCoord.target, ENNReal.ofReal p.1 *
                (Metric.ball (0 : ℂ) 1).indicator (fun w => ‖‖w‖ ^ (-(1 / 2 : ℝ))‖ₑ) (Complex.polarCoord.symm p)) ≤
                ENNReal.ofReal (2 * Real.pi) := by
              have hpt : ∀ p ∈ polarCoord.target, ENNReal.ofReal p.1 *
                  (Metric.ball (0 : ℂ) 1).indicator (fun w => ‖‖w‖ ^ (-(1 / 2 : ℝ))‖ₑ) (Complex.polarCoord.symm p) ≤
                  (Set.Ioo 0 1 ×ˢ Set.Ioo (-Real.pi) Real.pi).indicator (fun _ => 1) p := by
                rintro ⟨ρ, θ⟩ ⟨hρ0, hθ⟩
                have hnorm : ‖Complex.polarCoord.symm (ρ, θ)‖ = ρ := by rw [Complex.norm_polarCoord_symm, abs_of_pos hρ0]
                by_cases hρ1 : ρ < 1
                · have h1 : Complex.polarCoord.symm (ρ, θ) ∈ Metric.ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, hnorm]; exact hρ1
                  have h2 : (ρ, θ) ∈ Set.Ioo 0 1 ×ˢ Set.Ioo (-Real.pi) Real.pi := ⟨⟨hρ0, hρ1⟩, hθ⟩
                  rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2, hnorm,
                    Real.enorm_eq_ofReal (Real.rpow_nonneg hρ0.le _), ← ENNReal.ofReal_mul hρ0.le, ← ENNReal.ofReal_one]
                  apply ENNReal.ofReal_le_ofReal
                  have hmul_ρ : ρ * ρ ^ (-(1 / 2 : ℝ)) = ρ ^ (1 / 2 : ℝ) :=
                    calc ρ * ρ ^ (-(1 / 2 : ℝ)) = ρ ^ (1 : ℝ) * ρ ^ (-(1 / 2 : ℝ)) := by rw [Real.rpow_one]
                      _ = ρ ^ ((1 : ℝ) + -(1 / 2 : ℝ)) := (Real.rpow_add hρ0 _ _).symm
                      _ = ρ ^ (1 / 2 : ℝ) := by norm_num
                  rw [hmul_ρ]; exact Real.rpow_le_one hρ0.le hρ1.le (by norm_num)
                · have h1 : Complex.polarCoord.symm (ρ, θ) ∉ Metric.ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, hnorm]; exact hρ1
                  rw [Set.indicator_of_notMem h1, mul_zero]; exact bot_le
              refine (setLIntegral_mono' (measurableSet_Ioi.prod measurableSet_Ioo) hpt).trans ?_
              rw [setLIntegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo),
                Set.inter_eq_left.mpr (Set.prod_mono Set.Ioo_subset_Ioi_self Subset.rfl),
                setLIntegral_const, one_mul, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo,
                sub_zero, sub_neg_eq_add, ← two_mul, ENNReal.ofReal_one, one_mul]
            exact lt_of_le_of_lt hle ENNReal.ofReal_lt_top
          have h0_ind : Integrable ((Metric.ball (0 : ℂ) 1).indicator (fun w : ℂ => ‖w‖ ^ (-(1 / 2 : ℝ)))) volume :=
            h0.integrable_indicator isOpen_ball.measurableSet
          refine (h0_ind.comp_sub_right c).congr (Eventually.of_forall fun w => ?_)
          by_cases hw : w ∈ Metric.ball c 1
          · have hw0 : w - c ∈ Metric.ball (0 : ℂ) 1 := by simpa [mem_ball, dist_eq_norm] using hw
            simp [Set.indicator_of_mem hw, Set.indicator_of_mem hw0]
          · have hw0 : w - c ∉ Metric.ball (0 : ℂ) 1 := by simpa [mem_ball, dist_eq_norm] using hw
            simp [Set.indicator_of_notMem hw, Set.indicator_of_notMem hw0]
        exact (hc_ind.const_mul 16).integrableOn.mono'
          (hmeas_c.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun z => by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hdom z)
      haveI : IsFiniteMeasure (volume.restrict (Metric.ball (0 : ℂ) (2 * (R / 16)))) :=
        ⟨by rw [Measure.restrict_apply_univ, Complex.volume_ball]; exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) ENNReal.coe_lt_top⟩
      have hsum_lp : MemLp (fun z => logNeg ‖a_lead‖ + ((criticalCopies P_poly).map (fun c => logPos (1 / ‖z - c‖))).sum) 2
          (volume.restrict (Metric.ball (0 : ℂ) (2 * (R / 16)))) := by
        refine (memLp_const _).add ?_
        have hind : ∀ M : Multiset ℂ, MemLp (fun z => (M.map (fun c => logPos (1 / ‖z - c‖))).sum) 2
            (volume.restrict (Metric.ball (0 : ℂ) (2 * (R / 16)))) := by
          intro M; induction M using Multiset.induction_on with
          | empty => simpa using (memLp_const (0 : ℝ))
          | cons b M ih =>
            have hadd : MemLp ((fun z => logPos (1 / ‖z - b‖)) + fun z => (M.map (fun c => logPos (1 / ‖z - c‖))).sum) 2
                (volume.restrict (Metric.ball (0 : ℂ) (2 * (R / 16)))) := (hlp_single b).add ih
            have heq : (fun z => ((b ::ₘ M).map (fun c => logPos (1 / ‖z - c‖))).sum) =
                ((fun z => logPos (1 / ‖z - b‖)) + fun z => (M.map (fun c => logPos (1 / ‖z - c‖))).sum) := by
              funext z; simp [Pi.add_apply]
            rw [heq]; exact hadd
        exact hind _
      have hrhs_int := (memLp_two_iff_integrable_sq hsum_lp.aestronglyMeasurable).mp hsum_lp
      exact hrhs_int.mono' hmeas (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (le_max_left _ _) (hpt_dom z) 2)
    have hmono := setIntegral_mono_on hint_N hint_logNeg isOpen_ball.measurableSet hpt_le
    have hmul := mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr (by positivity : 0 ≤ Real.pi * (2 * (R / 16)) ^ 2))
    have h1 := hcut.trans (mul_le_mul_of_nonneg_left (hmul.trans hL2) (by positivity))
    dsimp [K_F]; linarith
  have hX_m0 : (5 * Real.sqrt 2 * Real.log 32 + 1) * (m / 100) + m / 4 ≤ m := by
    have := mul_le_mul_of_nonneg_right hlog32_lt.le (show (0 : ℝ) ≤ m / 100 by positivity)
    linarith
  have hd2_big_R : (m / 100) / ((d : ℝ) ^ 2) ≤ (m / (4 * R)) * r₀ := by
    refine hd2_big.trans (mul_le_mul_of_nonneg_right ?_ hr₀_pos.le)
    exact div_le_div_of_nonneg_left hm_pos.le (by positivity) (by linarith)
  set L_sw : ℝ := L_const * Real.log (d : ℝ)
  have hLsw_ge_logd : Real.log (d : ℝ) ≤ L_sw := by
    dsimp [L_sw]; nlinarith only [hLconst_ge11, hL_ge1]
  have hLsw_ge_const : L_const ≤ L_sw := by
    dsimp [L_sw]; nlinarith only [hLconst_ge11, hL_ge1]
  have hLsw_ge10 : 10 ≤ L_sw := by linarith
  have ht1_sm : 4 * t₁ ≤ (m / 100) * L_sw ^ 2 := by
    have hrt : Real.sqrt (400 * t_hi / m) ≤ L_sw := by
      have : Real.sqrt (400 * t_hi / m) ≤ L_const := by
        dsimp [L_const]; linarith [Real.sqrt_nonneg (4 * (4 * (48 * Real.pi / 7)) * 72 / c_min)]
      linarith
    have hsq : 400 * t_hi / m ≤ L_sw ^ 2 := by
      rw [← Real.sq_sqrt (by positivity : 0 ≤ 400 * t_hi / m)]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hrt 2
    have hmul := (div_le_iff₀ hm_pos).mp hsq
    have hrew : (m / 100) * L_sw ^ 2 = (L_sw ^ 2 * m) / 100 := by ring
    linarith only [hmul, ht1_hi, hrew]
  have ht2_sm : 4 * t₂ ≤ (m / 100) * L_sw ^ 2 := by
    have hrt : Real.sqrt (400 * t_hi / m) ≤ L_sw := by
      have : Real.sqrt (400 * t_hi / m) ≤ L_const := by
        dsimp [L_const]; linarith [Real.sqrt_nonneg (4 * (4 * (48 * Real.pi / 7)) * 72 / c_min)]
      linarith
    have hsq : 400 * t_hi / m ≤ L_sw ^ 2 := by
      rw [← Real.sq_sqrt (by positivity : 0 ≤ 400 * t_hi / m)]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hrt 2
    have hmul := (div_le_iff₀ hm_pos).mp hsq
    have hrew : (m / 100) * L_sw ^ 2 = (L_sw ^ 2 * m) / 100 := by ring
    linarith only [hmul, ht2_hi, hrew]
  have hL4_big : 4 * ((48 * Real.pi / 7) * (2 * L_sw) ^ 2) * 72 ≤ c_min * L_sw ^ 4 := by
    have hrt : Real.sqrt (4 * (4 * (48 * Real.pi / 7)) * 72 / c_min) ≤ L_sw := by
      have : Real.sqrt (4 * (4 * (48 * Real.pi / 7)) * 72 / c_min) ≤ L_const := by
        dsimp [L_const]; linarith [Real.sqrt_nonneg (400 * t_hi / m)]
      linarith
    have hsq : 4 * (4 * (48 * Real.pi / 7)) * 72 / c_min ≤ L_sw ^ 2 := by
      rw [← Real.sq_sqrt (by positivity : 0 ≤ 4 * (4 * (48 * Real.pi / 7)) * 72 / c_min)]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hrt 2
    have hmul := (div_le_iff₀ hcmin_pos).mp hsq
    calc 4 * ((48 * Real.pi / 7) * (2 * L_sw) ^ 2) * 72
        = (4 * (4 * (48 * Real.pi / 7)) * 72) * L_sw ^ 2 := by ring
      _ ≤ (L_sw ^ 2 * c_min) * L_sw ^ 2 := mul_le_mul_of_nonneg_right hmul (sq_nonneg L_sw)
      _ = c_min * L_sw ^ 4 := by ring
  obtain ⟨S₁, hS1E0, hS1E1, hS1E2, _, hS1_disjP, hS1_supp⟩ :=
    coalescence_build_side_schedule hd3 hP (by linarith) hR_ge1 hT_pos ha hm_pos hr₀_pos hR_small
      he1 hv1 hφ1_diff hφ1_inj hφ1_inv hφ1_end h8R_z1 (hcrit_sep v₁ hv1_a)
      hP_ph hP_pos0 hH1_disj_P
      (fun h' M' hh' hh'_le hM' hM'_le z _ hzh => hN_disj_P_gen v₁ v₂ (Or.inl ⟨rfl, rfl⟩) h' M' hh'
        (hh'_le.trans (div_le_div_of_nonneg_left hm_pos.le hr₀_pos (by linarith))) hM' hM'_le z hzh)
      (fun S₁ hS1_r0 _ z hz => hN_disj_P_gen v₁ v₂ (Or.inl ⟨rfl, rfl⟩) ((m / 100) / S₁) (m / 100)
        (div_pos (by positivity) (lt_of_lt_of_le hr₀_pos hS1_r0))
        (div_le_div₀ hm_pos.le (by linarith) hr₀_pos hS1_r0)
        (by positivity) (by linarith) z
        (by
          have h1 : ‖z‖ < S₁ := mem_ball_zero_iff.mp hz
          rw [mul_div_assoc', div_le_iff₀ (by linarith)]
          exact (mul_le_mul_of_nonneg_right h1.le (by positivity)).trans (le_of_eq (mul_comm _ _))))
      hH1_lo (hNfin_hi v₁ hv1_a) (by positivity) hLsw_ge_logd hLsw_ge10 ht1_sm hL4_big hd2_big_R hX_m0
  obtain ⟨S₂, hS2E0, hS2E1, hS2E2, _, hS2_disjP, hS2_supp⟩ :=
    coalescence_build_side_schedule hd3 hP (by linarith) hR_ge1 hT_pos ha hm_pos hr₀_pos hR_small
      he2 hv2 hφ2_diff hφ2_inj hφ2_inv hφ2_end h8R_z2 (hcrit_sep v₂ hv2_a)
      hP_ph hP_pos0 hH2_disj_P
      (fun h' M' hh' hh'_le hM' hM'_le z _ hzh => hN_disj_P_gen v₂ v₁ (Or.inr ⟨rfl, rfl⟩) h' M' hh'
        (hh'_le.trans (div_le_div_of_nonneg_left hm_pos.le hr₀_pos (by linarith))) hM' hM'_le z hzh)
      (fun S₁ hS1_r0 _ z hz => hN_disj_P_gen v₂ v₁ (Or.inr ⟨rfl, rfl⟩) ((m / 100) / S₁) (m / 100)
        (div_pos (by positivity) (lt_of_lt_of_le hr₀_pos hS1_r0))
        (div_le_div₀ hm_pos.le (by linarith) hr₀_pos hS1_r0)
        (by positivity) (by linarith) z
        (by
          have h1 : ‖z‖ < S₁ := mem_ball_zero_iff.mp hz
          rw [mul_div_assoc', div_le_iff₀ (by linarith)]
          exact (mul_le_mul_of_nonneg_right h1.le (by positivity)).trans (le_of_eq (mul_comm _ _))))
      hH2_lo (hNfin_hi v₂ hv2_a) (by positivity) hLsw_ge_logd hLsw_ge10 ht2_sm hL4_big hd2_big_R hX_m0
  have hdisj_12 : ∀ j₁ j₂, S₁.active j₁ = true → S₂.active j₂ = true →
      ∀ z ∈ Metric.ball (0 : ℂ) (min (S₁.Rad j₁) (S₂.Rad j₂)), S₁.W j₁ z * S₂.W j₂ z = 0 := by
    intro j₁ j₂ ha1 ha2 z hz
    have hz1 : z ∈ Metric.ball (0 : ℂ) (S₁.Rad j₁) := Metric.ball_subset_ball (min_le_left _ _) hz
    have hz2 : z ∈ Metric.ball (0 : ℂ) (S₂.Rad j₂) := Metric.ball_subset_ball (min_le_right _ _) hz
    by_cases h1 : 0 < S₁.W j₁ z
    · by_cases h2 : 0 < S₂.W j₂ z
      · exfalso
        have hd1 := hS1_supp j₁ ha1 z hz1 h1
        have hd2 := hS2_supp j₂ ha2 z hz2 h2
        have hm_lt_δ : (5 * Real.sqrt 2 * Real.log 32 + 1) * m < δ / 2 := by
          have hlt := lt_of_lt_of_le (mul_lt_mul_of_pos_right hlog32_lt hm_pos) (mul_le_mul_of_nonneg_left hm_le_δ (by norm_num))
          linarith
        have hb1 : max (2 * t₁ / T) ((5 * Real.sqrt 2 * Real.log 32 + 1) * m) < δ / 2 := by
          apply max_lt
          · have hT1 : 16 * t_hi / δ < T := lt_of_lt_of_le (by linarith) (le_max_left _ _)
            rw [div_lt_div_iff₀ hT_pos (by norm_num)]
            have := (div_lt_iff₀ hδ).mp hT1; linarith
          · exact hm_lt_δ
        have hb2 : max (2 * t₂ / T) ((5 * Real.sqrt 2 * Real.log 32 + 1) * m) < δ / 2 := by
          apply max_lt
          · have hT1 : 16 * t_hi / δ < T := lt_of_lt_of_le (by linarith) (le_max_left _ _)
            rw [div_lt_div_iff₀ hT_pos (by norm_num)]
            have := (div_lt_iff₀ hδ).mp hT1; linarith
          · exact hm_lt_δ
        have htri : ‖v₁ - v₂‖ ≤ ‖P_poly.eval z - v₁‖ + ‖P_poly.eval z - v₂‖ := by
          calc ‖v₁ - v₂‖ = ‖-(P_poly.eval z - v₁) + (P_poly.eval z - v₂)‖ := by ring_nf
            _ ≤ ‖-(P_poly.eval z - v₁)‖ + ‖P_poly.eval z - v₂‖ := norm_add_le _ _
            _ = _ := by rw [norm_neg]
        linarith
      · rw [le_antisymm (not_lt.mp h2) ((S₂.hphase j₂ ha2).nonneg z hz2), mul_zero]
    · rw [le_antisymm (not_lt.mp h1) ((S₁.hphase j₁ ha1).nonneg z hz1), zero_mul]
  have htel_raw := three_phase_switching_telescope hr₀_pos (by linarith : r₀ < R / 16)
    hcmin_pos (by positivity) hcmin_pos (hP_ph.mono_radius (by linarith)) hP_lo hP_hi S₁ S₂
    (fun j hj z hz => hS1_disjP j hj z hz) (fun j hj z hz => hS2_disjP j hj z hz) hdisj_12
  have htel_log : 9 * Real.log R ≤ 3 * Real.log ((d : ℝ) * R) + 28 * Real.log (Real.log (d : ℝ)) + B_tel := by
    have hLsw_ge1 : 1 ≤ L_sw := by linarith
    have hLsw_pos : 0 < L_sw := by linarith
    have hlog_lhs : Real.log ((R / 16 / ((18 : ℝ) ^ 4 * r₀)) ^ 9) =
        9 * Real.log R - 9 * Real.log (16 * (18 : ℝ) ^ 4 * r₀) := by
      have hrew : R / 16 / ((18 : ℝ) ^ 4 * r₀) = R / (16 * (18 : ℝ) ^ 4 * r₀) := by ring
      rw [hrew, Real.log_pow, Real.log_div hR_pos.ne' (by positivity)]; push_cast; ring
    have hdR_ge1 : 1 ≤ (d : ℝ) * R := one_le_mul_of_one_le_of_one_le (by exact_mod_cast (show 1 ≤ d by omega)) hR_ge1
    have hE0_le : max 1 (max 1 (K_H * L_sw ^ 12) / c_min) ≤ max 1 (K_H / c_min) * L_sw ^ 12 := by
      have hL12 : 1 ≤ L_sw ^ 12 := one_le_pow₀ hLsw_ge1
      have hKH_big : 1 ≤ K_H * L_sw ^ 12 :=
        one_le_mul_of_one_le_of_one_le (by dsimp [K_H]; linarith [Real.pi_gt_three]) hL12
      rw [max_eq_right hKH_big]
      apply max_le
      · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) hL12
      · have : K_H * L_sw ^ 12 / c_min = (K_H / c_min) * L_sw ^ 12 := by ring
        rw [this]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    have hE1_le : max 1 (max 1 (K_H * (2 * L_sw) ^ 2) / c_min) ≤ max 1 (K_I / c_min) * L_sw ^ 2 := by
      have hL2 : 1 ≤ L_sw ^ 2 := one_le_pow₀ hLsw_ge1
      have hrew : K_H * (2 * L_sw) ^ 2 = K_I * L_sw ^ 2 := by dsimp [K_H, K_I]; ring
      rw [hrew]
      have hKI_big : 1 ≤ K_I * L_sw ^ 2 :=
        one_le_mul_of_one_le_of_one_le (by dsimp [K_I]; linarith [Real.pi_gt_three]) hL2
      rw [max_eq_right hKI_big]
      apply max_le
      · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) hL2
      · have : K_I * L_sw ^ 2 / c_min = (K_I / c_min) * L_sw ^ 2 := by ring
        rw [this]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    have hE2_le : max 1 (K_F * (d : ℝ) * R / c_min) ≤ max 1 (K_F / c_min) * ((d : ℝ) * R) := by
      apply max_le
      · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) hdR_ge1
      · have : K_F * (d : ℝ) * R / c_min = (K_F / c_min) * ((d : ℝ) * R) := by ring
        rw [this]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    have hlog_Lsw : Real.log (L_sw ^ 28) = 28 * Real.log L_const + 28 * Real.log (Real.log (d : ℝ)) := by
      dsimp [L_sw]
      rw [Real.log_pow, Real.log_mul (by linarith) (by linarith)]; push_cast; ring
    change S₁.E 0 = max 1 (K_H * L_sw ^ 12) at hS1E0
    change S₂.E 0 = max 1 (K_H * L_sw ^ 12) at hS2E0
    change S₁.E 1 = max 1 (K_H * (2 * L_sw) ^ 2) at hS1E1
    change S₂.E 1 = max 1 (K_H * (2 * L_sw) ^ 2) at hS2E1
    change S₁.E 2 = K_F * (d : ℝ) * R at hS1E2
    change S₂.E 2 = K_F * (d : ℝ) * R at hS2E2
    have hKI_eq : K_H * (2 * L_sw) ^ 2 = K_I * L_sw ^ 2 := by dsimp [K_H, K_I]; ring
    rw [hKI_eq] at hS1E1 hS2E1 hE1_le
    simp only [Fin.prod_univ_three, hS1E0, hS1E1, hS1E2, hS2E0, hS2E1, hS2E2] at htel_raw
    generalize K_P = kP at hKP_pos htel_raw hBtel_eq ⊢
    generalize K_H = kH at hE0_le htel_raw hBtel_eq ⊢
    generalize K_I = kI at hE1_le htel_raw hBtel_eq ⊢
    generalize K_F = kF at hE2_le htel_raw hBtel_eq ⊢
    generalize c_min = cm at hcmin_pos hE0_le hE1_le hE2_le htel_raw hBtel_eq ⊢
    generalize L_const = lc at hlog_Lsw hBtel_eq ⊢
    generalize L_sw = lsw at hLsw_pos hE0_le hE1_le htel_raw hlog_Lsw ⊢
    have hrhs_le : (kP * (d : ℝ) * R / cm) *
          (max 1 (max 1 (kH * lsw ^ 12) / cm) * max 1 (max 1 (kI * lsw ^ 2) / cm) * max 1 (kF * (d : ℝ) * R / cm)) *
          (max 1 (max 1 (kH * lsw ^ 12) / cm) * max 1 (max 1 (kI * lsw ^ 2) / cm) * max 1 (kF * (d : ℝ) * R / cm)) ≤
        ((kP / cm) * (max 1 (kH / cm)) ^ 2 * (max 1 (kI / cm)) ^ 2 * (max 1 (kF / cm)) ^ 2) *
          ((d : ℝ) * R) ^ 3 * lsw ^ 28 := by
      have h1 : (max 1 (max 1 (kH * lsw ^ 12) / cm) * max 1 (max 1 (kI * lsw ^ 2) / cm) *
          max 1 (kF * (d : ℝ) * R / cm)) ≤
          (max 1 (kH / cm) * lsw ^ 12) * (max 1 (kI / cm) * lsw ^ 2) *
          (max 1 (kF / cm) * ((d : ℝ) * R)) := by
        have hp2 : 0 ≤ max 1 (max 1 (kI * lsw ^ 2) / cm) := zero_le_one.trans (le_max_left _ _)
        have hp3 : 0 ≤ max 1 (kF * (d : ℝ) * R / cm) := zero_le_one.trans (le_max_left _ _)
        have hpA1 : 0 ≤ max 1 (kH / cm) * lsw ^ 12 := mul_nonneg (zero_le_one.trans (le_max_left _ _)) (pow_nonneg hLsw_pos.le 12)
        have hpB1 : 0 ≤ max 1 (kI / cm) * lsw ^ 2 := mul_nonneg (zero_le_one.trans (le_max_left _ _)) (pow_nonneg hLsw_pos.le 2)
        exact mul_le_mul (mul_le_mul hE0_le hE1_le hp2 hpA1) hE2_le hp3 (mul_nonneg hpA1 hpB1)
      have hp_rhs1 : 0 ≤ (max 1 (kH / cm) * lsw ^ 12) * (max 1 (kI / cm) * lsw ^ 2) *
          (max 1 (kF / cm) * ((d : ℝ) * R)) :=
        mul_nonneg (mul_nonneg (mul_nonneg (zero_le_one.trans (le_max_left _ _)) (pow_nonneg hLsw_pos.le 12))
          (mul_nonneg (zero_le_one.trans (le_max_left _ _)) (pow_nonneg hLsw_pos.le 2)))
          (mul_nonneg (zero_le_one.trans (le_max_left _ _)) (zero_le_one.trans hdR_ge1))
      have hp_lhs1 : 0 ≤ max 1 (max 1 (kH * lsw ^ 12) / cm) * max 1 (max 1 (kI * lsw ^ 2) / cm) *
          max 1 (kF * (d : ℝ) * R / cm) :=
        mul_nonneg (mul_nonneg (zero_le_one.trans (le_max_left _ _)) (zero_le_one.trans (le_max_left _ _)))
          (zero_le_one.trans (le_max_left _ _))
      have h2 := mul_le_mul_of_nonneg_left (mul_le_mul h1 h1 hp_lhs1 hp_rhs1)
        (div_nonneg (mul_nonneg (mul_nonneg hKP_pos.le hd_pos.le) hR_pos.le) hcmin_pos.le)
      have hrew : kP * (d : ℝ) * R / cm *
          ((max 1 (kH / cm) * lsw ^ 12 * (max 1 (kI / cm) * lsw ^ 2) * (max 1 (kF / cm) * ((d : ℝ) * R))) *
           (max 1 (kH / cm) * lsw ^ 12 * (max 1 (kI / cm) * lsw ^ 2) * (max 1 (kF / cm) * ((d : ℝ) * R)))) =
          ((kP / cm) * (max 1 (kH / cm)) ^ 2 * (max 1 (kI / cm)) ^ 2 * (max 1 (kF / cm)) ^ 2) *
            ((d : ℝ) * R) ^ 3 * lsw ^ 28 := by ring
      linarith only [h2, hrew]
    have hlhs_pos : 0 < (R / 16 / ((18 : ℝ) ^ 4 * r₀)) ^ 9 :=
      pow_pos (div_pos (div_pos hR_pos (by norm_num)) (mul_pos (by norm_num) hr₀_pos)) 9
    have hlog_rhs := Real.log_le_log hlhs_pos (htel_raw.trans hrhs_le)
    rw [hlog_lhs] at hlog_rhs
    have hposA : 0 < max 1 (kH / cm) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hposB : 0 < max 1 (kI / cm) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hposC : 0 < max 1 (kF / cm) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hrhs_log_eq : Real.log (((kP / cm) * (max 1 (kH / cm)) ^ 2 * (max 1 (kI / cm)) ^ 2 * (max 1 (kF / cm)) ^ 2) *
          ((d : ℝ) * R) ^ 3 * lsw ^ 28) =
        Real.log (kP / cm) + 2 * Real.log (max 1 (kH / cm)) + 2 * Real.log (max 1 (kI / cm)) +
          2 * Real.log (max 1 (kF / cm)) + 3 * Real.log ((d : ℝ) * R) +
          28 * Real.log lc + 28 * Real.log (Real.log (d : ℝ)) := by
      have hpKP : 0 < kP / cm := div_pos hKP_pos hcmin_pos
      have hp1 : 0 < (kP / cm) * (max 1 (kH / cm)) ^ 2 := mul_pos hpKP (pow_pos hposA 2)
      have hp2 : 0 < (kP / cm) * (max 1 (kH / cm)) ^ 2 * (max 1 (kI / cm)) ^ 2 := mul_pos hp1 (pow_pos hposB 2)
      have hp3 : 0 < (kP / cm) * (max 1 (kH / cm)) ^ 2 * (max 1 (kI / cm)) ^ 2 * (max 1 (kF / cm)) ^ 2 :=
        mul_pos hp2 (pow_pos hposC 2)
      have hdR_pos : 0 < (d : ℝ) * R := lt_of_lt_of_le zero_lt_one hdR_ge1
      have hp4 : 0 < ((kP / cm) * (max 1 (kH / cm)) ^ 2 * (max 1 (kI / cm)) ^ 2 * (max 1 (kF / cm)) ^ 2) *
          ((d : ℝ) * R) ^ 3 := mul_pos hp3 (pow_pos hdR_pos 3)
      rw [Real.log_mul hp4.ne' (pow_pos hLsw_pos 28).ne', Real.log_mul hp3.ne' (pow_pos hdR_pos 3).ne',
        Real.log_mul hp2.ne' (pow_pos hposC 2).ne', Real.log_mul hp1.ne' (pow_pos hposB 2).ne',
        Real.log_mul hpKP.ne' (pow_pos hposA 2).ne', hlog_Lsw,
        Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]
      push_cast; ring
    rw [hrhs_log_eq] at hlog_rhs
    rw [hBtel_eq]; linarith only [hlog_rhs]
  have hR_bound := coalescence_three_phase_telescoping hd3 hR_pos htel_log
  have hmin_eq_R : min ‖z₁‖ ‖z₂‖ / 8 = R := by
    have hlt : R < a * (d : ℝ) / 200 := lt_of_le_of_lt hR_bound hR_lt_lin
    have h1 : min (‖z₁‖ / 8) (‖z₂‖ / 8) = min ‖z₁‖ ‖z₂‖ / 8 := by
      rcases le_total ‖z₁‖ ‖z₂‖ with h | h
      · rw [min_eq_left h, min_eq_left (div_le_div_of_nonneg_right h (by norm_num))]
      · rw [min_eq_right h, min_eq_right (div_le_div_of_nonneg_right h (by norm_num))]
    have hlt' : min (‖z₁‖ / 8) (‖z₂‖ / 8) < a * (d : ℝ) / 200 := by
      by_contra hge; push Not at hge
      have hReq : R = a * (d : ℝ) / 200 := min_eq_left hge
      linarith
    have hReq : R = min (‖z₁‖ / 8) (‖z₂‖ / 8) := min_eq_right hlt'.le
    rw [hReq, h1]
  have hC_ge : 8 * Real.exp (B_tel / 6) ≤ C_final := hC_ge_exp
  have h1 : min ‖z₁‖ ‖z₂‖ ≤ 8 * Real.exp (B_tel / 6) * Real.sqrt (d : ℝ) * (Real.log (d : ℝ)) ^ 5 := by linarith
  exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC_ge (Real.sqrt_nonneg _)) (by positivity))

theorem prop_4_3_two_sheets_contradiction
    {d : ℕ} {a δ B t_lo t_hi Q_lo Q_hi : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hB : 0 ≤ B)
    (ht_lo : 0 < t_lo) (ht_hi : t_lo ≤ t_hi) (hQ_lo : 0 < Q_lo) (hQ_hi : Q_lo ≤ Q_hi)
    (hd_min : prop43MinDeg a δ B t_lo t_hi Q_lo Q_hi ≤ (d : ℝ))
    {P_poly : ℂ[X]} (hP : IsNormalized d P_poly)
    (hweak_crit : ∀ z : ℂ, P_poly.derivative.eval z = 0 → ‖P_poly.eval z‖ ≤ ‖z‖ / (d : ℝ))
    (hcount : ∀ s : ℝ, 0 < s →
      (((criticalCopies P_poly).filter (fun z => ‖z‖ ≤ s)).card : ℝ) ≤ 14 * Real.sqrt ((d : ℝ) * s))
    {w₁ w₂ v₁ v₂ e₁ e₂ z₁ z₂ : ℂ} {t₁ t₂ : ℝ} {φ₁ φ₂ : ℂ → ℂ}
    (ht1_lo : t_lo ≤ t₁) (ht1_hi : t₁ ≤ t_hi) (ht2_lo : t_lo ≤ t₂) (ht2_hi : t₂ ≤ t_hi)
    (he1 : ‖e₁‖ = 1) (he2 : ‖e₂‖ = 1)
    (hv1 : v₁ = w₁ + (t₁ : ℂ) * e₁) (hv2 : v₂ = w₂ + (t₂ : ℂ) * e₂)
    (hv1_a : a ≤ ‖v₁‖) (hv2_a : a ≤ ‖v₂‖) (hv12_δ : δ ≤ ‖v₁ - v₂‖)
    (hw1_B : ‖w₁‖ ≤ B) (hw2_B : ‖w₂‖ ≤ B)
    (hφ1_B : ‖φ₁ 0‖ ≤ B) (hφ2_B : ‖φ₂ 0‖ ≤ B)
    (hQ1_lo : Q_lo ≤ ‖P_poly.derivative.eval (φ₁ 0)‖) (hQ1_hi : ‖P_poly.derivative.eval (φ₁ 0)‖ ≤ Q_hi)
    (hQ2_lo : Q_lo ≤ ‖P_poly.derivative.eval (φ₂ 0)‖) (hQ2_hi : ‖P_poly.derivative.eval (φ₂ 0)‖ ≤ Q_hi)
    (hφ1_diff : DifferentiableOn ℂ φ₁ (Metric.ball 0 1)) (hφ1_inj : InjOn φ₁ (Metric.ball 0 1))
    (hφ1_inv : ∀ ξ ∈ Metric.ball (0 : ℂ) 1, P_poly.eval (φ₁ ξ) = w₁ + (t₁ : ℂ) * ξ)
    (hφ1_end : Tendsto (fun s : ℝ => φ₁ ((s : ℂ) * e₁)) (𝓝[<] 1) (𝓝 z₁))
    (hz1_crit : P_poly.derivative.eval z₁ = 0 ∧ P_poly.eval z₁ = v₁)
    (hφ2_diff : DifferentiableOn ℂ φ₂ (Metric.ball 0 1)) (hφ2_inj : InjOn φ₂ (Metric.ball 0 1))
    (hφ2_inv : ∀ ξ ∈ Metric.ball (0 : ℂ) 1, P_poly.eval (φ₂ ξ) = w₂ + (t₂ : ℂ) * ξ)
    (hφ2_end : Tendsto (fun s : ℝ => φ₂ ((s : ℂ) * e₂)) (𝓝[<] 1) (𝓝 z₂))
    (hz2_crit : P_poly.derivative.eval z₂ = 0 ∧ P_poly.eval z₂ = v₂) :
    False := by
  have hbd := prop_4_3_explicit_bound ha hδ hB ht_lo ht_hi hQ_lo hQ_hi hd_min hP hweak_crit hcount
    ht1_lo ht1_hi ht2_lo ht2_hi he1 he2 hv1 hv2 hv1_a hv2_a hv12_δ hw1_B hw2_B hφ1_B hφ2_B
    hQ1_lo hQ1_hi hQ2_lo hQ2_hi hφ1_diff hφ1_inj hφ1_inv hφ1_end hφ2_diff hφ2_inj hφ2_inv hφ2_end
  have hd_ge3_r : (3 : ℝ) ≤ (d : ℝ) := (prop43MinDeg_ge_three a δ B t_lo t_hi Q_lo Q_hi).trans hd_min
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have hz1_ge : a * (d : ℝ) ≤ ‖z₁‖ := by
    have h1 := hweak_crit z₁ hz1_crit.1
    rw [hz1_crit.2] at h1
    exact (le_div_iff₀ hd_pos).mp (hv1_a.trans h1)
  have hz2_ge : a * (d : ℝ) ≤ ‖z₂‖ := by
    have h1 := hweak_crit z₂ hz2_crit.1
    rw [hz2_crit.2] at h1
    exact (le_div_iff₀ hd_pos).mp (hv2_a.trans h1)
  have hmin_ge : a * (d : ℝ) ≤ min ‖z₁‖ ‖z₂‖ := le_min hz1_ge hz2_ge
  have hpow4 : (200 * (20 : ℝ) ^ 5 * prop43CFinal a δ B t_lo t_hi Q_lo Q_hi / a + 2) ^ 4 ≤ (d : ℝ) :=
    (prop43MinDeg_ge_pow4 a δ B t_lo t_hi Q_lo Q_hi).trans hd_min
  have hCfinal_pos : 0 < prop43CFinal a δ B t_lo t_hi Q_lo Q_hi := prop43CFinal_pos
  clear hd_min
  generalize prop43CFinal a δ B t_lo t_hi Q_lo Q_hi = C_final at *
  have hL_ge1 : 1 ≤ Real.log (d : ℝ) := by
    rw [Real.le_log_iff_exp_le hd_pos]
    exact le_trans Real.exp_one_lt_d9.le (by linarith only [hd_ge3_r])
  have hlog_le : Real.log (d : ℝ) ≤ 20 * (d : ℝ) ^ (1 / 20 : ℝ) := by
    have h1 : Real.log ((d : ℝ) ^ (1 / 20 : ℝ)) ≤ (d : ℝ) ^ (1 / 20 : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hd_pos _)
    rw [Real.log_rpow hd_pos] at h1; linarith
  have hpow5 : (Real.log (d : ℝ)) ^ 5 ≤ (20 : ℝ) ^ 5 * (d : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 := pow_le_pow_left₀ (by linarith) hlog_le 5
    rw [mul_pow, ← Real.rpow_natCast ((d : ℝ) ^ (1 / 20 : ℝ)) 5, ← Real.rpow_mul hd_pos.le] at h1
    norm_num at h1 ⊢; exact h1
  have hd14 : 200 * (20 : ℝ) ^ 5 * C_final / a + 2 ≤ (d : ℝ) ^ (1 / 4 : ℝ) := by
    calc 200 * (20 : ℝ) ^ 5 * C_final / a + 2
        = ((200 * (20 : ℝ) ^ 5 * C_final / a + 2) ^ 4) ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (by positivity)]; norm_num
      _ ≤ (d : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) hpow4 (by norm_num)
  have hK_lt : (20 : ℝ) ^ 5 * C_final < a * (d : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 : (20 : ℝ) ^ 5 * C_final / a < (d : ℝ) ^ (1 / 4 : ℝ) := by
      have hpos : 0 < (20 : ℝ) ^ 5 * C_final / a := by positivity
      have hrew : 200 * (20 : ℝ) ^ 5 * C_final / a = 200 * ((20 : ℝ) ^ 5 * C_final / a) := by ring
      linarith only [hd14, hrew, hpos]
    have h2 := (div_lt_iff₀ ha).mp h1; linarith only [h2]
  have hprod_d : Real.sqrt (d : ℝ) * (d : ℝ) ^ (1 / 4 : ℝ) * (d : ℝ) ^ (1 / 4 : ℝ) = (d : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hd_pos, ← Real.rpow_add hd_pos]; norm_num
  have hlt : C_final * Real.sqrt (d : ℝ) * (Real.log (d : ℝ)) ^ 5 < a * (d : ℝ) := by
    calc C_final * Real.sqrt (d : ℝ) * (Real.log (d : ℝ)) ^ 5
        ≤ C_final * Real.sqrt (d : ℝ) * ((20 : ℝ) ^ 5 * (d : ℝ) ^ (1 / 4 : ℝ)) := by gcongr
      _ = ((20 : ℝ) ^ 5 * C_final) * (Real.sqrt (d : ℝ) * (d : ℝ) ^ (1 / 4 : ℝ)) := by ring
      _ < (a * (d : ℝ) ^ (1 / 4 : ℝ)) * (Real.sqrt (d : ℝ) * (d : ℝ) ^ (1 / 4 : ℝ)) :=
          mul_lt_mul_of_pos_right hK_lt (by positivity)
      _ = a * (Real.sqrt (d : ℝ) * (d : ℝ) ^ (1 / 4 : ℝ) * (d : ℝ) ^ (1 / 4 : ℝ)) := by ring
      _ = a * (d : ℝ) := by rw [hprod_d]
  linarith

theorem univalent_inverse_ball_of_local
    {d : ℕ} {a δ B t_lo t_hi Q_lo Q_hi : ℝ}
    (ha : 0 < a) (hha1 : a ≤ 1) (hδ : 0 < δ) (hB : 0 ≤ B)
    (ht_lo : 0 < t_lo) (ht1_lo1 : t_lo ≤ 1) (ht_hi : 1 ≤ t_hi)
    (hQ_lo : 0 < Q_lo) (hQ1_lo1 : Q_lo ≤ 1) (hQ_hi : 1 ≤ Q_hi)
    (hd_min : prop43MinDeg a δ B t_lo t_hi Q_lo Q_hi ≤ (d : ℝ))
    {P_poly : ℂ[X]} (hP : IsNormalized d P_poly)
    (hweak_crit : ∀ z : ℂ, P_poly.derivative.eval z = 0 → ‖P_poly.eval z‖ ≤ ‖z‖ / (d : ℝ))
    (hcount : ∀ s : ℝ, 0 < s →
      (((criticalCopies P_poly).filter (fun z => ‖z‖ ≤ s)).card : ℝ) ≤ 14 * Real.sqrt ((d : ℝ) * s))
    {f_c : ℂ → ℂ} {A_d c₁ : ℂ}
    (hfc_inv : IsFirstInverseBranch P_poly f_c 1)
    (hfc_sing : IsFirstSingularTarget P_poly f_c 1 A_d c₁)
    {y : ℂ} {ρ : ℝ} (hρ_lo : t_lo ≤ ρ) (hρ_hi : ρ ≤ t_hi)
    (hy_B : ‖y‖ ≤ B) (hPy_B : ‖P_poly.eval y‖ ≤ B)
    (hQy_lo : Q_lo ≤ ‖P_poly.derivative.eval y‖) (hQy_hi : ‖P_poly.derivative.eval y‖ ≤ Q_hi)
    {ψ_loc : ℂ → ℂ}
    (hloc_diff : DifferentiableOn ℂ ψ_loc (Metric.ball (P_poly.eval y) t_lo))
    (hloc_y : ψ_loc (P_poly.eval y) = y)
    (hloc_inv : ∀ w ∈ Metric.ball (P_poly.eval y) t_lo, P_poly.eval (ψ_loc w) = w)
    (hsep : ∀ v : ℂ, t_lo ≤ ‖v - P_poly.eval y‖ → ‖v - P_poly.eval y‖ < ρ →
      a ≤ ‖v‖ ∧ δ ≤ ‖v - A_d‖) :
    ∃ ψ : ℂ → ℂ,
      DifferentiableOn ℂ ψ (Metric.ball (P_poly.eval y) ρ) ∧
      InjOn ψ (Metric.ball (P_poly.eval y) ρ) ∧
      ψ (P_poly.eval y) = y ∧
      ∀ w ∈ Metric.ball (P_poly.eval y) ρ, P_poly.eval (ψ w) = w := by
  have hd_ge3_r : (3 : ℝ) ≤ (d : ℝ) := (prop43MinDeg_ge_three a δ B t_lo t_hi Q_lo Q_hi).trans hd_min
  have hd2 : 2 ≤ d := by exact_mod_cast (show (2 : ℝ) ≤ (d : ℝ) by linarith only [hd_ge3_r])
  set α : ℂ := P_poly.derivative.eval y
  have hα_pos : 0 < ‖α‖ := lt_of_lt_of_le hQ_lo hQy_lo
  have hα_ne : α ≠ 0 := norm_pos_iff.mp hα_pos
  have hQnorm := affine_invariance_norm hd2 hP.1 y hα_ne
  obtain ⟨h_inv, ρQ, vQ, cQ, hQinv, hQsing⟩ :=
    exists_first_inverse_branch_and_singular_target d hd2 (normalizePoly P_poly y) hQnorm
  set r : ℝ := ρQ * ‖α‖
  have hr_pos : 0 < r := mul_pos hQinv.1 hα_pos
  have ht_lo_le_r : t_lo ≤ r := by
    by_contra hlt; push Not at hlt
    set r_loc : ℝ := t_lo / ‖α‖
    have hrloc_gt : ρQ < r_loc := by
      dsimp [r_loc]; rw [lt_div_iff₀ hα_pos]; exact hlt
    let g_loc : ℂ → ℂ := fun u => ψ_loc (P_poly.eval y + α * u) - y
    have hmaps_loc : MapsTo (fun u : ℂ => P_poly.eval y + α * u) (Metric.ball 0 r_loc)
        (Metric.ball (P_poly.eval y) t_lo) := fun u hu => by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul]
      have hu_lt : ‖u‖ < t_lo / ‖α‖ := mem_ball_zero_iff.mp hu
      have := (lt_div_iff₀ hα_pos).mp hu_lt
      linarith only [this]
    have hg_diff : DifferentiableOn ℂ g_loc (Metric.ball 0 r_loc) :=
      (hloc_diff.comp ((differentiableOn_const _).add ((differentiableOn_const α).mul differentiableOn_id))
        hmaps_loc).sub (differentiableOn_const y)
    have hg0 : g_loc 0 = 0 := by simp [g_loc, hloc_y]
    have hg_inv : ∀ u ∈ Metric.ball (0 : ℂ) r_loc, (normalizePoly P_poly y).eval (g_loc u) = u := fun u hu => by
      dsimp [normalizePoly, g_loc]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_comp,
        Polynomial.eval_add, Polynomial.eval_X, sub_add_cancel]
      rw [hloc_inv _ (hmaps_loc hu), add_sub_cancel_left, ← mul_assoc, inv_mul_cancel₀ hα_ne, one_mul]
    exact hQinv.2.2.2.2 r_loc g_loc hrloc_gt hg_diff hg0 hg_inv
  set v₁ : ℂ := P_poly.eval y + α * vQ
  set c_star : ℂ := y + cQ
  let φ₁ : ℂ → ℂ := fun ξ => y + h_inv (((r : ℂ) * ξ) / α)
  have hmaps_Q : MapsTo (fun ξ : ℂ => ((r : ℂ) * ξ) / α) (Metric.ball 0 1) (Metric.ball 0 ρQ) := fun ξ hξ => by
    rw [mem_ball_zero_iff, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
    dsimp [r]; rw [mul_right_comm, mul_div_cancel_right₀ _ hα_pos.ne']
    have := mem_ball_zero_iff.mp hξ; nlinarith [hQinv.1]
  have hφ1_diff : DifferentiableOn ℂ φ₁ (Metric.ball 0 1) :=
    (differentiableOn_const y).add
      (hQinv.2.1.comp (((differentiableOn_const (r : ℂ)).mul differentiableOn_id).div_const α) hmaps_Q)
  have hφ1_inv : ∀ ξ ∈ Metric.ball (0 : ℂ) 1, P_poly.eval (φ₁ ξ) = P_poly.eval y + (r : ℂ) * ξ := fun ξ hξ => by
    have h1 := hQinv.2.2.2.1 _ (hmaps_Q hξ)
    dsimp [normalizePoly] at h1
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_comp,
      Polynomial.eval_add, Polynomial.eval_X] at h1
    have h2 := congrArg (α * ·) h1
    rw [← mul_assoc, mul_inv_cancel₀ hα_ne, one_mul, mul_div_cancel₀ _ hα_ne] at h2
    dsimp [φ₁]; rw [add_comm y]; linear_combination h2
  have hφ1_inj : InjOn φ₁ (Metric.ball 0 1) := fun ξ₁ hξ₁ ξ₂ hξ₂ heq => by
    have h1 := congrArg P_poly.eval heq
    rw [hφ1_inv ξ₁ hξ₁, hφ1_inv ξ₂ hξ₂] at h1
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr_pos.ne') (add_left_cancel h1)
  have hφ1_0 : φ₁ 0 = y := by simp [φ₁, hQinv.2.2.1]
  have hr_ge_ρ : ρ ≤ r := by
    by_contra hlt; push Not at hlt
    have hv1_dist : ‖v₁ - P_poly.eval y‖ = r := by
      dsimp [v₁, r]; rw [add_sub_cancel_left, norm_mul, hQsing.1, mul_comm]
    obtain ⟨hv1_a, hv1_sep⟩ := hsep v₁ (hv1_dist.symm ▸ ht_lo_le_r) (hv1_dist.symm ▸ hlt)
    set e₁ : ℂ := (v₁ - P_poly.eval y) / (r : ℂ)
    have he1_norm : ‖e₁‖ = 1 := by
      dsimp [e₁]; rw [norm_div, hv1_dist, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, div_self hr_pos.ne']
    have hv1_eq : v₁ = P_poly.eval y + (r : ℂ) * e₁ := by
      dsimp [e₁]; rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hr_pos.ne'), add_sub_cancel]
    have hc_star_Q : P_poly.derivative.eval c_star = 0 := by
      have hdQ := hQsing.2.1
      rw [derivative_normalizePoly] at hdQ
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp,
        Polynomial.eval_add, Polynomial.eval_X] at hdQ
      have h1 := (mul_eq_zero.mp hdQ).resolve_left (inv_ne_zero hα_ne)
      rwa [add_comm] at h1
    have hc_star_v : P_poly.eval c_star = v₁ := by
      have hvQ := hQsing.2.2.1; dsimp [normalizePoly] at hvQ
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_comp,
        Polynomial.eval_add, Polynomial.eval_X] at hvQ
      have h2 := congrArg (α * ·) hvQ
      rw [← mul_assoc, mul_inv_cancel₀ hα_ne, one_mul] at h2
      dsimp [v₁, c_star]; rw [add_comm y cQ]; linear_combination h2
    have hφ1_end : Tendsto (fun s : ℝ => φ₁ ((s : ℂ) * e₁)) (𝓝[<] 1) (𝓝 c_star) := by
      refine (tendsto_const_nhds.add hQsing.2.2.2).congr fun s => ?_
      dsimp [φ₁, e₁, v₁]
      have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
      congr 2; rw [add_sub_cancel_left]; field_simp [hr_ne, hα_ne]
    have hfc_inj : InjOn f_c (Metric.ball 0 1) := fun u₁ hu₁ u₂ hu₂ heq => by
      rw [← hfc_inv.2.2.2.1 u₁ hu₁, ← hfc_inv.2.2.2.1 u₂ hu₂, heq]
    exact prop_4_3_two_sheets_contradiction ha hδ hB ht_lo (ht1_lo1.trans ht_hi) hQ_lo (hQ1_lo1.trans hQ_hi)
      hd_min hP hweak_crit hcount
      ht_lo_le_r (hlt.le.trans hρ_hi) ht1_lo1 ht_hi
      he1_norm hfc_sing.1 hv1_eq (show A_d = (0 : ℂ) + ((1 : ℝ) : ℂ) * A_d by simp)
      hv1_a (by rw [hfc_sing.1]; exact hha1) hv1_sep
      hPy_B (by rw [norm_zero]; exact hB)
      (by rw [hφ1_0]; exact hy_B) (by rw [hfc_inv.2.2.1, norm_zero]; exact hB)
      (by rw [hφ1_0]; exact hQy_lo) (by rw [hφ1_0]; exact hQy_hi)
      (by rw [hfc_inv.2.2.1, hP.2.2, norm_one]; exact hQ1_lo1)
      (by rw [hfc_inv.2.2.1, hP.2.2, norm_one]; exact hQ_hi)
      hφ1_diff hφ1_inj hφ1_inv hφ1_end ⟨hc_star_Q, hc_star_v⟩
      hfc_inv.2.1 hfc_inj (fun ξ hξ => by simpa using hfc_inv.2.2.2.1 ξ hξ)
      hfc_sing.2.2.2 ⟨hfc_sing.2.1, hfc_sing.2.2.1⟩
  have hρ_pos : 0 < ρ := lt_of_lt_of_le ht_lo hρ_lo
  let ψ : ℂ → ℂ := fun w => φ₁ ((w - P_poly.eval y) / (r : ℂ))
  have hmaps : MapsTo (fun w : ℂ => (w - P_poly.eval y) / (r : ℂ))
      (Metric.ball (P_poly.eval y) ρ) (Metric.ball 0 1) := fun w hw => by
    rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, div_lt_one hr_pos]
    have hw_lt : ‖w - P_poly.eval y‖ < ρ := by simpa [mem_ball, dist_eq_norm] using hw
    exact lt_of_lt_of_le hw_lt hr_ge_ρ
  refine ⟨ψ, hφ1_diff.comp ((differentiableOn_id.sub (differentiableOn_const _)).div_const _) hmaps,
    fun w₁ hw₁ w₂ hw₂ heq => ?_, by simp [ψ, hφ1_0], fun w hw => ?_⟩
  · have h1 := hφ1_inj (hmaps hw₁) (hmaps hw₂) heq
    exact sub_left_inj.mp ((div_left_inj₀ (Complex.ofReal_ne_zero.mpr hr_pos.ne')).mp h1)
  · dsimp [ψ]
    rw [hφ1_inv _ (hmaps hw), mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hr_pos.ne'), add_sub_cancel]

end DualSmale.Step5a
end
