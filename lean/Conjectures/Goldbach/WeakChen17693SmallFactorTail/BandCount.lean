import Mathlib
import Conjectures.Goldbach.WeakChen17693SmallFactorTail.Dispersion.TwoFactorDispersion

open Finset BigOperators
open scoped Classical

namespace WeakChen17693

/-! ### 1. PNT Upper Bounds from Siegel-Walfisz (`FrontierMedcoreSiegelBand`) -/

private lemma primeCharacterPrefix_one (x : ℝ) :
    OAI.LargePrimeGaps.primeCharacterPrefix x (1 : DirichletCharacter ℂ 1) =
      ((Chebyshev.psi x : ℝ) : ℂ) := by
  unfold OAI.LargePrimeGaps.primeCharacterPrefix Chebyshev.psi
  rw [Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro n _
  have hn1 : (n : ZMod 1) = 1 := Subsingleton.elim _ _
  rw [hn1, map_one, one_mul]

private lemma log_le_c_mul_rpow_eighth {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ≤ 8 * x ^ (1 / 8 : ℝ) := by
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < x ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos hx0 _
  have hlog : Real.log (x ^ (1 / 8 : ℝ)) ≤ x ^ (1 / 8 : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos hy0
  rw [Real.log_rpow hx0] at hlog
  linarith

private lemma theta_sub_id_bound :
    ∃ C : ℝ, 0 < C ∧ ∃ x₀ : ℝ, 4 < x₀ ∧
      ∀ x : ℝ, x₀ ≤ x → |Chebyshev.theta x - x| ≤ C * x / (Real.log x) ^ 2 := by
  obtain ⟨M, hM, x₀, _, hx₀⟩ := OAI.LargePrimeGaps.siegelWalfisz 2 1 (by norm_num) (by norm_num)
  refine ⟨M + 1, by linarith, max x₀ (max (Real.exp 2) ((1024 : ℝ) ^ (8 : ℕ))), ?_, ?_⟩
  · have hexp2 : (4 : ℝ) < Real.exp 2 := by
      have h1 : (3 : ℝ) ≤ 1 + 2 + 2 ^ 2 / 2 := by norm_num
      have h2 := Real.sum_le_exp_of_nonneg (x := (2 : ℝ)) (by norm_num) 3
      simp [Finset.sum_range_succ, Nat.factorial] at h2
      linarith
    exact lt_of_lt_of_le hexp2 (le_trans (le_max_left _ _) (le_max_right _ _))
  · intro x hx
    have hx_sw : x₀ ≤ x := (le_max_left _ _).trans hx
    have hx_exp : Real.exp 2 ≤ x := ((le_max_left _ _).trans (le_max_right _ _)).trans hx
    have hx_1024 : (1024 : ℝ) ^ (8 : ℕ) ≤ x := ((le_max_right _ _).trans (le_max_right _ _)).trans hx
    have hx1 : (1 : ℝ) ≤ x := by
      have : (1 : ℝ) ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
      linarith
    have hlog2 : (2 : ℝ) ≤ Real.log x := by
      rw [← Real.log_exp 2]
      exact Real.log_le_log (Real.exp_pos 2) hx_exp
    have hlog_pos : 0 < Real.log x := by linarith
    have hd1 : (1 : ℝ) ≤ (Real.log x) ^ (1 : ℝ) := by
      rw [Real.rpow_one]; linarith
    have hsw := hx₀ x hx_sw 1 Nat.one_pos hd1 (1 : DirichletCharacter ℂ 1)
      DirichletCharacter.isPrimitive_one_level_one
    have herr_eq : OAI.LargePrimeGaps.primeCharacterError x (1 : DirichletCharacter ℂ 1) =
        ((Chebyshev.psi x - x : ℝ) : ℂ) := by
      unfold OAI.LargePrimeGaps.primeCharacterError
      rw [primeCharacterPrefix_one]
      simp only [ite_true]
      push_cast
      ring
    rw [herr_eq, Complex.norm_real, Real.norm_eq_abs] at hsw
    have hsw' : |Chebyshev.psi x - x| ≤ M * x / (Real.log x) ^ 2 := by
      have hrpow : (Real.log x) ^ (-2 : ℝ) = ((Real.log x) ^ 2)⁻¹ := by
        rw [Real.rpow_neg hlog_pos.le, Real.rpow_two]
      rw [hrpow, ← div_eq_mul_inv] at hsw
      exact hsw
    have hpt : |Chebyshev.psi x - Chebyshev.theta x| ≤ 2 * Real.sqrt x * Real.log x :=
      Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log hx1
    have hlog_pow3 : (Real.log x) ^ 3 ≤ 512 * x ^ (3 / 8 : ℝ) := by
      have h1 := log_le_c_mul_rpow_eighth hx1
      have h2 : (Real.log x) ^ 3 ≤ (8 * x ^ (1 / 8 : ℝ)) ^ 3 :=
        pow_le_pow_left₀ hlog_pos.le h1 3
      have h3 : (x ^ (1 / 8 : ℝ)) ^ 3 = x ^ (3 / 8 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
        norm_num
      linarith [show (8 * x ^ (1 / 8 : ℝ)) ^ 3 = 512 * (x ^ (1 / 8 : ℝ)) ^ 3 by ring]
    have h1024_rpow : (1024 : ℝ) ≤ x ^ (1 / 8 : ℝ) := by
      have h0 := Real.rpow_le_rpow (by positivity) hx_1024 (by norm_num : (0 : ℝ) ≤ 1 / 8)
      rw [← Real.rpow_natCast (1024 : ℝ) 8, ← Real.rpow_mul (by positivity)] at h0
      norm_num at h0
      exact h0
    have hsqrt_log3 : 2 * Real.sqrt x * (Real.log x) ^ 3 ≤ x := by
      have hsqrt_eq : Real.sqrt x = x ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow x
      have h78 : x ^ (1 / 2 : ℝ) * x ^ (3 / 8 : ℝ) = x ^ (7 / 8 : ℝ) := by
        rw [← Real.rpow_add (by linarith)]; norm_num
      have h88 : x ^ (7 / 8 : ℝ) * x ^ (1 / 8 : ℝ) = x := by
        rw [← Real.rpow_add (by linarith)]; norm_num
      calc 2 * Real.sqrt x * (Real.log x) ^ 3
          ≤ 2 * Real.sqrt x * (512 * x ^ (3 / 8 : ℝ)) :=
            mul_le_mul_of_nonneg_left hlog_pow3 (by positivity)
        _ = 1024 * (x ^ (1 / 2 : ℝ) * x ^ (3 / 8 : ℝ)) := by rw [hsqrt_eq]; ring
        _ = 1024 * x ^ (7 / 8 : ℝ) := by rw [h78]
        _ ≤ x ^ (1 / 8 : ℝ) * x ^ (7 / 8 : ℝ) :=
            mul_le_mul_of_nonneg_right h1024_rpow (by positivity)
        _ = x := by rw [mul_comm, h88]
    have hpt_div : 2 * Real.sqrt x * Real.log x ≤ x / (Real.log x) ^ 2 := by
      rw [le_div_iff₀ (pow_pos hlog_pos 2)]
      linarith [show 2 * Real.sqrt x * Real.log x * (Real.log x) ^ 2 =
        2 * Real.sqrt x * (Real.log x) ^ 3 by ring]
    calc |Chebyshev.theta x - x|
        = |(Chebyshev.psi x - x) - (Chebyshev.psi x - Chebyshev.theta x)| := by ring_nf
      _ ≤ |Chebyshev.psi x - x| + |Chebyshev.psi x - Chebyshev.theta x| := abs_sub _ _
      _ ≤ M * x / (Real.log x) ^ 2 + x / (Real.log x) ^ 2 :=
          (add_le_add hsw' (hpt.trans hpt_div))
      _ = (M + 1) * x / (Real.log x) ^ 2 := by ring

private lemma log_le_two_sqrt {L : ℝ} (hL : 0 < L) : Real.log L ≤ 2 * Real.sqrt L := by
  have hs : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL
  have h := Real.log_le_sub_one_of_pos hs
  have hsq : Real.log L = 2 * Real.log (Real.sqrt L) := by
    conv_lhs => rw [← Real.sq_sqrt hL.le]
    rw [Real.log_pow]
    ring
  linarith

private lemma prime_count_le_of_theta {C x₀ δ : ℝ} (hC : 0 < C) (hx₀ : 4 < x₀)
    (hθ : ∀ y : ℝ, x₀ ≤ y → |Chebyshev.theta y - y| ≤ C * y / (Real.log y) ^ 2)
    (hδ : 0 < δ) :
    ∃ x₁ : ℝ, x₀ ≤ x₁ ∧ ∀ x : ℝ, x₁ ≤ x →
      (((Finset.Ioc 0 ⌊x⌋₊).filter Nat.Prime).card : ℝ) ≤ (1 + δ) * x / Real.log x := by
  let δ' := min δ 1
  have hδ'0 : 0 < δ' := lt_min hδ zero_lt_one
  have hδ'1 : δ' ≤ 1 := min_le_right _ _
  let L₀ : ℝ := max 100 (max ((16 / δ') ^ 2) (max (10 / δ') (10 * C / δ')))
  refine ⟨max x₀ (Real.exp L₀), le_max_left _ _, ?_⟩
  intro x hx
  have hx_0 : x₀ ≤ x := (le_max_left _ _).trans hx
  have hx_exp : Real.exp L₀ ≤ x := (le_max_right _ _).trans hx
  have hL_ge : L₀ ≤ Real.log x := by
    rw [← Real.log_exp L₀]
    exact Real.log_le_log (Real.exp_pos L₀) hx_exp
  have hL_100 : (100 : ℝ) ≤ Real.log x := (le_max_left _ _).trans hL_ge
  have hL_pos : 0 < Real.log x := by linarith
  have hx_pos : 0 < x := by linarith
  have hL_sq : (16 / δ') ^ 2 ≤ Real.log x :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hL_ge
  have hL_10δ : 10 / δ' ≤ Real.log x :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hL_ge
  have hL_C : 10 * C / δ' ≤ Real.log x :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hL_ge
  let y : ℝ := x / (Real.log x) ^ 2
  have hy_pos : 0 < y := by positivity
  have hlog_y : Real.log y = Real.log x - 2 * Real.log (Real.log x) := by
    dsimp [y]
    rw [Real.log_div hx_pos.ne' (pow_ne_zero 2 hL_pos.ne'), Real.log_pow]
    ring
  have hsqrtL : 16 / δ' ≤ Real.sqrt (Real.log x) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 16 / δ')]
    exact Real.sqrt_le_sqrt hL_sq
  have h2logL : 2 * Real.log (Real.log x) ≤ (δ' / 4) * Real.log x := by
    have h1 := log_le_two_sqrt hL_pos
    have hs_nn : 0 ≤ Real.sqrt (Real.log x) := Real.sqrt_nonneg _
    have h2 : (16 / δ') * Real.sqrt (Real.log x) ≤ (Real.sqrt (Real.log x)) ^ 2 := by
      nlinarith only [hsqrtL, hs_nn]
    rw [Real.sq_sqrt hL_pos.le] at h2
    have h3 : 4 * Real.sqrt (Real.log x) ≤ (δ' / 4) * Real.log x := by
      have hd_pos : (0 : ℝ) < δ' / 4 := by linarith
      calc 4 * Real.sqrt (Real.log x)
          = (δ' / 4) * ((16 / δ') * Real.sqrt (Real.log x)) := by field_simp [hδ'0.ne']; ring
        _ ≤ (δ' / 4) * Real.log x := mul_le_mul_of_nonneg_left h2 hd_pos.le
    linarith
  have hlog_y_lb : (1 - δ' / 4) * Real.log x ≤ Real.log y := by linarith
  have h1d4_pos : 0 < 1 - δ' / 4 := by linarith
  have hlog_y_pos : 0 < Real.log y := lt_of_lt_of_le (mul_pos h1d4_pos hL_pos) hlog_y_lb
  have hθx : Chebyshev.theta x ≤ x * (1 + C / (Real.log x) ^ 2) := by
    have h := (abs_le.mp (hθ x hx_0)).2
    linarith [show x * (1 + C / (Real.log x) ^ 2) = x + C * x / (Real.log x) ^ 2 by ring]
  let P_all := (Finset.Ioc 0 ⌊x⌋₊).filter Nat.Prime
  let P_lo := P_all.filter (fun p : ℕ => (p : ℝ) ≤ y)
  let P_hi := P_all.filter (fun p : ℕ => y < (p : ℝ))
  have hcard_split : P_all.card = P_lo.card + P_hi.card := by
    have hnot : P_all.filter (fun p : ℕ => ¬ (p : ℝ) ≤ y) = P_hi := by
      ext p; simp [P_hi, Finset.mem_filter, not_le]
    rw [← hnot]
    exact (Finset.card_filter_add_card_filter_not (s := P_all) (p := fun p : ℕ => (p : ℝ) ≤ y)).symm
  have hlo_le : (P_lo.card : ℝ) ≤ y := by
    have hsub : P_lo ⊆ Finset.Ioc 0 ⌊y⌋₊ := by
      intro p hp
      have hp1 := Finset.mem_filter.mp hp
      have hp0 : 0 < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp1.1).1).1
      exact Finset.mem_Ioc.mpr ⟨hp0, Nat.le_floor hp1.2⟩
    calc (P_lo.card : ℝ) ≤ ((Finset.Ioc 0 ⌊y⌋₊).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
      _ = (⌊y⌋₊ : ℝ) := by simp [Nat.card_Ioc]
      _ ≤ y := Nat.floor_le hy_pos.le
  have hhi_le : (P_hi.card : ℝ) * Real.log y ≤ Chebyshev.theta x := by
    calc (P_hi.card : ℝ) * Real.log y
        = ∑ _ ∈ P_hi, Real.log y := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ P_hi, Real.log (p : ℝ) := by
          apply Finset.sum_le_sum; intro p hp
          exact Real.log_le_log hy_pos (Finset.mem_filter.mp hp).2.le
      _ ≤ ∑ p ∈ P_all, Real.log (p : ℝ) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          intro p hp _
          exact Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_lt.le)
      _ = Chebyshev.theta x := rfl
  have hhi_bound : (P_hi.card : ℝ) ≤ (x / Real.log x) * ((1 + C / (Real.log x) ^ 2) / (1 - δ' / 4)) := by
    have hhi_div : (P_hi.card : ℝ) ≤ Chebyshev.theta x / Real.log y :=
      (le_div_iff₀ hlog_y_pos).mpr hhi_le
    have hdiv : Chebyshev.theta x / Real.log y ≤
        (x * (1 + C / (Real.log x) ^ 2)) / ((1 - δ' / 4) * Real.log x) :=
      div_le_div₀ (by positivity) hθx (mul_pos h1d4_pos hL_pos) hlog_y_lb
    calc (P_hi.card : ℝ) ≤ Chebyshev.theta x / Real.log y := hhi_div
      _ ≤ (x * (1 + C / (Real.log x) ^ 2)) / ((1 - δ' / 4) * Real.log x) := hdiv
      _ = (x / Real.log x) * ((1 + C / (Real.log x) ^ 2) / (1 - δ' / 4)) := by
          field_simp [hL_pos.ne', h1d4_pos.ne']
  have hcoeff1 : (1 : ℝ) / Real.log x ≤ δ' / 10 := by
    rw [div_le_iff₀ hL_pos]
    have hm := mul_le_mul_of_nonneg_right hL_10δ hδ'0.le
    rw [div_mul_cancel₀ _ hδ'0.ne'] at hm
    linarith
  have hcoeff2 : C / (Real.log x) ^ 2 ≤ δ' / 100 := by
    have h1 : C ≤ (δ' / 10) * Real.log x := by
      have hm := mul_le_mul_of_nonneg_right hL_C hδ'0.le
      rw [div_mul_cancel₀ _ hδ'0.ne'] at hm
      linarith
    have h2 : C ≤ (δ' / 100) * (Real.log x) ^ 2 := by
      have hsq_l : (δ' / 10) * Real.log x ≤ (δ' / 100) * (Real.log x) ^ 2 := by
        calc (δ' / 10) * Real.log x = (δ' / 100 * Real.log x) * 10 := by ring
          _ ≤ (δ' / 100 * Real.log x) * Real.log x :=
              mul_le_mul_of_nonneg_left (by linarith only [hL_100]) (by positivity)
          _ = (δ' / 100) * (Real.log x) ^ 2 := by ring
      linarith
    exact (div_le_iff₀ (pow_pos hL_pos 2)).mpr h2
  have hcoeff3 : (1 : ℝ) / Real.log x + (1 + C / (Real.log x) ^ 2) / (1 - δ' / 4) ≤ 1 + δ := by
    have hnum : 1 + C / (Real.log x) ^ 2 ≤ 1 + δ' / 100 := by linarith
    have hdiv : (1 + δ' / 100) ≤ (1 + δ' / 2) * (1 - δ' / 4) := by
      nlinarith only [hδ'0, hδ'1]
    have hdiv2 : (1 + C / (Real.log x) ^ 2) / (1 - δ' / 4) ≤ 1 + δ' / 2 :=
      (div_le_iff₀ h1d4_pos).mpr (hnum.trans hdiv)
    have hδ'le : δ' ≤ δ := min_le_left _ _
    linarith
  calc ((P_all.card : ℝ))
      = (P_lo.card : ℝ) + (P_hi.card : ℝ) := by exact_mod_cast hcard_split
    _ ≤ y + (x / Real.log x) * ((1 + C / (Real.log x) ^ 2) / (1 - δ' / 4)) :=
        (add_le_add hlo_le hhi_bound)
    _ = (x / Real.log x) * (1 / Real.log x + (1 + C / (Real.log x) ^ 2) / (1 - δ' / 4)) := by
        dsimp [y]; ring
    _ ≤ (x / Real.log x) * (1 + δ) :=
        mul_le_mul_of_nonneg_left hcoeff3 (div_nonneg hx_pos.le hL_pos.le)
    _ = (1 + δ) * x / Real.log x := by ring

private lemma short_interval_prime_card_le
    {C x₀ δ ρ : ℝ} (hC : 0 < C) (hx₀ : 4 < x₀)
    (hθ : ∀ y : ℝ, x₀ ≤ y → |Chebyshev.theta y - y| ≤ C * y / (Real.log y) ^ 2)
    (hδ : 0 < δ) (hρ1 : 1 < ρ) (hρ2 : ρ ≤ 2) :
    ∃ a₂ : ℝ, x₀ ≤ a₂ ∧ ∀ a : ℝ, a₂ ≤ a →
      (((Finset.Icc (1 : ℕ) ⌊ρ * a⌋₊).filter (fun r : ℕ => r.Prime ∧ a ≤ (r : ℝ))).card : ℝ) ≤
        (1 + δ) * (ρ - 1) * a / Real.log a := by
  let γ : ℝ := ρ - 1
  have hγ : 0 < γ := by linarith
  let L₁ : ℝ := max 10 (12 * C / (δ * γ))
  let a₂ : ℝ := max x₀ (max (Real.exp L₁) ((16 / (δ * γ)) ^ 2))
  refine ⟨a₂, le_max_left _ _, fun a ha => ?_⟩
  let b : ℝ := ρ * a
  let Iset := (Finset.Icc (1 : ℕ) ⌊b⌋₊).filter (fun r : ℕ => r.Prime ∧ a ≤ (r : ℝ))
  have ha_x0 : x₀ ≤ a := (le_max_left _ _).trans ha
  have ha_exp : Real.exp L₁ ≤ a := ((le_max_left _ _).trans (le_max_right _ _)).trans ha
  have ha_sq : (16 / (δ * γ)) ^ 2 ≤ a := ((le_max_right _ _).trans (le_max_right _ _)).trans ha
  have ha_gt4 : 4 < a := lt_of_lt_of_le hx₀ ha_x0
  have hb_x0 : x₀ ≤ b := ha_x0.trans (le_mul_of_one_le_left (by linarith) hρ1.le)
  have hL_ge : L₁ ≤ Real.log a := by
    rw [← Real.log_exp L₁]; exact Real.log_le_log (Real.exp_pos L₁) ha_exp
  have hL_10 : (10 : ℝ) ≤ Real.log a := (le_max_left _ _).trans hL_ge
  have hL_pos : 0 < Real.log a := by linarith
  have hlog_le : Real.log a ≤ Real.log b :=
    Real.log_le_log (by linarith) (le_mul_of_one_le_left (by linarith) hρ1.le)
  have hL_C : 12 * C / (δ * γ) ≤ Real.log a := (le_max_right _ _).trans hL_ge
  have hsub_card : Iset.card ≤ ((Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime).card + 1 := by
    let S1 := Iset.filter (fun r => r ≤ ⌊a⌋₊)
    let S2 := Iset.filter (fun r => ⌊a⌋₊ < r)
    have hs : Iset.card = S1.card + S2.card := by
      have hnot : Iset.filter (fun r : ℕ => ¬ r ≤ ⌊a⌋₊) = S2 := by
        ext r; simp [S2, Finset.mem_filter, not_le]
      rw [← hnot]
      exact (Finset.card_filter_add_card_filter_not (s := Iset) (p := fun r : ℕ => r ≤ ⌊a⌋₊)).symm
    have hS1 : S1.card ≤ 1 := by
      have hsub1 : S1 ⊆ {⌊a⌋₊} := by
        intro r hr
        have hr1 := Finset.mem_filter.mp hr
        have hra : a ≤ (r : ℝ) := (Finset.mem_filter.mp hr1.1).2.2
        have hrfl : ⌊a⌋₊ ≤ r := Nat.floor_le_of_le hra
        exact Finset.mem_singleton.mpr (by omega)
      exact (Finset.card_le_card hsub1).trans (by simp)
    have hS2 : S2.card ≤ ((Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime).card := by
      apply Finset.card_le_card
      intro r hr
      have hr1 := Finset.mem_filter.mp hr
      have hrf := Finset.mem_filter.mp hr1.1
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_Ioc.mpr ⟨hr1.2, (Finset.mem_Icc.mp hrf.1).2⟩, hrf.2.1⟩
    omega
  have htheta_diff : ((((Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime).card : ℝ)) * Real.log a ≤
      Chebyshev.theta b - Chebyshev.theta a := by
    have hsum_split : Chebyshev.theta b =
        Chebyshev.theta a + ∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, Real.log (p : ℝ) := by
      unfold Chebyshev.theta
      have hfl : ⌊a⌋₊ ≤ ⌊b⌋₊ := Nat.floor_mono (le_mul_of_one_le_left (by linarith) hρ1.le)
      have hpart : (Finset.Ioc 0 ⌊b⌋₊).filter Nat.Prime =
          ((Finset.Ioc 0 ⌊a⌋₊).filter Nat.Prime) ∪ ((Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime) := by
        ext p
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Ioc]
        constructor
        · rintro ⟨⟨hp0, hpb⟩, hp⟩
          by_cases hpa : p ≤ ⌊a⌋₊
          · left; exact ⟨⟨hp0, hpa⟩, hp⟩
          · right; exact ⟨⟨not_le.mp hpa, hpb⟩, hp⟩
        · rintro (⟨⟨hp0, hpa⟩, hp⟩ | ⟨⟨hpa, hpb⟩, hp⟩)
          · exact ⟨⟨hp0, hpa.trans hfl⟩, hp⟩
          · exact ⟨⟨by omega, hpb⟩, hp⟩
      have hdisj : Disjoint ((Finset.Ioc 0 ⌊a⌋₊).filter Nat.Prime)
          ((Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime) := by
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        have h1 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp1).1).2
        have h2 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp2).1).1
        omega
      rw [hpart, Finset.sum_union hdisj]
    rw [hsum_split]
    have hle_sum : ((((Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime).card : ℝ)) * Real.log a ≤
        ∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, Real.log (p : ℝ) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      apply Finset.sum_le_sum
      intro p hp
      have hp_gt : ⌊a⌋₊ < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
      have hp_a : a < (p : ℝ) := (Nat.lt_floor_add_one a).trans_le (by exact_mod_cast hp_gt)
      exact Real.log_le_log (by linarith) hp_a.le
    linarith
  have hθa : a - C * a / (Real.log a) ^ 2 ≤ Chebyshev.theta a := by
    have h := (abs_le.mp (hθ a ha_x0)).1; linarith
  have hθb : Chebyshev.theta b ≤ b + C * b / (Real.log b) ^ 2 := by
    have h := (abs_le.mp (hθ b hb_x0)).2; linarith
  have hθ_err : Chebyshev.theta b - Chebyshev.theta a ≤
      γ * a + 3 * C * a / (Real.log a) ^ 2 := by
    have hb2a : b ≤ 2 * a := by
      dsimp [b]; nlinarith only [hρ2, ha_gt4]
    have hdivb : C * b / (Real.log b) ^ 2 ≤ C * (2 * a) / (Real.log a) ^ 2 := by
      apply div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hb2a hC.le) (pow_pos hL_pos 2)
      exact pow_le_pow_left₀ hL_pos.le hlog_le 2
    have hba : b - a = γ * a := by dsimp [b, γ]; ring
    have hsum_err : C * (2 * a) / (Real.log a) ^ 2 + C * a / (Real.log a) ^ 2 =
        3 * C * a / (Real.log a) ^ 2 := by ring
    linarith
  have h3C : 3 * C / Real.log a ≤ (δ / 2) * γ := by
    have h1 : 12 * C ≤ (δ * γ) * Real.log a := by
      have hmul := mul_le_mul_of_nonneg_right hL_C (by positivity : 0 ≤ δ * γ)
      rw [div_mul_cancel₀ _ (mul_ne_zero hδ.ne' hγ.ne')] at hmul
      linarith
    exact (div_le_iff₀ hL_pos).mpr (by linarith)
  have hone : Real.log a ≤ (δ / 2) * γ * a := by
    have hsqrt_a : 16 / (δ * γ) ≤ Real.sqrt a := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 16 / (δ * γ))]
      exact Real.sqrt_le_sqrt ha_sq
    have hlog_a : Real.log a ≤ 2 * Real.sqrt a := log_le_two_sqrt (by linarith)
    have hsr_nn : 0 ≤ Real.sqrt a := Real.sqrt_nonneg a
    have h2 : (16 / (δ * γ)) * Real.sqrt a ≤ (Real.sqrt a) ^ 2 := by
      nlinarith only [hsqrt_a, hsr_nn]
    rw [Real.sq_sqrt (by linarith)] at h2
    have hdg_pos : 0 < δ * γ := by positivity
    have h3 : 2 * Real.sqrt a ≤ (δ / 2 * γ) * a := by
      calc 2 * Real.sqrt a
          = (δ * γ / 8) * ((16 / (δ * γ)) * Real.sqrt a) := by field_simp [hdg_pos.ne']; ring
        _ ≤ (δ * γ / 8) * a := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ ≤ (δ / 2 * γ) * a := by
            have hdga : 0 ≤ δ * γ * a := by positivity
            linarith
    linarith
  have hcard_R : (Iset.card : ℝ) ≤
      (((Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime).card : ℝ) + 1 := by exact_mod_cast hsub_card
  have hcard_mul : (Iset.card : ℝ) * Real.log a ≤ (1 + δ) * γ * a := by
    have ha_div : a / Real.log a ≤ a := div_le_self (by linarith) (by linarith)
    calc (Iset.card : ℝ) * Real.log a
        ≤ ((((Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime).card : ℝ) + 1) * Real.log a :=
          mul_le_mul_of_nonneg_right hcard_R hL_pos.le
      _ = (((Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime).card : ℝ) * Real.log a + Real.log a := by ring
      _ ≤ (γ * a + 3 * C * a / (Real.log a) ^ 2) + (δ / 2) * γ * a :=
          (add_le_add (htheta_diff.trans hθ_err) hone)
      _ = γ * a + (3 * C / Real.log a) * (a / Real.log a) + (δ / 2) * γ * a := by
          field_simp [hL_pos.ne']
      _ ≤ γ * a + ((δ / 2) * γ) * a + (δ / 2) * γ * a := by
          have hm : (3 * C / Real.log a) * (a / Real.log a) ≤ ((δ / 2) * γ) * a :=
            mul_le_mul h3C ha_div (by positivity) (by positivity)
          linarith
      _ = (1 + δ) * γ * a := by ring
  exact (le_div_iff₀ hL_pos).mpr hcard_mul

/-! ### 2. Geometric-Block Cardinality Upper Bound on `bandPairs N K_cut u v` -/

private lemma sub_one_div_log_le {ρ : ℝ} (hρ : 1 < ρ) :
    (ρ - 1) / Real.log ρ ≤ ρ := by
  have hρ0 : 0 < ρ := by linarith
  have hlog_pos : 0 < Real.log ρ := Real.log_pos hρ
  have hinv := Real.log_le_sub_one_of_pos (one_div_pos.mpr hρ0)
  rw [one_div, Real.log_inv] at hinv
  have hlb : (ρ - 1) / ρ ≤ Real.log ρ := by
    have : 1 - ρ⁻¹ = (ρ - 1) / ρ := by field_simp [hρ0.ne']
    linarith
  rw [div_le_iff₀ hlog_pos]
  have hm := mul_le_mul_of_nonneg_right hlb hρ0.le
  rw [div_mul_cancel₀ _ hρ0.ne'] at hm
  linarith

theorem bandPairs_card_le
    {u v δ : ℝ} (hu : 1 / 3 ≤ u) (huv : u < v) (hv : v ≤ 1 / 2) (hδ : 0 < δ) :
    ∃ N_cnt : ℕ, 64 ≤ N_cnt ∧ ∀ N : ℕ, N_cnt ≤ N → ∀ K_cut : ℕ,
      ((bandPairs N K_cut u v).card : ℝ) ≤
        (1 + δ) * ((v - u) / (u * (1 - v))) * (N : ℝ) / Real.log (N : ℝ) := by
  obtain ⟨C_θ, hCθ, x₀, hx₀, hθ⟩ := theta_sub_id_bound
  let η : ℝ := min (1 / 10) (δ / 10)
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  have hη_10 : η ≤ 1 / 10 := min_le_left _ _
  have hη_δ : η ≤ δ / 10 := min_le_right _ _
  let ρ : ℝ := 1 + η ^ 2
  have hρ1 : 1 < ρ := by dsimp [ρ]; linarith [sq_pos_of_pos hη_pos]
  have hρ2 : ρ ≤ 2 := by dsimp [ρ]; nlinarith only [hη_10, hη_pos]
  have hlogρ_pos : 0 < Real.log ρ := Real.log_pos hρ1
  obtain ⟨x₁, _, hJ_bd⟩ := prime_count_le_of_theta hCθ hx₀ hθ hη_pos
  obtain ⟨a₂, _, hI_bd⟩ := short_interval_prime_card_le hCθ hx₀ hθ hη_pos hρ1 hρ2
  let T_thr : ℝ := max (max x₁ a₂) 4
  have hT_pos : 0 < T_thr := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  obtain ⟨N_thr, hNthr⟩ := eventually_log_pow_le_rpow 0
    (c := 1 / T_thr) (δ := 1 / 3) (by positivity) (by norm_num)
  let L_need : ℝ := max 10 (2 / (v - u))
  let N_L : ℕ := Nat.ceil (Real.exp L_need) + 1
  refine ⟨max 64 (max N_thr N_L), le_max_left _ _, ?_⟩
  intro N hN K_cut
  have hN64 : 64 ≤ N := (le_max_left _ _).trans hN
  have hN_t : N_thr ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hN_l : N_L ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  have hNR1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hNR_pos : (0 : ℝ) < (N : ℝ) := by positivity
  set L : ℝ := Real.log (N : ℝ)
  have hL_ge : L_need ≤ L := by
    dsimp [L]
    have h1 : Real.exp L_need ≤ (N : ℝ) := by
      have : (Nat.ceil (Real.exp L_need) + 1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_l
      linarith [Nat.le_ceil (Real.exp L_need)]
    rw [← Real.log_exp L_need]
    exact Real.log_le_log (Real.exp_pos L_need) h1
  have hL10 : 10 ≤ L := (le_max_left _ _).trans hL_ge
  have hL_vu : 2 / (v - u) ≤ L := (le_max_right _ _).trans hL_ge
  have hL_pos : 0 < L := by linarith
  have hvu_pos : 0 < v - u := by linarith
  have hu_pos : 0 < u := by linarith
  have h1v_pos : 0 < 1 - v := by linarith
  have hT_N13 : T_thr ≤ (N : ℝ) ^ (1 / 3 : ℝ) := by
    have hp := hNthr N hN_t
    simp only [pow_zero] at hp
    have hm := mul_le_mul_of_nonneg_left hp hT_pos.le
    have hc : T_thr * (1 / T_thr * (N : ℝ) ^ (1 / 3 : ℝ)) = (N : ℝ) ^ (1 / 3 : ℝ) := by
      field_simp [hT_pos.ne']
    linarith
  let M_blk : ℕ := Nat.floor (((v - u) * L) / Real.log ρ) + 1
  let a_fn : ℕ → ℝ := fun m => (N : ℝ) ^ u * ρ ^ m
  let I_fn : ℕ → Finset ℕ := fun m =>
    (Finset.Icc (1 : ℕ) ⌊ρ * a_fn m⌋₊).filter (fun r : ℕ => r.Prime ∧ a_fn m ≤ (r : ℝ))
  let J_fn : ℕ → Finset ℕ := fun m =>
    (Finset.Ioc 0 ⌊(N : ℝ) / a_fn m⌋₊).filter Nat.Prime
  have hcover : bandPairs N K_cut u v ⊆
      (Finset.range M_blk).biUnion (fun m => I_fn m ×ˢ J_fn m) := by
    intro pq hpq
    obtain ⟨hpq_box, hr_pr, hq_pr, _, _, hrq_lt⟩ := Finset.mem_filter.mp hpq
    obtain ⟨hr_Icc, _⟩ := Finset.mem_product.mp hpq_box
    have hr_lo : (N : ℝ) ^ u ≤ (pq.1 : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (Finset.mem_Icc.mp hr_Icc).1)
    have hr_hi : (pq.1 : ℝ) ≤ (N : ℝ) ^ v :=
      (by exact_mod_cast (Finset.mem_Icc.mp hr_Icc).2 : (pq.1 : ℝ) ≤ (bandRMax N v : ℝ)).trans
        (Nat.floor_le (by positivity))
    have hNu_pos : 0 < (N : ℝ) ^ u := Real.rpow_pos_of_pos hNR_pos u
    let ratio : ℝ := (pq.1 : ℝ) / (N : ℝ) ^ u
    have hrat_ge1 : 1 ≤ ratio := (one_le_div hNu_pos).mpr hr_lo
    have hrat_hi : ratio ≤ (N : ℝ) ^ (v - u) := by
      dsimp [ratio]
      calc (pq.1 : ℝ) / (N : ℝ) ^ u ≤ (N : ℝ) ^ v / (N : ℝ) ^ u :=
            div_le_div_of_nonneg_right hr_hi hNu_pos.le
        _ = (N : ℝ) ^ (v - u) := (Real.rpow_sub hNR_pos v u).symm
    let m : ℕ := Nat.floor (Real.log ratio / Real.log ρ)
    have hm_lt : m < M_blk := by
      have hlog_rat : Real.log ratio ≤ (v - u) * L := by
        calc Real.log ratio ≤ Real.log ((N : ℝ) ^ (v - u)) :=
              Real.log_le_log (by positivity) hrat_hi
          _ = (v - u) * L := Real.log_rpow hNR_pos (v - u)
      have hdiv_le : Real.log ratio / Real.log ρ ≤ ((v - u) * L) / Real.log ρ :=
        div_le_div_of_nonneg_right hlog_rat hlogρ_pos.le
      exact Nat.lt_succ_of_le (Nat.floor_mono hdiv_le)
    have ham_le : a_fn m ≤ (pq.1 : ℝ) := by
      have hm_le : (m : ℝ) ≤ Real.log ratio / Real.log ρ :=
        Nat.floor_le (div_nonneg (Real.log_nonneg hrat_ge1) hlogρ_pos.le)
      have hm_mul : (m : ℝ) * Real.log ρ ≤ Real.log ratio := (le_div_iff₀ hlogρ_pos).mp hm_le
      have hexp := Real.exp_le_exp.mpr hm_mul
      have hρm : Real.exp ((m : ℝ) * Real.log ρ) = ρ ^ m := by
        rw [mul_comm, ← Real.rpow_def_of_pos (by linarith : 0 < ρ), Real.rpow_natCast]
      rw [hρm, Real.exp_log (by positivity : 0 < ratio)] at hexp
      have hm2 := mul_le_mul_of_nonneg_left hexp hNu_pos.le
      have hc : (N : ℝ) ^ u * ratio = (pq.1 : ℝ) := mul_div_cancel₀ _ hNu_pos.ne'
      dsimp [a_fn]; linarith
    have hr_lt_ρam : (pq.1 : ℝ) < ρ * a_fn m := by
      have hm_gt : Real.log ratio / Real.log ρ < (m : ℝ) + 1 := Nat.lt_floor_add_one _
      have hm_mul : Real.log ratio < ((m : ℝ) + 1) * Real.log ρ := (div_lt_iff₀ hlogρ_pos).mp hm_gt
      have hexp := Real.exp_lt_exp.mpr hm_mul
      have hρm1 : Real.exp (((m : ℝ) + 1) * Real.log ρ) = ρ * ρ ^ m := by
        have hcast : (m : ℝ) + 1 = ((m + 1 : ℕ) : ℝ) := by push_cast; ring
        rw [hcast, mul_comm, ← Real.rpow_def_of_pos (by linarith : 0 < ρ), Real.rpow_natCast, pow_succ']
      rw [hρm1, Real.exp_log (by positivity : 0 < ratio)] at hexp
      have hm2 := mul_lt_mul_of_pos_left hexp hNu_pos
      have hc : (N : ℝ) ^ u * ratio = (pq.1 : ℝ) := mul_div_cancel₀ _ hNu_pos.ne'
      dsimp [a_fn]; linarith
    refine Finset.mem_biUnion.mpr ⟨m, Finset.mem_range.mpr hm_lt, Finset.mem_product.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hr_pr.pos, Nat.le_floor hr_lt_ρam.le⟩, hr_pr, ham_le⟩
    · have hq_le : (pq.2 : ℝ) ≤ (N : ℝ) / a_fn m := by
        have hr_pos : (0 : ℝ) < (pq.1 : ℝ) := by exact_mod_cast hr_pr.pos
        have hrq_R : (pq.1 : ℝ) * (pq.2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hrq_lt.le
        have h1 : (pq.2 : ℝ) ≤ (N : ℝ) / (pq.1 : ℝ) :=
          (le_div_iff₀ hr_pos).mpr (by linarith)
        exact h1.trans (div_le_div_of_nonneg_left hNR_pos.le (by dsimp [a_fn]; positivity) ham_le)
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hq_pr.pos, Nat.le_floor hq_le⟩, hq_pr⟩
  have hper_m : ∀ m ∈ Finset.range M_blk,
      ((I_fn m).card : ℝ) * ((J_fn m).card : ℝ) ≤
        ((1 + η) ^ 2 * (ρ - 1) / (u * (1 - v))) * ((N : ℝ) / L ^ 2) := by
    intro m hm
    have hm_le : (m : ℝ) ≤ ((v - u) * L) / Real.log ρ := by
      have hm_nat : m ≤ Nat.floor (((v - u) * L) / Real.log ρ) :=
        Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      exact (by exact_mod_cast hm_nat : (m : ℝ) ≤ _).trans (Nat.floor_le (by positivity))
    have ham_lo : (N : ℝ) ^ u ≤ a_fn m := by
      dsimp [a_fn]
      exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hρ1.le)
    have ham_hi : a_fn m ≤ (N : ℝ) ^ v := by
      have hm_mul : (m : ℝ) * Real.log ρ ≤ (v - u) * L := (le_div_iff₀ hlogρ_pos).mp hm_le
      have hexp := Real.exp_le_exp.mpr hm_mul
      have hρm : Real.exp ((m : ℝ) * Real.log ρ) = ρ ^ m := by
        rw [mul_comm, ← Real.rpow_def_of_pos (by linarith : 0 < ρ), Real.rpow_natCast]
      have hNvu : Real.exp ((v - u) * L) = (N : ℝ) ^ (v - u) := by
        dsimp [L]; rw [mul_comm, ← Real.rpow_def_of_pos hNR_pos]
      rw [hρm, hNvu] at hexp
      calc a_fn m = (N : ℝ) ^ u * ρ ^ m := rfl
        _ ≤ (N : ℝ) ^ u * (N : ℝ) ^ (v - u) := mul_le_mul_of_nonneg_left hexp (by positivity)
        _ = (N : ℝ) ^ v := by rw [← Real.rpow_add hNR_pos]; ring_nf
    have ham_N13 : (N : ℝ) ^ (1 / 3 : ℝ) ≤ a_fn m :=
      (Real.rpow_le_rpow_of_exponent_le hNR1 hu).trans ham_lo
    have hNa_N13 : (N : ℝ) ^ (1 / 3 : ℝ) ≤ (N : ℝ) / a_fn m := by
      have h1 : (N : ℝ) ^ (1 - v) ≤ (N : ℝ) / a_fn m := by
        calc (N : ℝ) ^ (1 - v) = (N : ℝ) / (N : ℝ) ^ v := by
              rw [Real.rpow_sub hNR_pos, Real.rpow_one]
          _ ≤ (N : ℝ) / a_fn m :=
              div_le_div_of_nonneg_left hNR_pos.le (by positivity) ham_hi
      exact (Real.rpow_le_rpow_of_exponent_le hNR1 (by linarith)).trans h1
    have ha2_am : a₂ ≤ a_fn m :=
      ((le_max_right _ _).trans (le_max_left _ _)).trans (hT_N13.trans ham_N13)
    have hx1_Na : x₁ ≤ (N : ℝ) / a_fn m :=
      ((le_max_left _ _).trans (le_max_left _ _)).trans (hT_N13.trans hNa_N13)
    have hlog_am : u * L ≤ Real.log (a_fn m) := by
      calc u * L = Real.log ((N : ℝ) ^ u) := (Real.log_rpow hNR_pos u).symm
        _ ≤ Real.log (a_fn m) := Real.log_le_log (by positivity) ham_lo
    have hlog_Na : (1 - v) * L ≤ Real.log ((N : ℝ) / a_fn m) := by
      have h1 : (N : ℝ) ^ (1 - v) ≤ (N : ℝ) / a_fn m := by
        calc (N : ℝ) ^ (1 - v) = (N : ℝ) / (N : ℝ) ^ v := by
              rw [Real.rpow_sub hNR_pos, Real.rpow_one]
          _ ≤ (N : ℝ) / a_fn m :=
              div_le_div_of_nonneg_left hNR_pos.le (by positivity) ham_hi
      calc (1 - v) * L = Real.log ((N : ℝ) ^ (1 - v)) := (Real.log_rpow hNR_pos (1 - v)).symm
        _ ≤ Real.log ((N : ℝ) / a_fn m) := Real.log_le_log (by positivity) h1
    have ham_pos : 0 < a_fn m := by positivity
    have hnum_nn : 0 ≤ (1 + η) * (ρ - 1) * a_fn m :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) ham_pos.le
    have hI_m : ((I_fn m).card : ℝ) ≤ (1 + η) * (ρ - 1) * a_fn m / (u * L) :=
      (hI_bd (a_fn m) ha2_am).trans
        (div_le_div_of_nonneg_left hnum_nn (mul_pos hu_pos hL_pos) hlog_am)
    have hJ_m : ((J_fn m).card : ℝ) ≤ (1 + η) * ((N : ℝ) / a_fn m) / ((1 - v) * L) :=
      (hJ_bd ((N : ℝ) / a_fn m) hx1_Na).trans
        (div_le_div_of_nonneg_left (by positivity) (mul_pos h1v_pos hL_pos) hlog_Na)
    calc ((I_fn m).card : ℝ) * ((J_fn m).card : ℝ)
        ≤ ((1 + η) * (ρ - 1) * a_fn m / (u * L)) *
            ((1 + η) * ((N : ℝ) / a_fn m) / ((1 - v) * L)) :=
          mul_le_mul hI_m hJ_m (Nat.cast_nonneg _) (div_nonneg hnum_nn (mul_pos hu_pos hL_pos).le)
      _ = ((1 + η) ^ 2 * (ρ - 1) / (u * (1 - v))) * ((N : ℝ) / L ^ 2) := by
          field_simp [hu_pos.ne', h1v_pos.ne', hL_pos.ne', ham_pos.ne']
  have hcard_bi : ((bandPairs N K_cut u v).card : ℝ) ≤
      ∑ m ∈ Finset.range M_blk, ((I_fn m).card : ℝ) * ((J_fn m).card : ℝ) := by
    have h1 : (bandPairs N K_cut u v).card ≤
        ∑ m ∈ Finset.range M_blk, (I_fn m ×ˢ J_fn m).card :=
      (Finset.card_le_card hcover).trans Finset.card_biUnion_le
    simp only [Finset.card_product] at h1
    exact_mod_cast h1
  have hM_mul : (M_blk : ℝ) * (ρ - 1) ≤ (1 + 2 * η) * (v - u) * L := by
    have hM_le : (M_blk : ℝ) ≤ ((v - u) * L) / Real.log ρ + 1 := by
      dsimp [M_blk]; push_cast
      have hfl := Nat.floor_le (div_nonneg (mul_nonneg hvu_pos.le hL_pos.le) hlogρ_pos.le)
      linarith
    have hρ_sub : ρ - 1 = η ^ 2 := by dsimp [ρ]; ring
    have hrat_log : (ρ - 1) / Real.log ρ ≤ 1 + η ^ 2 := sub_one_div_log_le hρ1
    have hvuL_ge2 : 2 ≤ (v - u) * L := by
      have hm := mul_le_mul_of_nonneg_left hL_vu hvu_pos.le
      have hc : (v - u) * (2 / (v - u)) = 2 := mul_div_cancel₀ 2 hvu_pos.ne'
      linarith
    calc (M_blk : ℝ) * (ρ - 1)
        ≤ (((v - u) * L) / Real.log ρ + 1) * (ρ - 1) :=
          mul_le_mul_of_nonneg_right hM_le (by linarith)
      _ = (v - u) * L * ((ρ - 1) / Real.log ρ) + (ρ - 1) := by ring
      _ ≤ (v - u) * L * (1 + η ^ 2) + η ^ 2 := by
          have hm := mul_le_mul_of_nonneg_left hrat_log (mul_nonneg hvu_pos.le hL_pos.le)
          linarith
      _ ≤ (1 + 2 * η) * (v - u) * L := by
          have hη2_le : η ^ 2 ≤ η := by nlinarith only [hη_pos, hη_10]
          have h1 : η ^ 2 ≤ η * ((v - u) * L) :=
            hη2_le.trans (le_mul_of_one_le_right hη_pos.le (by linarith only [hvuL_ge2]))
          have h2 : ((v - u) * L) * η ^ 2 ≤ ((v - u) * L) * η :=
            mul_le_mul_of_nonneg_left hη2_le (mul_nonneg hvu_pos.le hL_pos.le)
          linarith [show (v - u) * L * (1 + η ^ 2) + η ^ 2 =
              (v - u) * L + ((v - u) * L) * η ^ 2 + η ^ 2 by ring,
            show (1 + 2 * η) * (v - u) * L =
              (v - u) * L + ((v - u) * L) * η + η * ((v - u) * L) by ring]
  have hη_poly : (1 + η) ^ 2 * (1 + 2 * η) ≤ 1 + δ := by
    have h2 : η ^ 2 ≤ (1 / 10 : ℝ) * η := by nlinarith only [hη_pos, hη_10]
    have h3 : η ^ 3 ≤ (1 / 100 : ℝ) * η := by
      calc η ^ 3 = η ^ 2 * η := by ring
        _ ≤ ((1 / 10 : ℝ) * η) * (1 / 10 : ℝ) :=
            mul_le_mul h2 hη_10 hη_pos.le (by positivity)
        _ = (1 / 100 : ℝ) * η := by ring
    have hexp : (1 + η) ^ 2 * (1 + 2 * η) = 1 + 4 * η + 5 * η ^ 2 + 2 * η ^ 3 := by ring
    linarith
  calc ((bandPairs N K_cut u v).card : ℝ)
      ≤ ∑ _m ∈ Finset.range M_blk,
          (((1 + η) ^ 2 * (ρ - 1) / (u * (1 - v))) * ((N : ℝ) / L ^ 2)) :=
        hcard_bi.trans (Finset.sum_le_sum hper_m)
    _ = ((M_blk : ℝ) * (ρ - 1)) * (((1 + η) ^ 2 / (u * (1 - v))) * ((N : ℝ) / L ^ 2)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    _ ≤ ((1 + 2 * η) * (v - u) * L) *
          (((1 + η) ^ 2 / (u * (1 - v))) * ((N : ℝ) / L ^ 2)) :=
        mul_le_mul_of_nonneg_right hM_mul (by positivity)
    _ = ((1 + η) ^ 2 * (1 + 2 * η)) * (((v - u) / (u * (1 - v))) * (N : ℝ) / L) := by
        field_simp [hu_pos.ne', h1v_pos.ne', hL_pos.ne']
    _ ≤ (1 + δ) * (((v - u) / (u * (1 - v))) * (N : ℝ) / L) :=
        mul_le_mul_of_nonneg_right hη_poly (by positivity)
    _ = (1 + δ) * ((v - u) / (u * (1 - v))) * (N : ℝ) / Real.log (N : ℝ) := by
        dsimp [L]; ring

/-! ### 3. The 64-Band Partition of `[1087 / 2500, 1 / 2]` & Exact Rational Riemann Sum -/

noncomputable def bandU (j : ℕ) : ℝ :=
  1087 / 2500 + (j : ℝ) * (163 / 160000)

noncomputable def bandV (j : ℕ) : ℝ :=
  bandU j + 163 / 160000

noncomputable def bandSigma1 (j : ℕ) : ℝ :=
  bandU j - 4 / 1000

noncomputable def bandSigma2 (j : ℕ) : ℝ :=
  (996 / 1000 - (5 / 4) * bandV j - (1 / 2) * bandSigma1 j) / (5 / 2)

noncomputable def bandTheta (j : ℕ) : ℝ :=
  bandSigma1 j + bandSigma2 j

noncomputable def bandDens (j : ℕ) : ℝ :=
  (bandV j - bandU j) / (bandU j * (1 - bandV j))

lemma band_params_valid (j : ℕ) (hj : j < 64) :
    1087 / 2500 ≤ bandU j ∧
    bandU j < bandV j ∧
    bandV j ≤ 1 / 2 ∧
    1 / 10 ≤ bandSigma1 j ∧
    bandSigma1 j ≤ bandU j - 4 / 1000 ∧
    1 / 50 ≤ bandSigma2 j ∧
    bandSigma2 j ≤ 1 / 10 ∧
    2 / 5 ≤ bandTheta j ∧
    bandTheta j ≤ 3 / 5 ∧
    bandSigma1 j + bandSigma2 j = bandTheta j ∧
    (5 / 2) * bandSigma2 j + (1 / 2) * bandSigma1 j + (5 / 4) * bandV j ≤ 996 / 1000 ∧
    0 < bandDens j ∧
    bandDens j ≤ 1 / 100 := by
  have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  have hj63 : (j : ℝ) ≤ 63 := by exact_mod_cast (Nat.lt_succ_iff.mp hj)
  unfold bandTheta bandDens bandSigma2 bandSigma1 bandV bandU
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith, by linarith, rfl, by linarith, ?_, ?_⟩
  · apply div_pos (by linarith)
    exact mul_pos (by linarith) (by linarith)
  · rw [div_le_iff₀ (mul_pos (by linarith) (by linarith))]
    have hu_lo : (1087 / 2500 : ℝ) ≤ 1087 / 2500 + (j : ℝ) * (163 / 160000) := by linarith
    have hv_lo : (1 / 2 : ℝ) ≤ 1 - (1087 / 2500 + (j : ℝ) * (163 / 160000) + 163 / 160000) := by
      linarith
    have hprod : (1087 / 2500 : ℝ) * (1 / 2) ≤
        (1087 / 2500 + (j : ℝ) * (163 / 160000)) *
          (1 - (1087 / 2500 + (j : ℝ) * (163 / 160000) + 163 / 160000)) :=
      mul_le_mul hu_lo hv_lo (by norm_num) (by linarith)
    linarith

lemma sum_bandDens_le_one :
    ∑ j ∈ Finset.range 64, bandDens j ≤ 1 := by
  calc ∑ j ∈ Finset.range 64, bandDens j
      ≤ ∑ _j ∈ Finset.range 64, (1 / 100 : ℝ) :=
        Finset.sum_le_sum fun j hj => (band_params_valid j (Finset.mem_range.mp hj)).2.2.2.2.2.2.2.2.2.2.2.2
    _ = 64 / 100 := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; norm_num
    _ ≤ 1 := by norm_num

def bandCapMicro : List ℕ :=
  [31634, 31599, 31564, 31530, 31495, 31461, 31428, 31394,
   31361, 31329, 31296, 31264, 31233, 31201, 31170, 31139,
   31109, 31079, 31049, 31019, 30990, 30961, 30932, 30904,
   30876, 30848, 30820, 30793, 30766, 30740, 30713, 30687,
   30662, 30636, 30611, 30586, 30562, 30537, 30513, 30490,
   30466, 30443, 30420, 30397, 30375, 30353, 30331, 30310,
   30289, 30268, 30247, 30227, 30207, 30187, 30167, 30148,
   30129, 30110, 30092, 30074, 30056, 30038, 30021, 30004]

private lemma band_term_le_cap (j : ℕ) (hj : j < 64) :
    (4 / bandTheta j) * bandDens j ≤ ((bandCapMicro.getD j 0 : ℕ) : ℝ) / 1000000 := by
  unfold bandTheta bandDens bandSigma2 bandSigma1 bandV bandU bandCapMicro
  interval_cases j <;> norm_num [List.getD]

lemma band_riemann_sum_le :
    ∑ j ∈ Finset.range 64, (4 / bandTheta j) * bandDens j ≤ 1967 / 1000 := by
  have hsum_nat : ∑ j ∈ Finset.range 64, bandCapMicro.getD j 0 ≤ 1967000 := by decide
  calc ∑ j ∈ Finset.range 64, (4 / bandTheta j) * bandDens j
      ≤ ∑ j ∈ Finset.range 64, (((bandCapMicro.getD j 0 : ℕ) : ℝ) / 1000000) :=
        Finset.sum_le_sum fun j hj => band_term_le_cap j (Finset.mem_range.mp hj)
    _ = ((∑ j ∈ Finset.range 64, bandCapMicro.getD j 0 : ℕ) : ℝ) / 1000000 := by
        rw [← Finset.sum_div, Nat.cast_sum]
    _ ≤ (1967000 : ℝ) / 1000000 :=
        div_le_div_of_nonneg_right (by exact_mod_cast hsum_nat) (by norm_num)
    _ = 1967 / 1000 := by norm_num

lemma band_intervals_cover {N r : ℕ}
    (hlo : bandRMin N (1087 / 2500) ≤ r) (hhi : r ≤ bandRMax N (1 / 2)) :
    ∃ j ∈ Finset.range 64, bandRMin N (bandU j) ≤ r ∧ r ≤ bandRMax N (bandV j) := by
  have h0 : bandU 0 = 1087 / 2500 := by unfold bandU; norm_num
  have h63 : bandV 63 = 1 / 2 := by unfold bandV bandU; norm_num
  have hstep : ∀ k : ℕ, bandU (k + 1) = bandV k := by
    intro k; unfold bandV bandU; push_cast; ring
  have haux : ∀ k : ℕ, r ≤ bandRMax N (bandV k) →
      ∃ j ≤ k, bandRMin N (bandU j) ≤ r ∧ r ≤ bandRMax N (bandV j) := by
    intro k
    induction k with
    | zero =>
      intro hr
      exact ⟨0, le_rfl, by rwa [h0], hr⟩
    | succ m ih =>
      intro hr
      by_cases hm : r ≤ bandRMax N (bandV m)
      · obtain ⟨j, hjm, hj1, hj2⟩ := ih hm
        exact ⟨j, hjm.trans (Nat.le_succ m), hj1, hj2⟩
      · refine ⟨m + 1, le_rfl, ?_, hr⟩
        have hgt : Nat.floor ((N : ℝ) ^ bandV m) < r := not_le.mp hm
        have hlt_R : (N : ℝ) ^ bandV m < (r : ℝ) :=
          (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast hgt)
        rw [hstep m]
        exact Nat.ceil_le.mpr hlt_R.le
  rw [← h63] at hhi
  obtain ⟨j, hj63, hj1, hj2⟩ := haux 63 hhi
  exact ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj63), hj1, hj2⟩

end WeakChen17693
