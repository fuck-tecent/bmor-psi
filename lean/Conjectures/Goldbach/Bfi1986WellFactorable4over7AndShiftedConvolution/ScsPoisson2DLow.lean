import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.ScsPoisson2DLowCore

/-!
Part 2 (`τ₃ * d` shifted convolution at `x^(8/9 + ε)`, `1 ≤ h ≤ x^(2/3)`):
Low-Oscillation Shell Bound (`ScsPoisson2DLow`).

Exports `scsShellSum_low_osc_le` bounding `scsShellSum x p K L sk sl ry rz rk rl`
whenever `F₀ = max (K_r * B_r / p.Q₀) (L_r * C_r / p.Q₀) ≤ 2 * x^(5 * δ₀)`.
-/

noncomputable section

namespace Bfi47Scs

open Complex Finset Filter MeasureTheory Set
open scoped FourierTransform BigOperators ContDiff Topology
open Goldbach.Dyadic2k.HighModulus
open Goldbach.Dyadic2k.HighModulus.BilateralLocal

/-! ### 5. Main Low-Oscillation Shell Bound -/

private lemma continuous_finset_sum_low {ι α : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℂ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := scs_continuous_finset_sum s hf

private lemma norm_integral_mono_const {a₀ b₀ : ℝ} (hab : a₀ ≤ b₀)
    {f : ℝ → ℂ} {w : ℝ → ℝ} {M : ℝ}
    (hf : Continuous f) (hw : Continuous w) (_hw_nn : ∀ t, 0 ≤ w t) (_hM : 0 ≤ M)
    (hbd : ∀ t ∈ Set.Icc a₀ b₀, ‖f t‖ ≤ w t * M) :
    ‖∫ t in a₀..b₀, f t‖ ≤ (∫ t in a₀..b₀, w t) * M := by
  have h1 : ‖∫ t in a₀..b₀, f t‖ ≤ ∫ t in a₀..b₀, ‖f t‖ := by
    rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
    exact norm_integral_le_integral_norm _
  have hint_f : IntervalIntegrable (fun t => ‖f t‖) volume a₀ b₀ := hf.norm.intervalIntegrable a₀ b₀
  have hint_w : IntervalIntegrable (fun t => w t * M) volume a₀ b₀ :=
    (hw.mul continuous_const).intervalIntegrable a₀ b₀
  refine h1.trans ((intervalIntegral.integral_mono_on hab hint_f hint_w fun t ht => hbd t ht).trans_eq ?_)
  exact intervalIntegral.integral_mul_const M w

set_option maxHeartbeats 3200000 in
private lemma norm_five_intervalIntegrals_le {Ξ : ℝ} (hΞ : -Ξ ≤ Ξ)
    {w1 w2 w3 w4 w5 : ℝ → ℝ} (hw1 : Continuous w1) (hw2 : Continuous w2) (hw3 : Continuous w3)
    (hw4 : Continuous w4) (hw5 : Continuous w5)
    (hw1_nn : ∀ t, 0 ≤ w1 t) (hw2_nn : ∀ t, 0 ≤ w2 t) (hw3_nn : ∀ t, 0 ≤ w3 t)
    (hw4_nn : ∀ t, 0 ≤ w4 t) (hw5_nn : ∀ t, 0 ≤ w5 t)
    {C : ℝ} (hC : 0 ≤ C) {H : ℝ × ℝ × ℝ × ℝ × ℝ → ℂ} (hH : Continuous H)
    (hbd : ∀ μ η₁ η₂ ξ_rz ξ_D : ℝ,
      μ ∈ Set.Icc (-Ξ) Ξ → η₁ ∈ Set.Icc (-Ξ) Ξ → η₂ ∈ Set.Icc (-Ξ) Ξ →
      ξ_rz ∈ Set.Icc (-Ξ) Ξ → ξ_D ∈ Set.Icc (-Ξ) Ξ →
      ‖H (μ, η₁, η₂, ξ_rz, ξ_D)‖ ≤ w1 μ * w2 η₁ * w3 η₂ * w4 ξ_rz * w5 ξ_D * C) :
    ‖∫ μ in (-Ξ)..Ξ, ∫ η₁ in (-Ξ)..Ξ, ∫ η₂ in (-Ξ)..Ξ, ∫ ξ_rz in (-Ξ)..Ξ, ∫ ξ_D in (-Ξ)..Ξ,
        H (μ, η₁, η₂, ξ_rz, ξ_D)‖ ≤
      (∫ μ in (-Ξ)..Ξ, w1 μ) * (∫ η₁ in (-Ξ)..Ξ, w2 η₁) * (∫ η₂ in (-Ξ)..Ξ, w3 η₂) *
        (∫ ξ_rz in (-Ξ)..Ξ, w4 ξ_rz) * (∫ ξ_D in (-Ξ)..Ξ, w5 ξ_D) * C := by
  have hw_nn : ∀ (w : ℝ → ℝ), (∀ t, 0 ≤ w t) → Continuous w →
      0 ≤ ∫ t in (-Ξ)..Ξ, w t := fun w hwn hwc => by
    rw [intervalIntegral.integral_of_le hΞ]
    exact MeasureTheory.integral_nonneg fun t => hwn t
  set I5 : ℝ := ∫ ξ_D in (-Ξ)..Ξ, w5 ξ_D
  set I4 : ℝ := ∫ ξ_rz in (-Ξ)..Ξ, w4 ξ_rz
  set I3 : ℝ := ∫ η₂ in (-Ξ)..Ξ, w3 η₂
  set I2 : ℝ := ∫ η₁ in (-Ξ)..Ξ, w2 η₁
  have I5_nn : 0 ≤ I5 := hw_nn w5 hw5_nn hw5
  have I4_nn : 0 ≤ I4 := hw_nn w4 hw4_nn hw4
  have I3_nn : 0 ≤ I3 := hw_nn w3 hw3_nn hw3
  have I2_nn : 0 ≤ I2 := hw_nn w2 hw2_nn hw2
  let G4 : ℝ × ℝ × ℝ × ℝ → ℂ := fun q => ∫ ξ_D in (-Ξ)..Ξ, H (q.1, q.2.1, q.2.2.1, q.2.2.2, ξ_D)
  let G3 : ℝ × ℝ × ℝ → ℂ := fun q => ∫ ξ_rz in (-Ξ)..Ξ, G4 (q.1, q.2.1, q.2.2, ξ_rz)
  let G2 : ℝ × ℝ → ℂ := fun q => ∫ η₂ in (-Ξ)..Ξ, G3 (q.1, q.2, η₂)
  let G1 : ℝ → ℂ := fun μ => ∫ η₁ in (-Ξ)..Ξ, G2 (μ, η₁)
  have hc4 : Continuous G4 :=
    continuous_intervalIntegral_of_continuous hΞ
      (hH.comp (continuous_fst.fst.prodMk (continuous_fst.snd.fst.prodMk
        (continuous_fst.snd.snd.fst.prodMk (continuous_fst.snd.snd.snd.prodMk continuous_snd)))))
  have hc3 : Continuous G3 :=
    continuous_intervalIntegral_of_continuous hΞ
      (hc4.comp (continuous_fst.fst.prodMk (continuous_fst.snd.fst.prodMk (continuous_fst.snd.snd.prodMk continuous_snd))))
  have hc2 : Continuous G2 :=
    continuous_intervalIntegral_of_continuous hΞ
      (hc3.comp (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd)))
  have hc1 : Continuous G1 :=
    continuous_intervalIntegral_of_continuous hΞ hc2
  have b4 : ∀ μ ∈ Set.Icc (-Ξ) Ξ, ∀ η₁ ∈ Set.Icc (-Ξ) Ξ, ∀ η₂ ∈ Set.Icc (-Ξ) Ξ, ∀ ξ_rz ∈ Set.Icc (-Ξ) Ξ,
      ‖G4 (μ, η₁, η₂, ξ_rz)‖ ≤ w4 ξ_rz * (w1 μ * w2 η₁ * w3 η₂ * (I5 * C)) :=
    fun μ hμ η₁ hη₁ η₂ hη₂ ξ_rz hξrz => by
      have hM_nn : 0 ≤ w1 μ * w2 η₁ * w3 η₂ * w4 ξ_rz * C :=
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hw1_nn μ) (hw2_nn η₁)) (hw3_nn η₂)) (hw4_nn ξ_rz)) hC
      have h1 := norm_integral_mono_const hΞ (hH.comp ((continuous_const (y := μ)).prodMk ((continuous_const (y := η₁)).prodMk
        ((continuous_const (y := η₂)).prodMk ((continuous_const (y := ξ_rz)).prodMk continuous_id)))))
        hw5 hw5_nn hM_nn (fun ξ_D hξD => (hbd μ η₁ η₂ ξ_rz ξ_D hμ hη₁ hη₂ hξrz hξD).trans_eq (by ring))
      exact h1.trans_eq (by ring)
  have b3 : ∀ μ ∈ Set.Icc (-Ξ) Ξ, ∀ η₁ ∈ Set.Icc (-Ξ) Ξ, ∀ η₂ ∈ Set.Icc (-Ξ) Ξ,
      ‖G3 (μ, η₁, η₂)‖ ≤ w3 η₂ * (w1 μ * w2 η₁ * (I4 * I5 * C)) :=
    fun μ hμ η₁ hη₁ η₂ hη₂ => by
      have hM_nn : 0 ≤ w1 μ * w2 η₁ * w3 η₂ * (I5 * C) :=
        mul_nonneg (mul_nonneg (mul_nonneg (hw1_nn μ) (hw2_nn η₁)) (hw3_nn η₂)) (mul_nonneg I5_nn hC)
      have h1 := norm_integral_mono_const hΞ (hc4.comp ((continuous_const (y := μ)).prodMk ((continuous_const (y := η₁)).prodMk
        ((continuous_const (y := η₂)).prodMk continuous_id))))
        hw4 hw4_nn hM_nn (fun ξ_rz hξrz => b4 μ hμ η₁ hη₁ η₂ hη₂ ξ_rz hξrz)
      exact h1.trans_eq (by ring)
  have b2 : ∀ μ ∈ Set.Icc (-Ξ) Ξ, ∀ η₁ ∈ Set.Icc (-Ξ) Ξ,
      ‖G2 (μ, η₁)‖ ≤ w2 η₁ * (w1 μ * (I3 * I4 * I5 * C)) :=
    fun μ hμ η₁ hη₁ => by
      have hM_nn : 0 ≤ w1 μ * w2 η₁ * (I4 * I5 * C) :=
        mul_nonneg (mul_nonneg (hw1_nn μ) (hw2_nn η₁)) (mul_nonneg (mul_nonneg I4_nn I5_nn) hC)
      have h1 := norm_integral_mono_const hΞ (hc3.comp ((continuous_const (y := μ)).prodMk ((continuous_const (y := η₁)).prodMk continuous_id)))
        hw3 hw3_nn hM_nn (fun η₂ hη₂ => b3 μ hμ η₁ hη₁ η₂ hη₂)
      exact h1.trans_eq (by ring)
  have b1 : ∀ μ ∈ Set.Icc (-Ξ) Ξ,
      ‖G1 μ‖ ≤ w1 μ * (I2 * I3 * I4 * I5 * C) := fun μ hμ => by
    have hM_nn : 0 ≤ w1 μ * (I3 * I4 * I5 * C) :=
      mul_nonneg (hw1_nn μ) (mul_nonneg (mul_nonneg (mul_nonneg I3_nn I4_nn) I5_nn) hC)
    have h1 := norm_integral_mono_const hΞ (hc2.comp ((continuous_const (y := μ)).prodMk continuous_id))
      hw2 hw2_nn hM_nn (fun η₁ hη₁ => b2 μ hμ η₁ hη₁)
    exact h1.trans_eq (by ring)
  have hM_nn : 0 ≤ I2 * I3 * I4 * I5 * C :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg I2_nn I3_nn) I4_nn) I5_nn) hC
  have h1 := norm_integral_mono_const hΞ hc1 hw1 hw1_nn hM_nn b1
  exact h1.trans_eq (by ring)

set_option maxHeartbeats 6400000 in
/-- **Low-Oscillation Shell Bound**:
bounds `‖scsShellSum x p K L sk sl ry rz rk rl‖ ≤ C_low * x ^ (8 / 9 + 60 * δ + 150 * δ₀)`
whenever `F₀ = max (K_r * B_r / p.Q₀) (L_r * C_r / p.Q₀) ≤ 2 * x ^ (5 * δ₀)`. -/
theorem scsShellSum_low_osc_le {δ δ₀ : ℝ} (hδ : 0 < δ) (hδ10 : δ ≤ 1 / 10)
    (hδ₀ : 0 < δ₀) (hδ₀_le : δ₀ ≤ 1 / 100) :
    ∃ (x₀ C_low : ℝ), 2 ^ 18 ≤ x₀ ∧ 0 < C_low ∧
      ∀ {x : ℝ} {h : ℕ} (p : ScsSmoothBoxParams x h) {K L : ℝ} {sk sl : ℤ} {ry rz rk rl : Fin 3},
        x₀ ≤ x → 1 ≤ h → (h : ℝ) ≤ x ^ ((2 : ℝ) / 3) →
        1 ≤ K → 1 ≤ L → |sk| = 1 → |sl| = 1 →
        let B_r := scsSubCenter ry * p.B
        let C_r := scsSubCenter rz * p.C
        let K_r := scsSubCenter rk * K
        let L_r := scsSubCenter rl * L
        let F₀ := max (K_r * B_r / p.Q₀) (L_r * C_r / p.Q₀)
        F₀ ≤ 2 * x ^ (5 * δ₀) →
        ‖scsShellSum x p K L sk sl ry rz rk rl‖ ≤ C_low * x ^ ((8 : ℝ) / 9 + 60 * δ + 150 * δ₀) := by
  obtain ⟨x₀, hx₀_ge, hx₀_X⟩ := scs_exists_x0_X_le_exp_neg8 (C_X := (64 : ℝ) ^ 3) (α := 1 / 90)
    (by positivity) (by norm_num)
  let m : ℕ := Nat.ceil (3 / δ) + 2
  let k_tail : ℕ := Nat.ceil (15 / δ₀) + 2
  have hk_tail_ge2 : 2 ≤ k_tail := by omega
  obtain ⟨C_lo, hClo_pos, hlo⟩ := scs_canon_bilin_low_osc_le hδ hδ10
  obtain ⟨C_ev, hCev_pos, hev⟩ := scs_low_osc_bilin_eval_le
  obtain ⟨C_w, hCw_pos, hw⟩ := scsSubOscW_props
  obtain ⟨C_log, hClog_pos, _, _, hlog_wq⟩ := scs_log_fourier_uniform k_tail hk_tail_ge2
  obtain ⟨C_step14, hCstep14_pos, hstep14_props⟩ := scsStepSep14_fourier_uniform k_tail hk_tail_ge2
  obtain ⟨C_sub14, hCsub14_pos, hsub14_props⟩ := scsSubWLog14_fourier_uniform k_tail hk_tail_ge2
  obtain ⟨C_osc14, hCosc14_pos, hosc14_props⟩ := scsBumpLog14Osc_fourier_uniform k_tail hk_tail_ge2
  obtain ⟨M_φ, hMφ_pos, hMφ_bd⟩ := scsBumpLog7_exp_iteratedDeriv_bound m
  obtain ⟨C_d, hCd_pos, hCd⟩ := card_divisors_le_rpow (δ := δ) hδ
  set C_D14 : ℝ := max C_step14 C_osc14
  set C_four : ℝ := max 1 C_log * max 1 C_sub14 * (max 1 C_osc14) ^ 2 * max 1 C_D14
  obtain ⟨C_tail_tot, hCtail_pos, htail_core⟩ := scsLow_tail_le hδ₀ hδ₀_le
  set C_main_tot : ℝ := 10 ^ 24 * C_lo * M_φ * C_w ^ 2 * C_ev * C_d ^ 3 * (1 + 1 / δ) ^ 2 *
    (1 + 2 * Real.pi * 64) ^ 4 * C_four * (2 * Real.pi * 64) ^ 20
  refine ⟨x₀, C_tail_tot + C_main_tot + 1, hx₀_ge, by positivity, ?_⟩
  intro x h p K L sk sl ry rz rk rl hx hh hh_hi hK hL hsk hsl B_r C_r K_r L_r F₀ hF₀
  have hx_ge18 : (2 : ℝ) ^ 18 ≤ x := hx₀_ge.trans hx
  have hx_pos : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hA_ge1 : 1 ≤ p.A := p.hA_ge
  have hA_pos : 0 < p.A := by linarith
  have hB_ge1 : 1 ≤ p.B := p.hA_ge.trans p.hAB
  have hB_pos : 0 < p.B := by linarith
  have hC_ge1 : 1 ≤ p.C := hB_ge1.trans p.hBC
  have hC_pos : 0 < p.C := by linarith
  have hQ₀_pos : 0 < p.Q₀ := lt_of_lt_of_le zero_lt_one p.hQ₀_ge
  have hBr_pos : 0 < B_r := mul_pos (scsSubCenter_pos ry) hB_pos
  have hCr_pos : 0 < C_r := mul_pos (scsSubCenter_pos rz) hC_pos
  have hKr_pos : 0 < K_r := mul_pos (scsSubCenter_pos rk) (by linarith)
  have hLr_pos : 0 < L_r := mul_pos (scsSubCenter_pos rl) (by linarith)
  have hj_pos : (0 : ℝ) < (p.j : ℝ) := by exact_mod_cast p.hj_pos
  have hgj_ge1 : (1 : ℝ) ≤ ((p.g * p.j : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos p.hg_pos p.hj_pos
  have hh₁_pos_nat : 1 ≤ p.h₁ := Nat.div_pos (Nat.le_of_dvd hh p.hg_dvd) p.hg_pos
  have hh₁_le_h_top : (p.h₁ : ℝ) ≤ (h : ℝ) := by
    exact_mod_cast Nat.le_of_dvd hh ⟨p.g, by rw [mul_comm]; exact (Nat.mul_div_cancel' p.hg_dvd).symm⟩
  have hh₁_pos : (0 : ℝ) < (p.h₁ : ℝ) := by exact_mod_cast hh₁_pos_nat
  have hgh₁ : (p.g : ℝ) * (p.h₁ : ℝ) = (h : ℝ) := by exact_mod_cast Nat.mul_div_cancel' p.hg_dvd
  have hZ₀_pos : 0 < p.Z₀ := div_pos hx_pos (by linarith)
  have hQ₀_x : p.Q₀ ≤ 8 * Real.sqrt x :=
    (le_mul_of_one_le_left hQ₀_pos.le (by exact_mod_cast p.hg_pos)).trans p.hQ₀_le
  have hABC_x : p.A * p.B * p.C ≤ 16 * x :=
    p.hABC_hi.trans (mul_le_mul_of_nonneg_left (div_le_self hx_pos.le hgj_ge1) (by norm_num))
  have hA_x : p.A ≤ 16 * x := by
    have h1 : p.A ≤ p.A * (p.B * p.C) := le_mul_of_one_le_right hA_pos.le (one_le_mul_of_one_le_of_one_le hB_ge1 hC_ge1)
    linarith [hABC_x]
  have hBC_x : p.B * p.C ≤ 16 * x :=
    (le_mul_of_one_le_left (by positivity) hA_ge1).trans (by linarith [hABC_x])
  have hx5d_ge1 : (1 : ℝ) ≤ x ^ (5 * δ₀) := Real.one_le_rpow hx1 (by positivity)
  have hKB_F₀ : K_r * B_r / p.Q₀ ≤ 2 * x ^ (5 * δ₀) := (le_max_left _ _).trans hF₀
  have hLC_F₀ : L_r * C_r / p.Q₀ ≤ 2 * x ^ (5 * δ₀) := (le_max_right _ _).trans hF₀
  have hKL_52 : ∀ (rK rB : Fin 3) {K0 B0 : ℝ}, 1 ≤ K0 → 1 ≤ B0 →
      (scsSubCenter rK * K0) * (scsSubCenter rB * B0) / p.Q₀ ≤ 2 * x ^ (5 * δ₀) → K0 ≤ 52 * x := by
    intro rK rB K0 B0 hK0 hB0 hF
    have hK0r_pos : 0 < scsSubCenter rK * K0 := mul_pos (scsSubCenter_pos rK) (by linarith)
    have hBr_ge : (5 / 8 : ℝ) ≤ scsSubCenter rB * B0 :=
      (by norm_num : (5 / 8 : ℝ) = (5 / 8) * 1).trans_le (mul_le_mul (scsSubCenter_ge rB) hB0 zero_le_one (scsSubCenter_pos rB).le)
    have hKr_le : scsSubCenter rK * K0 ≤ (16 / 5 : ℝ) * p.Q₀ * x ^ (5 * δ₀) := by
      have h1 : scsSubCenter rK * K0 ≤ (8 / 5 : ℝ) * ((scsSubCenter rK * K0) * (scsSubCenter rB * B0)) := by nlinarith
      have h2 : (scsSubCenter rK * K0) * (scsSubCenter rB * B0) ≤ 2 * p.Q₀ * x ^ (5 * δ₀) :=
        ((div_le_iff₀ hQ₀_pos).mp hF).trans_eq (by ring)
      linarith
    have hK_le : K0 ≤ (8 / 5 : ℝ) * (scsSubCenter rK * K0) := by nlinarith [scsSubCenter_ge rK, hK0]
    have hx_half : Real.sqrt x * x ^ (5 * δ₀) ≤ x := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx_pos]
      exact (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [hδ₀_le])).trans_eq (Real.rpow_one x)
    have hKr_x : scsSubCenter rK * K0 ≤ (16 / 5 : ℝ) * 8 * (Real.sqrt x * x ^ (5 * δ₀)) := by
      calc _ ≤ (16 / 5 : ℝ) * p.Q₀ * x ^ (5 * δ₀) := hKr_le
        _ = ((16 / 5 : ℝ) * x ^ (5 * δ₀)) * p.Q₀ := by ring
        _ ≤ ((16 / 5 : ℝ) * x ^ (5 * δ₀)) * (8 * Real.sqrt x) := mul_le_mul_of_nonneg_left hQ₀_x (by positivity)
        _ = (16 / 5 : ℝ) * 8 * (Real.sqrt x * x ^ (5 * δ₀)) := by ring
    linarith [hK_le, hKr_x, hx_half]
  have hK_52 : K ≤ 52 * x := hKL_52 rk ry hK hB_ge1 hKB_F₀
  have hL_52 : L ≤ 52 * x := hKL_52 rl rz hL hC_ge1 hLC_F₀
  set h₁ : ℕ := p.h₁
  set R : ℕ := ∏ pr ∈ h₁.primeFactors, pr
  set ε : ℤ := -(sk * sl)
  have hε_abs : |ε| = 1 := by
    dsimp only [ε]; rw [abs_neg, abs_mul, hsk, hsl, mul_one]
  have hR_dvd_h₁ : R ∣ h₁ := by dsimp only [R]; exact Nat.prod_primeFactors_dvd h₁
  have hR_pos : 1 ≤ R := Nat.pos_of_dvd_of_pos hR_dvd_h₁ hh₁_pos_nat
  let F_tot : ℝ := 2 * K_r
  let M_tot : ℝ := 2 * L_r
  let X_eval : ℝ := 2 * Real.pi * Real.sqrt (F_tot * M_tot * (h₁ : ℝ) / (p.A * (p.j : ℝ))) / p.Q₀
  have hF_tot_ge : 1 ≤ F_tot := by
    have h1 : (5 / 8 : ℝ) ≤ K_r := by nlinarith [scsSubCenter_ge rk, hK]
    dsimp only [F_tot]; linarith
  have hM_tot_ge : 1 ≤ M_tot := by
    have h1 : (5 / 8 : ℝ) ≤ L_r := by nlinarith [scsSubCenter_ge rl, hL]
    dsimp only [M_tot]; linarith
  have hX_eval_pos : 0 < X_eval := by dsimp only [X_eval]; positivity
  have hKB64 : 1 * F_tot * p.B ≤ 64 * p.Q₀ * x ^ (5 * δ₀) := by
    have hBr_53 : p.B ≤ (8 / 5 : ℝ) * B_r := by nlinarith [scsSubCenter_ge ry, hB_pos]
    have h1 : F_tot * p.B ≤ (16 / 5 : ℝ) * (K_r * B_r) := by dsimp only [F_tot]; nlinarith
    have h2 : K_r * B_r ≤ 2 * p.Q₀ * x ^ (5 * δ₀) := by
      calc K_r * B_r = (K_r * B_r / p.Q₀) * p.Q₀ := by field_simp [hQ₀_pos.ne']
        _ ≤ (2 * x ^ (5 * δ₀)) * p.Q₀ := mul_le_mul_of_nonneg_right hKB_F₀ hQ₀_pos.le
        _ = 2 * p.Q₀ * x ^ (5 * δ₀) := by ring
    nlinarith [mul_pos hQ₀_pos (by positivity : 0 < x ^ (5 * δ₀))]
  have hLC64 : 1 * M_tot * p.C ≤ 64 * p.Q₀ * x ^ (5 * δ₀) := by
    have hCr_53 : p.C ≤ (8 / 5 : ℝ) * C_r := by nlinarith [scsSubCenter_ge rz, hC_pos]
    have h1 : M_tot * p.C ≤ (16 / 5 : ℝ) * (L_r * C_r) := by dsimp only [M_tot]; nlinarith
    have h2 : L_r * C_r ≤ 2 * p.Q₀ * x ^ (5 * δ₀) := by
      calc L_r * C_r = (L_r * C_r / p.Q₀) * p.Q₀ := by field_simp [hQ₀_pos.ne']
        _ ≤ (2 * x ^ (5 * δ₀)) * p.Q₀ := mul_le_mul_of_nonneg_right hLC_F₀ hQ₀_pos.le
        _ = 2 * p.Q₀ * x ^ (5 * δ₀) := by ring
    nlinarith [mul_pos hQ₀_pos (by positivity : 0 < x ^ (5 * δ₀))]
  have hX_lo : Real.sqrt (F_tot * M_tot * (h₁ : ℝ) / (p.A * (p.j : ℝ))) / (p.Q₀ / 1) ≤ X_eval := by
    dsimp only [X_eval]; rw [div_one]
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_left (Real.sqrt_nonneg _)
      (by linarith [Real.pi_gt_three])) hQ₀_pos.le
  have hX_hi : X_eval ≤ 64 * Real.sqrt (F_tot * M_tot * (h₁ : ℝ) / (p.A * (p.j : ℝ))) / (p.Q₀ / 1) := by
    dsimp only [X_eval]; rw [div_one]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four])
      (Real.sqrt_nonneg _)) hQ₀_pos.le
  have hX_eval_le : X_eval ≤ Real.exp (-8) := by
    have hev1 := (hev (x := x) (δ := δ) (δ₀ := δ₀) (A := p.A) (B := p.B) (C := p.C)
      (Q₀ := p.Q₀) (g := (p.g : ℝ)) (j := (p.j : ℝ)) (h₁ := (h₁ : ℝ)) (d := 1)
      (F := F_tot) (M := M_tot) (A_c := 1) (Q_r := p.A * (p.j : ℝ)) (X := X_eval)
      hx_ge18 hδ hδ10 hδ₀.le hδ₀_le hA_ge1 p.hAB p.hBC (by exact_mod_cast p.hg_pos)
      (by exact_mod_cast p.hj_pos) (by exact_mod_cast p.hj_le) (by exact_mod_cast p.hgj_lt.le)
      p.hABC_lo.le (by simpa only [Nat.cast_mul] using p.hABC_hi)
        p.hQ₀_ge p.hQ₀_le p.hABQ_lo.le (by exact_mod_cast hh₁_pos_nat) (by rw [hgh₁]; exact hh_hi)
      le_rfl hF_tot_ge hM_tot_ge hKB64 hLC64 zero_le_one (by linarith [hA_ge1])
      (by nlinarith [mul_pos hA_pos hj_pos]) (by nlinarith [mul_pos hA_pos hj_pos]) hX_lo hX_hi).1
    have hexp_le : -1 / 9 + 10 * δ₀ ≤ -(1 / 90 : ℝ) := by linarith [hδ₀_le]
    calc X_eval ≤ 64 ^ 3 * x ^ (-1 / 9 + 10 * δ₀) := hev1
      _ ≤ 64 ^ 3 * x ^ (-(1 / 90 : ℝ)) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1 hexp_le) (by positivity)
      _ ≤ Real.exp (-8) := hx₀_X x hx
  let Ξ : ℝ := x ^ (6 * δ₀)
  have hΞ_ge1 : 1 ≤ Ξ := Real.one_le_rpow hx1 (by positivity)
  have hΞ_pos : 0 < Ξ := by linarith
  let Q_hi : ℕ := ⌊Real.exp 9 * p.Q₀⌋₊ + ⌊2 * p.Q₀⌋₊ + 1
  let V_lo : ℝ := (1 / 4 : ℝ) * B_r * C_r
  let V_hi : ℝ := 4 * B_r * C_r
  have hV_le : V_lo ≤ V_hi := by dsimp only [V_lo, V_hi]; linarith [mul_pos hBr_pos hCr_pos]
  let α_y : ℝ := -2 * Real.pi * (sk : ℝ) * (K_r * B_r / p.Q₀)
  let α_z : ℝ := -2 * Real.pi * (sl : ℝ) * (L_r * C_r / p.Q₀)
  have hαy_bd : |α_y| ≤ 4 * Real.pi * x ^ (5 * δ₀) := by
    dsimp only [α_y]
    rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos Real.pi_pos, show |(sk : ℝ)| = 1 by exact_mod_cast hsk, mul_one,
      abs_of_nonneg (div_nonneg (mul_nonneg hKr_pos.le hBr_pos.le) hQ₀_pos.le)]
    calc 2 * Real.pi * (K_r * B_r / p.Q₀)
        ≤ 2 * Real.pi * (2 * x ^ (5 * δ₀)) := mul_le_mul_of_nonneg_left hKB_F₀ (by positivity)
      _ = 4 * Real.pi * x ^ (5 * δ₀) := by ring
  have hαz_bd : |α_z| ≤ 4 * Real.pi * x ^ (5 * δ₀) := by
    dsimp only [α_z]
    rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos Real.pi_pos, show |(sl : ℝ)| = 1 by exact_mod_cast hsl, mul_one,
      abs_of_nonneg (div_nonneg (mul_nonneg hLr_pos.le hCr_pos.le) hQ₀_pos.le)]
    calc 2 * Real.pi * (L_r * C_r / p.Q₀)
        ≤ 2 * Real.pi * (2 * x ^ (5 * δ₀)) := mul_le_mul_of_nonneg_left hLC_F₀ (by positivity)
      _ = 4 * Real.pi * x ^ (5 * δ₀) := by ring
  let t_D : ℝ := Real.log (2 * (p.j : ℝ) * p.A * B_r * C_r / (p.Q₀ * Real.sqrt x))
  let f_wq : ℝ → ℂ := scsWqLog p.α_q
  let f_y : ℝ → ℂ := scsBumpLog14Osc α_y
  let f_z : ℝ → ℂ := scsBumpLog14Osc α_z
  let f_rz : ℝ → ℂ := scsSubWLog14 rz
  let f_D : ℝ → ℂ := if p.isSum2 then scsStepSep14 t_D else scsBumpLog14Osc 0
  obtain ⟨hwq_int, hwq_inv, hwq_L1, hwq_tail⟩ := hlog_wq p.α_q p.hα_nn p.hα_le
  obtain ⟨hy_int, _, hy_L1, hy_tail⟩ := hosc14_props α_y
  obtain ⟨hz_int, _, hz_L1, hz_tail⟩ := hosc14_props α_z
  obtain ⟨hrz_int, _, hrz_L1, hrz_tail⟩ := hsub14_props rz
  have hfD_props : Integrable (𝓕 f_D) ∧
      (∫ ξ : ℝ, ‖𝓕 f_D ξ‖) ≤ C_D14 ∧
      (∀ Ξ' : ℝ, 1 ≤ Ξ' → (∫ ξ in {ξ : ℝ | Ξ' < |ξ|}, ‖𝓕 f_D ξ‖) ≤ C_D14 * Ξ' ^ (1 - (k_tail : ℝ))) := by
    by_cases hsum : p.isSum2
    · simp only [f_D, hsum, ↓reduceIte]
      obtain ⟨h1, _, h3, h4⟩ := hstep14_props t_D
      exact ⟨h1, h3.trans (le_max_left _ _), fun Ξ' hΞ' =>
        (h4 Ξ' hΞ').trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by linarith) _))⟩
    · simp only [f_D, hsum, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨h1, _, h3, h4⟩ := hosc14_props 0
      simp only [abs_zero, add_zero, one_pow, mul_one] at h3 h4
      exact ⟨h1, h3.trans (le_max_right _ _), fun Ξ' hΞ' =>
        (h4 Ξ' hΞ').trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (by linarith) _))⟩
  obtain ⟨hD_int, hD_L1, hD_tail⟩ := hfD_props
  obtain ⟨hf_wq_cont, hosc_c, hrz_c, hD_c⟩ := scsLow_fourier_cont p rz t_D
  obtain ⟨A_props, _⟩ := scsADyadSlice_props hA_ge1
  let R3_set := R.divisors.filter (fun r₃ => r₃.Coprime p.j)
  let Rk_set := fun r₃ : ℕ => (R / r₃).divisors.filter (fun r_k => r_k.Coprime p.j)
  let Rl_set := fun r₃ r_k : ℕ => (R / r₃).divisors.filter (fun r_l => r_l.Coprime p.j ∧ r_k * r_l ∣ h₁ / r₃)
  let D_set := fun r_k r_l r₃ : ℕ => (Finset.Icc 1 ⌊2 * K⌋₊).filter (fun d =>
    d.Coprime (p.j * r₃) ∧ ((d * r_k : ℕ) : ℝ) ≤ 4 / 3 * K_r ∧ ((d * r_l : ℕ) : ℝ) ≤ 4 / 3 * L_r)
  let C_win := fun q_pre : ℕ => (Finset.Icc 1 Q_hi).filter (fun c =>
    Real.exp (-9) ≤ ((q_pre * c : ℕ) : ℝ) / p.Q₀ ∧ ((q_pre * c : ℕ) : ℝ) / p.Q₀ ≤ Real.exp 9)
  let term_d_trunc : ℕ → ℕ → ℕ → ℕ → ℕ → ℂ := fun j_a r₃ r_k r_l d =>
    scsLowTermDTrunc x p K L sk sl ry rz rk rl Ξ X_eval j_a r₃ r_k r_l d
  have hM_wq : (∫ ξ : ℝ, ‖𝓕 f_wq ξ‖) ≤ max 1 C_log := hwq_L1.trans (le_max_right _ _)
  have hM_rz : (∫ ξ : ℝ, ‖𝓕 f_rz ξ‖) ≤ max 1 C_sub14 := hrz_L1.trans (le_max_right _ _)
  have hM_D : (∫ ξ : ℝ, ‖𝓕 f_D ξ‖) ≤ max 1 C_D14 := hD_L1.trans (le_max_right _ _)
  have h1_αy : 1 + |α_y| ≤ (1 + 2 * Real.pi * 64) * x ^ (5 * δ₀) := by
    calc 1 + |α_y| ≤ 1 * x ^ (5 * δ₀) + 4 * Real.pi * x ^ (5 * δ₀) := by linarith [hx5d_ge1, hαy_bd]
      _ ≤ (1 + 2 * Real.pi * 64) * x ^ (5 * δ₀) := by nlinarith [Real.pi_pos, hx5d_ge1]
  have h1_αz : 1 + |α_z| ≤ (1 + 2 * Real.pi * 64) * x ^ (5 * δ₀) := by
    calc 1 + |α_z| ≤ 1 * x ^ (5 * δ₀) + 4 * Real.pi * x ^ (5 * δ₀) := by linarith [hx5d_ge1, hαz_bd]
      _ ≤ (1 + 2 * Real.pi * 64) * x ^ (5 * δ₀) := by nlinarith [Real.pi_pos, hx5d_ge1]
  have hM_y : (∫ ξ : ℝ, ‖𝓕 f_y ξ‖) ≤ max 1 C_osc14 * (1 + 2 * Real.pi * 64) ^ 2 * x ^ (10 * δ₀) := by
    refine hy_L1.trans ?_
    have hsq : (1 + |α_y|) ^ 2 ≤ (1 + 2 * Real.pi * 64) ^ 2 * x ^ (10 * δ₀) := by
      calc (1 + |α_y|) ^ 2 ≤ ((1 + 2 * Real.pi * 64) * x ^ (5 * δ₀)) ^ 2 := pow_le_pow_left₀ (by positivity) h1_αy 2
        _ = (1 + 2 * Real.pi * 64) ^ 2 * (x ^ (5 * δ₀) * x ^ (5 * δ₀)) := by ring
        _ = (1 + 2 * Real.pi * 64) ^ 2 * x ^ (10 * δ₀) := by rw [← Real.rpow_add hx_pos]; congr 2; ring
    calc C_osc14 * (1 + |α_y|) ^ 2 ≤ max 1 C_osc14 * ((1 + 2 * Real.pi * 64) ^ 2 * x ^ (10 * δ₀)) :=
          mul_le_mul (le_max_right _ _) hsq (by positivity) (by positivity)
      _ = max 1 C_osc14 * (1 + 2 * Real.pi * 64) ^ 2 * x ^ (10 * δ₀) := by ring
  have hM_z : (∫ ξ : ℝ, ‖𝓕 f_z ξ‖) ≤ max 1 C_osc14 * (1 + 2 * Real.pi * 64) ^ 2 * x ^ (10 * δ₀) := by
    refine hz_L1.trans ?_
    have hsq : (1 + |α_z|) ^ 2 ≤ (1 + 2 * Real.pi * 64) ^ 2 * x ^ (10 * δ₀) := by
      calc (1 + |α_z|) ^ 2 ≤ ((1 + 2 * Real.pi * 64) * x ^ (5 * δ₀)) ^ 2 := pow_le_pow_left₀ (by positivity) h1_αz 2
        _ = (1 + 2 * Real.pi * 64) ^ 2 * (x ^ (5 * δ₀) * x ^ (5 * δ₀)) := by ring
        _ = (1 + 2 * Real.pi * 64) ^ 2 * x ^ (10 * δ₀) := by rw [← Real.rpow_add hx_pos]; congr 2; ring
    calc C_osc14 * (1 + |α_z|) ^ 2 ≤ max 1 C_osc14 * ((1 + 2 * Real.pi * 64) ^ 2 * x ^ (10 * δ₀)) :=
          mul_le_mul (le_max_right _ _) hsq (by positivity) (by positivity)
      _ = max 1 C_osc14 * (1 + 2 * Real.pi * 64) ^ 2 * x ^ (10 * δ₀) := by ring
  have hmoeb_bd : ∀ n : ℕ, ‖(ArithmeticFunction.moebius n : ℂ)‖ ≤ 1 := fun n => by
    rw [Complex.norm_intCast, ← Int.cast_abs]
    exact_mod_cast (by
      by_cases hsq : Squarefree n
      · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq, abs_pow, abs_neg, abs_one, one_pow]
      · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq, abs_zero]; norm_num : |ArithmeticFunction.moebius n| ≤ 1)
  have hK_fl_le : (⌊2 * K⌋₊ : ℝ) ≤ 104 * x := (Nat.floor_le (by positivity)).trans (by linarith)
  have hBrCr_x : B_r * C_r ≤ 41 * x := by
    have h1 : B_r * C_r ≤ (8 / 5 : ℝ) ^ 2 * (p.B * p.C) := by
      dsimp only [B_r, C_r]
      calc scsSubCenter ry * p.B * (scsSubCenter rz * p.C)
          = (scsSubCenter ry * scsSubCenter rz) * (p.B * p.C) := by ring
        _ ≤ ((8 / 5 : ℝ) * (8 / 5 : ℝ)) * (p.B * p.C) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul (scsSubCenter_le ry) (scsSubCenter_le rz) (scsSubCenter_pos rz).le (by norm_num))
              (mul_nonneg hB_pos.le hC_pos.le)
        _ = (8 / 5 : ℝ) ^ 2 * (p.B * p.C) := by ring
    calc B_r * C_r ≤ (8 / 5 : ℝ) ^ 2 * (p.B * p.C) := h1
      _ ≤ (8 / 5 : ℝ) ^ 2 * (16 * x) := mul_le_mul_of_nonneg_left hBC_x (by positivity)
      _ ≤ 41 * x := by linarith only [hx_pos]
  -- Step 3: Bound `‖MainTerm‖ ≤ C_main_tot * x ^ (8 / 9 + 60 * δ + 150 * δ₀)`!
  have hmain_tot : ‖∑ j_a ∈ Finset.range 3, ∑ r₃ ∈ R3_set, ∑ r_k ∈ Rk_set r₃, ∑ r_l ∈ Rl_set r₃ r_k,
        ∑ d ∈ D_set r_k r_l r₃,
          ((ArithmeticFunction.moebius r_k * ArithmeticFunction.moebius r_l : ℤ) : ℂ) * term_d_trunc j_a r₃ r_k r_l d‖ ≤
      C_main_tot * x ^ ((8 : ℝ) / 9 + 60 * δ + 150 * δ₀) := by
    have hM_prod : (∫ ξ : ℝ, ‖𝓕 f_wq ξ‖) * (∫ ξ : ℝ, ‖𝓕 f_y ξ‖) * (∫ ξ : ℝ, ‖𝓕 f_z ξ‖) *
        (∫ ξ : ℝ, ‖𝓕 f_rz ξ‖) * (∫ ξ : ℝ, ‖𝓕 f_D ξ‖) ≤
        C_four * (1 + 2 * Real.pi * 64) ^ 4 * x ^ (20 * δ₀) := by
      have h1 : (∫ ξ : ℝ, ‖𝓕 f_wq ξ‖) * (∫ ξ : ℝ, ‖𝓕 f_y ξ‖) * (∫ ξ : ℝ, ‖𝓕 f_z ξ‖) *
          (∫ ξ : ℝ, ‖𝓕 f_rz ξ‖) * (∫ ξ : ℝ, ‖𝓕 f_D ξ‖) ≤
          max 1 C_log * (max 1 C_osc14 * (1 + 2 * Real.pi * 64) ^ 2 * x ^ (10 * δ₀)) *
            (max 1 C_osc14 * (1 + 2 * Real.pi * 64) ^ 2 * x ^ (10 * δ₀)) * max 1 C_sub14 * max 1 C_D14 :=
        mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul hM_wq hM_y (by positivity) (by positivity))
          hM_z (by positivity) (by positivity)) hM_rz (by positivity) (by positivity)) hM_D (by positivity) (by positivity)
      refine h1.trans_eq ?_
      have h2 : x ^ (10 * δ₀) * x ^ (10 * δ₀) = x ^ (20 * δ₀) := by
        rw [← Real.rpow_add hx_pos]; congr 1; ring
      dsimp only [C_four]; rw [← h2]; ring
    have hlogX_bd : 1 + |Real.log X_eval| ≤ 2 * (1 + 1 / δ) * x ^ δ := by
      have hX_lb : x ^ (-2 : ℝ) ≤ X_eval := by
        have hF1 : (1 : ℝ) ≤ F_tot * M_tot * (h₁ : ℝ) := by
          have hh1_r : (1 : ℝ) ≤ (h₁ : ℝ) := by exact_mod_cast hh₁_pos_nat
          calc (1 : ℝ) = 1 * 1 * 1 := by norm_num
            _ ≤ F_tot * M_tot * (h₁ : ℝ) :=
                mul_le_mul (mul_le_mul hF_tot_ge hM_tot_ge zero_le_one (by positivity)) hh1_r zero_le_one (by positivity)
        have hAj : p.A * (p.j : ℝ) ≤ 16 * x := by
          have h1 : (p.A : ℝ) * (p.j : ℝ) ≤ p.A * p.B * p.C * ((p.g * p.j : ℕ) : ℝ) := by
            have hB1 : 1 ≤ p.B := hB_ge1
            have hC1 : 1 ≤ p.C := hC_ge1
            have hg1 : (1 : ℝ) ≤ (p.g : ℝ) := by exact_mod_cast p.hg_pos
            push_cast
            calc p.A * (p.j : ℝ) = p.A * 1 * 1 * (1 * (p.j : ℝ)) := by ring
              _ ≤ p.A * p.B * p.C * ((p.g : ℝ) * (p.j : ℝ)) := by
                  exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hB1 hA_pos.le) hC1 zero_le_one (by positivity))
                    (mul_le_mul_of_nonneg_right hg1 hj_pos.le) (by positivity) (by positivity)
          exact h1.trans (by
            have h2 := p.hABC_hi
            have : (p.A * p.B * p.C) * ((p.g * p.j : ℕ) : ℝ) ≤ 16 * x := by
              calc _ ≤ (16 * (x / ((p.g * p.j : ℕ) : ℝ))) * ((p.g * p.j : ℕ) : ℝ) :=
                    mul_le_mul_of_nonneg_right h2 (by positivity)
                _ = 16 * x := by field_simp [(by positivity : ((p.g * p.j : ℕ) : ℝ) ≠ 0)]
            exact this)
        have hsq : Real.sqrt (1 / (16 * x)) ≤ Real.sqrt (F_tot * M_tot * (h₁ : ℝ) / (p.A * (p.j : ℝ))) :=
          Real.sqrt_le_sqrt (div_le_div₀ (by positivity) hF1 (by positivity) hAj)
        have hden : 0 < 8 * Real.sqrt x := by positivity
        have hX1 : 2 * Real.pi * Real.sqrt (1 / (16 * x)) / (8 * Real.sqrt x) ≤ X_eval := by
          dsimp only [X_eval]
          exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hsq (by positivity)) hQ₀_pos hQ₀_x
        have hX2 : (3 / (16 * x)) ≤ 2 * Real.pi * Real.sqrt (1 / (16 * x)) / (8 * Real.sqrt x) := by
          conv_rhs => rw [Real.sqrt_div (by norm_num), Real.sqrt_one, show (16 * x : ℝ) = 4 ^ 2 * x by ring,
            Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
          have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
          have hrew : 2 * Real.pi * (1 / (4 * Real.sqrt x)) / (8 * Real.sqrt x) =
              Real.pi / (16 * (Real.sqrt x * Real.sqrt x)) := by ring
          rw [hrew, Real.mul_self_sqrt hx_pos.le]
          exact div_le_div_of_nonneg_right hpi3.le (by positivity)
        have hx_inv : x ^ (-2 : ℝ) ≤ 3 / (16 * x) := by
          rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg hx_pos.le, Real.rpow_natCast,
            inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [hx_ge18]
        exact hx_inv.trans (hX2.trans hX1)
      have hneg : |Real.log X_eval| ≤ 2 * Real.log x := by
        have hX_le1 : X_eval ≤ 1 := hX_eval_le.trans (Real.exp_le_one_iff.mpr (by norm_num))
        rw [abs_of_nonpos (Real.log_nonpos hX_eval_pos.le hX_le1)]
        have h1 := Real.log_le_log (Real.rpow_pos_of_pos hx_pos (-2 : ℝ)) hX_lb
        rw [Real.log_rpow hx_pos] at h1
        linarith
      have hlog1 := one_add_log_le_rpow hx1 hδ
      have hx_rpow_1 : 1 ≤ x ^ δ := Real.one_le_rpow hx1 hδ.le
      have hpos : 0 ≤ Real.log x := Real.log_nonneg hx1
      calc 1 + |Real.log X_eval| ≤ 2 * (1 + Real.log x) := by linarith
        _ ≤ 2 * ((1 + 1 / δ) * x ^ δ) := by linarith [hlog1]
        _ = 2 * (1 + 1 / δ) * x ^ δ := by ring
    -- Bound each `(j_a, r₃, r_k, r_l, d)` term `term_d_trunc` cleanly!
    have hd_bound : ∀ j_a ∈ Finset.range 3, ∀ r₃ ∈ R3_set, ∀ r_k ∈ Rk_set r₃, ∀ r_l ∈ Rl_set r₃ r_k,
        ∀ d ∈ D_set r_k r_l r₃,
          ‖term_d_trunc j_a r₃ r_k r_l d‖ ≤
            (10 ^ 19 * C_lo * M_φ * C_w ^ 2 * C_ev * (1 + 1 / δ) *
              (1 + 2 * Real.pi * 64) ^ 4 * C_four * (2 * Real.pi * 64) ^ 20) *
              ((1 : ℝ) / (d : ℝ)) * x ^ ((8 : ℝ) / 9 + 55 * δ + 150 * δ₀) := by
      intro j_a hj_a r₃ hr₃ r_k hrk r_l hrl d hd
      have hr₃_dvd_R : r₃ ∣ R := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hr₃).1
      have hr₃_pos : 1 ≤ r₃ := Nat.pos_of_dvd_of_pos hr₃_dvd_R hR_pos
      have hr₃_dvd_h₁ : r₃ ∣ h₁ := hr₃_dvd_R.trans hR_dvd_h₁
      have hrk_pos : 1 ≤ r_k := Nat.pos_of_mem_divisors (Finset.mem_filter.mp hrk).1
      have hrl_pos : 1 ≤ r_l := Nat.pos_of_mem_divisors (Finset.mem_filter.mp hrl).1
      have hrkl_dvd : r_k * r_l ∣ h₁ / r₃ := (Finset.mem_filter.mp hrl).2.2
      have hrkl3_dvd : r_k * r_l * r₃ ∣ h₁ := by
        rw [mul_comm (r_k * r_l) r₃, ← Nat.dvd_div_iff_mul_dvd hr₃_dvd_h₁]; exact hrkl_dvd
      have hh₁'_pos_nat : 1 ≤ h₁ / (r_k * r_l * r₃) :=
        Nat.div_pos (Nat.le_of_dvd hh₁_pos_nat hrkl3_dvd) (by positivity)
      have hd_mem := Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1
      have hd_pos : 1 ≤ d := hd_mem.1
      set F_orig : ℝ := K_r / ((d * r_k : ℕ) : ℝ)
      set M_orig : ℝ := L_r / ((d * r_l : ℕ) : ℝ)
      set F' : ℝ := max 1 F_orig
      set M' : ℝ := max 1 M_orig
      have hF'_ge1 : 1 ≤ F' := le_max_left _ _
      have hM'_ge1 : 1 ≤ M' := le_max_left _ _
      by_cases hFM_empty : F_orig < 3 / 4 ∨ M_orig < 3 / 4
      · have hzero_term : term_d_trunc j_a r₃ r_k r_l d = 0 := by
          dsimp only [term_d_trunc, scsLowTermDTrunc]
          rcases hFM_empty with hF_lt | hM_lt
          · refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun a _ =>
              mul_eq_zero_of_right _ (Finset.sum_eq_zero fun k' hk' => ?_))
            have hk'1 : (1 : ℝ) ≤ (k' : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hk').1).1
            have hgt : (4 / 3 : ℝ) < ((d * r_k * k' : ℕ) : ℝ) / K_r := by
              have h1 : (4 / 3 : ℝ) < ((d * r_k : ℕ) : ℝ) / K_r := by
                rw [lt_div_iff₀ hKr_pos]; dsimp only [F_orig] at hF_lt
                have hdk_pos : (0 : ℝ) < ((d * r_k : ℕ) : ℝ) := by positivity
                nlinarith only [(div_lt_iff₀ hdk_pos).mp hF_lt]
              have h2 : ((d * r_k : ℕ) : ℝ) / K_r ≤ ((d * r_k * k' : ℕ) : ℝ) / K_r := by
                apply div_le_div_of_nonneg_right _ hKr_pos.le
                push_cast; exact le_mul_of_one_le_right (by positivity) hk'1
              linarith only [h1, h2]
            have hzero : scsSubW rk (((d * r_k * k' : ℕ) : ℝ) / K_r) = 0 :=
              scsSubW_zero_of_not_mem rk fun hmem => not_lt.mpr hmem.2 hgt
            dsimp only [K_r] at hzero
            exact False.elim ((Finset.mem_filter.mp hk').2 hzero)
          · refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun a _ =>
              mul_eq_zero_of_right _ (Finset.sum_eq_zero fun k' _ =>
                Finset.sum_eq_zero fun l' hl' => ?_))
            have hl'1 : (1 : ℝ) ≤ (l' : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hl').1).1
            have hgt : (4 / 3 : ℝ) < ((d * r_l * l' : ℕ) : ℝ) / L_r := by
              have h1 : (4 / 3 : ℝ) < ((d * r_l : ℕ) : ℝ) / L_r := by
                rw [lt_div_iff₀ hLr_pos]; dsimp only [M_orig] at hM_lt
                have hdl_pos : (0 : ℝ) < ((d * r_l : ℕ) : ℝ) := by positivity
                nlinarith only [(div_lt_iff₀ hdl_pos).mp hM_lt]
              have h2 : ((d * r_l : ℕ) : ℝ) / L_r ≤ ((d * r_l * l' : ℕ) : ℝ) / L_r := by
                apply div_le_div_of_nonneg_right _ hLr_pos.le
                push_cast; exact le_mul_of_one_le_right (by positivity) hl'1
              linarith only [h1, h2]
            have hzero : scsSubW rl (((d * r_l * l' : ℕ) : ℝ) / L_r) = 0 :=
              scsSubW_zero_of_not_mem rl fun hmem => not_lt.mpr hmem.2 hgt
            dsimp only [L_r] at hzero
            exact False.elim ((Finset.mem_filter.mp hl').2 hzero)
        rw [hzero_term, norm_zero]; positivity
      push Not at hFM_empty
      obtain ⟨hF_orig_ge, hM_orig_ge⟩ := hFM_empty
      set h₁' : ℕ := h₁ / (r_k * r_l * r₃)
      set A_filt := (scsADyadSlice p.A j_a).filter (fun a : ℕ => scsDyadW0 ((a : ℝ) / p.A) ≠ 0 ∧ a.Coprime (r₃ * r_k * r_l * d))
      set K_filt := (Finset.Icc 1 ⌊2 * F'⌋₊).filter (fun k' => scsSubW rk (((d * r_k * k' : ℕ) : ℝ) / K_r) ≠ 0)
      set L_filt := (Finset.Icc 1 ⌊2 * M'⌋₊).filter (fun l' => scsSubW rl (((d * r_l * l' : ℕ) : ℝ) / L_r) ≠ 0)
      set S_aklc := A_filt ×ˢ K_filt ×ˢ L_filt ×ˢ C_win (d * r_k * r_l * r₃)
      have hA_lo_props := A_props j_a hj_a
      set A₀ : ℕ := max 1 ⌊p.A / 2⌋₊
      set A_lo : ℕ := 2 ^ j_a * A₀
      have hA_lo_ge1 : 1 ≤ A_lo := hA_lo_props.1
      -- Rewrite `term_d_trunc` as 7-fold `intervalIntegral` of `((√(p.A * j) / (p.Q₀ * √r₃))) * ... * scsCanonBilin`:
      have hkl_eq_rv : ∀ (a k' l' c : ℕ),
          (a ∈ A_filt → k' ∈ K_filt → l' ∈ L_filt → c ∈ C_win (d * r_k * r_l * r₃) →
            let q' := d * r_k * r_l * r₃ * c
            let q_geom : ℝ := (c : ℝ) * Real.sqrt ((a * p.j * r₃ : ℕ) : ℝ)
            let w_geom : ℝ := 4 * Real.pi * Real.sqrt ((h₁' : ℝ) * ((k' * l' : ℕ) : ℝ)) / q_geom
            let u : ℝ := Real.log (w_geom / X_eval)
            ((r_k * r_l * d : ℕ) : ℂ) * ((q' : ℂ) ^ 2)⁻¹ * ((p.A / (a : ℝ) : ℝ) : ℂ) =
              ((Real.sqrt (p.A * (p.j : ℝ)) / (p.Q₀ * Real.sqrt (r₃ : ℝ)) : ℝ) : ℂ) *
                ((Real.exp ((-1 / 2 : ℝ) * Real.log ((k' : ℝ) / F_orig)) : ℝ) : ℂ) *
                ((Real.exp ((-1 / 2 : ℝ) * Real.log ((l' : ℝ) / M_orig)) : ℝ) : ℂ) *
                ((Real.exp u : ℝ) : ℂ) * ((q_geom : ℝ) : ℂ)⁻¹ ∧
            Real.log ((q' : ℝ) / p.Q₀) =
              -u + (1 / 2 : ℝ) * Real.log ((k' : ℝ) / F_orig) +
                (1 / 2 : ℝ) * Real.log ((l' : ℝ) / M_orig) -
                (1 / 2 : ℝ) * Real.log ((a : ℝ) / p.A)) := fun a k' l' c ha hk' hl' hc => by
        have ha_mem := hA_lo_props.2.2.2 a (Finset.mem_filter.mp ha).1
        have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha_mem.2.2.1
        have hk'1 : 1 ≤ k' := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk').1).1
        have hl'1 : 1 ≤ l' := (Finset.mem_Icc.mp (Finset.mem_filter.mp hl').1).1
        have hc1 : 1 ≤ c := (Finset.mem_Icc.mp (Finset.mem_filter.mp hc).1).1
        have hw_ratio := scs_low_osc_w_geom_ratio_exact hA_pos hj_pos hQ₀_pos hKr_pos hLr_pos
          hh₁_pos_nat hd_pos hrk_pos hrl_pos hr₃_pos ha_mem.2.2.1 hk'1 hl'1 hc1 hrkl3_dvd
        have hF_orig_pos : 0 < F_orig := by dsimp only [F_orig]; positivity
        have hM_orig_pos : 0 < M_orig := by dsimp only [M_orig]; positivity
        have hk_ratio : (((d * r_k * k' : ℕ) : ℝ) / K_r) = (k' : ℝ) / F_orig := by
          dsimp only [F_orig]; push_cast; field_simp [hKr_pos.ne', (by positivity : (d : ℝ) ≠ 0), (by positivity : (r_k : ℝ) ≠ 0)]
        have hl_ratio : (((d * r_l * l' : ℕ) : ℝ) / L_r) = (l' : ℝ) / M_orig := by
          dsimp only [M_orig]; push_cast; field_simp [hLr_pos.ne', (by positivity : (d : ℝ) ≠ 0), (by positivity : (r_l : ℝ) ≠ 0)]
        have hapjr_pos : (0 : ℝ) < ((a * p.j * r₃ : ℕ) : ℝ) := by
          exact_mod_cast Nat.mul_pos (Nat.mul_pos ha_mem.2.2.1 p.hj_pos) hr₃_pos
        have hh1'_pos_r : (0 : ℝ) < (h₁' : ℝ) := by exact_mod_cast hh₁'_pos_nat
        have hkl'_pos : (0 : ℝ) < ((k' * l' : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hk'1 hl'1
        have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc1
        have hr3_pos_r : (0 : ℝ) < (r₃ : ℝ) := by exact_mod_cast hr₃_pos
        have hw_pos : 0 < 4 * Real.pi * Real.sqrt ((h₁' : ℝ) * ((k' * l' : ℕ) : ℝ)) /
            ((c : ℝ) * Real.sqrt ((a * p.j * r₃ : ℕ) : ℝ)) := by positivity
        have hu_exp : Real.exp (Real.log (4 * Real.pi * Real.sqrt ((h₁' : ℝ) * ((k' * l' : ℕ) : ℝ)) /
            ((c : ℝ) * Real.sqrt ((a * p.j * r₃ : ℕ) : ℝ)) / X_eval)) =
            (p.Q₀ / ((d * r_k * r_l * r₃ * c : ℕ) : ℝ)) *
              Real.sqrt ((k' : ℝ) / F_orig) * Real.sqrt ((l' : ℝ) / M_orig) * Real.sqrt (p.A / (a : ℝ)) := by
          rw [Real.exp_log (div_pos hw_pos hX_eval_pos)]
          have h1 : (4 * Real.pi * Real.sqrt ((h₁' : ℝ) * ((k' * l' : ℕ) : ℝ)) /
              ((c : ℝ) * Real.sqrt ((a * p.j * r₃ : ℕ) : ℝ)) / X_eval) =
              (p.Q₀ / ((d * r_k * r_l * r₃ * c : ℕ) : ℝ)) *
                Real.sqrt (((d * r_k * k' : ℕ) : ℝ) / K_r) *
                Real.sqrt (((d * r_l * l' : ℕ) : ℝ) / L_r) * Real.sqrt (p.A / (a : ℝ)) := by
            convert hw_ratio using 2; push_cast; rfl
          rw [h1, hk_ratio, hl_ratio]
        have hq_ratio : ((d * r_k * r_l * r₃ * c : ℕ) : ℝ) / p.Q₀ =
            Real.exp (-Real.log (4 * Real.pi * Real.sqrt ((h₁' : ℝ) * ((k' * l' : ℕ) : ℝ)) /
              ((c : ℝ) * Real.sqrt ((a * p.j * r₃ : ℕ) : ℝ)) / X_eval)) *
              Real.sqrt ((k' : ℝ) / F_orig) * Real.sqrt ((l' : ℝ) / M_orig) * Real.sqrt (p.A / (a : ℝ)) := by
          rw [Real.exp_neg, hu_exp]
          have hpos1 : 0 < Real.sqrt ((k' : ℝ) / F_orig) := Real.sqrt_pos.mpr (by positivity)
          have hpos2 : 0 < Real.sqrt ((l' : ℝ) / M_orig) := Real.sqrt_pos.mpr (by positivity)
          have hpos3 : 0 < Real.sqrt (p.A / (a : ℝ)) := Real.sqrt_pos.mpr (by positivity)
          field_simp [hQ₀_pos.ne', (by positivity : ((d * r_k * r_l * r₃ * c : ℕ) : ℝ) ≠ 0),
            hpos1.ne', hpos2.ne', hpos3.ne']
        refine ⟨?_, ?_⟩
        · rw [hu_exp]
          have hek : Real.exp ((-1 / 2 : ℝ) * Real.log ((k' : ℝ) / F_orig)) = (Real.sqrt ((k' : ℝ) / F_orig))⁻¹ := by
            rw [show (-1 / 2 : ℝ) * Real.log ((k' : ℝ) / F_orig) = -(Real.log ((k' : ℝ) / F_orig) * (1 / 2 : ℝ)) by ring,
              Real.exp_neg, ← Real.rpow_def_of_pos (by positivity), ← Real.sqrt_eq_rpow]
          have hel : Real.exp ((-1 / 2 : ℝ) * Real.log ((l' : ℝ) / M_orig)) = (Real.sqrt ((l' : ℝ) / M_orig))⁻¹ := by
            rw [show (-1 / 2 : ℝ) * Real.log ((l' : ℝ) / M_orig) = -(Real.log ((l' : ℝ) / M_orig) * (1 / 2 : ℝ)) by ring,
              Real.exp_neg, ← Real.rpow_def_of_pos (by positivity), ← Real.sqrt_eq_rpow]
          rw [hek, hel]
          rw [show ((r_k * r_l * d : ℕ) : ℂ) = (((r_k * r_l * d : ℕ) : ℝ) : ℂ) by simp,
            show ((d * r_k * r_l * r₃ * c : ℕ) : ℂ) = (((d * r_k * r_l * r₃ * c : ℕ) : ℝ) : ℂ) by simp]
          simp only [← Complex.ofReal_pow, ← Complex.ofReal_inv, ← Complex.ofReal_mul]
          congr 1
          have hsq1 : Real.sqrt (p.A * (p.j : ℝ)) * Real.sqrt (p.A / (a : ℝ)) /
              (Real.sqrt (r₃ : ℝ) * Real.sqrt ((a * p.j * r₃ : ℕ) : ℝ)) =
              p.A / ((a : ℝ) * (r₃ : ℝ)) := by
            have hsq : (Real.sqrt (p.A * (p.j : ℝ)) * Real.sqrt (p.A / (a : ℝ)) /
                (Real.sqrt (r₃ : ℝ) * Real.sqrt ((a * p.j * r₃ : ℕ) : ℝ))) ^ 2 =
                (p.A / ((a : ℝ) * (r₃ : ℝ))) ^ 2 := by
              simp only [div_pow, mul_pow]; repeat rw [Real.sq_sqrt (by positivity)]
              push_cast; field_simp [hA_pos.ne', ha_pos.ne', hj_pos.ne', hr3_pos_r.ne']
            exact (pow_left_inj₀ (by positivity) (by positivity) (by norm_num : 2 ≠ 0)).mp hsq
          have hsk_ne : Real.sqrt ((k' : ℝ) / F_orig) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
          have hsl_ne : Real.sqrt ((l' : ℝ) / M_orig) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
          calc ((r_k * r_l * d : ℕ) : ℝ) * (((d * r_k * r_l * r₃ * c : ℕ) : ℝ) ^ 2)⁻¹ * (p.A / (a : ℝ))
              = (p.A / ((a : ℝ) * (r₃ : ℝ))) /
                  (((d * r_k * r_l * r₃ * c : ℕ) : ℝ) * (c : ℝ)) := by
                push_cast; field_simp [ha_pos.ne', hr3_pos_r.ne', (by positivity : (d : ℝ) ≠ 0),
                  (by positivity : (r_k : ℝ) ≠ 0), (by positivity : (r_l : ℝ) ≠ 0), hc_pos.ne']
            _ = _ := by
                rw [← hsq1]
                field_simp [hQ₀_pos.ne', ha_pos.ne', hj_pos.ne', hsk_ne, hsl_ne,
                  hr3_pos_r.ne', (by positivity : (d : ℝ) ≠ 0),
                  (by positivity : (r_k : ℝ) ≠ 0), (by positivity : (r_l : ℝ) ≠ 0),
                  hc_pos.ne', (by positivity : Real.sqrt (r₃ : ℝ) ≠ 0),
                  (by positivity : Real.sqrt ((a * p.j * r₃ : ℕ) : ℝ) ≠ 0)]
        · rw [hq_ratio, Real.log_mul (by positivity) (by positivity),
            Real.log_mul (by positivity) (by positivity),
            Real.log_mul (by positivity) (by positivity), Real.log_exp,
            Real.log_sqrt (by positivity), Real.log_sqrt (by positivity), Real.log_sqrt (by positivity),
            show p.A / (a : ℝ) = ((a : ℝ) / p.A)⁻¹ by rw [inv_div], Real.log_inv]
          ring
      -- Build the 7D integrand `G7` over `(r₁, v', μ, η₁, η₂, ξ_rz, ξ_D)` and pull `∑ S_aklc` inside!
      let G7 : (ℕ × ℕ × ℕ × ℕ) → ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℂ := fun p_idx pt =>
        let a := p_idx.1; let k' := p_idx.2.1; let l' := p_idx.2.2.1; let c := p_idx.2.2.2
        let r₁ := pt.1; let v' := pt.2.1; let μ := pt.2.2.1; let η₁ := pt.2.2.2.1
        let η₂ := pt.2.2.2.2.1; let ξ_rz := pt.2.2.2.2.2.1; let ξ_D := pt.2.2.2.2.2.2
        let q' := d * r_k * r_l * r₃ * c
        let q_geom : ℝ := (c : ℝ) * Real.sqrt ((a * p.j * r₃ : ℕ) : ℝ)
        let w_geom : ℝ := 4 * Real.pi * Real.sqrt ((h₁' : ℝ) * ((k' * l' : ℕ) : ℝ)) / q_geom
        if hc : (a * p.j * r₃).Coprime c ∧ c ≠ 0 then
          have : NeZero c := ⟨hc.2⟩
          𝓕 f_wq μ * 𝓕 f_y η₁ * 𝓕 f_z η₂ * 𝓕 f_rz ξ_rz * 𝓕 f_D ξ_D *
            ((scsSubW ry (Real.exp r₁) * scsCutP p.P (p.A * v' / p.Z₀) : ℝ) : ℂ) *
            (((scsDyadW0 ((a : ℝ) / p.A) : ℝ) : ℂ) *
              ((scsSubW rk (((d * r_k * k' : ℕ) : ℝ) / K_r) * scsSubW rl (((d * r_l * l' : ℕ) : ℝ) / L_r) : ℝ) : ℂ) *
              ((r_k * r_l * d : ℕ) : ℂ) * ((q' : ℂ) ^ 2)⁻¹ * ((scsBumpLog 7 (Real.log (w_geom / X_eval)) : ℝ) : ℂ) *
              ((p.A / (a : ℝ) : ℝ) : ℂ) *
              Complex.exp (2 * ↑Real.pi * Complex.I * (μ : ℂ) * ((Real.log ((q' : ℝ) / p.Q₀) : ℝ) : ℂ)) *
              Complex.exp (2 * ↑Real.pi * Complex.I * (η₁ : ℂ) *
                ((r₁ + Real.log (((d * r_k * k' : ℕ) : ℝ) / K_r) - Real.log ((q' : ℝ) / p.Q₀) : ℝ) : ℂ)) *
              Complex.exp (2 * ↑Real.pi * Complex.I * (η₂ : ℂ) *
                ((Real.log (max (V_lo / 2) v' / (B_r * C_r)) - Real.log ((a : ℝ) / p.A) - r₁ +
                  Real.log (((d * r_l * l' : ℕ) : ℝ) / L_r) - Real.log ((q' : ℝ) / p.Q₀) : ℝ) : ℂ)) *
              Complex.exp (2 * ↑Real.pi * Complex.I * (ξ_rz : ℂ) *
                ((Real.log (max (V_lo / 2) v' / (B_r * C_r)) - Real.log ((a : ℝ) / p.A) - r₁ : ℝ) : ℂ)) *
              Complex.exp (2 * ↑Real.pi * Complex.I * (ξ_D : ℂ) *
                ((Real.log (max (V_lo / 2) v' / (B_r * C_r)) - Real.log ((q' : ℝ) / p.Q₀) : ℝ) : ℂ)) *
              kloostermanSum c (h₁' : ZMod c)
                ((↑(ZMod.unitOfCoprime (a * p.j * r₃) hc.1)⁻¹ : ZMod c) * ((ε : ZMod c) * ((k' * l' : ℕ) : ZMod c))))
        else 0
      have hG7_cont : ∀ p_idx ∈ S_aklc, Continuous (G7 p_idx) := fun p_idx hp => by
        dsimp only [G7]
        by_cases hc : (p_idx.1 * p.j * r₃).Coprime p_idx.2.2.2 ∧ p_idx.2.2.2 ≠ 0
        · simp only [dif_pos hc]
          have : NeZero p_idx.2.2.2 := ⟨hc.2⟩
          have c_r1 : Continuous (fun pt : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ => pt.1) := continuous_fst
          have c_v : Continuous (fun pt : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ => pt.2.1) := continuous_snd.fst
          have c_mu : Continuous (fun pt : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ => pt.2.2.1) := continuous_snd.snd.fst
          have c_e1 : Continuous (fun pt : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ => pt.2.2.2.1) := continuous_snd.snd.snd.fst
          have c_e2 : Continuous (fun pt : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ => pt.2.2.2.2.1) := continuous_snd.snd.snd.snd.fst
          have c_rz : Continuous (fun pt : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ => pt.2.2.2.2.2.1) := continuous_snd.snd.snd.snd.snd.fst
          have c_D : Continuous (fun pt : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ => pt.2.2.2.2.2.2) := continuous_snd.snd.snd.snd.snd.snd
          have c_lv : Continuous (fun pt : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ => Real.log (max (V_lo / 2) pt.2.1 / (B_r * C_r))) :=
            ((continuous_const.max c_v).div_const _).log fun _ =>
              (div_pos (lt_of_lt_of_le (by dsimp only [V_lo]; positivity) (le_max_left _ _)) (mul_pos hBr_pos hCr_pos)).ne'
          have c_f5 : Continuous (fun pt : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ =>
              𝓕 f_wq pt.2.2.1 * 𝓕 f_y pt.2.2.2.1 * 𝓕 f_z pt.2.2.2.2.1 *
              𝓕 f_rz pt.2.2.2.2.2.1 * 𝓕 f_D pt.2.2.2.2.2.2) :=
            ((((hf_wq_cont.comp c_mu).mul ((hosc_c α_y).comp c_e1)).mul ((hosc_c α_z).comp c_e2)).mul
              (hrz_c.comp c_rz)).mul (hD_c.comp c_D)
          have c_sc : Continuous (fun pt : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ =>
              ((scsSubW ry (Real.exp pt.1) * scsCutP p.P (p.A * pt.2.1 / p.Z₀) : ℝ) : ℂ)) :=
            Complex.continuous_ofReal.comp (((scsSubW_contDiff ry).continuous.comp (Real.continuous_exp.comp c_r1)).mul
              ((scsCutP_contDiff p.P).continuous.comp ((continuous_const.mul c_v).div_const _)))
          refine (c_f5.mul c_sc).mul ((((((continuous_const.mul (Complex.continuous_exp.comp ?_)).mul
            (Complex.continuous_exp.comp ?_)).mul (Complex.continuous_exp.comp ?_)).mul
            (Complex.continuous_exp.comp ?_)).mul (Complex.continuous_exp.comp ?_)).mul continuous_const)
          · exact (continuous_const.mul (Complex.continuous_ofReal.comp c_mu)).mul continuous_const
          · exact (continuous_const.mul (Complex.continuous_ofReal.comp c_e1)).mul
              (Complex.continuous_ofReal.comp ((c_r1.add continuous_const).sub continuous_const))
          · exact (continuous_const.mul (Complex.continuous_ofReal.comp c_e2)).mul
              (Complex.continuous_ofReal.comp ((((c_lv.sub continuous_const).sub c_r1).add continuous_const).sub continuous_const))
          · exact (continuous_const.mul (Complex.continuous_ofReal.comp c_rz)).mul
              (Complex.continuous_ofReal.comp ((c_lv.sub continuous_const).sub c_r1))
          · exact (continuous_const.mul (Complex.continuous_ofReal.comp c_D)).mul
              (Complex.continuous_ofReal.comp (c_lv.sub continuous_const))
        · simp only [dif_neg hc]; exact continuous_const
      -- Express `term_d_trunc` as 7-fold integral of `∑ p_idx ∈ S_aklc, G7 p_idx pt`:
      have hterm_7d : term_d_trunc j_a r₃ r_k r_l d =
          ∫ r₁ in (-1 / 2 : ℝ)..(1 / 2), ∫ v' in V_lo..V_hi,
            ∫ μ in (-Ξ)..Ξ, ∫ η₁ in (-Ξ)..Ξ, ∫ η₂ in (-Ξ)..Ξ, ∫ ξ_rz in (-Ξ)..Ξ, ∫ ξ_D in (-Ξ)..Ξ,
              ∑ p_idx ∈ S_aklc, G7 p_idx (r₁, v', μ, η₁, η₂, ξ_rz, ξ_D) := by
        rw [← finset_sum_seven_intervalIntegrals S_aklc (by norm_num) hV_le (by linarith) (by linarith)
          (by linarith) (by linarith) (by linarith) G7 hG7_cont]
        dsimp only [term_d_trunc, scsLowTermDTrunc, S_aklc, A_filt, K_filt, L_filt]
        simp_rw [Finset.sum_product]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a ha => ?_
        rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun k' hk' => ?_
        rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun l' hl' => ?_
        rw [Finset.sum_filter]; conv_lhs => rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun c hc => ?_
        by_cases hcop : (a * p.j * r₃).Coprime c
        · have hc1 : 1 ≤ c := (Finset.mem_Icc.mp (Finset.mem_filter.mp hc).1).1
          haveI : NeZero c := ⟨by omega⟩
          rw [if_pos hcop, dif_pos ⟨hcop, by omega⟩]
          conv_rhs => simp only [G7, dif_pos (⟨hcop, by omega⟩ : (a * p.j * r₃).Coprime c ∧ c ≠ 0)]
          have hcl_eq : ∀ v' ∈ Set.Icc V_lo V_hi, max (V_lo / 2) v' = v' := fun v' hv' =>
            max_eq_right (by dsimp only [V_lo] at hv' ⊢; nlinarith only [hv'.1, hBr_pos, hCr_pos])
          have hpull1 : ∀ (C0 : ℂ) (F : ℝ → ℝ → ℂ),
              C0 * (∫ r₁ in (-1 / 2 : ℝ)..(1 / 2), ∫ v' in V_lo..V_hi, F r₁ v') =
              ∫ r₁ in (-1 / 2 : ℝ)..(1 / 2), ∫ v' in V_lo..V_hi, C0 * F r₁ v' := by
            intro C0 F; rw [← intervalIntegral.integral_const_mul]
            refine intervalIntegral.integral_congr fun r₁ _ => (intervalIntegral.integral_const_mul _ _).symm
          have hpull5 : ∀ (A_c : ℂ) (f1 f2 f3 f4 f5 : ℝ → ℂ),
              A_c * (∫ x1 in (-Ξ)..Ξ, f1 x1) * (∫ x2 in (-Ξ)..Ξ, f2 x2) * (∫ x3 in (-Ξ)..Ξ, f3 x3) *
                (∫ x4 in (-Ξ)..Ξ, f4 x4) * (∫ x5 in (-Ξ)..Ξ, f5 x5) =
              ∫ x1 in (-Ξ)..Ξ, ∫ x2 in (-Ξ)..Ξ, ∫ x3 in (-Ξ)..Ξ, ∫ x4 in (-Ξ)..Ξ, ∫ x5 in (-Ξ)..Ξ,
                A_c * (f1 x1 * f2 x2 * f3 x3 * f4 x4 * f5 x5) := fun A_c f1 f2 f3 f4 f5 => by
            have hp2 : ∀ (g1 g2 : ℝ → ℂ),
                (∫ x in (-Ξ)..Ξ, g1 x) * (∫ y in (-Ξ)..Ξ, g2 y) =
                ∫ x in (-Ξ)..Ξ, ∫ y in (-Ξ)..Ξ, g1 x * g2 y := fun g1 g2 => by
              rw [← intervalIntegral.integral_mul_const]
              exact intervalIntegral.integral_congr fun x _ => (intervalIntegral.integral_const_mul _ _).symm
            calc A_c * (∫ x1 in (-Ξ)..Ξ, f1 x1) * (∫ x2 in (-Ξ)..Ξ, f2 x2) * (∫ x3 in (-Ξ)..Ξ, f3 x3) *
                  (∫ x4 in (-Ξ)..Ξ, f4 x4) * (∫ x5 in (-Ξ)..Ξ, f5 x5)
                = A_c * ((∫ x1 in (-Ξ)..Ξ, f1 x1) * ((∫ x2 in (-Ξ)..Ξ, f2 x2) *
                    ((∫ x3 in (-Ξ)..Ξ, f3 x3) * ((∫ x4 in (-Ξ)..Ξ, f4 x4) * (∫ x5 in (-Ξ)..Ξ, f5 x5))))) := by ring
              _ = A_c * (∫ x1 in (-Ξ)..Ξ, ∫ x2 in (-Ξ)..Ξ, ∫ x3 in (-Ξ)..Ξ, ∫ x4 in (-Ξ)..Ξ, ∫ x5 in (-Ξ)..Ξ,
                    f1 x1 * (f2 x2 * (f3 x3 * (f4 x4 * f5 x5)))) := by
                  rw [hp2 f4 f5, hp2 f3 _, hp2 f2 _, hp2 f1 _]
                  simp_rw [← intervalIntegral.integral_const_mul]
              _ = _ := by
                  simp_rw [← intervalIntegral.integral_const_mul]
                  exact intervalIntegral.integral_congr fun _ _ => intervalIntegral.integral_congr fun _ _ =>
                    intervalIntegral.integral_congr fun _ _ => intervalIntegral.integral_congr fun _ _ =>
                    intervalIntegral.integral_congr fun _ _ => by ring
          set q_n := d * r_k * r_l * r₃ * c
          set I_wq := ∫ μ in (-Ξ)..Ξ, 𝓕 f_wq μ * Complex.exp (2 * ↑Real.pi * Complex.I * (μ : ℂ) *
            ((Real.log ((q_n : ℝ) / p.Q₀) : ℝ) : ℂ))
          set C_kl : ℂ := ((r_k * r_l * d : ℕ) : ℂ) * ((scsDyadW0 ((a : ℝ) / p.A) : ℝ) : ℂ) *
            ((scsSubW rk (((d * r_k * k' : ℕ) : ℝ) / K_r) * scsSubW rl (((d * r_l * l' : ℕ) : ℝ) / L_r) : ℝ) : ℂ) *
            (((q_n : ℂ) ^ 2)⁻¹ * ((scsBumpLog 7 (Real.log (4 * Real.pi * Real.sqrt ((h₁' : ℝ) * ((k' * l' : ℕ) : ℝ)) /
              ((c : ℝ) * Real.sqrt ((a * p.j * r₃ : ℕ) : ℝ)) / X_eval)) : ℝ) : ℂ) * ((p.A / (a : ℝ) : ℝ) : ℂ) *
              kloostermanSum c (h₁' : ZMod c)
                ((↑(ZMod.unitOfCoprime (a * p.j * r₃) hcop)⁻¹ : ZMod c) * ((ε : ZMod c) * ((k' * l' : ℕ) : ZMod c))))
          calc _ = C_kl * I_wq * (∫ r₁ in (-1 / 2 : ℝ)..(1 / 2), ∫ v' in V_lo..V_hi,
                  ((scsSubW ry (Real.exp r₁) * scsCutP p.P (p.A * v' / p.Z₀) : ℝ) : ℂ) *
                  (∫ η₁ in (-Ξ)..Ξ, 𝓕 f_y η₁ * Complex.exp (2 * ↑Real.pi * Complex.I * (η₁ : ℂ) *
                    ((r₁ + Real.log (((d * r_k * k' : ℕ) : ℝ) / K_r) - Real.log ((q_n : ℝ) / p.Q₀) : ℝ) : ℂ))) *
                  (∫ η₂ in (-Ξ)..Ξ, 𝓕 f_z η₂ * Complex.exp (2 * ↑Real.pi * Complex.I * (η₂ : ℂ) *
                    ((Real.log (v' / (B_r * C_r)) - Real.log ((a : ℝ) / p.A) - r₁ +
                      Real.log (((d * r_l * l' : ℕ) : ℝ) / L_r) - Real.log ((q_n : ℝ) / p.Q₀) : ℝ) : ℂ))) *
                  (∫ ξ_rz in (-Ξ)..Ξ, 𝓕 f_rz ξ_rz * Complex.exp (2 * ↑Real.pi * Complex.I * (ξ_rz : ℂ) *
                    ((Real.log (v' / (B_r * C_r)) - Real.log ((a : ℝ) / p.A) - r₁ : ℝ) : ℂ))) *
                  (∫ ξ_D in (-Ξ)..Ξ, 𝓕 f_D ξ_D * Complex.exp (2 * ↑Real.pi * Complex.I * (ξ_D : ℂ) *
                    ((Real.log (v' / (B_r * C_r)) - Real.log ((q_n : ℝ) / p.Q₀) : ℝ) : ℂ)))) := by
                dsimp only [C_kl, I_wq]; ring
            _ = ∫ r₁ in (-1 / 2 : ℝ)..(1 / 2), ∫ v' in V_lo..V_hi, C_kl * I_wq *
                  (((scsSubW ry (Real.exp r₁) * scsCutP p.P (p.A * v' / p.Z₀) : ℝ) : ℂ) *
                    (∫ η₁ in (-Ξ)..Ξ, 𝓕 f_y η₁ * Complex.exp (2 * ↑Real.pi * Complex.I * (η₁ : ℂ) *
                      ((r₁ + Real.log (((d * r_k * k' : ℕ) : ℝ) / K_r) - Real.log ((q_n : ℝ) / p.Q₀) : ℝ) : ℂ))) *
                    (∫ η₂ in (-Ξ)..Ξ, 𝓕 f_z η₂ * Complex.exp (2 * ↑Real.pi * Complex.I * (η₂ : ℂ) *
                      ((Real.log (v' / (B_r * C_r)) - Real.log ((a : ℝ) / p.A) - r₁ +
                        Real.log (((d * r_l * l' : ℕ) : ℝ) / L_r) - Real.log ((q_n : ℝ) / p.Q₀) : ℝ) : ℂ))) *
                    (∫ ξ_rz in (-Ξ)..Ξ, 𝓕 f_rz ξ_rz * Complex.exp (2 * ↑Real.pi * Complex.I * (ξ_rz : ℂ) *
                      ((Real.log (v' / (B_r * C_r)) - Real.log ((a : ℝ) / p.A) - r₁ : ℝ) : ℂ))) *
                    (∫ ξ_D in (-Ξ)..Ξ, 𝓕 f_D ξ_D * Complex.exp (2 * ↑Real.pi * Complex.I * (ξ_D : ℂ) *
                      ((Real.log (v' / (B_r * C_r)) - Real.log ((q_n : ℝ) / p.Q₀) : ℝ) : ℂ)))) := hpull1 _ _
            _ = _ := by
                refine intervalIntegral.integral_congr fun r₁ _ => intervalIntegral.integral_congr fun v' hv' => ?_
                rw [Set.uIcc_of_le hV_le] at hv'
                rw [show ∀ (c1 c2 sc i1 i2 i3 i4 : ℂ), (c1 * c2) * (sc * i1 * i2 * i3 * i4) =
                    (c1 * sc) * c2 * i1 * i2 * i3 * i4 from fun _ _ _ _ _ _ _ => by ring]
                rw [hpull5]
                refine intervalIntegral.integral_congr fun μ _ => intervalIntegral.integral_congr fun η₁ _ =>
                  intervalIntegral.integral_congr fun η₂ _ => intervalIntegral.integral_congr fun ξ_rz _ =>
                  intervalIntegral.integral_congr fun ξ_D _ => ?_
                rw [hcl_eq v' hv']; ring
        · rw [if_neg hcop, mul_zero, mul_zero, mul_zero]
          dsimp only [G7]; simp only [hcop, false_and, ↓reduceDIte, intervalIntegral.integral_zero]
      -- Bound `∑ p_idx ∈ S_aklc, G7 p_idx pt` pointwise via `scs_canon_bilin_low_osc_le` + `scs_low_osc_Bpa_monotone` + `hev`!
      set Q_r : ℝ := ((A_lo * p.j : ℕ) : ℝ)
      have hQr_lo : p.A * (p.j : ℝ) / 4 ≤ Q_r := by
        dsimp only [Q_r]; push_cast
        calc p.A * (p.j : ℝ) / 4 = (p.A / 4) * (p.j : ℝ) := by ring
          _ ≤ (A_lo : ℝ) * (p.j : ℝ) := mul_le_mul_of_nonneg_right hA_lo_props.2.1 hj_pos.le
      have hQr_hi : Q_r ≤ 4 * p.A * (p.j : ℝ) := by
        dsimp only [Q_r]; push_cast
        calc (A_lo : ℝ) * (p.j : ℝ) ≤ (4 * p.A) * (p.j : ℝ) := mul_le_mul_of_nonneg_right hA_lo_props.2.2.1 hj_pos.le
          _ = 4 * p.A * (p.j : ℝ) := by ring
      have hev_full := hev (x := x) (δ := δ) (δ₀ := δ₀) (A := p.A) (B := p.B) (C := p.C)
        (Q₀ := p.Q₀) (g := (p.g : ℝ)) (j := (p.j : ℝ)) (h₁ := (h₁ : ℝ)) (d := 1)
        (F := F_tot) (M := M_tot) (A_c := 4 * p.A) (Q_r := Q_r) (X := X_eval)
        hx_ge18 hδ hδ10 hδ₀.le hδ₀_le hA_ge1 p.hAB p.hBC (by exact_mod_cast p.hg_pos)
        (by exact_mod_cast p.hj_pos) (by exact_mod_cast p.hj_le) (by exact_mod_cast p.hgj_lt.le)
        p.hABC_lo.le (by simpa only [Nat.cast_mul] using p.hABC_hi)
        p.hQ₀_ge p.hQ₀_le p.hABQ_lo.le (by exact_mod_cast hh₁_pos_nat) (by rw [hgh₁]; exact hh_hi)
        le_rfl hF_tot_ge hM_tot_ge hKB64 hLC64
        (by linarith) le_rfl hQr_lo hQr_hi hX_lo hX_hi
      have hBpa_eval := hev_full.2
      have hpt_bd : ∀ (r₁ v' μ η₁ η₂ ξ_rz ξ_D : ℝ),
          μ ∈ Set.Icc (-Ξ) Ξ → η₁ ∈ Set.Icc (-Ξ) Ξ → η₂ ∈ Set.Icc (-Ξ) Ξ →
          ξ_rz ∈ Set.Icc (-Ξ) Ξ → ξ_D ∈ Set.Icc (-Ξ) Ξ →
          ‖∑ p_idx ∈ S_aklc, G7 p_idx (r₁, v', μ, η₁, η₂, ξ_rz, ξ_D)‖ ≤
            ‖𝓕 f_wq μ‖ * ‖𝓕 f_y η₁‖ * ‖𝓕 f_z η₂‖ * ‖𝓕 f_rz ξ_rz‖ * ‖𝓕 f_D ξ_D‖ *
            ((10 ^ 16 * C_lo * M_φ * C_w ^ 2 * C_ev * (1 + 1 / δ) *
              (2 * Real.pi * 64) ^ 20 / (p.B * p.C)) *
              ((1 : ℝ) / (d : ℝ)) * x ^ ((8 : ℝ) / 9 + 55 * δ + 130 * δ₀)) := fun
          r₁ v' μ η₁ η₂ ξ_rz ξ_D hμ hη₁ hη₂ hξrz hξD => by
        let θ_a : ℝ := 2 * Real.pi * (-η₂ - ξ_rz - (μ - η₁ - η₂ - ξ_D) / 2)
        let θ_k : ℝ := 2 * Real.pi * (η₁ + (μ - η₁ - η₂ - ξ_D) / 2)
        let θ_l : ℝ := 2 * Real.pi * (η₂ + (μ - η₁ - η₂ - ξ_D) / 2)
        let θ_u : ℝ := μ - η₁ - η₂ - ξ_D
        let Φ : ℝ → ℂ := scsSubOscW rk F_orig θ_k
        let W : ℝ → ℂ := scsSubOscW rl M_orig θ_l
        let W_a : ℕ → ℂ := fun a => ((scsDyadW0 ((a : ℝ) / p.A) : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((θ_a * Real.log ((a : ℝ) / p.A) : ℝ) : ℂ))
        let φ : ℝ → ℂ := fun u => ((scsBumpLog 7 u : ℝ) : ℂ) *
          Complex.exp ((1 - Complex.I * (2 * Real.pi * θ_u : ℂ)) * (u : ℂ))
        let lv : ℝ := Real.log (max (V_lo / 2) v' / (B_r * C_r))
        let ph_rv : ℂ := Complex.exp (2 * ↑Real.pi * Complex.I *
          (((η₁ * r₁ + η₂ * (lv - r₁) + ξ_rz * (lv - r₁) + ξ_D * lv : ℝ) : ℂ)))
        have hsum_eq_canon : (∑ p_idx ∈ S_aklc, G7 p_idx (r₁, v', μ, η₁, η₂, ξ_rz, ξ_D)) =
            (𝓕 f_wq μ * 𝓕 f_y η₁ * 𝓕 f_z η₂ * 𝓕 f_rz ξ_rz * 𝓕 f_D ξ_D *
              ((scsSubW ry (Real.exp r₁) * scsCutP p.P (p.A * v' / p.Z₀) : ℝ) : ℂ) * ph_rv *
              ((Real.sqrt (p.A * (p.j : ℝ)) / (p.Q₀ * Real.sqrt (r₃ : ℝ)) : ℝ) : ℂ)) *
            scsCanonBilin A_filt (p.j * r₃) 1 h₁' ε X_eval Φ W F' M' W_a φ := by
          dsimp only [S_aklc, scsCanonBilin]
          simp_rw [Finset.sum_product]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a ha => ?_
          have hinner_eq : (∑ k' ∈ K_filt, ∑ l' ∈ L_filt, ∑ c ∈ C_win (d * r_k * r_l * r₃),
                G7 (a, k', l', c) (r₁, v', μ, η₁, η₂, ξ_rz, ξ_D)) =
              (𝓕 f_wq μ * 𝓕 f_y η₁ * 𝓕 f_z η₂ * 𝓕 f_rz ξ_rz * 𝓕 f_D ξ_D *
                ((scsSubW ry (Real.exp r₁) * scsCutP p.P (p.A * v' / p.Z₀) : ℝ) : ℂ) * ph_rv *
                ((Real.sqrt (p.A * (p.j : ℝ)) / (p.Q₀ * Real.sqrt (r₃ : ℝ)) : ℝ) : ℂ)) *
              (W_a a * ∑ n ∈ Finset.Icc 1 ⌊4 * F' * M'⌋₊,
                Bfi47Spec.Watt.prodCoeff 1 Φ W F' M' n *
                  BilateralLocal.geom (a * (p.j * r₃)) 1 ε (fun w => φ (Real.log (w / X_eval))) h₁' n) := by
            have hK_rew : ∀ Gkl : ℕ → ℕ → ℂ,
                (∑ k' ∈ K_filt, ∑ l' ∈ L_filt, Gkl k' l') =
                (∑ k' ∈ Finset.Icc 1 ⌊2 * F'⌋₊, ∑ l' ∈ Finset.Icc 1 ⌊2 * M'⌋₊,
                  if scsSubW rk (((d * r_k * k' : ℕ) : ℝ) / K_r) ≠ 0 ∧
                     scsSubW rl (((d * r_l * l' : ℕ) : ℝ) / L_r) ≠ 0 then Gkl k' l' else 0) := by
              intro Gkl; dsimp only [K_filt, L_filt]; rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun k' _ => ?_
              by_cases hk0 : scsSubW rk (((d * r_k * k' : ℕ) : ℝ) / K_r) = 0
              · simp only [hk0, ne_eq, not_true_eq_false, false_and, ↓reduceIte, Finset.sum_const_zero]
              · rw [if_pos hk0, Finset.sum_filter]; refine Finset.sum_congr rfl fun l' _ => ?_
                by_cases hl0 : scsSubW rl (((d * r_l * l' : ℕ) : ℝ) / L_r) = 0
                · simp only [hl0, ne_eq, not_true_eq_false, and_false, ↓reduceIte]
                · simp only [hk0, hl0, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
            -- Rewrite each `(k', l')` term via `geomTerm` and `tsum_eq_sum`:
            have hper_kl : ∀ k' ∈ K_filt, ∀ l' ∈ L_filt,
                (∑ c ∈ C_win (d * r_k * r_l * r₃), G7 (a, k', l', c) (r₁, v', μ, η₁, η₂, ξ_rz, ξ_D)) =
                (𝓕 f_wq μ * 𝓕 f_y η₁ * 𝓕 f_z η₂ * 𝓕 f_rz ξ_rz * 𝓕 f_D ξ_D *
                  ((scsSubW ry (Real.exp r₁) * scsCutP p.P (p.A * v' / p.Z₀) : ℝ) : ℂ) * ph_rv *
                  ((Real.sqrt (p.A * (p.j : ℝ)) / (p.Q₀ * Real.sqrt (r₃ : ℝ)) : ℝ) : ℂ)) *
                  W_a a * (Φ (k' : ℝ) * W (l' : ℝ) *
                    BilateralLocal.geom (a * (p.j * r₃)) 1 ε (fun w => φ (Real.log (w / X_eval))) h₁' (k' * l')) := by
              intro k' hk' l' hl'
              have ha_mem := hA_lo_props.2.2.2 a (Finset.mem_filter.mp ha).1
              have ha_dy : (a : ℝ) / p.A ∈ Set.Icc (1 / 2 : ℝ) 2 :=
                ⟨(le_div_iff₀ hA_pos).mpr (by linarith [ha_mem.2.2.2.2.1]),
                 (div_le_iff₀ hA_pos).mpr (by linarith [ha_mem.2.2.2.2.2])⟩
              have hk_dy : ((d * r_k * k' : ℕ) : ℝ) / K_r ∈ Set.Icc (3 / 4 : ℝ) (4 / 3) := by
                by_contra hnot; exact (Finset.mem_filter.mp hk').2 (scsSubW_zero_of_not_mem rk hnot)
              have hl_dy : ((d * r_l * l' : ℕ) : ℝ) / L_r ∈ Set.Icc (3 / 4 : ℝ) (4 / 3) := by
                by_contra hnot; exact (Finset.mem_filter.mp hl').2 (scsSubW_zero_of_not_mem rl hnot)
              have htsum_win : BilateralLocal.geom (a * (p.j * r₃)) 1 ε (fun w => φ (Real.log (w / X_eval))) h₁' (k' * l') =
                  ∑ c ∈ C_win (d * r_k * r_l * r₃),
                    BilateralLocal.geomTerm (a * (p.j * r₃)) 1 c ε (fun w => φ (Real.log (w / X_eval))) h₁' (k' * l') := by
                unfold BilateralLocal.geom
                refine tsum_eq_sum fun c hc_not => ?_
                unfold BilateralLocal.geomTerm
                by_cases hc_cop : (a * (p.j * r₃)).Coprime (1 * c) ∧ 1 * c ≠ 0
                · rw [dif_pos hc_cop]
                  have hc1 : 1 ≤ c := by omega
                  have hk'1 : 1 ≤ k' := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk').1).1
                  have hl'1 : 1 ≤ l' := (Finset.mem_Icc.mp (Finset.mem_filter.mp hl').1).1
                  have hbump0 : scsBumpLog 7 (Real.log (4 * Real.pi * Real.sqrt ((h₁' : ℝ) * ((k' * l' : ℕ) : ℝ)) /
                      (((1 * c : ℕ) : ℝ) * Real.sqrt ((a * (p.j * r₃) : ℕ) : ℝ)) / X_eval)) = 0 := by
                    by_contra hnz
                    have hlog_mem : Real.log (4 * Real.pi * Real.sqrt ((h₁' : ℝ) * ((k' * l' : ℕ) : ℝ)) /
                        (((1 * c : ℕ) : ℝ) * Real.sqrt ((a * (p.j * r₃) : ℕ) : ℝ)) / X_eval) ∈ Set.Icc (-8 : ℝ) 8 := by
                      by_contra hnot; exact hnz (scsBumpLog_eq_zero_of_not_mem (by
                        simpa only [show (-7 - 1 : ℝ) = -8 by norm_num, show (7 + 1 : ℝ) = 8 by norm_num] using hnot))
                    have hw_rat := scs_low_osc_w_geom_ratio_exact hA_pos hj_pos hQ₀_pos hKr_pos hLr_pos
                      hh₁_pos_nat hd_pos hrk_pos hrl_pos hr₃_pos ha_mem.2.2.1 hk'1 hl'1 hc1 hrkl3_dvd
                    have harg_eq : 4 * Real.pi * Real.sqrt ((h₁' : ℝ) * ((k' * l' : ℕ) : ℝ)) /
                        (((1 * c : ℕ) : ℝ) * Real.sqrt ((a * (p.j * r₃) : ℕ) : ℝ)) / X_eval =
                        (p.Q₀ / ((d * r_k * r_l * r₃ * c : ℕ) : ℝ)) *
                          Real.sqrt (((d * r_k * k' : ℕ) : ℝ) / K_r) *
                          Real.sqrt (((d * r_l * l' : ℕ) : ℝ) / L_r) * Real.sqrt (p.A / (a : ℝ)) := by
                      convert hw_rat using 2 <;> (try dsimp only [h₁']) <;> simp only [one_mul, Nat.cast_mul, ← mul_assoc]
                    rw [harg_eq] at hlog_mem
                    have hq'_pos : (0 : ℝ) < ((d * r_k * r_l * r₃ * c : ℕ) : ℝ) := by positivity
                    have ha_pos' : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha_mem.2.2.1
                    have hlog_q9 : |Real.log (((d * r_k * r_l * r₃ * c : ℕ) : ℝ) / p.Q₀)| ≤ 9 := by
                      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
                        Real.log_mul (by positivity) (by positivity), Real.log_div hQ₀_pos.ne' hq'_pos.ne',
                        Real.log_sqrt (by positivity), Real.log_sqrt (by positivity), Real.log_sqrt (by positivity),
                        show p.A / (a : ℝ) = ((a : ℝ) / p.A)⁻¹ by rw [inv_div], Real.log_inv] at hlog_mem
                      have h8 : |Real.log p.Q₀ - Real.log ((d * r_k * r_l * r₃ * c : ℕ) : ℝ) +
                          Real.log (((d * r_k * k' : ℕ) : ℝ) / K_r) / 2 +
                          Real.log (((d * r_l * l' : ℕ) : ℝ) / L_r) / 2 +
                          (-Real.log ((a : ℝ) / p.A)) / 2| ≤ 8 := abs_le.mpr hlog_mem
                      have h8' : |Real.log p.Q₀ - Real.log ((d * r_k * r_l * r₃ * c : ℕ) : ℝ) +
                          (Real.log (((d * r_k * k' : ℕ) : ℝ) / K_r) / 2 +
                            Real.log (((d * r_l * l' : ℕ) : ℝ) / L_r) / 2 +
                            (-Real.log ((a : ℝ) / p.A)) / 2)| ≤ 8 := by
                        simpa only [add_assoc] using h8
                      have hk_l := abs_log_le_of_mem_sub hk_dy
                      have hl_l := abs_log_le_of_mem_sub hl_dy
                      have ha_l := abs_log_le_of_mem_dyad ha_dy
                      rw [show Real.log (((d * r_k * r_l * r₃ * c : ℕ) : ℝ) / p.Q₀) =
                        -(Real.log p.Q₀ - Real.log ((d * r_k * r_l * r₃ * c : ℕ) : ℝ)) by
                          rw [Real.log_div hq'_pos.ne' hQ₀_pos.ne']; ring, abs_neg]
                      have h1' : |Real.log p.Q₀ - Real.log ((d * r_k * r_l * r₃ * c : ℕ) : ℝ)| ≤
                          8 + |Real.log (((d * r_k * k' : ℕ) : ℝ) / K_r) / 2| +
                            |Real.log (((d * r_l * l' : ℕ) : ℝ) / L_r) / 2| +
                            |(-Real.log ((a : ℝ) / p.A)) / 2| := by
                        have hsub := abs_sub_abs_le_abs_add (Real.log p.Q₀ - Real.log ((d * r_k * r_l * r₃ * c : ℕ) : ℝ))
                          (Real.log (((d * r_k * k' : ℕ) : ℝ) / K_r) / 2 +
                            Real.log (((d * r_l * l' : ℕ) : ℝ) / L_r) / 2 +
                            (-Real.log ((a : ℝ) / p.A)) / 2)
                        have ha1 := abs_add_le (Real.log (((d * r_k * k' : ℕ) : ℝ) / K_r) / 2 +
                          Real.log (((d * r_l * l' : ℕ) : ℝ) / L_r) / 2) ((-Real.log ((a : ℝ) / p.A)) / 2)
                        have ha2 := abs_add_le (Real.log (((d * r_k * k' : ℕ) : ℝ) / K_r) / 2)
                          (Real.log (((d * r_l * l' : ℕ) : ℝ) / L_r) / 2)
                        linarith only [h8', hsub, ha1, ha2]
                      simp only [abs_div, abs_neg, abs_two] at h1'
                      linarith only [h1', hk_l, hl_l, ha_l]
                    have hq_rng : Real.exp (-9) ≤ ((d * r_k * r_l * r₃ * c : ℕ) : ℝ) / p.Q₀ ∧
                        ((d * r_k * r_l * r₃ * c : ℕ) : ℝ) / p.Q₀ ≤ Real.exp 9 := by
                      have h9 := abs_le.mp hlog_q9
                      exact ⟨by rw [← Real.exp_log (div_pos hq'_pos hQ₀_pos)]; exact Real.exp_le_exp.mpr h9.1,
                             by rw [← Real.exp_log (div_pos hq'_pos hQ₀_pos)]; exact Real.exp_le_exp.mpr h9.2⟩
                    have hc_le_Q : c ≤ Q_hi := by
                      have hq_le : ((d * r_k * r_l * r₃ * c : ℕ) : ℝ) ≤ Real.exp 9 * p.Q₀ :=
                        (div_le_iff₀ hQ₀_pos).mp hq_rng.2
                      have hc_le_q : c ≤ d * r_k * r_l * r₃ * c :=
                        Nat.le_mul_of_pos_left c (by positivity)
                      exact hc_le_q.trans ((Nat.le_floor hq_le).trans (by dsimp only [Q_hi]; omega))
                    exact hc_not (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hc1, hc_le_Q⟩, hq_rng⟩)
                  dsimp only [φ]
                  rw [hbump0, Complex.ofReal_zero, zero_mul, zero_mul, zero_div]
                · rw [dif_neg hc_cop]
              rw [htsum_win, Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun c hc => ?_
              dsimp only [G7, BilateralLocal.geomTerm]
              have hcop_eq : ((a * p.j * r₃).Coprime c ∧ c ≠ 0) ↔ ((a * (p.j * r₃)).Coprime (1 * c) ∧ 1 * c ≠ 0) := by
                simp only [one_mul, Nat.mul_assoc]
              by_cases hcop : (a * p.j * r₃).Coprime c ∧ c ≠ 0
              · rw [dif_pos hcop, dif_pos (hcop_eq.mp hcop)]
                have : NeZero c := ⟨hcop.2⟩
                obtain ⟨hcoeff, hlogq⟩ := hkl_eq_rv a k' l' c ha hk' hl' hc
                have hΦ_val : Φ (k' : ℝ) = ((scsSubW rk (((d * r_k * k' : ℕ) : ℝ) / K_r) : ℝ) : ℂ) *
                    ((Real.exp ((-1 / 2 : ℝ) * Real.log ((k' : ℝ) / F_orig)) : ℝ) : ℂ) *
                    Complex.exp (Complex.I * ((θ_k * Real.log ((k' : ℝ) / F_orig) : ℝ) : ℂ)) := by
                  dsimp only [Φ, scsSubOscW]
                  have hk_r : (k' : ℝ) / F_orig = ((d * r_k * k' : ℕ) : ℝ) / K_r := by
                    dsimp only [F_orig]; push_cast; field_simp [hKr_pos.ne', (by positivity : (d : ℝ) ≠ 0), (by positivity : (r_k : ℝ) ≠ 0)]
                  rw [hk_r, Complex.exp_add, show (-1 / 2 : ℂ) * (Real.log (((d * r_k * k' : ℕ) : ℝ) / K_r) : ℂ) =
                    ((-1 / 2 * Real.log (((d * r_k * k' : ℕ) : ℝ) / K_r) : ℝ) : ℂ) by push_cast; ring,
                    ← Complex.ofReal_exp]; push_cast; ring
                have hW_val : W (l' : ℝ) = ((scsSubW rl (((d * r_l * l' : ℕ) : ℝ) / L_r) : ℝ) : ℂ) *
                    ((Real.exp ((-1 / 2 : ℝ) * Real.log ((l' : ℝ) / M_orig)) : ℝ) : ℂ) *
                    Complex.exp (Complex.I * ((θ_l * Real.log ((l' : ℝ) / M_orig) : ℝ) : ℂ)) := by
                  dsimp only [W, scsSubOscW]
                  have hl_r : (l' : ℝ) / M_orig = ((d * r_l * l' : ℕ) : ℝ) / L_r := by
                    dsimp only [M_orig]; push_cast; field_simp [hLr_pos.ne', (by positivity : (d : ℝ) ≠ 0), (by positivity : (r_l : ℝ) ≠ 0)]
                  rw [hl_r, Complex.exp_add, show (-1 / 2 : ℂ) * (Real.log (((d * r_l * l' : ℕ) : ℝ) / L_r) : ℂ) =
                    ((-1 / 2 * Real.log (((d * r_l * l' : ℕ) : ℝ) / L_r) : ℝ) : ℂ) by push_cast; ring,
                    ← Complex.ofReal_exp]; push_cast; ring
                have hφ_val : φ (Real.log (4 * Real.pi * Real.sqrt ((h₁' : ℝ) * ((k' * l' : ℕ) : ℝ)) /
                      (((1 * c : ℕ) : ℝ) * Real.sqrt ((a * (p.j * r₃) : ℕ) : ℝ)) / X_eval)) =
                    ((scsBumpLog 7 (Real.log (4 * Real.pi * Real.sqrt ((h₁' : ℝ) * ((k' * l' : ℕ) : ℝ)) /
                      ((c : ℝ) * Real.sqrt ((a * p.j * r₃ : ℕ) : ℝ)) / X_eval)) : ℝ) : ℂ) *
                    ((Real.exp (Real.log (4 * Real.pi * Real.sqrt ((h₁' : ℝ) * ((k' * l' : ℕ) : ℝ)) /
                      ((c : ℝ) * Real.sqrt ((a * p.j * r₃ : ℕ) : ℝ)) / X_eval)) : ℝ) : ℂ) *
                    Complex.exp (-Complex.I * ((2 * Real.pi * θ_u * Real.log (4 * Real.pi * Real.sqrt ((h₁' : ℝ) * ((k' * l' : ℕ) : ℝ)) /
                      ((c : ℝ) * Real.sqrt ((a * p.j * r₃ : ℕ) : ℝ)) / X_eval) : ℝ) : ℂ)) := by
                  dsimp only [φ]
                  set w_g := 4 * Real.pi * Real.sqrt ((h₁' : ℝ) * ((k' * l' : ℕ) : ℝ)) /
                    ((c : ℝ) * Real.sqrt ((a * p.j * r₃ : ℕ) : ℝ)) / X_eval
                  have hrew : (4 * Real.pi * Real.sqrt ((h₁' : ℝ) * ((k' * l' : ℕ) : ℝ)) /
                      (((1 * c : ℕ) : ℝ) * Real.sqrt ((a * (p.j * r₃) : ℕ) : ℝ)) / X_eval) = w_g := by
                    dsimp only [w_g]; simp only [one_mul, Nat.mul_assoc]
                  rw [hrew, show (1 - Complex.I * (2 * Real.pi * θ_u : ℂ)) * (Real.log w_g : ℂ) =
                    ((Real.log w_g : ℝ) : ℂ) + (-Complex.I * ((2 * Real.pi * θ_u * Real.log w_g : ℝ) : ℂ)) by push_cast; ring,
                    Complex.exp_add, ← Complex.ofReal_exp]; ring
                have hk_r : (k' : ℝ) / F_orig = ((d * r_k * k' : ℕ) : ℝ) / K_r := by
                  dsimp only [F_orig]; push_cast; field_simp [hKr_pos.ne', (by positivity : (d : ℝ) ≠ 0), (by positivity : (r_k : ℝ) ≠ 0)]
                have hl_r : (l' : ℝ) / M_orig = ((d * r_l * l' : ℕ) : ℝ) / L_r := by
                  dsimp only [M_orig]; push_cast; field_simp [hLr_pos.ne', (by positivity : (d : ℝ) ≠ 0), (by positivity : (r_l : ℝ) ≠ 0)]
                have hexp_all : Complex.exp (2 * ↑Real.pi * Complex.I * (μ : ℂ) * ((Real.log (((d * r_k * r_l * r₃ * c : ℕ) : ℝ) / p.Q₀) : ℝ) : ℂ)) *
                    Complex.exp (2 * ↑Real.pi * Complex.I * (η₁ : ℂ) *
                      ((r₁ + Real.log (((d * r_k * k' : ℕ) : ℝ) / K_r) - Real.log (((d * r_k * r_l * r₃ * c : ℕ) : ℝ) / p.Q₀) : ℝ) : ℂ)) *
                    Complex.exp (2 * ↑Real.pi * Complex.I * (η₂ : ℂ) *
                      ((lv - Real.log ((a : ℝ) / p.A) - r₁ + Real.log (((d * r_l * l' : ℕ) : ℝ) / L_r) -
                        Real.log (((d * r_k * r_l * r₃ * c : ℕ) : ℝ) / p.Q₀) : ℝ) : ℂ)) *
                    Complex.exp (2 * ↑Real.pi * Complex.I * (ξ_rz : ℂ) * ((lv - Real.log ((a : ℝ) / p.A) - r₁ : ℝ) : ℂ)) *
                    Complex.exp (2 * ↑Real.pi * Complex.I * (ξ_D : ℂ) * ((lv - Real.log (((d * r_k * r_l * r₃ * c : ℕ) : ℝ) / p.Q₀) : ℝ) : ℂ)) =
                    ph_rv * Complex.exp (Complex.I * ((θ_a * Real.log ((a : ℝ) / p.A) : ℝ) : ℂ)) *
                      Complex.exp (Complex.I * ((θ_k * Real.log ((k' : ℝ) / F_orig) : ℝ) : ℂ)) *
                      Complex.exp (Complex.I * ((θ_l * Real.log ((l' : ℝ) / M_orig) : ℝ) : ℂ)) *
                      Complex.exp (-Complex.I * ((2 * Real.pi * θ_u * Real.log (4 * Real.pi * Real.sqrt ((h₁' : ℝ) * ((k' * l' : ℕ) : ℝ)) /
                        ((c : ℝ) * Real.sqrt ((a * p.j * r₃ : ℕ) : ℝ)) / X_eval) : ℝ) : ℂ)) := by
                  rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add,
                    ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
                  congr 1
                  rw [hlogq, hk_r, hl_r]
                  dsimp only [ph_rv, θ_a, θ_k, θ_l, θ_u]
                  push_cast; ring
                have hkl_aux : ∀ (m a' : ℕ) (hm : m = c) (ha' : a' = a * p.j * r₃)
                    [NeZero m] (hmc : a'.Coprime m),
                    kloostermanSum m (h₁' : ZMod m)
                      ((↑(ZMod.unitOfCoprime a' hmc)⁻¹ : ZMod m) * ((ε : ZMod m) * ((k' * l' : ℕ) : ZMod m))) =
                    kloostermanSum c (h₁' : ZMod c)
                      ((↑(ZMod.unitOfCoprime (a * p.j * r₃) hcop.1)⁻¹ : ZMod c) * ((ε : ZMod c) * ((k' * l' : ℕ) : ZMod c))) := by
                  intro m a' hm ha' _ hmc; subst hm; subst ha'; rfl
                have hkl_zmod := hkl_aux (1 * c) (a * (p.j * r₃)) (one_mul c) (Nat.mul_assoc _ _ _).symm (hcop_eq.mp hcop).1
                have hq_geom_eq : ∀ z : ℂ, z / ((((1 * c : ℕ) : ℝ) * Real.sqrt ((a * (p.j * r₃) : ℕ) : ℝ) : ℝ) : ℂ) =
                    z * (((c : ℝ) * Real.sqrt ((a * (p.j * r₃) : ℕ) : ℝ)) : ℂ)⁻¹ := fun z => by
                  rw [one_mul, div_eq_mul_inv, Complex.ofReal_mul]
                rw [hΦ_val, hW_val, hφ_val, hq_geom_eq, hkl_zmod]
                dsimp only [W_a]
                have h_nat_a : a * (p.j * r₃) = a * p.j * r₃ := (Nat.mul_assoc _ _ _).symm
                rw [← h_nat_a] at hcoeff hexp_all
                let rk_n := ((d * r_k * k' : ℕ) : ℝ)
                let rl_n := ((d * r_l * l' : ℕ) : ℝ)
                let q_n : ℕ := d * r_k * r_l * r₃ * c
                calc _ = (𝓕 f_wq μ * 𝓕 f_y η₁ * 𝓕 f_z η₂ * 𝓕 f_rz ξ_rz * 𝓕 f_D ξ_D *
                        ((scsSubW ry (Real.exp r₁) * scsCutP p.P (p.A * v' / p.Z₀) : ℝ) : ℂ)) *
                        ((scsDyadW0 ((a : ℝ) / p.A) : ℝ) : ℂ) *
                        ((scsSubW rk (rk_n / K_r) * scsSubW rl (rl_n / L_r) : ℝ) : ℂ) *
                        (((r_k * r_l * d : ℕ) : ℂ) * ((q_n : ℂ) ^ 2)⁻¹ * ((p.A / (a : ℝ) : ℝ) : ℂ)) *
                        ((scsBumpLog 7 (Real.log (4 * Real.pi * Real.sqrt ((h₁' : ℝ) * ((k' * l' : ℕ) : ℝ)) /
                          ((c : ℝ) * Real.sqrt ((a * (p.j * r₃) : ℕ) : ℝ)) / X_eval)) : ℝ) : ℂ) *
                        (Complex.exp (2 * ↑Real.pi * Complex.I * (μ : ℂ) * ((Real.log ((q_n : ℝ) / p.Q₀) : ℝ) : ℂ)) *
                          Complex.exp (2 * ↑Real.pi * Complex.I * (η₁ : ℂ) * ((r₁ + Real.log (rk_n / K_r) - Real.log ((q_n : ℝ) / p.Q₀) : ℝ) : ℂ)) *
                          Complex.exp (2 * ↑Real.pi * Complex.I * (η₂ : ℂ) * ((lv - Real.log ((a : ℝ) / p.A) - r₁ + Real.log (rl_n / L_r) - Real.log ((q_n : ℝ) / p.Q₀) : ℝ) : ℂ)) *
                          Complex.exp (2 * ↑Real.pi * Complex.I * (ξ_rz : ℂ) * ((lv - Real.log ((a : ℝ) / p.A) - r₁ : ℝ) : ℂ)) *
                          Complex.exp (2 * ↑Real.pi * Complex.I * (ξ_D : ℂ) * ((lv - Real.log ((q_n : ℝ) / p.Q₀) : ℝ) : ℂ))) *
                        kloostermanSum c (h₁' : ZMod c)
                          ((↑(ZMod.unitOfCoprime (a * p.j * r₃) hcop.1)⁻¹ : ZMod c) * ((ε : ZMod c) * ((k' * l' : ℕ) : ZMod c))) := by
                      dsimp only [rk_n, rl_n, q_n, lv]; ring
                  _ = _ := by
                      dsimp only [rk_n, rl_n, q_n]
                      rw [hcoeff, hexp_all]; push_cast; ring
              · rw [dif_neg hcop, dif_neg (fun h => hcop (hcop_eq.mpr h)), mul_zero, mul_zero]
            have hsum_kl : (∑ k' ∈ K_filt, ∑ l' ∈ L_filt, ∑ c ∈ C_win (d * r_k * r_l * r₃),
                  G7 (a, k', l', c) (r₁, v', μ, η₁, η₂, ξ_rz, ξ_D)) =
                (𝓕 f_wq μ * 𝓕 f_y η₁ * 𝓕 f_z η₂ * 𝓕 f_rz ξ_rz * 𝓕 f_D ξ_D *
                  ((scsSubW ry (Real.exp r₁) * scsCutP p.P (p.A * v' / p.Z₀) : ℝ) : ℂ) * ph_rv *
                  ((Real.sqrt (p.A * (p.j : ℝ)) / (p.Q₀ * Real.sqrt (r₃ : ℝ)) : ℝ) : ℂ)) *
                W_a a * ∑ k' ∈ Finset.Icc 1 ⌊2 * F'⌋₊, ∑ l' ∈ Finset.Icc 1 ⌊2 * M'⌋₊,
                  Φ (k' : ℝ) * W (l' : ℝ) *
                    BilateralLocal.geom (a * (p.j * r₃)) 1 ε (fun w => φ (Real.log (w / X_eval))) h₁' (k' * l') := by
              rw [Finset.sum_congr rfl fun k' hk' => Finset.sum_congr rfl fun l' hl' => hper_kl k' hk' l' hl']
              simp_rw [← Finset.mul_sum]
              congr 1; rw [hK_rew]
              refine Finset.sum_congr rfl fun k' _ => Finset.sum_congr rfl fun l' _ => ?_
              by_cases hk0 : scsSubW rk (((d * r_k * k' : ℕ) : ℝ) / K_r) = 0
              · have hΦ0 : Φ (k' : ℝ) = 0 := by
                  dsimp only [Φ, scsSubOscW]
                  have hk_r : (k' : ℝ) / F_orig = ((d * r_k * k' : ℕ) : ℝ) / K_r := by
                    dsimp only [F_orig]; push_cast; field_simp [hKr_pos.ne', (by positivity : (d : ℝ) ≠ 0), (by positivity : (r_k : ℝ) ≠ 0)]
                  rw [hk_r, hk0, Complex.ofReal_zero, zero_mul]
                simp [hΦ0]
              · by_cases hl0 : scsSubW rl (((d * r_l * l' : ℕ) : ℝ) / L_r) = 0
                · have hW0 : W (l' : ℝ) = 0 := by
                    dsimp only [W, scsSubOscW]
                    have hl_r : (l' : ℝ) / M_orig = ((d * r_l * l' : ℕ) : ℝ) / L_r := by
                      dsimp only [M_orig]; push_cast; field_simp [hLr_pos.ne', (by positivity : (d : ℝ) ≠ 0), (by positivity : (r_l : ℝ) ≠ 0)]
                    rw [hl_r, hl0, Complex.ofReal_zero, zero_mul]
                  simp [hW0]
                · simp only [hk0, hl0, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
            have hΦ_s : ∀ t ∉ Set.Icc (F' / 2) (2 * F'), Φ t = 0 :=
              (hw rk hF_orig_ge).2.1
            have hW_s : ∀ t ∉ Set.Icc (M' / 2) (2 * M'), W t = 0 :=
              (hw rl hM_orig_ge).2.1
            rw [hsum_kl, scs_prodCoeff_sum_eq hF'_ge1 hM'_ge1 hΦ_s hW_s]; ring
          exact hinner_eq
        rw [hsum_eq_canon, norm_mul]
        -- Apply `scs_canon_bilin_low_osc_le`, `scs_low_osc_Bpa_monotone`, and `hBpa_eval`:
        have hBφ_ge1 : 1 ≤ 1 + 2 * Real.pi * (1 + |θ_u|) := by nlinarith only [Real.pi_gt_three, abs_nonneg θ_u]
        have hθu_le : |θ_u| ≤ 4 * Ξ := by
          dsimp only [θ_u]
          have h1 := abs_sub (μ - η₁ - η₂) ξ_D
          have h2 := abs_sub (μ - η₁) η₂
          have h3 := abs_sub μ η₁
          linarith [abs_le.mpr hμ, abs_le.mpr hη₁, abs_le.mpr hη₂, abs_le.mpr hξD]
        have hθk_le : |θ_k| ≤ 2 * Real.pi * (3 * Ξ) := by
          dsimp only [θ_k]; rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
          have h1 := abs_add_le η₁ ((μ - η₁ - η₂ - ξ_D) / 2)
          have h2 : |(μ - η₁ - η₂ - ξ_D) / 2| ≤ 2 * Ξ := by
            rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
          exact mul_le_mul_of_nonneg_left (by linarith [abs_le.mpr hη₁]) (by positivity)
        have hθl_le : |θ_l| ≤ 2 * Real.pi * (3 * Ξ) := by
          dsimp only [θ_l]; rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
          have h1 := abs_add_le η₂ ((μ - η₁ - η₂ - ξ_D) / 2)
          have h2 : |(μ - η₁ - η₂ - ξ_D) / 2| ≤ 2 * Ξ := by
            rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
          exact mul_le_mul_of_nonneg_left (by linarith [abs_le.mpr hη₂]) (by positivity)
        have hKw_th : ∀ θ : ℝ, |θ| ≤ 2 * Real.pi * (3 * Ξ) →
            C_w * (1 + |θ|) ^ 4 ≤ C_w * (2 * Real.pi * 64) ^ 4 * x ^ (24 * δ₀) := fun θ hθ => by
          have h1 : 1 + |θ| ≤ (2 * Real.pi * 64) * Ξ := by nlinarith only [Real.pi_gt_three, hΞ_ge1, hθ]
          have h2 : (1 + |θ|) ^ 4 ≤ (2 * Real.pi * 64) ^ 4 * x ^ (24 * δ₀) := by
            calc (1 + |θ|) ^ 4 ≤ ((2 * Real.pi * 64) * Ξ) ^ 4 := pow_le_pow_left₀ (by positivity) h1 4
              _ = (2 * Real.pi * 64) ^ 4 * (x ^ (6 * δ₀)) ^ 4 := by dsimp only [Ξ]; rw [mul_pow]
              _ = (2 * Real.pi * 64) ^ 4 * x ^ (24 * δ₀) := by
                  rw [← Real.rpow_natCast (x ^ (6 * δ₀)) 4, ← Real.rpow_mul hx_pos.le]; ring_nf
          exact (mul_le_mul_of_nonneg_left h2 hCw_pos.le).trans_eq (by ring)
        have hKΦ_le := hKw_th θ_k hθk_le
        have hKW_le := hKw_th θ_l hθl_le
        have hBφ_pow : (1 + 2 * Real.pi * (1 + |θ_u|)) ^ (3 + 3 * δ) ≤ (2 * Real.pi * 64) ^ 4 * x ^ (20 * δ₀) := by
          have h1 : 1 + 2 * Real.pi * (1 + |θ_u|) ≤ (2 * Real.pi * 64) * Ξ := by nlinarith only [Real.pi_gt_three, hΞ_ge1, hθu_le]
          have h2 : (1 + 2 * Real.pi * (1 + |θ_u|)) ^ (3 + 3 * δ) ≤ ((2 * Real.pi * 64) * Ξ) ^ (3 + 3 * δ) :=
            Real.rpow_le_rpow (by positivity) h1 (by positivity)
          have h3 : ((2 * Real.pi * 64) * Ξ) ^ (3 + 3 * δ) = (2 * Real.pi * 64) ^ (3 + 3 * δ) * Ξ ^ (3 + 3 * δ) :=
            Real.mul_rpow (by positivity) hΞ_pos.le
          have h4 : (2 * Real.pi * 64) ^ (3 + 3 * δ) ≤ (2 * Real.pi * 64) ^ (4 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith [Real.pi_gt_three]) (by linarith)
          have h5 : Ξ ^ (3 + 3 * δ) ≤ x ^ (20 * δ₀) := by
            dsimp only [Ξ]; rw [← Real.rpow_mul hx_pos.le]
            exact Real.rpow_le_rpow_of_exponent_le hx1 (by nlinarith only [hδ10, hδ₀.le])
          calc _ ≤ (2 * Real.pi * 64) ^ (3 + 3 * δ) * Ξ ^ (3 + 3 * δ) := h2.trans_eq h3
            _ ≤ (2 * Real.pi * 64) ^ (4 : ℝ) * x ^ (20 * δ₀) :=
                mul_le_mul h4 h5 (by positivity) (by positivity)
            _ = (2 * Real.pi * 64) ^ 4 * x ^ (20 * δ₀) := by
                rw [show (2 * Real.pi * 64) ^ (4 : ℝ) = (2 * Real.pi * 64) ^ (4 : ℕ) by exact_mod_cast Real.rpow_natCast _ 4]
        have hφ_supp : Function.support φ ⊆ Set.Icc (-8 : ℝ) 8 := fun u hu => by
          by_contra hnot; apply hu; dsimp only [φ]
          rw [scsBumpLog_eq_zero_of_not_mem (by simpa only [show (-7 - 1 : ℝ) = -8 by norm_num, show (7 + 1 : ℝ) = 8 by norm_num] using hnot),
            Complex.ofReal_zero, zero_mul]
        have hφ_sm : ContDiff ℝ ∞ φ := (Complex.ofRealCLM.contDiff.comp (scsBumpLog_contDiff 7)).mul
          ((contDiff_const.mul Complex.ofRealCLM.contDiff).cexp)
        have hΦ_pr := hw rk (θ := θ_k) hF_orig_ge
        have hW_pr := hw rl (θ := θ_l) hM_orig_ge
        have hcanon := hlo (A_set := A_filt) (m₀ := p.j * r₃) (h₁ := h₁') (A_lo := A_lo) (ε := ε)
          (X := X_eval) (M_wa := 1) (M_φ := M_φ) (B_φ := 1 + 2 * Real.pi * (1 + |θ_u|))
          (F := F') (M := M') (KΦ := C_w * (1 + |θ_k|) ^ 4) (KW := C_w * (1 + |θ_l|) ^ 4)
          (Φ := Φ) (W := W) (φ := φ) (W_a := W_a)
          hε_abs (Nat.mul_pos p.hj_pos hr₃_pos) hh₁'_pos_nat hA_lo_ge1 hX_eval_pos hX_eval_le
          zero_le_one hMφ_pos.le hBφ_ge1 hF'_ge1 hM'_ge1 (by positivity) (by positivity)
          (fun a ha => let h := hA_lo_props.2.2.2 a (Finset.mem_filter.mp ha).1; ⟨h.1, h.2.1⟩)
          (fun a _ => by
            dsimp only [W_a]; rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one,
              Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (scsDyadW0_nonneg _)]
            exact scsDyadW0_le_one _)
          hΦ_pr.1 hΦ_pr.2.1 hΦ_pr.2.2 hW_pr.1 hW_pr.2.1 hW_pr.2.2 hφ_sm hφ_supp
          (fun k hk u hu => hMφ_bd θ_u k hk u hu)
        have hTaux_le : (max 16 (((A_lo * (p.j * r₃) : ℕ) : ℝ) * F' * M')) ^ (12 * δ) ≤
            10 ^ 12 * x ^ (34 * δ) := by
          have hQr_le : ((A_lo * (p.j * r₃) : ℕ) : ℝ) ≤ 64 * x * x ^ (2 / 3 : ℝ) := by
            have h1 : (A_lo : ℝ) * (p.j : ℝ) ≤ 64 * x := by
              have hAj : p.A * (p.j : ℝ) ≤ 16 * x := by
                have h2 := p.hABC_hi
                have hB1 : 1 ≤ p.B := hB_ge1
                have hC1 : 1 ≤ p.C := hC_ge1
                have hg1 : (1 : ℝ) ≤ (p.g : ℝ) := by exact_mod_cast p.hg_pos
                calc p.A * (p.j : ℝ) = (p.A * 1 * 1) * (1 * (p.j : ℝ)) := by ring
                  _ ≤ (p.A * p.B * p.C) * ((p.g * p.j : ℕ) : ℝ) := by
                      push_cast
                      exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hB1 hA_pos.le) hC1 zero_le_one (by positivity))
                        (mul_le_mul_of_nonneg_right hg1 hj_pos.le) (by positivity) (by positivity)
                  _ ≤ (16 * (x / ((p.g * p.j : ℕ) : ℝ))) * ((p.g * p.j : ℕ) : ℝ) :=
                      mul_le_mul_of_nonneg_right h2 (by positivity)
                  _ = 16 * x := by field_simp [(by positivity : ((p.g * p.j : ℕ) : ℝ) ≠ 0)]
              calc (A_lo : ℝ) * (p.j : ℝ) ≤ (4 * p.A) * (p.j : ℝ) := mul_le_mul_of_nonneg_right hA_lo_props.2.2.1 hj_pos.le
                _ = 4 * (p.A * (p.j : ℝ)) := by ring
                _ ≤ 4 * (16 * x) := by linarith
                _ = 64 * x := by ring
            have hr3_le : (r₃ : ℝ) ≤ x ^ (2 / 3 : ℝ) :=
              (Nat.cast_le (α := ℝ).mpr (Nat.le_of_dvd hh₁_pos_nat hr₃_dvd_h₁)).trans
                (hh₁_le_h_top.trans hh_hi)
            push_cast
            calc (A_lo : ℝ) * ((p.j : ℝ) * (r₃ : ℝ)) = ((A_lo : ℝ) * (p.j : ℝ)) * (r₃ : ℝ) := by ring
              _ ≤ (64 * x) * x ^ (2 / 3 : ℝ) := mul_le_mul h1 hr3_le (Nat.cast_nonneg _) (by positivity)
              _ = 64 * x * x ^ (2 / 3 : ℝ) := by ring
          have hKL'_bd : ∀ {X_r Y_r : ℝ} {r_x : ℕ}, 0 < X_r → (5 / 8 : ℝ) ≤ Y_r → 1 ≤ r_x →
              X_r * Y_r / p.Q₀ ≤ 2 * x ^ (5 * δ₀) →
              max 1 (X_r / ((d * r_x : ℕ) : ℝ)) ≤ 52 * x ^ (1 / 2 + 5 * δ₀) := by
            intro X_r Y_r r_x hXr hYr hrx hXY
            have h2 : X_r * Y_r ≤ 2 * p.Q₀ * x ^ (5 * δ₀) := by
              calc X_r * Y_r = (X_r * Y_r / p.Q₀) * p.Q₀ := by field_simp [hQ₀_pos.ne']
                _ ≤ (2 * x ^ (5 * δ₀)) * p.Q₀ := mul_le_mul_of_nonneg_right hXY hQ₀_pos.le
                _ = 2 * p.Q₀ * x ^ (5 * δ₀) := by ring
            have h3 : X_r ≤ (8 / 5 : ℝ) * (X_r * Y_r) := by nlinarith only [hXr, hYr]
            have hXr_le : X_r ≤ (16 / 5 : ℝ) * (8 * Real.sqrt x) * x ^ (5 * δ₀) := by
              nlinarith only [hQ₀_x, h2, h3, hx5d_ge1, hXr]
            have hXo : X_r / ((d * r_x : ℕ) : ℝ) ≤ 26 * x ^ (1 / 2 + 5 * δ₀) := by
              have h1 : X_r / ((d * r_x : ℕ) : ℝ) ≤ X_r :=
                div_le_self hXr.le (by exact_mod_cast Nat.mul_pos hd_pos hrx)
              refine h1.trans (hXr_le.trans ?_)
              calc (16 / 5 : ℝ) * (8 * Real.sqrt x) * x ^ (5 * δ₀)
                  = (128 / 5 : ℝ) * (x ^ ((1 : ℝ) / 2) * x ^ (5 * δ₀)) := by rw [Real.sqrt_eq_rpow]; ring
                _ = (128 / 5 : ℝ) * x ^ (1 / 2 + 5 * δ₀) := by rw [← Real.rpow_add hx_pos]
                _ ≤ 26 * x ^ (1 / 2 + 5 * δ₀) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
            have hx_ge5 : (1 : ℝ) ≤ 52 * x ^ (1 / 2 + 5 * δ₀) := by
              have : (1 : ℝ) ≤ x ^ (1 / 2 + 5 * δ₀) := Real.one_le_rpow hx1 (by positivity)
              linarith only [this]
            have hxp_nn : 0 ≤ x ^ ((1 : ℝ) / 2 + 5 * δ₀) := (Real.rpow_pos_of_pos hx_pos _).le
            exact max_le hx_ge5 (hXo.trans (by linarith only [hxp_nn]))
          have hF'_2K : F' ≤ 52 * x ^ (1 / 2 + 5 * δ₀) := hKL'_bd hKr_pos
            ((by norm_num : (5 / 8 : ℝ) = (5 / 8) * 1).trans_le (mul_le_mul (scsSubCenter_ge ry) hB_ge1 zero_le_one (scsSubCenter_pos _).le))
            hrk_pos hKB_F₀
          have hM'_2L : M' ≤ 52 * x ^ (1 / 2 + 5 * δ₀) := hKL'_bd hLr_pos
            ((by norm_num : (5 / 8 : ℝ) = (5 / 8) * 1).trans_le (mul_le_mul (scsSubCenter_ge rz) hC_ge1 zero_le_one (scsSubCenter_pos _).le))
            hrl_pos hLC_F₀
          have hT_arg : max 16 (((A_lo * (p.j * r₃) : ℕ) : ℝ) * F' * M') ≤ 10 ^ 6 * x ^ ((83 : ℝ) / 30) := by
            have hpow : x * x ^ (2 / 3 : ℝ) * (x ^ (1 / 2 + 5 * δ₀) * x ^ (1 / 2 + 5 * δ₀)) ≤ x ^ ((83 : ℝ) / 30) := by
              rw [← Real.rpow_add hx_pos, show x * x ^ (2 / 3 : ℝ) = x ^ (1 : ℝ) * x ^ (2 / 3 : ℝ) by rw [Real.rpow_one],
                ← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]
              exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hδ₀_le])
            have hprod : ((A_lo * (p.j * r₃) : ℕ) : ℝ) * F' * M' ≤ 10 ^ 6 * x ^ ((83 : ℝ) / 30) := by
              calc ((A_lo * (p.j * r₃) : ℕ) : ℝ) * F' * M'
                  ≤ (64 * x * x ^ (2 / 3 : ℝ)) * (52 * x ^ (1 / 2 + 5 * δ₀)) * (52 * x ^ (1 / 2 + 5 * δ₀)) :=
                    mul_le_mul (mul_le_mul hQr_le hF'_2K (by positivity) (by positivity)) hM'_2L (by positivity) (by positivity)
                _ = 173056 * (x * x ^ (2 / 3 : ℝ) * (x ^ (1 / 2 + 5 * δ₀) * x ^ (1 / 2 + 5 * δ₀))) := by ring
                _ ≤ 10 ^ 6 * x ^ ((83 : ℝ) / 30) :=
                    mul_le_mul (by norm_num) hpow (by positivity) (by positivity)
            exact max_le ((by norm_num : (16 : ℝ) ≤ 10 ^ 6).trans (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hx1 (by norm_num)))) hprod
          calc (max 16 (((A_lo * (p.j * r₃) : ℕ) : ℝ) * F' * M')) ^ (12 * δ)
              ≤ (10 ^ 6 * x ^ ((83 : ℝ) / 30)) ^ (12 * δ) := Real.rpow_le_rpow (by positivity) hT_arg (by positivity)
            _ = (10 ^ 6 : ℝ) ^ (12 * δ) * (x ^ ((83 : ℝ) / 30)) ^ (12 * δ) := Real.mul_rpow (by positivity) (by positivity)
            _ ≤ (10 ^ 6 : ℝ) ^ (2 : ℝ) * x ^ (34 * δ) := by
                have h1 : (10 ^ 6 : ℝ) ^ (12 * δ) ≤ (10 ^ 6 : ℝ) ^ (2 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hδ10])
                have h2 : (x ^ ((83 : ℝ) / 30)) ^ (12 * δ) ≤ x ^ (34 * δ) := by
                  rw [← Real.rpow_mul hx_pos.le]
                  exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hδ.le])
                exact mul_le_mul h1 h2 (by positivity) (by positivity)
            _ = 10 ^ 12 * x ^ (34 * δ) := by
                rw [show (10 ^ 6 : ℝ) ^ (2 : ℝ) = (10 ^ 6 : ℝ) ^ (2 : ℕ) by
                  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]]
                norm_num
        have hQr_pos_c : 0 < Q_r := by dsimp only [Q_r]; exact_mod_cast Nat.mul_pos hA_lo_ge1 p.hj_pos
        have hdmin_pos : 0 < (d : ℝ) * ((min r_k r_l : ℕ) : ℝ) := by
          exact_mod_cast Nat.mul_pos hd_pos (lt_min hrk_pos hrl_pos)
        have hdmin_ge1 : (1 : ℝ) ≤ (d : ℝ) * ((min r_k r_l : ℕ) : ℝ) := by
          exact_mod_cast Nat.mul_pos hd_pos (lt_min hrk_pos hrl_pos)
        have hdiv_bd : ∀ {X_r : ℝ} {r_x : ℕ}, 0 < X_r → (3 / 4 : ℝ) ≤ X_r / ((d * r_x : ℕ) : ℝ) →
            ((min r_k r_l : ℕ) : ℝ) ≤ (r_x : ℝ) →
            max 1 (X_r / ((d * r_x : ℕ) : ℝ)) ≤ (2 * X_r) / ((d : ℝ) * ((min r_k r_l : ℕ) : ℝ)) := by
          intro X_r r_x hXr h34 hmin
          have h1 : X_r / ((d * r_x : ℕ) : ℝ) ≤ (2 * X_r) / ((d : ℝ) * ((min r_k r_l : ℕ) : ℝ)) := by
            refine div_le_div₀ (by linarith) (by linarith) hdmin_pos ?_
            exact (mul_le_mul_of_nonneg_left hmin (Nat.cast_nonneg _)).trans_eq (Nat.cast_mul _ _).symm
          have h2 : (1 : ℝ) ≤ (2 * X_r) / ((d : ℝ) * ((min r_k r_l : ℕ) : ℝ)) := by
            calc (1 : ℝ) ≤ (4 / 3 : ℝ) * (X_r / ((d * r_x : ℕ) : ℝ)) := by linarith only [h34]
              _ = ((4 / 3 : ℝ) * X_r) / ((d * r_x : ℕ) : ℝ) := by rw [← mul_div_assoc]
              _ ≤ (2 * X_r) / ((d : ℝ) * ((min r_k r_l : ℕ) : ℝ)) := by
                  refine div_le_div₀ (by linarith) (by linarith) hdmin_pos ?_
                  exact (mul_le_mul_of_nonneg_left hmin (Nat.cast_nonneg _)).trans_eq (Nat.cast_mul _ _).symm
          exact max_le h2 h1
        have hBpa_mono := scs_low_osc_Bpa_monotone hδ hδ10
          (Q_r := Q_r) (h₁ := (h₁ : ℝ)) (F := F_tot) (M := M_tot) (X := X_eval) (A_c := 4 * p.A)
          (r₃ := (r₃ : ℝ)) (h₁' := (h₁' : ℝ)) (F' := F') (M' := M') (A_c' := (A_filt.card : ℝ))
          (d_eff := (d : ℝ) * ((min r_k r_l : ℕ) : ℝ))
          hQr_pos_c hh₁_pos.le hF_tot_ge hM_tot_ge hX_eval_pos (by linarith only [hA_pos])
          (by exact_mod_cast hr₃_pos) (by positivity) (by exact_mod_cast Nat.div_le_self h₁ (r_k * r_l * r₃))
          hdmin_ge1 (by positivity) (by positivity)
          (hdiv_bd hKr_pos hF_orig_ge (by exact_mod_cast min_le_left r_k r_l))
          (hdiv_bd hLr_pos hM_orig_ge (by exact_mod_cast min_le_right r_k r_l))
          (Nat.cast_nonneg _)
          (by have hsub : A_filt ⊆ Finset.Icc 1 ⌊2 * p.A⌋₊ := fun a ha => by
                have ha0 := hA_lo_props.2.2.2 a (Finset.mem_filter.mp ha).1
                exact Finset.mem_Icc.mpr ⟨ha0.2.2.1, ha0.2.2.2.1⟩
              have hc : (A_filt.card : ℝ) ≤ (⌊2 * p.A⌋₊ : ℝ) := by exact_mod_cast (Finset.card_le_card hsub).trans (by simp)
              exact hc.trans ((Nat.floor_le (by linarith only [hA_pos])).trans (by linarith only [hA_pos])))
        have hmin_le : ∀ {x_a x_b : ℝ}, min x_a x_b ≤ x_b := fun {x_a x_b} => min_le_right x_a x_b
        have hdeff_inv : (1 : ℝ) / ((d : ℝ) * ((min r_k r_l : ℕ) : ℝ)) ≤ 1 / (d : ℝ) := by
          have hm1 : (1 : ℝ) ≤ ((min r_k r_l : ℕ) : ℝ) := by exact_mod_cast le_min hrk_pos hrl_pos
          exact one_div_le_one_div_of_le (by positivity) (le_mul_of_one_le_right (Nat.cast_nonneg _) hm1)
        have hsc1 : ‖((scsSubW ry (Real.exp r₁) * scsCutP p.P (p.A * v' / p.Z₀) : ℝ) : ℂ)‖ ≤ 1 := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (scsSubW_nonneg _ _) (scsCutP_nonneg _ _))]
          exact mul_le_one₀ (scsSubW_le_one _ _) (scsCutP_nonneg _ _) (scsCutP_le_one _ _)
        have hph1 : ‖ph_rv‖ = 1 := by
          dsimp only [ph_rv]; rw [show 2 * ↑Real.pi * Complex.I * _ =
            ((2 * Real.pi * (η₁ * r₁ + η₂ * (lv - r₁) + ξ_rz * (lv - r₁) + ξ_D * lv) : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I]
        have hpref_pos : 0 ≤ Real.sqrt (p.A * (p.j : ℝ)) / (p.Q₀ * Real.sqrt (r₃ : ℝ)) := by positivity
        have hcanon' : (Real.sqrt (p.A * (p.j : ℝ)) / (p.Q₀ * Real.sqrt (r₃ : ℝ))) * ‖scsCanonBilin A_filt (p.j * r₃) 1 h₁' ε X_eval Φ W F' M' W_a φ‖ ≤
            (10 ^ 16 * C_lo * M_φ * C_w ^ 2 * C_ev * (1 + 1 / δ) *
              (2 * Real.pi * 64) ^ 20 / (p.B * p.C)) *
              ((1 : ℝ) / (d : ℝ)) * x ^ ((8 : ℝ) / 9 + 55 * δ + 130 * δ₀) := by
          have hQr_rew : ((A_lo * (p.j * r₃) : ℕ) : ℝ) = Q_r * (r₃ : ℝ) := by dsimp only [Q_r]; push_cast; ring
          have hcanon_b := mul_le_mul_of_nonneg_left (hcanon.trans (mul_le_mul_of_nonneg_left hmin_le (by positivity))) hpref_pos
          have hpref_fact : C_lo * 1 * M_φ * (C_w * (1 + |θ_k|) ^ 4) * (C_w * (1 + |θ_l|) ^ 4) *
              (1 + |Real.log X_eval|) * (1 + 2 * Real.pi * (1 + |θ_u|)) ^ (3 + 3 * δ) *
              (max 16 (((A_lo * (p.j * r₃) : ℕ) : ℝ) * F' * M')) ^ (12 * δ) ≤
              C_lo * M_φ * C_w ^ 2 * (2 * (1 + 1 / δ)) * 10 ^ 12 * (2 * Real.pi * 64) ^ 20 *
                x ^ (35 * δ + 68 * δ₀) := by
            have hpi_le : (2 * Real.pi * 64) ^ 12 ≤ (2 * Real.pi * 64) ^ 20 :=
              pow_le_pow_right₀ (by linarith [Real.pi_gt_three]) (by norm_num)
            have hx_p : x ^ (24 * δ₀) * x ^ (24 * δ₀) * x ^ δ * x ^ (20 * δ₀) * x ^ (34 * δ) =
                x ^ (35 * δ + 68 * δ₀) := by
              rw [← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]
              congr 1; ring
            have h1 := mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul
              (mul_le_mul_of_nonneg_left hKΦ_le (by positivity : 0 ≤ C_lo * 1 * M_φ))
              hKW_le (by positivity) (by positivity)) hlogX_bd (by positivity) (by positivity))
              hBφ_pow (by positivity) (by positivity)) hTaux_le (by positivity) (by positivity)
            refine h1.trans ?_
            rw [show C_lo * 1 * M_φ * (C_w * (2 * Real.pi * 64) ^ 4 * x ^ (24 * δ₀)) *
                (C_w * (2 * Real.pi * 64) ^ 4 * x ^ (24 * δ₀)) * (2 * (1 + 1 / δ) * x ^ δ) *
                ((2 * Real.pi * 64) ^ 4 * x ^ (20 * δ₀)) * (10 ^ 12 * x ^ (34 * δ)) =
              C_lo * M_φ * C_w ^ 2 * (2 * (1 + 1 / δ)) * 10 ^ 12 * (2 * Real.pi * 64) ^ 12 *
                (x ^ (24 * δ₀) * x ^ (24 * δ₀) * x ^ δ * x ^ (20 * δ₀) * x ^ (34 * δ)) by ring, hx_p]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpi_le (by positivity)) (by positivity)
          have h_bpa_nn : ∀ (P_n Q_w Y_L A_c h_v F_v M_v Q_v X_v : ℝ), 0 ≤ X_v → 0 ≤ A_c →
              0 ≤ Real.sqrt P_n * X_v * A_c * Real.sqrt (1 + h_v / Q_v) * Real.sqrt (F_v * M_v) +
                Real.sqrt P_n * Real.sqrt (A_c + (P_n * h_v) ^ ((1 : ℝ) / 2 + δ)) * Real.sqrt (A_c * (F_v * M_v)) +
                Real.sqrt (A_c + (Y_L * P_n * h_v) ^ ((1 : ℝ) / 2 + δ)) * Real.sqrt (Q_w * F_v * M_v) := by
            intro P_n Q_w Y_L A_c h_v F_v M_v Q_v X_v hXv hAc
            exact add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hXv) hAc)
              (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)) (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _)
              (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
          have hite_le : ∀ (t1 t2 t3 : ℝ), 0 ≤ t1 → (if ε = 1 then t1 else 0) + t2 + t3 ≤ t1 + t2 + t3 := by
            intro t1 t2 t3 ht1; split_ifs <;> linarith
          have hpref_lhs_nn : 0 ≤ C_lo * 1 * M_φ * (C_w * (1 + |θ_k|) ^ 4) * (C_w * (1 + |θ_l|) ^ 4) *
              (1 + |Real.log X_eval|) * (1 + 2 * Real.pi * (1 + |θ_u|)) ^ (3 + 3 * δ) *
              (max 16 (((A_lo * (p.j * r₃) : ℕ) : ℝ) * F' * M')) ^ (12 * δ) := by positivity
          have hcanon_b' := hcanon_b.trans (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hite_le _ _ _
              (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hX_eval_pos.le)
                (Nat.cast_nonneg _)) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))) hpref_lhs_nn) hpref_pos)
          have hmono := hBpa_mono
          rw [← hQr_rew] at hmono
          have hBpa_1 := hmono.trans (mul_le_mul_of_nonneg_right hdeff_inv
            (h_bpa_nn _ _ _ _ _ _ _ _ _ hX_eval_pos.le (by linarith only [hA_pos])))
          have hBpa_2 := mul_le_mul_of_nonneg_left hBpa_1 (div_nonneg (Real.sqrt_nonneg (p.A * (p.j : ℝ))) hQ₀_pos.le)
          have hBpa_3 := mul_le_mul_of_nonneg_left hBpa_eval
            (div_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg d)) (mul_pos hB_pos hC_pos).le)
          have hBpa_eq1 : ∀ b : ℝ, Real.sqrt (p.A * (p.j : ℝ)) / (p.Q₀ * Real.sqrt (r₃ : ℝ)) * b =
              Real.sqrt (p.A * (p.j : ℝ)) / p.Q₀ * (1 / Real.sqrt (r₃ : ℝ) * b) := fun b => by ring
          have hBpa_eq : ∀ b : ℝ, Real.sqrt (p.A * (p.j : ℝ)) / p.Q₀ * (1 / (d : ℝ) * b) =
              1 / (d : ℝ) / (p.B * p.C) * (Real.sqrt (p.A * (p.j : ℝ)) / p.Q₀ * p.B * p.C * b) := fun b => by
            field_simp [hB_pos.ne', hC_pos.ne']
          have hBpa_eq2 : ∀ r : ℝ, 1 / (d : ℝ) / (p.B * p.C) * (C_ev * r) =
              C_ev / (p.B * p.C) * (1 / (d : ℝ)) * r := fun r => by ring
          rw [← hBpa_eq1, hBpa_eq] at hBpa_2
          rw [hBpa_eq2] at hBpa_3
          have hBpa_rw := hBpa_2.trans hBpa_3
          have hcanon_eq : ∀ a1 a2 a3 : ℝ, a1 * (a2 * a3) = a2 * (a1 * a3) := fun _ _ _ => by ring
          have hcanon_3 := (hcanon_b'.trans_eq (hcanon_eq _ _ _)).trans
            (mul_le_mul hpref_fact hBpa_rw
              (mul_nonneg hpref_pos (h_bpa_nn _ _ _ _ _ _ _ _ _ hX_eval_pos.le (Nat.cast_nonneg _)))
              (by positivity))
          have hx_comb : x ^ (35 * δ + 68 * δ₀) * x ^ ((8 : ℝ) / 9 + 20 * δ + 60 * δ₀) ≤
              x ^ ((8 : ℝ) / 9 + 55 * δ + 130 * δ₀) := by
            rw [← Real.rpow_add hx_pos]
            exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [hδ₀.le])
          have hnum : (2 : ℝ) * 10 ^ 12 ≤ 10 ^ 16 := by norm_num
          have h_fin : (C_lo * M_φ * C_w ^ 2 * (2 * (1 + 1 / δ)) * 10 ^ 12 * (2 * Real.pi * 64) ^ 20 *
                x ^ (35 * δ + 68 * δ₀)) *
              ((C_ev / (p.B * p.C)) * ((1 : ℝ) / (d : ℝ)) * x ^ ((8 : ℝ) / 9 + 20 * δ + 60 * δ₀)) ≤
              (10 ^ 16 * C_lo * M_φ * C_w ^ 2 * C_ev * (1 + 1 / δ) *
                (2 * Real.pi * 64) ^ 20 / (p.B * p.C)) * ((1 : ℝ) / (d : ℝ)) *
                x ^ ((8 : ℝ) / 9 + 55 * δ + 130 * δ₀) := by
            calc _ = (2 * 10 ^ 12) * C_lo * M_φ * C_w ^ 2 * C_ev * (1 + 1 / δ) *
                    (2 * Real.pi * 64) ^ 20 / (p.B * p.C) * ((1 : ℝ) / (d : ℝ)) *
                    (x ^ (35 * δ + 68 * δ₀) * x ^ ((8 : ℝ) / 9 + 20 * δ + 60 * δ₀)) := by ring
              _ ≤ (10 ^ 16 * C_lo * M_φ * C_w ^ 2 * C_ev * (1 + 1 / δ) *
                    (2 * Real.pi * 64) ^ 20 / (p.B * p.C)) * ((1 : ℝ) / (d : ℝ)) *
                    x ^ ((8 : ℝ) / 9 + 55 * δ + 130 * δ₀) :=
                  mul_le_mul (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hnum hClo_pos.le)
                      hMφ_pos.le) (by positivity)) hCev_pos.le) (by positivity)) (by positivity))
                    (by positivity)) (by positivity)) hx_comb (by positivity) (by positivity)
          exact hcanon_3.trans h_fin
        have hstep1 : ‖𝓕 f_wq μ * 𝓕 f_y η₁ * 𝓕 f_z η₂ * 𝓕 f_rz ξ_rz * 𝓕 f_D ξ_D *
              ((scsSubW ry (Real.exp r₁) * scsCutP p.P (p.A * v' / p.Z₀) : ℝ) : ℂ) * ph_rv *
              ((Real.sqrt (p.A * (p.j : ℝ)) / (p.Q₀ * Real.sqrt (r₃ : ℝ)) : ℝ) : ℂ)‖ *
            ‖scsCanonBilin A_filt (p.j * r₃) 1 h₁' ε X_eval Φ W F' M' W_a φ‖ ≤
            (‖𝓕 f_wq μ‖ * ‖𝓕 f_y η₁‖ * ‖𝓕 f_z η₂‖ * ‖𝓕 f_rz ξ_rz‖ * ‖𝓕 f_D ξ_D‖) *
              ((Real.sqrt (p.A * (p.j : ℝ)) / (p.Q₀ * Real.sqrt (r₃ : ℝ))) *
                ‖scsCanonBilin A_filt (p.j * r₃) 1 h₁' ε X_eval Φ W F' M' W_a φ‖) := by
          simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hpref_pos, hph1, mul_one]
          have hsc_m : |scsSubW ry (Real.exp r₁)| * |scsCutP p.P (p.A * v' / p.Z₀)| ≤ 1 := by
            rw [abs_of_nonneg (scsSubW_nonneg _ _), abs_of_nonneg (scsCutP_nonneg _ _)]
            exact mul_le_one₀ (scsSubW_le_one _ _) (scsCutP_nonneg _ _) (scsCutP_le_one _ _)
          have h1 := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hsc_m
              (by positivity : 0 ≤ ‖𝓕 f_wq μ‖ * ‖𝓕 f_y η₁‖ * ‖𝓕 f_z η₂‖ * ‖𝓕 f_rz ξ_rz‖ * ‖𝓕 f_D ξ_D‖))
            (by positivity : 0 ≤ Real.sqrt (p.A * (p.j : ℝ)) / (p.Q₀ * Real.sqrt (r₃ : ℝ)) *
              ‖scsCanonBilin A_filt (p.j * r₃) 1 h₁' ε X_eval Φ W F' M' W_a φ‖)
          simpa only [mul_one, mul_assoc] using h1
        exact hstep1.trans (mul_le_mul_of_nonneg_left hcanon' (by positivity))
      -- Integrate `hpt_bd` over `(r₁, v', μ, η₁, η₂, ξ_rz, ξ_D)`!
      rw [hterm_7d]
      set C_pt : ℝ := (10 ^ 16 * C_lo * M_φ * C_w ^ 2 * C_ev * (1 + 1 / δ) *
        (2 * Real.pi * 64) ^ 20 / (p.B * p.C)) *
        ((1 : ℝ) / (d : ℝ)) * x ^ ((8 : ℝ) / 9 + 55 * δ + 130 * δ₀)
      have hC_pt_nn : 0 ≤ C_pt := by positivity
      have hsum_cont : Continuous (fun pt : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ => ∑ p_idx ∈ S_aklc, G7 p_idx pt) :=
        continuous_finset_sum_low S_aklc hG7_cont
      have h5_bd : ∀ r₁ v' : ℝ,
          ‖∫ μ in (-Ξ)..Ξ, ∫ η₁ in (-Ξ)..Ξ, ∫ η₂ in (-Ξ)..Ξ, ∫ ξ_rz in (-Ξ)..Ξ, ∫ ξ_D in (-Ξ)..Ξ,
              ∑ p_idx ∈ S_aklc, G7 p_idx (r₁, v', μ, η₁, η₂, ξ_rz, ξ_D)‖ ≤
            (∫ ξ : ℝ, ‖𝓕 f_wq ξ‖) * (∫ ξ : ℝ, ‖𝓕 f_y ξ‖) * (∫ ξ : ℝ, ‖𝓕 f_z ξ‖) *
              (∫ ξ : ℝ, ‖𝓕 f_rz ξ‖) * (∫ ξ : ℝ, ‖𝓕 f_D ξ‖) * C_pt := fun r₁ v' => by
        have hH_c : Continuous (fun q : ℝ × ℝ × ℝ × ℝ × ℝ =>
            ∑ p_idx ∈ S_aklc, G7 p_idx (r₁, v', q.1, q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2)) :=
          hsum_cont.comp ((continuous_const (y := r₁)).prodMk ((continuous_const (y := v')).prodMk continuous_id))
        have h5 := norm_five_intervalIntegrals_le (by linarith : -Ξ ≤ Ξ)
          hf_wq_cont.norm (hosc_c α_y).norm (hosc_c α_z).norm hrz_c.norm hD_c.norm
          (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
          (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) hC_pt_nn hH_c
          (fun μ η₁ η₂ ξ_rz ξ_D hμ hη₁ hη₂ hξrz hξD => hpt_bd r₁ v' μ η₁ η₂ ξ_rz ξ_D hμ hη₁ hη₂ hξrz hξD)
        have hL1_sub : ∀ (f : ℝ → ℂ) (hf_int : Integrable (𝓕 f)),
            (∫ ξ in (-Ξ)..Ξ, ‖𝓕 f ξ‖) ≤ ∫ ξ : ℝ, ‖𝓕 f ξ‖ := fun f hf_int => by
          rw [intervalIntegral.integral_of_le (by linarith)]
          exact setIntegral_le_integral hf_int.norm (Eventually.of_forall fun _ => norm_nonneg _)
        have hnn : ∀ f : ℝ → ℂ, 0 ≤ ∫ ξ in (-Ξ)..Ξ, ‖𝓕 f ξ‖ := fun f => by
          rw [intervalIntegral.integral_of_le (by linarith)]; exact integral_nonneg fun _ => norm_nonneg _
        refine h5.trans (mul_le_mul_of_nonneg_right ?_ hC_pt_nn)
        exact mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul (hL1_sub f_wq hwq_int) (hL1_sub f_y hy_int)
          (hnn _) (by positivity)) (hL1_sub f_z hz_int) (hnn _) (by positivity))
          (hL1_sub f_rz hrz_int) (hnn _) (by positivity)) (hL1_sub f_D hD_int) (hnn _) (by positivity)
      set B_5 := (∫ ξ : ℝ, ‖𝓕 f_wq ξ‖) * (∫ ξ : ℝ, ‖𝓕 f_y ξ‖) * (∫ ξ : ℝ, ‖𝓕 f_z ξ‖) *
        (∫ ξ : ℝ, ‖𝓕 f_rz ξ‖) * (∫ ξ : ℝ, ‖𝓕 f_D ξ‖) * C_pt
      have hB5_le : B_5 ≤ C_four * (1 + 2 * Real.pi * 64) ^ 4 * x ^ (20 * δ₀) * C_pt :=
        mul_le_mul_of_nonneg_right hM_prod hC_pt_nn
      have hr1_bd : ∀ r₁ : ℝ, ‖∫ v' in V_lo..V_hi, ∫ μ in (-Ξ)..Ξ, ∫ η₁ in (-Ξ)..Ξ,
            ∫ η₂ in (-Ξ)..Ξ, ∫ ξ_rz in (-Ξ)..Ξ, ∫ ξ_D in (-Ξ)..Ξ,
              ∑ p_idx ∈ S_aklc, G7 p_idx (r₁, v', μ, η₁, η₂, ξ_rz, ξ_D)‖ ≤
          (10 * p.B * p.C) * B_5 := fun r₁ => by
        have hlen : |V_hi - V_lo| ≤ 10 * p.B * p.C := by
          rw [abs_of_nonneg (by linarith [hV_le])]
          dsimp only [V_hi, V_lo, B_r, C_r]
          have hs1 := scsSubCenter_le ry; have hs2 := scsSubCenter_le rz
          have h1 : (scsSubCenter ry * scsSubCenter rz) ≤ (8 / 5 : ℝ) ^ 2 := by
            calc scsSubCenter ry * scsSubCenter rz ≤ (8 / 5 : ℝ) * (8 / 5 : ℝ) :=
                  mul_le_mul hs1 hs2 (scsSubCenter_pos rz).le (by norm_num)
              _ = (8 / 5 : ℝ) ^ 2 := by ring
          calc _ = (15 / 4 : ℝ) * (scsSubCenter ry * scsSubCenter rz) * (p.B * p.C) := by ring
            _ ≤ (15 / 4 : ℝ) * (8 / 5 : ℝ) ^ 2 * (p.B * p.C) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num)) (by positivity)
            _ ≤ 10 * p.B * p.C := by
                have hBC_nn : 0 ≤ p.B * p.C := mul_nonneg hB_pos.le hC_pos.le
                nlinarith only [hBC_nn]
        refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := B_5) fun v' _ => h5_bd r₁ v').trans ?_
        rw [mul_comm B_5]
        exact mul_le_mul_of_nonneg_right hlen (by positivity)
      have htot_r1 : ‖∫ r₁ in (-1 / 2 : ℝ)..(1 / 2), ∫ v' in V_lo..V_hi,
            ∫ μ in (-Ξ)..Ξ, ∫ η₁ in (-Ξ)..Ξ, ∫ η₂ in (-Ξ)..Ξ, ∫ ξ_rz in (-Ξ)..Ξ, ∫ ξ_D in (-Ξ)..Ξ,
              ∑ p_idx ∈ S_aklc, G7 p_idx (r₁, v', μ, η₁, η₂, ξ_rz, ξ_D)‖ ≤
          (10 * p.B * p.C) * B_5 := by
        refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := (10 * p.B * p.C) * B_5)
          fun r₁ _ => hr1_bd r₁).trans ?_
        norm_num
      refine htot_r1.trans ?_
      have hx_20 : x ^ (20 * δ₀) * x ^ ((8 : ℝ) / 9 + 55 * δ + 130 * δ₀) =
          x ^ ((8 : ℝ) / 9 + 55 * δ + 150 * δ₀) := by
        rw [← Real.rpow_add hx_pos]; congr 1; ring
      calc (10 * p.B * p.C) * B_5
          ≤ (10 * p.B * p.C) * (C_four * (1 + 2 * Real.pi * 64) ^ 4 * x ^ (20 * δ₀) * C_pt) :=
            mul_le_mul_of_nonneg_left hB5_le (by positivity)
        _ = (10 ^ 17 * C_lo * M_φ * C_w ^ 2 * C_ev * (1 + 1 / δ) *
              (1 + 2 * Real.pi * 64) ^ 4 * C_four * (2 * Real.pi * 64) ^ 20) *
              ((p.B * p.C) / (p.B * p.C)) *
              ((1 : ℝ) / (d : ℝ)) * (x ^ (20 * δ₀) * x ^ ((8 : ℝ) / 9 + 55 * δ + 130 * δ₀)) := by
            dsimp only [C_pt]; ring
        _ ≤ (10 ^ 19 * C_lo * M_φ * C_w ^ 2 * C_ev * (1 + 1 / δ) *
              (1 + 2 * Real.pi * 64) ^ 4 * C_four * (2 * Real.pi * 64) ^ 20) *
              ((1 : ℝ) / (d : ℝ)) * x ^ ((8 : ℝ) / 9 + 55 * δ + 150 * δ₀) := by
            rw [div_self (mul_pos hB_pos hC_pos).ne', mul_one, hx_20]
            have h19 : (10 ^ 17 : ℝ) ≤ 10 ^ 19 := by norm_num
            have hfac : 0 ≤ C_lo * M_φ * C_w ^ 2 * C_ev * (1 + 1 / δ) *
                (1 + 2 * Real.pi * 64) ^ 4 * C_four * (2 * Real.pi * 64) ^ 20 *
                ((1 : ℝ) / (d : ℝ)) * x ^ ((8 : ℝ) / 9 + 55 * δ + 150 * δ₀) := by positivity
            calc _ = 10 ^ 17 * (C_lo * M_φ * C_w ^ 2 * C_ev * (1 + 1 / δ) *
                    (1 + 2 * Real.pi * 64) ^ 4 * C_four * (2 * Real.pi * 64) ^ 20 *
                    ((1 : ℝ) / (d : ℝ)) * x ^ ((8 : ℝ) / 9 + 55 * δ + 150 * δ₀)) := by ring
              _ ≤ 10 ^ 19 * _ := mul_le_mul_of_nonneg_right h19 hfac
              _ = _ := by ring
    -- Sum `hd_bound` over `(j_a, r₃, r_k, r_l, d)` cleanly!
    refine (scs_norm_sum5_le _ _ _ _ _ _).trans ?_
    calc ∑ j_a ∈ Finset.range 3, ∑ r₃ ∈ R3_set, ∑ r_k ∈ Rk_set r₃, ∑ r_l ∈ Rl_set r₃ r_k,
          ∑ d ∈ D_set r_k r_l r₃,
            ‖((ArithmeticFunction.moebius r_k * ArithmeticFunction.moebius r_l : ℤ) : ℂ) * term_d_trunc j_a r₃ r_k r_l d‖
        ≤ ∑ j_a ∈ Finset.range 3, ∑ r₃ ∈ R3_set, ∑ r_k ∈ Rk_set r₃, ∑ r_l ∈ Rl_set r₃ r_k,
            ∑ d ∈ D_set r_k r_l r₃, ‖term_d_trunc j_a r₃ r_k r_l d‖ := by
          refine Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
            Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => ?_
          rw [norm_mul]
          refine (mul_le_mul ?_ le_rfl (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
          push_cast; rw [norm_mul]; exact mul_le_one₀ (hmoeb_bd _) (norm_nonneg _) (hmoeb_bd _)
      _ ≤ _ := by
          set C_sum : ℝ := 10 ^ 19 * C_lo * M_φ * C_w ^ 2 * C_ev * (1 + 1 / δ) *
            (1 + 2 * Real.pi * 64) ^ 4 * C_four * (2 * Real.pi * 64) ^ 20
          have hC_sum_nn : 0 ≤ C_sum := by positivity
          have hd_sum_bd : ∀ r_k r_l r₃ : ℕ,
              (∑ d ∈ D_set r_k r_l r₃, (1 : ℝ) / (d : ℝ)) ≤ 104 * (1 + 1 / δ) * x ^ δ := fun r_k r_l r₃ => by
            have hsub : D_set r_k r_l r₃ ⊆ Finset.Icc 1 ⌊2 * K⌋₊ := Finset.filter_subset _ _
            have h1 : (∑ d ∈ D_set r_k r_l r₃, (1 : ℝ) / (d : ℝ)) ≤ ∑ d ∈ Finset.Icc 1 ⌊2 * K⌋₊, (1 : ℝ) / (d : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
            have h2 := sum_inv_Icc_le_one_add_log ⌊2 * K⌋₊
            have hmax : max 1 (⌊2 * K⌋₊ : ℝ) ≤ 104 * x := max_le (by linarith) hK_fl_le
            have hlog_le : 1 + Real.log (max 1 (⌊2 * K⌋₊ : ℝ)) ≤ 1 + Real.log (104 * x) := by
              linarith [Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hmax]
            have h3 := one_add_log_le_rpow (by linarith : (1 : ℝ) ≤ 104 * x) hδ
            have h104 : (104 : ℝ) ^ δ ≤ 104 :=
              (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [hδ10])).trans_eq (Real.rpow_one 104)
            calc _ ≤ 1 + Real.log (104 * x) := h1.trans (h2.trans hlog_le)
              _ ≤ (1 + 1 / δ) * (104 * x) ^ δ := h3
              _ = (1 + 1 / δ) * ((104 : ℝ) ^ δ * x ^ δ) := by rw [Real.mul_rpow (by norm_num) hx_pos.le]
              _ ≤ (1 + 1 / δ) * (104 * x ^ δ) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h104 (by positivity)) (by positivity)
              _ = 104 * (1 + 1 / δ) * x ^ δ := by ring
          have hR3_d : (R3_set.card : ℝ) ≤ C_d * x ^ δ := by
            have h1 : (R3_set.card : ℝ) ≤ (R.divisors.card : ℝ) := by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
            have hR_x : (R : ℝ) ≤ x := (Nat.cast_le (α := ℝ).mpr (Nat.le_of_dvd hh₁_pos_nat hR_dvd_h₁)).trans
              (hh₁_le_h_top.trans
                (hh_hi.trans ((Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)).trans_eq (Real.rpow_one x))))
            exact h1.trans ((hCd R hR_pos).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hR_x hδ.le) hCd_pos.le))
          have hR_div_d : ∀ r₃ : ℕ, (((R / r₃).divisors.card : ℝ) ≤ C_d * x ^ δ) := fun r₃ => by
            by_cases h0 : R / r₃ = 0
            · simp [h0]; positivity
            · have hR_x : ((R / r₃ : ℕ) : ℝ) ≤ x := (Nat.cast_le (α := ℝ).mpr ((Nat.div_le_self R r₃).trans (Nat.le_of_dvd hh₁_pos_nat hR_dvd_h₁))).trans
                (hh₁_le_h_top.trans (hh_hi.trans ((Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)).trans_eq (Real.rpow_one x))))
              exact (hCd (R / r₃) (Nat.pos_of_ne_zero h0)).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hR_x hδ.le) hCd_pos.le)
          have hRk_d : ∀ r₃, ((Rk_set r₃).card : ℝ) ≤ C_d * x ^ δ := fun r₃ => by
            have h1 : ((Rk_set r₃).card : ℝ) ≤ ((R / r₃).divisors.card : ℝ) := by
              exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
            exact h1.trans (hR_div_d r₃)
          have hRl_d : ∀ r₃ r_k, ((Rl_set r₃ r_k).card : ℝ) ≤ C_d * x ^ δ := fun r₃ r_k => by
            have h1 : ((Rl_set r₃ r_k).card : ℝ) ≤ ((R / r₃).divisors.card : ℝ) := by
              exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
            exact h1.trans (hR_div_d r₃)
          calc _ ≤ ∑ j_a ∈ Finset.range 3, ∑ r₃ ∈ R3_set, ∑ r_k ∈ Rk_set r₃, ∑ r_l ∈ Rl_set r₃ r_k,
                ∑ d ∈ D_set r_k r_l r₃, C_sum * ((1 : ℝ) / (d : ℝ)) * x ^ ((8 : ℝ) / 9 + 55 * δ + 150 * δ₀) := by
                refine Finset.sum_le_sum fun j_a hj_a => Finset.sum_le_sum fun r₃ hr₃ =>
                  Finset.sum_le_sum fun r_k hrk => Finset.sum_le_sum fun r_l hrl =>
                  Finset.sum_le_sum fun d hd => hd_bound j_a hj_a r₃ hr₃ r_k hrk r_l hrl d hd
            _ ≤ ∑ _j_a ∈ Finset.range 3, ∑ _r₃ ∈ R3_set, ∑ _r_k ∈ Rk_set _r₃, ∑ _r_l ∈ Rl_set _r₃ _r_k,
                  C_sum * (104 * (1 + 1 / δ) * x ^ δ) * x ^ ((8 : ℝ) / 9 + 55 * δ + 150 * δ₀) := by
                refine Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun r₃ _ =>
                  Finset.sum_le_sum fun r_k _ => Finset.sum_le_sum fun r_l _ => ?_
                simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
                exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hd_sum_bd r_k r_l r₃) hC_sum_nn) (by positivity)
            _ ≤ 3 * (C_d * x ^ δ) * (C_d * x ^ δ) * (C_d * x ^ δ) *
                  (C_sum * (104 * (1 + 1 / δ) * x ^ δ) * x ^ ((8 : ℝ) / 9 + 55 * δ + 150 * δ₀)) := by
                set B_d : ℝ := C_sum * (104 * (1 + 1 / δ) * x ^ δ) * x ^ ((8 : ℝ) / 9 + 55 * δ + 150 * δ₀)
                have hB_nn : 0 ≤ B_d := by positivity
                calc ∑ _j_a ∈ Finset.range 3, ∑ _r₃ ∈ R3_set, ∑ _r_k ∈ Rk_set _r₃, ∑ _r_l ∈ Rl_set _r₃ _r_k, B_d
                    ≤ ∑ _j_a ∈ Finset.range 3, ∑ r₃ ∈ R3_set, ∑ _r_k ∈ Rk_set r₃, (C_d * x ^ δ) * B_d := by
                        refine Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun r₃ _ => Finset.sum_le_sum fun r_k _ => ?_
                        rw [Finset.sum_const, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (hRl_d r₃ r_k) hB_nn
                  _ ≤ ∑ _j_a ∈ Finset.range 3, ∑ r₃ ∈ R3_set, (C_d * x ^ δ) * ((C_d * x ^ δ) * B_d) := by
                        refine Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun r₃ _ => ?_
                        rw [Finset.sum_const, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (hRk_d r₃) (by positivity)
                  _ ≤ ∑ _j_a ∈ Finset.range 3, (C_d * x ^ δ) * ((C_d * x ^ δ) * ((C_d * x ^ δ) * B_d)) := by
                        refine Finset.sum_le_sum fun _ _ => ?_
                        rw [Finset.sum_const, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hR3_d (by positivity)
                  _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; norm_num; ring
            _ ≤ C_main_tot * x ^ ((8 : ℝ) / 9 + 60 * δ + 150 * δ₀) := by
                have hx_p : x ^ δ * x ^ δ * x ^ δ * x ^ δ * x ^ ((8 : ℝ) / 9 + 55 * δ + 150 * δ₀) ≤
                    x ^ ((8 : ℝ) / 9 + 60 * δ + 150 * δ₀) := by
                  rw [← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]
                  exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [hδ.le])
                calc _ = 312 * 10 ^ 19 * C_lo * M_φ * C_w ^ 2 * C_ev * C_d ^ 3 * (1 + 1 / δ) ^ 2 *
                        (1 + 2 * Real.pi * 64) ^ 4 * C_four * (2 * Real.pi * 64) ^ 20 *
                        (x ^ δ * x ^ δ * x ^ δ * x ^ δ * x ^ ((8 : ℝ) / 9 + 55 * δ + 150 * δ₀)) := by
                      dsimp only [C_sum]; ring
                  _ ≤ C_main_tot * x ^ ((8 : ℝ) / 9 + 60 * δ + 150 * δ₀) := by
                      dsimp only [C_main_tot]
                      exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                        (mul_le_mul_of_nonneg_right (by norm_num : (312 * 10 ^ 19 : ℝ) ≤ 10 ^ 24)
                          hClo_pos.le) hMφ_pos.le) (by positivity)) hCev_pos.le) (by positivity)) (by positivity))
                        (by positivity)) (by positivity)) (by positivity)) hx_p (by positivity) (by positivity)
  -- Combine `htail_core` and `hmain_tot`!
  have htail_tot := htail_core p hx_ge18 hh hh_hi hK hL hsk hsl hF₀
  have htri : ‖scsShellSum x p K L sk sl ry rz rk rl‖ ≤
      ‖scsShellSum x p K L sk sl ry rz rk rl -
          scsLowMainSum x p K L sk sl ry rz rk rl (x ^ (6 * δ₀)) X_eval‖ +
      ‖scsLowMainSum x p K L sk sl ry rz rk rl (x ^ (6 * δ₀)) X_eval‖ := by
    have h1 := norm_add_le
      (scsShellSum x p K L sk sl ry rz rk rl - scsLowMainSum x p K L sk sl ry rz rk rl (x ^ (6 * δ₀)) X_eval)
      (scsLowMainSum x p K L sk sl ry rz rk rl (x ^ (6 * δ₀)) X_eval)
    simpa only [sub_add_cancel] using h1
  have hmain_eq : scsLowMainSum x p K L sk sl ry rz rk rl (x ^ (6 * δ₀)) X_eval =
      ∑ j_a ∈ Finset.range 3, ∑ r₃ ∈ R3_set, ∑ r_k ∈ Rk_set r₃, ∑ r_l ∈ Rl_set r₃ r_k,
        ∑ d ∈ D_set r_k r_l r₃,
          ((ArithmeticFunction.moebius r_k * ArithmeticFunction.moebius r_l : ℤ) : ℂ) * term_d_trunc j_a r₃ r_k r_l d := rfl
  have hmain_tot' : ‖scsLowMainSum x p K L sk sl ry rz rk rl (x ^ (6 * δ₀)) X_eval‖ ≤
      C_main_tot * x ^ ((8 : ℝ) / 9 + 60 * δ + 150 * δ₀) := by rw [hmain_eq]; exact hmain_tot
  have hx_pow_le : x ^ ((8 : ℝ) / 9) ≤ x ^ ((8 : ℝ) / 9 + 60 * δ + 150 * δ₀) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [hδ.le, hδ₀.le])
  calc ‖scsShellSum x p K L sk sl ry rz rk rl‖
      ≤ C_tail_tot * x ^ ((8 : ℝ) / 9) + C_main_tot * x ^ ((8 : ℝ) / 9 + 60 * δ + 150 * δ₀) :=
        htri.trans (add_le_add htail_tot hmain_tot')
    _ ≤ C_tail_tot * x ^ ((8 : ℝ) / 9 + 60 * δ + 150 * δ₀) +
        C_main_tot * x ^ ((8 : ℝ) / 9 + 60 * δ + 150 * δ₀) :=
        (add_le_add (mul_le_mul_of_nonneg_left hx_pow_le (by positivity)) le_rfl)
    _ ≤ (C_tail_tot + C_main_tot + 1) * x ^ ((8 : ℝ) / 9 + 60 * δ + 150 * δ₀) := by
        linarith [Real.rpow_pos_of_pos hx_pos ((8 : ℝ) / 9 + 60 * δ + 150 * δ₀)]

end Bfi47Scs



