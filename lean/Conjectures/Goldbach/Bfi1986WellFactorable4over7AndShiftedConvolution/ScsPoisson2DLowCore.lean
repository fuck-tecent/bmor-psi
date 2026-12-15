import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.ScsPoisson2DFourier14

/-!
Part 2 (`τ₃ * d` shifted convolution at `x^(8/9 + ε)`, `1 ≤ h ≤ x^(2/3)`):
Low-Oscillation Shell Core & Tail Truncation (`ScsPoisson2DLowCore`).

Exports `scsLowTermDTrunc`, `scsLowMainSum`, `scsLow_fourier_cont`, and `scsLow_tail_le`.
-/

noncomputable section

namespace Bfi47Scs

open Complex Finset Filter MeasureTheory Set
open scoped FourierTransform BigOperators ContDiff Topology
open Goldbach.Dyadic2k.HighModulus
open Goldbach.Dyadic2k.HighModulus.BilateralLocal

noncomputable def scsLowTermDTrunc (x : ℝ) {h : ℕ} (p : ScsSmoothBoxParams x h)
    (K L : ℝ) (sk sl : ℤ) (ry rz rk rl : Fin 3) (Ξ X_eval : ℝ)
    (j_a r₃ r_k r_l d : ℕ) : ℂ :=
  let B_r : ℝ := scsSubCenter ry * p.B
  let C_r : ℝ := scsSubCenter rz * p.C
  let K_r : ℝ := scsSubCenter rk * K
  let L_r : ℝ := scsSubCenter rl * L
  let V_lo : ℝ := (1 / 4 : ℝ) * B_r * C_r
  let V_hi : ℝ := 4 * B_r * C_r
  let α_y : ℝ := -2 * Real.pi * (sk : ℝ) * (K_r * B_r / p.Q₀)
  let α_z : ℝ := -2 * Real.pi * (sl : ℝ) * (L_r * C_r / p.Q₀)
  let t_D : ℝ := Real.log (2 * (p.j : ℝ) * p.A * B_r * C_r / (p.Q₀ * Real.sqrt x))
  let f_wq : ℝ → ℂ := scsWqLog p.α_q
  let f_y : ℝ → ℂ := scsBumpLog14Osc α_y
  let f_z : ℝ → ℂ := scsBumpLog14Osc α_z
  let f_rz : ℝ → ℂ := scsSubWLog14 rz
  let f_D : ℝ → ℂ := if p.isSum2 then scsStepSep14 t_D else scsBumpLog14Osc 0
  let ε : ℤ := -(sk * sl)
  let Q_hi : ℕ := ⌊Real.exp 9 * p.Q₀⌋₊ + ⌊2 * p.Q₀⌋₊ + 1
  let C_win := fun q_pre : ℕ => (Finset.Icc 1 Q_hi).filter (fun c =>
    Real.exp (-9) ≤ ((q_pre * c : ℕ) : ℝ) / p.Q₀ ∧ ((q_pre * c : ℕ) : ℝ) / p.Q₀ ≤ Real.exp 9)
  let F' : ℝ := max 1 (K_r / ((d * r_k : ℕ) : ℝ))
  let M' : ℝ := max 1 (L_r / ((d * r_l : ℕ) : ℝ))
  let A_filt := (scsADyadSlice p.A j_a).filter (fun a : ℕ => scsDyadW0 ((a : ℝ) / p.A) ≠ 0 ∧ a.Coprime (r₃ * r_k * r_l * d))
  let K_filt := (Finset.Icc 1 ⌊2 * F'⌋₊).filter (fun k' => scsSubW rk (((d * r_k * k' : ℕ) : ℝ) / K_r) ≠ 0)
  let L_filt := (Finset.Icc 1 ⌊2 * M'⌋₊).filter (fun l' => scsSubW rl (((d * r_l * l' : ℕ) : ℝ) / L_r) ≠ 0)
  ((r_k * r_l * d : ℕ) : ℂ) *
    ∑ a ∈ A_filt, ((scsDyadW0 ((a : ℝ) / p.A) : ℝ) : ℂ) *
      ∑ k' ∈ K_filt, ∑ l' ∈ L_filt,
        ((scsSubW rk (((d * r_k * k' : ℕ) : ℝ) / K_r) *
          scsSubW rl (((d * r_l * l' : ℕ) : ℝ) / L_r) : ℝ) : ℂ) *
        ∑ c ∈ (C_win (d * r_k * r_l * r₃)).filter (fun c => (a * p.j * r₃).Coprime c),
          let q' := d * r_k * r_l * r₃ * c
          let h₁' := p.h₁ / (r_k * r_l * r₃)
          let q_geom : ℝ := (c : ℝ) * Real.sqrt ((a * p.j * r₃ : ℕ) : ℝ)
          let w_geom : ℝ := 4 * Real.pi * Real.sqrt ((h₁' : ℝ) * ((k' * l' : ℕ) : ℝ)) / q_geom
          (∫ μ in (-Ξ)..Ξ, 𝓕 f_wq μ * Complex.exp (2 * ↑Real.pi * Complex.I * (μ : ℂ) * ((Real.log ((q' : ℝ) / p.Q₀) : ℝ) : ℂ))) *
          ((q' : ℂ) ^ 2)⁻¹ * ((scsBumpLog 7 (Real.log (w_geom / X_eval)) : ℝ) : ℂ) *
          ((p.A / (a : ℝ) : ℝ) : ℂ) *
          (∫ r₁ in (-1 / 2 : ℝ)..(1 / 2), ∫ v' in V_lo..V_hi,
            ((scsSubW ry (Real.exp r₁) * scsCutP p.P (p.A * v' / p.Z₀) : ℝ) : ℂ) *
            (∫ η₁ in (-Ξ)..Ξ, 𝓕 f_y η₁ * Complex.exp (2 * ↑Real.pi * Complex.I * (η₁ : ℂ) *
              ((r₁ + Real.log (((d * r_k * k' : ℕ) : ℝ) / K_r) - Real.log ((q' : ℝ) / p.Q₀) : ℝ) : ℂ))) *
            (∫ η₂ in (-Ξ)..Ξ, 𝓕 f_z η₂ * Complex.exp (2 * ↑Real.pi * Complex.I * (η₂ : ℂ) *
              ((Real.log (v' / (B_r * C_r)) - Real.log ((a : ℝ) / p.A) - r₁ +
                Real.log (((d * r_l * l' : ℕ) : ℝ) / L_r) - Real.log ((q' : ℝ) / p.Q₀) : ℝ) : ℂ))) *
            (∫ ξ_rz in (-Ξ)..Ξ, 𝓕 f_rz ξ_rz * Complex.exp (2 * ↑Real.pi * Complex.I * (ξ_rz : ℂ) *
              ((Real.log (v' / (B_r * C_r)) - Real.log ((a : ℝ) / p.A) - r₁ : ℝ) : ℂ))) *
            (∫ ξ_D in (-Ξ)..Ξ, 𝓕 f_D ξ_D * Complex.exp (2 * ↑Real.pi * Complex.I * (ξ_D : ℂ) *
              ((Real.log (v' / (B_r * C_r)) - Real.log ((q' : ℝ) / p.Q₀) : ℝ) : ℂ)))) *
          if hc : (a * p.j * r₃).Coprime c ∧ c ≠ 0 then
            have : NeZero c := ⟨hc.2⟩
            kloostermanSum c (h₁' : ZMod c)
              ((↑(ZMod.unitOfCoprime (a * p.j * r₃) hc.1)⁻¹ : ZMod c) * ((ε : ZMod c) * ((k' * l' : ℕ) : ZMod c)))
          else 0

noncomputable def scsLowMainSum (x : ℝ) {h : ℕ} (p : ScsSmoothBoxParams x h)
    (K L : ℝ) (sk sl : ℤ) (ry rz rk rl : Fin 3) (Ξ X_eval : ℝ) : ℂ :=
  let R : ℕ := ∏ pr ∈ p.h₁.primeFactors, pr
  let K_r : ℝ := scsSubCenter rk * K
  let L_r : ℝ := scsSubCenter rl * L
  let R3_set := R.divisors.filter (fun r₃ => r₃.Coprime p.j)
  let Rk_set := fun r₃ : ℕ => (R / r₃).divisors.filter (fun r_k => r_k.Coprime p.j)
  let Rl_set := fun r₃ r_k : ℕ => (R / r₃).divisors.filter (fun r_l => r_l.Coprime p.j ∧ r_k * r_l ∣ p.h₁ / r₃)
  let D_set := fun r_k r_l r₃ : ℕ => (Finset.Icc 1 ⌊2 * K⌋₊).filter (fun d =>
    d.Coprime (p.j * r₃) ∧ ((d * r_k : ℕ) : ℝ) ≤ 4 / 3 * K_r ∧ ((d * r_l : ℕ) : ℝ) ≤ 4 / 3 * L_r)
  ∑ j_a ∈ Finset.range 3, ∑ r₃ ∈ R3_set, ∑ r_k ∈ Rk_set r₃, ∑ r_l ∈ Rl_set r₃ r_k,
    ∑ d ∈ D_set r_k r_l r₃,
      ((ArithmeticFunction.moebius r_k * ArithmeticFunction.moebius r_l : ℤ) : ℂ) *
        scsLowTermDTrunc x p K L sk sl ry rz rk rl Ξ X_eval j_a r₃ r_k r_l d

theorem scsLow_fourier_cont {x : ℝ} {h : ℕ} (p : ScsSmoothBoxParams x h) (rz : Fin 3) (t_D : ℝ) :
    Continuous (𝓕 (scsWqLog p.α_q)) ∧
    (∀ α : ℝ, Continuous (𝓕 (scsBumpLog14Osc α))) ∧
    Continuous (𝓕 (scsSubWLog14 rz)) ∧
    Continuous (𝓕 (if p.isSum2 then scsStepSep14 t_D else scsBumpLog14Osc 0)) := by
  have h_int_f : ∀ (f : ℝ → ℂ), Continuous f → (∀ w ∉ Set.Icc (-15 : ℝ) 15, f w = 0) →
      Continuous (𝓕 f) := fun f hf_c hf_s =>
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂
      (hf_c.integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact isCompact_Icc
        fun w hw => by by_contra hnot; exact hw (hf_s w hnot)))
  have hf_wq_cont : Continuous (𝓕 (scsWqLog p.α_q)) := h_int_f (scsWqLog p.α_q)
    (Complex.continuous_ofReal.comp ((scsDyadW0_contDiff.continuous.comp Real.continuous_exp).mul
      (scsHypW_contDiff.continuous.comp (continuous_const.mul Real.continuous_exp))))
    fun s hs => by
      dsimp only [scsWqLog]
      by_contra hnz
      have hexp_mem : Real.exp s ∈ Set.Icc (1 / 2 : ℝ) 2 := by
        by_contra hnot; simp only [Set.mem_Icc, not_and_or, not_le] at hnot
        rcases hnot with hlo | hhi
        · apply hnz; rw [scsDyadW0_zero_of_le_half hlo.le, zero_mul, Complex.ofReal_zero]
        · apply hnz; rw [scsDyadW0_zero_of_two_le hhi.le, zero_mul, Complex.ofReal_zero]
      have hs_mem : |s| ≤ 3 / 4 := by
        simpa [Real.log_exp] using abs_log_le_of_mem_dyad hexp_mem
      exact hs ⟨by linarith [(abs_le.mp hs_mem).1], by linarith [(abs_le.mp hs_mem).2]⟩
  have hosc_c : ∀ α : ℝ, Continuous (𝓕 (scsBumpLog14Osc α)) := fun α => h_int_f _
    ((Complex.continuous_ofReal.comp ((scsBumpLog_contDiff 14).continuous)).mul
      (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_const.mul Real.continuous_exp)))))
    fun w hw => by
      dsimp only [scsBumpLog14Osc]
      rw [scsBumpLog_eq_zero_of_not_mem (fun h => hw ⟨by linarith [h.1], by linarith [h.2]⟩),
        Complex.ofReal_zero, zero_mul]
  have hrz_c : Continuous (𝓕 (scsSubWLog14 rz)) := h_int_f _
    (Complex.continuous_ofReal.comp (((scsBumpLog_contDiff 14).continuous).mul
      ((scsSubW_contDiff rz).continuous.comp Real.continuous_exp)))
    fun w hw => by
      dsimp only [scsSubWLog14]
      rw [scsBumpLog_eq_zero_of_not_mem (fun h => hw ⟨by linarith [h.1], by linarith [h.2]⟩),
        zero_mul, Complex.ofReal_zero]
  have hD_c : Continuous (𝓕 (if p.isSum2 then scsStepSep14 t_D else scsBumpLog14Osc 0)) := by
    by_cases hsum : p.isSum2
    · simp only [hsum, ↓reduceIte]
      exact h_int_f _ (Complex.continuous_ofReal.comp (((scsBumpLog_contDiff 14).continuous).mul
        (scsExpStep_contDiff.continuous.comp (continuous_const.add continuous_id))))
        fun w hw => by
          dsimp only [scsStepSep14]
          rw [scsBumpLog_eq_zero_of_not_mem (fun h => hw ⟨by linarith [h.1], by linarith [h.2]⟩),
            zero_mul, Complex.ofReal_zero]
    · simp only [hsum, Bool.false_eq_true, ↓reduceIte]; exact hosc_c 0
  exact ⟨hf_wq_cont, hosc_c, hrz_c, hD_c⟩

lemma scs_norm_sum5_le {α₁ α₂ α₃ α₄ α₅ : Type*}
    (s₁ : Finset α₁) (s₂ : α₁ → Finset α₂) (s₃ : α₁ → α₂ → Finset α₃)
    (s₄ : α₁ → α₂ → α₃ → Finset α₄) (s₅ : α₁ → α₂ → α₃ → α₄ → Finset α₅)
    (f : α₁ → α₂ → α₃ → α₄ → α₅ → ℂ) :
    ‖∑ a ∈ s₁, ∑ b ∈ s₂ a, ∑ c ∈ s₃ a b, ∑ d ∈ s₄ a b c, ∑ e ∈ s₅ a b c d, f a b c d e‖ ≤
      ∑ a ∈ s₁, ∑ b ∈ s₂ a, ∑ c ∈ s₃ a b, ∑ d ∈ s₄ a b c, ∑ e ∈ s₅ a b c d, ‖f a b c d e‖ :=
  (norm_sum_le _ _).trans <| Finset.sum_le_sum fun _ _ =>
  (norm_sum_le _ _).trans <| Finset.sum_le_sum fun _ _ =>
  (norm_sum_le _ _).trans <| Finset.sum_le_sum fun _ _ =>
  (norm_sum_le _ _).trans <| Finset.sum_le_sum fun _ _ => norm_sum_le _ _

lemma scs_norm_sum4_le {α₁ α₂ α₃ α₄ : Type*}
    (s₁ : Finset α₁) (s₂ : α₁ → Finset α₂) (s₃ : α₁ → α₂ → Finset α₃)
    (s₄ : α₁ → α₂ → α₃ → Finset α₄) (f : α₁ → α₂ → α₃ → α₄ → ℂ) :
    ‖∑ a ∈ s₁, ∑ b ∈ s₂ a, ∑ c ∈ s₃ a b, ∑ d ∈ s₄ a b c, f a b c d‖ ≤
      ∑ a ∈ s₁, ∑ b ∈ s₂ a, ∑ c ∈ s₃ a b, ∑ d ∈ s₄ a b c, ‖f a b c d‖ :=
  (norm_sum_le _ _).trans <| Finset.sum_le_sum fun _ _ =>
  (norm_sum_le _ _).trans <| Finset.sum_le_sum fun _ _ =>
  (norm_sum_le _ _).trans <| Finset.sum_le_sum fun _ _ => norm_sum_le _ _

set_option maxHeartbeats 12800000 in
/-- **Low-Oscillation Shell Core Tail Bound**:
bounds `‖scsShellSum - scsLowMainSum‖ ≤ C_tail_tot * x ^ (8 / 9)`
whenever `F₀ = max (K_r * B_r / p.Q₀) (L_r * C_r / p.Q₀) ≤ 2 * x ^ (5 * δ₀)`. -/
theorem scsLow_tail_le {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hδ₀_le : δ₀ ≤ 1 / 100) :
    ∃ C_tail_tot : ℝ, 0 < C_tail_tot ∧
      ∀ {x : ℝ} {h : ℕ} (p : ScsSmoothBoxParams x h) {K L : ℝ} {sk sl : ℤ} {ry rz rk rl : Fin 3},
        2 ^ 18 ≤ x → 1 ≤ h → (h : ℝ) ≤ x ^ ((2 : ℝ) / 3) →
        1 ≤ K → 1 ≤ L → |sk| = 1 → |sl| = 1 →
        let B_r := scsSubCenter ry * p.B
        let C_r := scsSubCenter rz * p.C
        let K_r := scsSubCenter rk * K
        let L_r := scsSubCenter rl * L
        let F₀ := max (K_r * B_r / p.Q₀) (L_r * C_r / p.Q₀)
        let X_eval := 2 * Real.pi * Real.sqrt ((2 * K_r) * (2 * L_r) * (p.h₁ : ℝ) / (p.A * (p.j : ℝ))) / p.Q₀
        F₀ ≤ 2 * x ^ (5 * δ₀) →
        ‖scsShellSum x p K L sk sl ry rz rk rl -
          scsLowMainSum x p K L sk sl ry rz rk rl (x ^ (6 * δ₀)) X_eval‖ ≤ C_tail_tot * x ^ ((8 : ℝ) / 9) := by
  let k_tail : ℕ := Nat.ceil (15 / δ₀) + 2
  have hk_tail_ge2 : 2 ≤ k_tail := by omega
  obtain ⟨C_log, hClog_pos, _, _, hlog_wq⟩ := scs_log_fourier_uniform k_tail hk_tail_ge2
  obtain ⟨C_step14, hCstep14_pos, hstep14_props⟩ := scsStepSep14_fourier_uniform k_tail hk_tail_ge2
  obtain ⟨C_sub14, hCsub14_pos, hsub14_props⟩ := scsSubWLog14_fourier_uniform k_tail hk_tail_ge2
  obtain ⟨C_osc14, hCosc14_pos, hosc14_props⟩ := scsBumpLog14Osc_fourier_uniform k_tail hk_tail_ge2
  set C_D14 : ℝ := max C_step14 C_osc14
  set C_four : ℝ := max 1 C_log * max 1 C_sub14 * (max 1 C_osc14) ^ 2 * max 1 C_D14
  set C_tail_tot : ℝ := 10 ^ 25 * C_four * (1 + 2 * Real.pi * 64) ^ (k_tail + 4)
  refine ⟨C_tail_tot, by positivity, ?_⟩
  intro x h p K L sk sl ry rz rk rl hx_ge18 hh hh_hi hK hL hsk hsl B_r C_r K_r L_r F₀ X_eval_arg hF₀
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
  have hh₁_pos : (0 : ℝ) < (p.h₁ : ℝ) := by exact_mod_cast hh₁_pos_nat
  have hgh₁ : (p.g : ℝ) * (p.h₁ : ℝ) = (h : ℝ) := by exact_mod_cast Nat.mul_div_cancel' p.hg_dvd
  have hh₁_le_h_top : (p.h₁ : ℝ) ≤ (h : ℝ) := by
    exact_mod_cast Nat.le_of_dvd hh ⟨p.g, by rw [mul_comm]; exact (Nat.mul_div_cancel' p.hg_dvd).symm⟩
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
  have hK_52 : K ≤ 52 * x := by
    have hBr_ge : (5 / 8 : ℝ) ≤ B_r :=
      (by norm_num : (5 / 8 : ℝ) = (5 / 8) * 1).trans_le (mul_le_mul (scsSubCenter_ge ry) hB_ge1 zero_le_one (scsSubCenter_pos ry).le)
    have hKr_le : K_r ≤ (16 / 5 : ℝ) * p.Q₀ * x ^ (5 * δ₀) := by
      have h1 : K_r ≤ (8 / 5 : ℝ) * (K_r * B_r) := by nlinarith
      have h2 : K_r * B_r ≤ 2 * p.Q₀ * x ^ (5 * δ₀) := by
        calc K_r * B_r = (K_r * B_r / p.Q₀) * p.Q₀ := by field_simp [hQ₀_pos.ne']
          _ ≤ (2 * x ^ (5 * δ₀)) * p.Q₀ := mul_le_mul_of_nonneg_right hKB_F₀ hQ₀_pos.le
          _ = 2 * p.Q₀ * x ^ (5 * δ₀) := by ring
      linarith
    have hK_le : K ≤ (8 / 5 : ℝ) * K_r := by nlinarith [scsSubCenter_ge rk, hK]
    have hx_half : Real.sqrt x * x ^ (5 * δ₀) ≤ x := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx_pos]
      have hexp : (1 : ℝ) / 2 + 5 * δ₀ ≤ 1 := by linarith [hδ₀_le]
      exact (Real.rpow_le_rpow_of_exponent_le hx1 hexp).trans_eq (Real.rpow_one x)
    have hKr_x : K_r ≤ (16 / 5 : ℝ) * 8 * (Real.sqrt x * x ^ (5 * δ₀)) := by
      have h0 : 0 ≤ (16 / 5 : ℝ) * x ^ (5 * δ₀) := by positivity
      calc K_r ≤ (16 / 5 : ℝ) * p.Q₀ * x ^ (5 * δ₀) := hKr_le
        _ = ((16 / 5 : ℝ) * x ^ (5 * δ₀)) * p.Q₀ := by ring
        _ ≤ ((16 / 5 : ℝ) * x ^ (5 * δ₀)) * (8 * Real.sqrt x) := mul_le_mul_of_nonneg_left hQ₀_x h0
        _ = (16 / 5 : ℝ) * 8 * (Real.sqrt x * x ^ (5 * δ₀)) := by ring
    linarith [hK_le, hKr_x, hx_half]
  have hL_52 : L ≤ 52 * x := by
    have hCr_ge : (5 / 8 : ℝ) ≤ C_r :=
      (by norm_num : (5 / 8 : ℝ) = (5 / 8) * 1).trans_le (mul_le_mul (scsSubCenter_ge rz) hC_ge1 zero_le_one (scsSubCenter_pos rz).le)
    have hLr_le : L_r ≤ (16 / 5 : ℝ) * p.Q₀ * x ^ (5 * δ₀) := by
      have h1 : L_r ≤ (8 / 5 : ℝ) * (L_r * C_r) := by nlinarith
      have h2 : L_r * C_r ≤ 2 * p.Q₀ * x ^ (5 * δ₀) := by
        calc L_r * C_r = (L_r * C_r / p.Q₀) * p.Q₀ := by field_simp [hQ₀_pos.ne']
          _ ≤ (2 * x ^ (5 * δ₀)) * p.Q₀ := mul_le_mul_of_nonneg_right hLC_F₀ hQ₀_pos.le
          _ = 2 * p.Q₀ * x ^ (5 * δ₀) := by ring
      linarith
    have hL_le : L ≤ (8 / 5 : ℝ) * L_r := by nlinarith [scsSubCenter_ge rl, hL]
    have hx_half : Real.sqrt x * x ^ (5 * δ₀) ≤ x := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx_pos]
      have hexp : (1 : ℝ) / 2 + 5 * δ₀ ≤ 1 := by linarith [hδ₀_le]
      exact (Real.rpow_le_rpow_of_exponent_le hx1 hexp).trans_eq (Real.rpow_one x)
    have hLr_x : L_r ≤ (16 / 5 : ℝ) * 8 * (Real.sqrt x * x ^ (5 * δ₀)) := by
      have h0 : 0 ≤ (16 / 5 : ℝ) * x ^ (5 * δ₀) := by positivity
      calc L_r ≤ (16 / 5 : ℝ) * p.Q₀ * x ^ (5 * δ₀) := hLr_le
        _ = ((16 / 5 : ℝ) * x ^ (5 * δ₀)) * p.Q₀ := by ring
        _ ≤ ((16 / 5 : ℝ) * x ^ (5 * δ₀)) * (8 * Real.sqrt x) := mul_le_mul_of_nonneg_left hQ₀_x h0
        _ = (16 / 5 : ℝ) * 8 * (Real.sqrt x * x ^ (5 * δ₀)) := by ring
    linarith [hL_le, hLr_x, hx_half]
  rw [scsShellSum_selberg_eq p ry rz rk rl hh hK hL hsk hsl]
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
  let Ξ : ℝ := x ^ (6 * δ₀)
  have hΞ_ge1 : 1 ≤ Ξ := Real.one_le_rpow hx1 (by positivity)
  have hΞ_pos : 0 < Ξ := by linarith
  let Q_hi : ℕ := ⌊Real.exp 9 * p.Q₀⌋₊ + ⌊2 * p.Q₀⌋₊ + 1
  have hQ_hi_lt : (Q_hi : ℝ) ≤ 10 ^ 6 * Real.sqrt x := by
    have hfl1 : (⌊Real.exp 9 * p.Q₀⌋₊ : ℝ) ≤ Real.exp 9 * p.Q₀ := Nat.floor_le (by positivity)
    have hfl2 : (⌊2 * p.Q₀⌋₊ : ℝ) ≤ 2 * p.Q₀ := Nat.floor_le (by positivity)
    have hexp9 : Real.exp 9 ≤ 20000 := by
      have : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
      have h9 : Real.exp 9 = Real.exp 1 ^ 9 := by rw [← Real.exp_nat_mul]; ring_nf
      rw [h9]; exact (pow_le_pow_left₀ (Real.exp_pos 1).le this.le 9).trans (by norm_num)
    have h1 : (Q_hi : ℝ) ≤ 20002 * p.Q₀ + 1 := by
      dsimp only [Q_hi]; push_cast; linarith [mul_le_mul_of_nonneg_left hexp9 hQ₀_pos.le]
    have hx_sqrt1 : 1 ≤ Real.sqrt x := Real.one_le_sqrt.mpr hx1
    nlinarith [hQ₀_x, hx_sqrt1]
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
    nlinarith [hKB_F₀, Real.pi_pos]
  have hαz_bd : |α_z| ≤ 4 * Real.pi * x ^ (5 * δ₀) := by
    dsimp only [α_z]
    rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos Real.pi_pos, show |(sl : ℝ)| = 1 by exact_mod_cast hsl, mul_one,
      abs_of_nonneg (div_nonneg (mul_nonneg hLr_pos.le hCr_pos.le) hQ₀_pos.le)]
    nlinarith [hLC_F₀, Real.pi_pos]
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
  -- Helper: split full vs truncated Fourier integral & bound the difference!
  have htrunc_sub : ∀ (f : ℝ → ℂ) (hf_int : Integrable (𝓕 f)) (w : ℝ),
      ‖(∫ ξ : ℝ, 𝓕 f ξ * Complex.exp (2 * ↑Real.pi * Complex.I * (ξ : ℂ) * (w : ℂ))) -
        ∫ ξ in (-Ξ)..Ξ, 𝓕 f ξ * Complex.exp (2 * ↑Real.pi * Complex.I * (ξ : ℂ) * (w : ℂ))‖ ≤
        ∫ ξ in {ξ : ℝ | Ξ < |ξ|}, ‖𝓕 f ξ‖ := fun f hf_int w => by
    let g : ℝ → ℂ := fun ξ => 𝓕 f ξ * Complex.exp (2 * ↑Real.pi * Complex.I * (ξ : ℂ) * (w : ℂ))
    have hg_norm : ∀ ξ : ℝ, ‖g ξ‖ = ‖𝓕 f ξ‖ := fun ξ => by
      dsimp only [g]
      have hexp_n : ‖Complex.exp (2 * ↑Real.pi * Complex.I * (ξ : ℂ) * (w : ℂ))‖ = 1 := by
        rw [show (2 * ↑Real.pi * Complex.I * (ξ : ℂ) * (w : ℂ)) =
          ((2 * Real.pi * ξ * w : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
      rw [norm_mul, hexp_n, mul_one]
    have hg_int : Integrable g := by
      have hce : Continuous (fun ξ : ℝ => Complex.exp (2 * ↑Real.pi * Complex.I * (ξ : ℂ) * (w : ℂ))) :=
        Complex.continuous_exp.comp (((continuous_const.mul (Complex.continuous_ofReal.comp continuous_id)).mul continuous_const))
      refine hf_int.norm.mono' ?_ (Eventually.of_forall fun ξ => by rw [hg_norm])
      exact hf_int.aestronglyMeasurable.mul hce.aestronglyMeasurable
    have hcomp_eq : (Set.Icc (-Ξ) Ξ)ᶜ = {ξ : ℝ | Ξ < |ξ|} := by
      ext ξ; simp only [Set.mem_compl_iff, Set.mem_Icc, Set.mem_setOf_eq, not_and_or, not_le, lt_abs]
      constructor <;> intro h <;> rcases h with h | h <;> [right; left; right; left] <;> linarith
    have hsplit := MeasureTheory.integral_add_compl (measurableSet_Icc : MeasurableSet (Set.Icc (-Ξ) Ξ)) hg_int
    have htr_eq : (∫ ξ in (-Ξ)..Ξ, g ξ) = ∫ ξ in Set.Icc (-Ξ) Ξ, g ξ := by
      rw [intervalIntegral.integral_of_le (by linarith), MeasureTheory.integral_Icc_eq_integral_Ioc]
    rw [htr_eq, ← hsplit, add_sub_cancel_left, hcomp_eq]
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    exact integral_congr_ae (Eventually.of_forall fun ξ => hg_norm ξ)
  have htrunc_bd : ∀ (f : ℝ → ℂ) (hf_int : Integrable (𝓕 f)) (w : ℝ),
      ‖∫ ξ in (-Ξ)..Ξ, 𝓕 f ξ * Complex.exp (2 * ↑Real.pi * Complex.I * (ξ : ℂ) * (w : ℂ))‖ ≤
        ∫ ξ : ℝ, ‖𝓕 f ξ‖ := fun f hf_int w => by
    rw [intervalIntegral.integral_of_le (by linarith)]
    refine (norm_integral_le_integral_norm _).trans ?_
    have h1 : ∀ ξ : ℝ, ‖𝓕 f ξ * Complex.exp (2 * ↑Real.pi * Complex.I * (ξ : ℂ) * (w : ℂ))‖ = ‖𝓕 f ξ‖ := fun ξ => by
      have hexp_n : ‖Complex.exp (2 * ↑Real.pi * Complex.I * (ξ : ℂ) * (w : ℂ))‖ = 1 := by
        rw [show (2 * ↑Real.pi * Complex.I * (ξ : ℂ) * (w : ℂ)) =
          ((2 * Real.pi * ξ * w : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
      rw [norm_mul, hexp_n, mul_one]
    simp_rw [h1]
    exact setIntegral_le_integral hf_int.norm (Eventually.of_forall fun _ => norm_nonneg _)
  have hfull_bd : ∀ (f : ℝ → ℂ) (w : ℝ),
      ‖∫ ξ : ℝ, 𝓕 f ξ * Complex.exp (2 * ↑Real.pi * Complex.I * (ξ : ℂ) * (w : ℂ))‖ ≤
        ∫ ξ : ℝ, ‖𝓕 f ξ‖ := fun f w => by
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    have hexp_n : ‖Complex.exp (2 * ↑Real.pi * Complex.I * (ξ : ℂ) * (w : ℂ))‖ = 1 := by
      rw [show (2 * ↑Real.pi * Complex.I * (ξ : ℂ) * (w : ℂ)) =
        ((2 * Real.pi * ξ * w : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    dsimp only
    rw [norm_mul, hexp_n, mul_one]
  -- Now construct the Main Term (`MainTerm`) vs the exact Selberg sum, and prove BOTH:
  -- (A) `‖SelbergSum - MainTerm‖ ≤ C_tail_tot * x ^ (8 / 9)`
  -- (B) `‖MainTerm‖ ≤ C_main_tot * x ^ (8 / 9 + 60 * δ + 150 * δ₀)`
  -- Let's define `mainD` for each `(j_a, r₃, r_k, r_l, d)`!
  obtain ⟨A_props, _⟩ := scsADyadSlice_props hA_ge1
  let R3_set := R.divisors.filter (fun r₃ => r₃.Coprime p.j)
  let Rk_set := fun r₃ : ℕ => (R / r₃).divisors.filter (fun r_k => r_k.Coprime p.j)
  let Rl_set := fun r₃ r_k : ℕ => (R / r₃).divisors.filter (fun r_l => r_l.Coprime p.j ∧ r_k * r_l ∣ h₁ / r₃)
  let D_set := fun r_k r_l r₃ : ℕ => (Finset.Icc 1 ⌊2 * K⌋₊).filter (fun d =>
    d.Coprime (p.j * r₃) ∧ ((d * r_k : ℕ) : ℝ) ≤ 4 / 3 * K_r ∧ ((d * r_l : ℕ) : ℝ) ≤ 4 / 3 * L_r)
  let C_win := fun q_pre : ℕ => (Finset.Icc 1 Q_hi).filter (fun c =>
    Real.exp (-9) ≤ ((q_pre * c : ℕ) : ℝ) / p.Q₀ ∧ ((q_pre * c : ℕ) : ℝ) / p.Q₀ ≤ Real.exp 9)
  let term_d_full : ℕ → ℕ → ℕ → ℕ → ℕ → ℂ := fun j_a r₃ r_k r_l d =>
    let F' : ℝ := max 1 (K_r / ((d * r_k : ℕ) : ℝ))
    let M' : ℝ := max 1 (L_r / ((d * r_l : ℕ) : ℝ))
    let A_filt := (scsADyadSlice p.A j_a).filter (fun a : ℕ => scsDyadW0 ((a : ℝ) / p.A) ≠ 0 ∧ a.Coprime (r₃ * r_k * r_l * d))
    let K_filt := (Finset.Icc 1 ⌊2 * F'⌋₊).filter (fun k' => scsSubW rk (((d * r_k * k' : ℕ) : ℝ) / K_r) ≠ 0)
    let L_filt := (Finset.Icc 1 ⌊2 * M'⌋₊).filter (fun l' => scsSubW rl (((d * r_l * l' : ℕ) : ℝ) / L_r) ≠ 0)
    ((r_k * r_l * d : ℕ) : ℂ) *
      ∑ a ∈ A_filt, ((scsDyadW0 ((a : ℝ) / p.A) : ℝ) : ℂ) *
        ∑ k' ∈ K_filt, ∑ l' ∈ L_filt,
          ((scsSubW rk (((d * r_k * k' : ℕ) : ℝ) / K_r) *
            scsSubW rl (((d * r_l * l' : ℕ) : ℝ) / L_r) : ℝ) : ℂ) *
          ∑ c ∈ (C_win (d * r_k * r_l * r₃)).filter (fun c => (a * p.j * r₃).Coprime c),
            let q' := d * r_k * r_l * r₃ * c
            let h₁' := h₁ / (r_k * r_l * r₃)
            let q_geom : ℝ := (c : ℝ) * Real.sqrt ((a * p.j * r₃ : ℕ) : ℝ)
            let w_geom : ℝ := 4 * Real.pi * Real.sqrt ((h₁' : ℝ) * ((k' * l' : ℕ) : ℝ)) / q_geom
            (∫ μ : ℝ, 𝓕 f_wq μ * Complex.exp (2 * ↑Real.pi * Complex.I * (μ : ℂ) * ((Real.log ((q' : ℝ) / p.Q₀) : ℝ) : ℂ))) *
            ((q' : ℂ) ^ 2)⁻¹ * ((scsBumpLog 7 (Real.log (w_geom / X_eval)) : ℝ) : ℂ) *
            ((p.A / (a : ℝ) : ℝ) : ℂ) *
            (∫ r₁ in (-1 / 2 : ℝ)..(1 / 2), ∫ v' in V_lo..V_hi,
              ((scsSubW ry (Real.exp r₁) * scsCutP p.P (p.A * v' / p.Z₀) : ℝ) : ℂ) *
              (∫ η₁ : ℝ, 𝓕 f_y η₁ * Complex.exp (2 * ↑Real.pi * Complex.I * (η₁ : ℂ) *
                ((r₁ + Real.log (((d * r_k * k' : ℕ) : ℝ) / K_r) - Real.log ((q' : ℝ) / p.Q₀) : ℝ) : ℂ))) *
              (∫ η₂ : ℝ, 𝓕 f_z η₂ * Complex.exp (2 * ↑Real.pi * Complex.I * (η₂ : ℂ) *
                ((Real.log (v' / (B_r * C_r)) - Real.log ((a : ℝ) / p.A) - r₁ +
                  Real.log (((d * r_l * l' : ℕ) : ℝ) / L_r) - Real.log ((q' : ℝ) / p.Q₀) : ℝ) : ℂ))) *
              (∫ ξ_rz : ℝ, 𝓕 f_rz ξ_rz * Complex.exp (2 * ↑Real.pi * Complex.I * (ξ_rz : ℂ) *
                ((Real.log (v' / (B_r * C_r)) - Real.log ((a : ℝ) / p.A) - r₁ : ℝ) : ℂ))) *
              (∫ ξ_D : ℝ, 𝓕 f_D ξ_D * Complex.exp (2 * ↑Real.pi * Complex.I * (ξ_D : ℂ) *
                ((Real.log (v' / (B_r * C_r)) - Real.log ((q' : ℝ) / p.Q₀) : ℝ) : ℂ)))) *
            if hc : (a * p.j * r₃).Coprime c ∧ c ≠ 0 then
              have : NeZero c := ⟨hc.2⟩
              kloostermanSum c (h₁' : ZMod c)
                ((↑(ZMod.unitOfCoprime (a * p.j * r₃) hc.1)⁻¹ : ZMod c) * ((ε : ZMod c) * ((k' * l' : ℕ) : ZMod c)))
            else 0
  let term_d_trunc : ℕ → ℕ → ℕ → ℕ → ℕ → ℂ := fun j_a r₃ r_k r_l d =>
    let F' : ℝ := max 1 (K_r / ((d * r_k : ℕ) : ℝ))
    let M' : ℝ := max 1 (L_r / ((d * r_l : ℕ) : ℝ))
    let A_filt := (scsADyadSlice p.A j_a).filter (fun a : ℕ => scsDyadW0 ((a : ℝ) / p.A) ≠ 0 ∧ a.Coprime (r₃ * r_k * r_l * d))
    let K_filt := (Finset.Icc 1 ⌊2 * F'⌋₊).filter (fun k' => scsSubW rk (((d * r_k * k' : ℕ) : ℝ) / K_r) ≠ 0)
    let L_filt := (Finset.Icc 1 ⌊2 * M'⌋₊).filter (fun l' => scsSubW rl (((d * r_l * l' : ℕ) : ℝ) / L_r) ≠ 0)
    ((r_k * r_l * d : ℕ) : ℂ) *
      ∑ a ∈ A_filt, ((scsDyadW0 ((a : ℝ) / p.A) : ℝ) : ℂ) *
        ∑ k' ∈ K_filt, ∑ l' ∈ L_filt,
          ((scsSubW rk (((d * r_k * k' : ℕ) : ℝ) / K_r) *
            scsSubW rl (((d * r_l * l' : ℕ) : ℝ) / L_r) : ℝ) : ℂ) *
          ∑ c ∈ (C_win (d * r_k * r_l * r₃)).filter (fun c => (a * p.j * r₃).Coprime c),
            let q' := d * r_k * r_l * r₃ * c
            let h₁' := h₁ / (r_k * r_l * r₃)
            let q_geom : ℝ := (c : ℝ) * Real.sqrt ((a * p.j * r₃ : ℕ) : ℝ)
            let w_geom : ℝ := 4 * Real.pi * Real.sqrt ((h₁' : ℝ) * ((k' * l' : ℕ) : ℝ)) / q_geom
            (∫ μ in (-Ξ)..Ξ, 𝓕 f_wq μ * Complex.exp (2 * ↑Real.pi * Complex.I * (μ : ℂ) * ((Real.log ((q' : ℝ) / p.Q₀) : ℝ) : ℂ))) *
            ((q' : ℂ) ^ 2)⁻¹ * ((scsBumpLog 7 (Real.log (w_geom / X_eval)) : ℝ) : ℂ) *
            ((p.A / (a : ℝ) : ℝ) : ℂ) *
            (∫ r₁ in (-1 / 2 : ℝ)..(1 / 2), ∫ v' in V_lo..V_hi,
              ((scsSubW ry (Real.exp r₁) * scsCutP p.P (p.A * v' / p.Z₀) : ℝ) : ℂ) *
              (∫ η₁ in (-Ξ)..Ξ, 𝓕 f_y η₁ * Complex.exp (2 * ↑Real.pi * Complex.I * (η₁ : ℂ) *
                ((r₁ + Real.log (((d * r_k * k' : ℕ) : ℝ) / K_r) - Real.log ((q' : ℝ) / p.Q₀) : ℝ) : ℂ))) *
              (∫ η₂ in (-Ξ)..Ξ, 𝓕 f_z η₂ * Complex.exp (2 * ↑Real.pi * Complex.I * (η₂ : ℂ) *
                ((Real.log (v' / (B_r * C_r)) - Real.log ((a : ℝ) / p.A) - r₁ +
                  Real.log (((d * r_l * l' : ℕ) : ℝ) / L_r) - Real.log ((q' : ℝ) / p.Q₀) : ℝ) : ℂ))) *
              (∫ ξ_rz in (-Ξ)..Ξ, 𝓕 f_rz ξ_rz * Complex.exp (2 * ↑Real.pi * Complex.I * (ξ_rz : ℂ) *
                ((Real.log (v' / (B_r * C_r)) - Real.log ((a : ℝ) / p.A) - r₁ : ℝ) : ℂ))) *
              (∫ ξ_D in (-Ξ)..Ξ, 𝓕 f_D ξ_D * Complex.exp (2 * ↑Real.pi * Complex.I * (ξ_D : ℂ) *
                ((Real.log (v' / (B_r * C_r)) - Real.log ((q' : ℝ) / p.Q₀) : ℝ) : ℂ)))) *
            if hc : (a * p.j * r₃).Coprime c ∧ c ≠ 0 then
              have : NeZero c := ⟨hc.2⟩
              kloostermanSum c (h₁' : ZMod c)
                ((↑(ZMod.unitOfCoprime (a * p.j * r₃) hc.1)⁻¹ : ZMod c) * ((ε : ZMod c) * ((k' * l' : ℕ) : ZMod c)))
            else 0
  -- Step 1: Identify Selberg sum with `term_d_full`!
  have hselberg_eq : (∑ j_a ∈ Finset.range 3, ∑ r₃ ∈ R3_set, ∑ r_k ∈ Rk_set r₃, ∑ r_l ∈ Rl_set r₃ r_k,
      ((ArithmeticFunction.moebius r_k * ArithmeticFunction.moebius r_l : ℤ) : ℂ) * ((r_k * r_l : ℕ) : ℂ) *
      ∑ d ∈ D_set r_k r_l r₃, (d : ℂ) *
        let F' : ℝ := max 1 (K_r / ((d * r_k : ℕ) : ℝ))
        let M' : ℝ := max 1 (L_r / ((d * r_l : ℕ) : ℝ))
        ∑ a ∈ (scsADyadSlice p.A j_a).filter (fun a : ℕ => scsDyadW0 ((a : ℝ) / p.A) ≠ 0 ∧ a.Coprime (r₃ * r_k * r_l * d)),
          ((scsDyadW0 ((a : ℝ) / p.A) : ℝ) : ℂ) *
          ∑ k' ∈ Finset.Icc 1 ⌊2 * F'⌋₊, ∑ l' ∈ Finset.Icc 1 ⌊2 * M'⌋₊,
            ((scsSubW rk (((d * r_k * k' : ℕ) : ℝ) / K_r) *
              scsSubW rl (((d * r_l * l' : ℕ) : ℝ) / L_r) : ℝ) : ℂ) *
            scsKlUnitSum (⌊2 * p.Q₀⌋₊ / (d * r_k * r_l * r₃)) (a * p.j * r₃) (h₁ / (r_k * r_l * r₃))
              ε k' l' (fun c =>
                let q' := d * r_k * r_l * r₃ * c
                ((p.Wq ((q' : ℝ) / p.Q₀) : ℝ) : ℂ) * ((q' : ℂ) ^ 2)⁻¹ *
                scsFhat2D (scsBoxSubF x p ry rz a q')
                  (((sk * ((d * r_k * k' : ℕ) : ℤ) : ℤ) : ℝ) / (q' : ℝ))
                  (((sl * ((d * r_l * l' : ℕ) : ℤ) : ℤ) : ℝ) / (q' : ℝ)))) =
      ∑ j_a ∈ Finset.range 3, ∑ r₃ ∈ R3_set, ∑ r_k ∈ Rk_set r₃, ∑ r_l ∈ Rl_set r₃ r_k,
        ∑ d ∈ D_set r_k r_l r₃,
          ((ArithmeticFunction.moebius r_k * ArithmeticFunction.moebius r_l : ℤ) : ℂ) * term_d_full j_a r₃ r_k r_l d := by
    refine Finset.sum_congr rfl fun j_a hj_a => Finset.sum_congr rfl fun r₃ hr₃ =>
      Finset.sum_congr rfl fun r_k hrk => Finset.sum_congr rfl fun r_l hrl => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hr₃_dvd_R : r₃ ∣ R := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hr₃).1
    have hr₃_pos : 1 ≤ r₃ := Nat.pos_of_dvd_of_pos hr₃_dvd_R hR_pos
    have hr₃_dvd_h₁ : r₃ ∣ h₁ := hr₃_dvd_R.trans hR_dvd_h₁
    have hrk_pos : 1 ≤ r_k := Nat.pos_of_mem_divisors (Finset.mem_filter.mp hrk).1
    have hrl_pos : 1 ≤ r_l := Nat.pos_of_mem_divisors (Finset.mem_filter.mp hrl).1
    have hrkl_dvd : r_k * r_l ∣ h₁ / r₃ := (Finset.mem_filter.mp hrl).2.2
    have hrkl3_dvd : r_k * r_l * r₃ ∣ h₁ := by
      rw [mul_comm (r_k * r_l) r₃, ← Nat.dvd_div_iff_mul_dvd hr₃_dvd_h₁]; exact hrkl_dvd
    have hh₁'_pos : 1 ≤ h₁ / (r_k * r_l * r₃) := Nat.div_pos (Nat.le_of_dvd hh₁_pos_nat hrkl3_dvd) (by positivity)
    have hd_pos : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
    have hqpre_pos : 1 ≤ d * r_k * r_l * r₃ := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hd_pos hrk_pos) hrl_pos) hr₃_pos
    dsimp only [term_d_full]
    rw [mul_assoc ((ArithmeticFunction.moebius r_k * ArithmeticFunction.moebius r_l : ℤ) : ℂ)]
    refine congr_arg (((ArithmeticFunction.moebius r_k * ArithmeticFunction.moebius r_l : ℤ) : ℂ) * ·) ?_
    rw [← mul_assoc, show ((r_k * r_l : ℕ) : ℂ) * (d : ℂ) = ((r_k * r_l * d : ℕ) : ℂ) by push_cast; ring]
    refine congr_arg (((r_k * r_l * d : ℕ) : ℂ) * ·) (Finset.sum_congr rfl fun a ha => ?_)
    refine congr_arg (((scsDyadW0 ((a : ℝ) / p.A) : ℝ) : ℂ) * ·) ?_
    have ha_mem := (A_props j_a hj_a).2.2.2 a (Finset.mem_filter.mp ha).1
    have ha_dy : (a : ℝ) / p.A ∈ Set.Icc (1 / 2 : ℝ) 2 :=
      ⟨(le_div_iff₀ hA_pos).mpr (by linarith [ha_mem.2.2.2.2.1]),
       (div_le_iff₀ hA_pos).mpr (by linarith [ha_mem.2.2.2.2.2])⟩
    let F' : ℝ := max 1 (K_r / ((d * r_k : ℕ) : ℝ))
    let M' : ℝ := max 1 (L_r / ((d * r_l : ℕ) : ℝ))
    have hK_filt : ∀ (ΦL : ℕ → ℕ → ℂ),
        (∑ k' ∈ Finset.Icc 1 ⌊2 * F'⌋₊, ∑ l' ∈ Finset.Icc 1 ⌊2 * M'⌋₊,
          ((scsSubW rk (((d * r_k * k' : ℕ) : ℝ) / K_r) *
            scsSubW rl (((d * r_l * l' : ℕ) : ℝ) / L_r) : ℝ) : ℂ) * ΦL k' l') =
        ∑ k' ∈ (Finset.Icc 1 ⌊2 * F'⌋₊).filter (fun k' => scsSubW rk (((d * r_k * k' : ℕ) : ℝ) / K_r) ≠ 0),
          ∑ l' ∈ (Finset.Icc 1 ⌊2 * M'⌋₊).filter (fun l' => scsSubW rl (((d * r_l * l' : ℕ) : ℝ) / L_r) ≠ 0),
            ((scsSubW rk (((d * r_k * k' : ℕ) : ℝ) / K_r) *
              scsSubW rl (((d * r_l * l' : ℕ) : ℝ) / L_r) : ℝ) : ℂ) * ΦL k' l' := fun ΦL => by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun k' _ => ?_
      rw [Finset.sum_filter]
      by_cases hk0 : scsSubW rk (((d * r_k * k' : ℕ) : ℝ) / K_r) = 0
      · simp only [hk0, ne_eq, not_true_eq_false, ↓reduceIte, zero_mul, Complex.ofReal_zero, Finset.sum_const_zero]
      · rw [if_pos hk0]; refine Finset.sum_congr rfl fun l' _ => ?_
        by_cases hl0 : scsSubW rl (((d * r_l * l' : ℕ) : ℝ) / L_r) = 0
        · simp only [hl0, ne_eq, not_true_eq_false, ↓reduceIte, mul_zero, Complex.ofReal_zero, zero_mul]
        · rw [if_pos hl0]
    rw [hK_filt]
    refine Finset.sum_congr rfl fun k' hk' => Finset.sum_congr rfl fun l' hl' => ?_
    congr 1
    have hk'_mem := Finset.mem_filter.mp hk'
    have hl'_mem := Finset.mem_filter.mp hl'
    have hk'_1 : 1 ≤ k' := (Finset.mem_Icc.mp hk'_mem.1).1
    have hl'_1 : 1 ≤ l' := (Finset.mem_Icc.mp hl'_mem.1).1
    have hk_dy : ((d * r_k * k' : ℕ) : ℝ) / K_r ∈ Set.Icc (3 / 4 : ℝ) (4 / 3) := by
      by_contra hnot; exact hk'_mem.2 (scsSubW_zero_of_not_mem rk hnot)
    have hl_dy : ((d * r_l * l' : ℕ) : ℝ) / L_r ∈ Set.Icc (3 / 4 : ℝ) (4 / 3) := by
      by_contra hnot; exact hl'_mem.2 (scsSubW_zero_of_not_mem rl hnot)
    unfold scsKlUnitSum
    -- Extend `Icc 1 (⌊2 * p.Q₀⌋₊ / q_pre)` to `C_win q_pre`, rewrite `p.Wq`, `scsBumpLog 7`, and `scsFhat2D`!
    let Qmax : ℕ := ⌊2 * p.Q₀⌋₊ / (d * r_k * r_l * r₃)
    have hwin_eq : (∑ c ∈ (Finset.Icc 1 Qmax).filter (fun c => (a * p.j * r₃).Coprime c),
          if hc : (a * p.j * r₃).Coprime c ∧ c ≠ 0 then
            have : NeZero c := ⟨hc.2⟩
            (((p.Wq (((d * r_k * r_l * r₃ * c : ℕ) : ℝ) / p.Q₀) : ℝ) : ℂ) *
              (((d * r_k * r_l * r₃ * c : ℕ) : ℂ) ^ 2)⁻¹ *
              scsFhat2D (scsBoxSubF x p ry rz a (d * r_k * r_l * r₃ * c))
                (((sk * ((d * r_k * k' : ℕ) : ℤ) : ℤ) : ℝ) / ((d * r_k * r_l * r₃ * c : ℕ) : ℝ))
                (((sl * ((d * r_l * l' : ℕ) : ℤ) : ℤ) : ℝ) / ((d * r_k * r_l * r₃ * c : ℕ) : ℝ))) *
              kloostermanSum c ((h₁ / (r_k * r_l * r₃) : ℕ) : ZMod c)
                ((↑(ZMod.unitOfCoprime (a * p.j * r₃) hc.1)⁻¹ : ZMod c) * ((ε : ZMod c) * ((k' * l' : ℕ) : ZMod c)))
          else 0) =
        ∑ c ∈ (C_win (d * r_k * r_l * r₃)).filter (fun c => (a * p.j * r₃).Coprime c),
          if hc : (a * p.j * r₃).Coprime c ∧ c ≠ 0 then
            have : NeZero c := ⟨hc.2⟩
            (((p.Wq (((d * r_k * r_l * r₃ * c : ℕ) : ℝ) / p.Q₀) : ℝ) : ℂ) *
              (((d * r_k * r_l * r₃ * c : ℕ) : ℂ) ^ 2)⁻¹ *
              scsFhat2D (scsBoxSubF x p ry rz a (d * r_k * r_l * r₃ * c))
                (((sk * ((d * r_k * k' : ℕ) : ℤ) : ℤ) : ℝ) / ((d * r_k * r_l * r₃ * c : ℕ) : ℝ))
                (((sl * ((d * r_l * l' : ℕ) : ℤ) : ℤ) : ℝ) / ((d * r_k * r_l * r₃ * c : ℕ) : ℝ))) *
              kloostermanSum c ((h₁ / (r_k * r_l * r₃) : ℕ) : ZMod c)
                ((↑(ZMod.unitOfCoprime (a * p.j * r₃) hc.1)⁻¹ : ZMod c) * ((ε : ZMod c) * ((k' * l' : ℕ) : ZMod c)))
          else 0 := by
      have hsub1 : ∀ c ∈ (Finset.Icc 1 Qmax).filter (fun c => (a * p.j * r₃).Coprime c),
          c ∉ (C_win (d * r_k * r_l * r₃)).filter (fun c => (a * p.j * r₃).Coprime c) →
            p.Wq (((d * r_k * r_l * r₃ * c : ℕ) : ℝ) / p.Q₀) = 0 := fun c hc hnot => by
        by_contra hnz
        have hdy : ((d * r_k * r_l * r₃ * c : ℕ) : ℝ) / p.Q₀ ∈ Set.Icc (1 / 2 : ℝ) 2 := by
          by_contra hnot2; simp only [Set.mem_Icc, not_and_or, not_le] at hnot2
          rcases hnot2 with hlo | hhi
          · apply hnz; unfold ScsSmoothBoxParams.Wq; rw [scsDyadW0_zero_of_le_half hlo.le, zero_mul]
          · apply hnz; unfold ScsSmoothBoxParams.Wq; rw [scsDyadW0_zero_of_two_le hhi.le, zero_mul]
        have hc_Icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hc).1
        have hq_le : d * r_k * r_l * r₃ * c ≤ Q_hi := by
          have h2q : ((d * r_k * r_l * r₃ * c : ℕ) : ℝ) ≤ 2 * p.Q₀ := (div_le_iff₀ hQ₀_pos).mp hdy.2
          exact (Nat.le_floor h2q).trans (by dsimp only [Q_hi]; omega)
        have hc_hi : c ≤ Q_hi := (Nat.le_mul_of_pos_left c hqpre_pos).trans hq_le
        have hexp9_lo : Real.exp (-9) ≤ (1 / 2 : ℝ) := by
          have : (2 : ℝ) ≤ Real.exp 9 := by
            have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
            have h19 : (1 : ℝ) ≤ 9 := by norm_num
            exact this.trans (Real.exp_le_exp.mpr h19)
          rw [Real.exp_neg]; exact (inv_le_comm₀ (Real.exp_pos 9) (by norm_num)).mpr (by linarith)
        have hexp9_hi : (2 : ℝ) ≤ Real.exp 9 := by
          have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
          exact this.trans (Real.exp_le_exp.mpr (by norm_num))
        apply hnot
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hc_Icc.1, hc_hi⟩,
          hexp9_lo.trans hdy.1, hdy.2.trans hexp9_hi⟩, (Finset.mem_filter.mp hc).2⟩
      have hsub2 : ∀ c ∈ (C_win (d * r_k * r_l * r₃)).filter (fun c => (a * p.j * r₃).Coprime c),
          c ∉ (Finset.Icc 1 Qmax).filter (fun c => (a * p.j * r₃).Coprime c) →
            p.Wq (((d * r_k * r_l * r₃ * c : ℕ) : ℝ) / p.Q₀) = 0 := fun c hc hnot => by
        by_contra hnz
        have hdy : ((d * r_k * r_l * r₃ * c : ℕ) : ℝ) / p.Q₀ ≤ 2 := by
          by_contra hnot2; push Not at hnot2; apply hnz; unfold ScsSmoothBoxParams.Wq
          rw [scsDyadW0_zero_of_two_le hnot2.le, zero_mul]
        have hq_le : d * r_k * r_l * r₃ * c ≤ ⌊2 * p.Q₀⌋₊ :=
          Nat.le_floor ((div_le_iff₀ hQ₀_pos).mp hdy)
        have hc_le : c ≤ Qmax := (Nat.le_div_iff_mul_le hqpre_pos).mpr (by rwa [mul_comm])
        have hc_1 : 1 ≤ c := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).1).1
        apply hnot
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hc_1, hc_le⟩, (Finset.mem_filter.mp hc).2⟩
      refine Finset.sum_congr_of_eq_on_inter ?_ ?_ (fun _ _ _ => rfl)
      · intro c hc hnot; split_ifs with hc1
        · simp only [hsub1 c hc hnot, Complex.ofReal_zero, zero_mul]
        · rfl
      · intro c hc hnot; split_ifs with hc1
        · simp only [hsub2 c hc hnot, Complex.ofReal_zero, zero_mul]
        · rfl
    rw [hwin_eq]
    refine Finset.sum_congr rfl fun c hc => ?_
    have hc_win := Finset.mem_filter.mp (Finset.mem_filter.mp hc).1
    have hc1 : 1 ≤ c := (Finset.mem_Icc.mp hc_win.1).1
    have hc_cop : (a * p.j * r₃).Coprime c := (Finset.mem_filter.mp hc).2
    have hq'_pos_nat : 1 ≤ d * r_k * r_l * r₃ * c := Nat.mul_pos hqpre_pos hc1
    have hq'_pos : (0 : ℝ) < ((d * r_k * r_l * r₃ * c : ℕ) : ℝ) := by exact_mod_cast hq'_pos_nat
    have hq_lo : Real.exp (-9) ≤ ((d * r_k * r_l * r₃ * c : ℕ) : ℝ) / p.Q₀ := hc_win.2.1
    have hq_hi : ((d * r_k * r_l * r₃ * c : ℕ) : ℝ) / p.Q₀ ≤ Real.exp 9 := hc_win.2.2
    rw [dif_pos ⟨hc_cop, by omega⟩, dif_pos ⟨hc_cop, by omega⟩]
    -- Rewrite `p.Wq` * `scsBumpLog 7` and `scsFhat2D`:
    have hwq_eq : ((p.Wq (((d * r_k * r_l * r₃ * c : ℕ) : ℝ) / p.Q₀) : ℝ) : ℂ) *
        ((scsBumpLog 7 (Real.log (4 * Real.pi * Real.sqrt (((h₁ / (r_k * r_l * r₃) : ℕ) : ℝ) * ((k' * l' : ℕ) : ℝ)) /
          ((c : ℝ) * Real.sqrt ((a * p.j * r₃ : ℕ) : ℝ)) / X_eval)) : ℝ) : ℂ) =
        ((p.Wq (((d * r_k * r_l * r₃ * c : ℕ) : ℝ) / p.Q₀) : ℝ) : ℂ) := by
      by_cases hdy_nz : p.Wq (((d * r_k * r_l * r₃ * c : ℕ) : ℝ) / p.Q₀) = 0
      · simp only [hdy_nz, Complex.ofReal_zero, zero_mul]
      · have hq_dy : ((d * r_k * r_l * r₃ * c : ℕ) : ℝ) / p.Q₀ ∈ Set.Icc (1 / 2 : ℝ) 2 := by
          by_contra hnot; simp only [Set.mem_Icc, not_and_or, not_le] at hnot
          rcases hnot with hlo | hhi
          · apply hdy_nz; unfold ScsSmoothBoxParams.Wq; rw [scsDyadW0_zero_of_le_half hlo.le, zero_mul]
          · apply hdy_nz; unfold ScsSmoothBoxParams.Wq; rw [scsDyadW0_zero_of_two_le hhi.le, zero_mul]
        have hw_ratio := scs_low_osc_w_geom_ratio_exact hA_pos hj_pos hQ₀_pos hKr_pos hLr_pos
          hh₁_pos_nat hd_pos hrk_pos hrl_pos hr₃_pos ha_mem.2.2.1 hk'_1 hl'_1 hc1 hrkl3_dvd
        have hq_norm : ((c : ℝ) * Real.sqrt ((a * p.j * r₃ : ℕ) : ℝ)) =
            ((c : ℝ) * Real.sqrt ((a : ℝ) * (p.j : ℝ) * (r₃ : ℝ))) := by push_cast; rfl
        have hX_norm : X_eval = 2 * Real.pi * Real.sqrt ((2 * K_r) * (2 * L_r) * (h₁ : ℝ) / (p.A * (p.j : ℝ))) / p.Q₀ := rfl
        rw [hq_norm, hX_norm, hw_ratio]
        have hmem_log : Real.log ((p.Q₀ / ((d * r_k * r_l * r₃ * c : ℕ) : ℝ)) *
            Real.sqrt (((d * r_k * k' : ℕ) : ℝ) / K_r) *
            Real.sqrt (((d * r_l * l' : ℕ) : ℝ) / L_r) *
            Real.sqrt (p.A / (a : ℝ))) ∈ Set.Icc (-7 : ℝ) 7 := by
          have ha_pos' : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha_mem.2.2.1
          have hq_pos' : (0 : ℝ) < ((d * r_k * r_l * r₃ * c : ℕ) : ℝ) := hq'_pos
          have hdk_pos' : (0 : ℝ) < ((d * r_k * k' : ℕ) : ℝ) := by positivity
          have hdl_pos' : (0 : ℝ) < ((d * r_l * l' : ℕ) : ℝ) := by positivity
          rw [Real.log_mul (by positivity) (by positivity),
            Real.log_mul (by positivity) (by positivity),
            Real.log_mul (by positivity) (by positivity),
            Real.log_div hQ₀_pos.ne' hq_pos'.ne',
            Real.log_sqrt (div_nonneg hdk_pos'.le hKr_pos.le),
            Real.log_sqrt (div_nonneg hdl_pos'.le hLr_pos.le),
            Real.log_sqrt (div_nonneg hA_pos.le ha_pos'.le)]
          have hlog_q : |Real.log p.Q₀ - Real.log ((d * r_k * r_l * r₃ * c : ℕ) : ℝ)| ≤ 3 / 4 := by
            rw [← Real.log_div hQ₀_pos.ne' hq_pos'.ne', show p.Q₀ / ((d * r_k * r_l * r₃ * c : ℕ) : ℝ) =
              (((d * r_k * r_l * r₃ * c : ℕ) : ℝ) / p.Q₀)⁻¹ by rw [inv_div],
              Real.log_inv, abs_neg]
            exact abs_log_le_of_mem_dyad hq_dy
          have hlog_k : |Real.log (((d * r_k * k' : ℕ) : ℝ) / K_r)| ≤ 1 / 3 := abs_log_le_of_mem_sub hk_dy
          have hlog_l : |Real.log (((d * r_l * l' : ℕ) : ℝ) / L_r)| ≤ 1 / 3 := abs_log_le_of_mem_sub hl_dy
          have hlog_a : |Real.log (p.A / (a : ℝ))| ≤ 3 / 4 := by
            rw [show p.A / (a : ℝ) = ((a : ℝ) / p.A)⁻¹ by rw [inv_div], Real.log_inv, abs_neg]
            exact abs_log_le_of_mem_dyad ha_dy
          exact abs_le.mp <| by
            have h1 := abs_add_le ((Real.log p.Q₀ - Real.log ((d * r_k * r_l * r₃ * c : ℕ) : ℝ)) +
              Real.log (((d * r_k * k' : ℕ) : ℝ) / K_r) / 2 + Real.log (((d * r_l * l' : ℕ) : ℝ) / L_r) / 2)
              (Real.log (p.A / (a : ℝ)) / 2)
            have h2 := abs_add_le ((Real.log p.Q₀ - Real.log ((d * r_k * r_l * r₃ * c : ℕ) : ℝ)) +
              Real.log (((d * r_k * k' : ℕ) : ℝ) / K_r) / 2) (Real.log (((d * r_l * l' : ℕ) : ℝ) / L_r) / 2)
            have h3 := abs_add_le (Real.log p.Q₀ - Real.log ((d * r_k * r_l * r₃ * c : ℕ) : ℝ))
              (Real.log (((d * r_k * k' : ℕ) : ℝ) / K_r) / 2)
            simp only [abs_div, abs_two] at h1 h2 h3
            linarith
        rw [scsBumpLog_eq_one hmem_log.1 hmem_log.2, Complex.ofReal_one, mul_one]
    -- Align factor order cleanly:
    have hWq_four : ((p.Wq (((d * r_k * r_l * r₃ * c : ℕ) : ℝ) / p.Q₀) : ℝ) : ℂ) =
        ∫ μ : ℝ, 𝓕 f_wq μ * Complex.exp (2 * ↑Real.pi * Complex.I * (μ : ℂ) *
          ((Real.log (((d * r_k * r_l * r₃ * c : ℕ) : ℝ) / p.Q₀) : ℝ) : ℂ)) := by
      have h1 : ((p.Wq (((d * r_k * r_l * r₃ * c : ℕ) : ℝ) / p.Q₀) : ℝ) : ℂ) =
          f_wq (Real.log (((d * r_k * r_l * r₃ * c : ℕ) : ℝ) / p.Q₀)) := by
        dsimp only [f_wq, scsWqLog, ScsSmoothBoxParams.Wq]
        rw [Real.exp_log (div_pos hq'_pos hQ₀_pos)]
      rw [h1]; dsimp only [f_wq]
      rw [hwq_inv (Real.log (((d * r_k * r_l * r₃ * c : ℕ) : ℝ) / p.Q₀))]
      refine integral_congr_ae (Eventually.of_forall fun μ => by ring)
    have hFhat' : scsFhat2D (scsBoxSubF x p ry rz a (d * r_k * r_l * r₃ * c))
        (((sk * ((d * r_k * k' : ℕ) : ℤ) : ℤ) : ℝ) / ((d * r_k * r_l * r₃ * c : ℕ) : ℝ))
        (((sl * ((d * r_l * l' : ℕ) : ℤ) : ℤ) : ℝ) / ((d * r_k * r_l * r₃ * c : ℕ) : ℝ)) =
        ((p.A / (a : ℝ) : ℝ) : ℂ) *
        ∫ r₁ in (-1 / 2 : ℝ)..(1 / 2), ∫ v' in V_lo..V_hi,
          ((scsSubW ry (Real.exp r₁) * scsCutP p.P (p.A * v' / p.Z₀) : ℝ) : ℂ) *
          (∫ η₁ : ℝ, 𝓕 f_y η₁ * Complex.exp (2 * ↑Real.pi * Complex.I * (η₁ : ℂ) *
            ((r₁ + Real.log (((d * r_k * k' : ℕ) : ℝ) / K_r) - Real.log (((d * r_k * r_l * r₃ * c : ℕ) : ℝ) / p.Q₀) : ℝ) : ℂ))) *
          (∫ η₂ : ℝ, 𝓕 f_z η₂ * Complex.exp (2 * ↑Real.pi * Complex.I * (η₂ : ℂ) *
            ((Real.log (v' / (B_r * C_r)) - Real.log ((a : ℝ) / p.A) - r₁ +
              Real.log (((d * r_l * l' : ℕ) : ℝ) / L_r) - Real.log (((d * r_k * r_l * r₃ * c : ℕ) : ℝ) / p.Q₀) : ℝ) : ℂ))) *
          (∫ ξ_rz : ℝ, 𝓕 f_rz ξ_rz * Complex.exp (2 * ↑Real.pi * Complex.I * (ξ_rz : ℂ) *
            ((Real.log (v' / (B_r * C_r)) - Real.log ((a : ℝ) / p.A) - r₁ : ℝ) : ℂ))) *
          (∫ ξ_D : ℝ, 𝓕 f_D ξ_D * Complex.exp (2 * ↑Real.pi * Complex.I * (ξ_D : ℂ) *
            ((Real.log (v' / (B_r * C_r)) - Real.log (((d * r_k * r_l * r₃ * c : ℕ) : ℝ) / p.Q₀) : ℝ) : ℂ))) :=
      scsFhat2D_boxSubF_cov_sep p (ry := ry) (rz := rz) (sk := sk) (sl := sl)
        hx_pos hKr_pos hLr_pos ha_dy hq_lo hq_hi hk_dy hl_dy k_tail hk_tail_ge2
    have hkl_mul : ((p.Wq (((d * r_k * r_l * r₃ * c : ℕ) : ℝ) / p.Q₀) : ℝ) : ℂ) =
        (∫ μ : ℝ, 𝓕 f_wq μ * Complex.exp (2 * ↑Real.pi * Complex.I * (μ : ℂ) *
          ((Real.log (((d * r_k * r_l * r₃ * c : ℕ) : ℝ) / p.Q₀) : ℝ) : ℂ))) *
        ((scsBumpLog 7 (Real.log (4 * Real.pi * Real.sqrt (((h₁ / (r_k * r_l * r₃) : ℕ) : ℝ) * ((k' * l' : ℕ) : ℝ)) /
          ((c : ℝ) * Real.sqrt ((a * p.j * r₃ : ℕ) : ℝ)) / X_eval)) : ℝ) : ℂ) := by
      calc ((p.Wq (((d * r_k * r_l * r₃ * c : ℕ) : ℝ) / p.Q₀) : ℝ) : ℂ)
          = ((p.Wq (((d * r_k * r_l * r₃ * c : ℕ) : ℝ) / p.Q₀) : ℝ) : ℂ) *
              ((scsBumpLog 7 (Real.log (4 * Real.pi * Real.sqrt (((h₁ / (r_k * r_l * r₃) : ℕ) : ℝ) * ((k' * l' : ℕ) : ℝ)) /
                ((c : ℝ) * Real.sqrt ((a * p.j * r₃ : ℕ) : ℝ)) / X_eval)) : ℝ) : ℂ) := hwq_eq.symm
        _ = _ := by rw [hWq_four]
    rw [hkl_mul, hFhat']
    dsimp only; congr 1; ring
  have hfour_cont_f : ∀ (f : ℝ → ℂ), Continuous (𝓕 f) →
      Continuous (fun w : ℝ => ∫ ξ in (-Ξ)..Ξ, 𝓕 f ξ * Complex.exp (2 * ↑Real.pi * Complex.I * (ξ : ℂ) * (w : ℂ))) :=
    fun f hf_cont => continuous_intervalIntegral_of_continuous (by linarith)
      ((hf_cont.comp continuous_snd).mul (Complex.continuous_exp.comp
        ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)).mul
          (Complex.continuous_ofReal.comp continuous_fst))))
  have h_int_f : ∀ (f : ℝ → ℂ), Continuous f → (∀ w ∉ Set.Icc (-15 : ℝ) 15, f w = 0) →
      Continuous (𝓕 f) := fun f hf_c hf_s =>
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂
      (hf_c.integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact isCompact_Icc
        fun w hw => by by_contra hnot; exact hw (hf_s w hnot)))
  have hf_wq_cont : Continuous (𝓕 f_wq) := h_int_f f_wq
    (Complex.continuous_ofReal.comp ((scsDyadW0_contDiff.continuous.comp Real.continuous_exp).mul
      (scsHypW_contDiff.continuous.comp (continuous_const.mul Real.continuous_exp))))
    fun s hs => by
      dsimp only [f_wq, scsWqLog]
      by_contra hnz
      have hexp_mem : Real.exp s ∈ Set.Icc (1 / 2 : ℝ) 2 := by
        by_contra hnot; simp only [Set.mem_Icc, not_and_or, not_le] at hnot
        rcases hnot with hlo | hhi
        · apply hnz; rw [scsDyadW0_zero_of_le_half hlo.le, zero_mul, Complex.ofReal_zero]
        · apply hnz; rw [scsDyadW0_zero_of_two_le hhi.le, zero_mul, Complex.ofReal_zero]
      have hs_mem : |s| ≤ 3 / 4 := by
        simpa [Real.log_exp] using abs_log_le_of_mem_dyad hexp_mem
      exact hs ⟨by linarith [(abs_le.mp hs_mem).1], by linarith [(abs_le.mp hs_mem).2]⟩
  have hosc_c : ∀ α : ℝ, Continuous (𝓕 (scsBumpLog14Osc α)) := fun α => h_int_f _
    ((Complex.continuous_ofReal.comp ((scsBumpLog_contDiff 14).continuous)).mul
      (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_const.mul Real.continuous_exp)))))
    fun w hw => by
      dsimp only [scsBumpLog14Osc]
      rw [scsBumpLog_eq_zero_of_not_mem (fun h => hw ⟨by linarith [h.1], by linarith [h.2]⟩),
        Complex.ofReal_zero, zero_mul]
  have hrz_c : Continuous (𝓕 f_rz) := h_int_f _
    (Complex.continuous_ofReal.comp (((scsBumpLog_contDiff 14).continuous).mul
      ((scsSubW_contDiff rz).continuous.comp Real.continuous_exp)))
    fun w hw => by
      dsimp only [f_rz, scsSubWLog14]
      rw [scsBumpLog_eq_zero_of_not_mem (fun h => hw ⟨by linarith [h.1], by linarith [h.2]⟩),
        zero_mul, Complex.ofReal_zero]
  have hD_c : Continuous (𝓕 f_D) := by
    by_cases hsum : p.isSum2
    · simp only [f_D, hsum, ↓reduceIte]
      exact h_int_f _ (Complex.continuous_ofReal.comp (((scsBumpLog_contDiff 14).continuous).mul
        (scsExpStep_contDiff.continuous.comp (continuous_const.add continuous_id))))
        fun w hw => by
          dsimp only [scsStepSep14]
          rw [scsBumpLog_eq_zero_of_not_mem (fun h => hw ⟨by linarith [h.1], by linarith [h.2]⟩),
            zero_mul, Complex.ofReal_zero]
    · simp only [f_D, hsum, Bool.false_eq_true, ↓reduceIte]; exact hosc_c 0
  -- Step 2: Subtract `term_d_trunc` and bound tails by `C_tail_tot * x ^ (8 / 9)`!
  have htail_tot : ‖(∑ j_a ∈ Finset.range 3, ∑ r₃ ∈ R3_set, ∑ r_k ∈ Rk_set r₃, ∑ r_l ∈ Rl_set r₃ r_k,
        ∑ d ∈ D_set r_k r_l r₃,
          ((ArithmeticFunction.moebius r_k * ArithmeticFunction.moebius r_l : ℤ) : ℂ) * term_d_full j_a r₃ r_k r_l d) -
      (∑ j_a ∈ Finset.range 3, ∑ r₃ ∈ R3_set, ∑ r_k ∈ Rk_set r₃, ∑ r_l ∈ Rl_set r₃ r_k,
        ∑ d ∈ D_set r_k r_l r₃,
          ((ArithmeticFunction.moebius r_k * ArithmeticFunction.moebius r_l : ℤ) : ℂ) * term_d_trunc j_a r₃ r_k r_l d)‖ ≤
      C_tail_tot * x ^ ((8 : ℝ) / 9) := by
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
        calc (1 + |α_y|) ^ 2 ≤ ((1 + 2 * Real.pi * 64) * x ^ (5 * δ₀)) ^ 2 :=
              pow_le_pow_left₀ (by positivity) h1_αy 2
          _ = (1 + 2 * Real.pi * 64) ^ 2 * (x ^ (5 * δ₀) * x ^ (5 * δ₀)) := by ring
          _ = (1 + 2 * Real.pi * 64) ^ 2 * x ^ (10 * δ₀) := by
              rw [← Real.rpow_add hx_pos]; congr 2; ring
      calc C_osc14 * (1 + |α_y|) ^ 2 ≤ max 1 C_osc14 * ((1 + 2 * Real.pi * 64) ^ 2 * x ^ (10 * δ₀)) :=
            mul_le_mul (le_max_right _ _) hsq (by positivity) (by positivity)
        _ = max 1 C_osc14 * (1 + 2 * Real.pi * 64) ^ 2 * x ^ (10 * δ₀) := by ring
    have hM_z : (∫ ξ : ℝ, ‖𝓕 f_z ξ‖) ≤ max 1 C_osc14 * (1 + 2 * Real.pi * 64) ^ 2 * x ^ (10 * δ₀) := by
      refine hz_L1.trans ?_
      have hsq : (1 + |α_z|) ^ 2 ≤ (1 + 2 * Real.pi * 64) ^ 2 * x ^ (10 * δ₀) := by
        calc (1 + |α_z|) ^ 2 ≤ ((1 + 2 * Real.pi * 64) * x ^ (5 * δ₀)) ^ 2 :=
              pow_le_pow_left₀ (by positivity) h1_αz 2
          _ = (1 + 2 * Real.pi * 64) ^ 2 * (x ^ (5 * δ₀) * x ^ (5 * δ₀)) := by ring
          _ = (1 + 2 * Real.pi * 64) ^ 2 * x ^ (10 * δ₀) := by
              rw [← Real.rpow_add hx_pos]; congr 2; ring
      calc C_osc14 * (1 + |α_z|) ^ 2 ≤ max 1 C_osc14 * ((1 + 2 * Real.pi * 64) ^ 2 * x ^ (10 * δ₀)) :=
            mul_le_mul (le_max_right _ _) hsq (by positivity) (by positivity)
        _ = max 1 C_osc14 * (1 + 2 * Real.pi * 64) ^ 2 * x ^ (10 * δ₀) := by ring
    have hX_pow_neg14 : x ^ (5 * δ₀ * (k_tail : ℝ)) * Ξ ^ (1 - (k_tail : ℝ)) ≤ x ^ (-14 : ℝ) := by
      have hΞ_eq : Ξ ^ (1 - (k_tail : ℝ)) = x ^ (6 * δ₀ * (1 - (k_tail : ℝ))) := by
        dsimp only [Ξ]; rw [← Real.rpow_mul hx_pos.le]
      rw [hΞ_eq, ← Real.rpow_add hx_pos]
      refine Real.rpow_le_rpow_of_exponent_le hx1 ?_
      have hk_ge : 15 / δ₀ ≤ (k_tail : ℝ) := by
        have := Nat.le_ceil (15 / δ₀)
        exact this.trans (by exact_mod_cast (by omega : Nat.ceil (15 / δ₀) ≤ k_tail))
      have hkδ : 15 ≤ (k_tail : ℝ) * δ₀ := by
        calc (15 : ℝ) = (15 / δ₀) * δ₀ := by field_simp [hδ₀.ne']
          _ ≤ (k_tail : ℝ) * δ₀ := mul_le_mul_of_nonneg_right hk_ge hδ₀.le
      linarith [hδ₀_le]
    have hT_wq : (∫ ξ in {ξ : ℝ | Ξ < |ξ|}, ‖𝓕 f_wq ξ‖) ≤ max 1 C_log * x ^ (-14 : ℝ) := by
      refine (hwq_tail Ξ hΞ_ge1).trans ?_
      have hx_le : Ξ ^ (1 - (k_tail : ℝ)) ≤ x ^ (-14 : ℝ) :=
        (le_mul_of_one_le_left (Real.rpow_nonneg hΞ_pos.le _) (Real.one_le_rpow hx1 (by positivity))).trans hX_pow_neg14
      exact mul_le_mul (le_max_right _ _) hx_le (Real.rpow_nonneg hΞ_pos.le _) (by positivity)
    have hT_rz : (∫ ξ in {ξ : ℝ | Ξ < |ξ|}, ‖𝓕 f_rz ξ‖) ≤ max 1 C_sub14 * x ^ (-14 : ℝ) := by
      refine (hrz_tail Ξ hΞ_ge1).trans ?_
      have hx_le : Ξ ^ (1 - (k_tail : ℝ)) ≤ x ^ (-14 : ℝ) :=
        (le_mul_of_one_le_left (Real.rpow_nonneg hΞ_pos.le _) (Real.one_le_rpow hx1 (by positivity))).trans hX_pow_neg14
      exact mul_le_mul (le_max_right _ _) hx_le (Real.rpow_nonneg hΞ_pos.le _) (by positivity)
    have hT_D : (∫ ξ in {ξ : ℝ | Ξ < |ξ|}, ‖𝓕 f_D ξ‖) ≤ max 1 C_D14 * x ^ (-14 : ℝ) := by
      refine (hD_tail Ξ hΞ_ge1).trans ?_
      have hx_le : Ξ ^ (1 - (k_tail : ℝ)) ≤ x ^ (-14 : ℝ) :=
        (le_mul_of_one_le_left (Real.rpow_nonneg hΞ_pos.le _) (Real.one_le_rpow hx1 (by positivity))).trans hX_pow_neg14
      exact mul_le_mul (le_max_right _ _) hx_le (Real.rpow_nonneg hΞ_pos.le _) (by positivity)
    have hT_y : (∫ ξ in {ξ : ℝ | Ξ < |ξ|}, ‖𝓕 f_y ξ‖) ≤
        max 1 C_osc14 * (1 + 2 * Real.pi * 64) ^ k_tail * x ^ (-14 : ℝ) := by
      refine (hy_tail Ξ hΞ_ge1).trans ?_
      have hp : (1 + |α_y|) ^ k_tail ≤ (1 + 2 * Real.pi * 64) ^ k_tail * x ^ (5 * δ₀ * (k_tail : ℝ)) := by
        calc (1 + |α_y|) ^ k_tail ≤ ((1 + 2 * Real.pi * 64) * x ^ (5 * δ₀)) ^ k_tail :=
              pow_le_pow_left₀ (by positivity) h1_αy k_tail
          _ = (1 + 2 * Real.pi * 64) ^ k_tail * (x ^ (5 * δ₀)) ^ k_tail := mul_pow _ _ _
          _ = (1 + 2 * Real.pi * 64) ^ k_tail * x ^ (5 * δ₀ * (k_tail : ℝ)) := by
              rw [← Real.rpow_natCast (x ^ (5 * δ₀)) k_tail, ← Real.rpow_mul hx_pos.le, mul_comm (5 * δ₀)]
      calc C_osc14 * (1 + |α_y|) ^ k_tail * Ξ ^ (1 - (k_tail : ℝ))
          ≤ max 1 C_osc14 * ((1 + 2 * Real.pi * 64) ^ k_tail * x ^ (5 * δ₀ * (k_tail : ℝ))) * Ξ ^ (1 - (k_tail : ℝ)) := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul (le_max_right _ _) hp (by positivity) (by positivity))
              (Real.rpow_nonneg hΞ_pos.le _)
        _ = max 1 C_osc14 * (1 + 2 * Real.pi * 64) ^ k_tail * (x ^ (5 * δ₀ * (k_tail : ℝ)) * Ξ ^ (1 - (k_tail : ℝ))) := by ring
        _ ≤ max 1 C_osc14 * (1 + 2 * Real.pi * 64) ^ k_tail * x ^ (-14 : ℝ) :=
            mul_le_mul_of_nonneg_left hX_pow_neg14 (by positivity)
    have hT_z : (∫ ξ in {ξ : ℝ | Ξ < |ξ|}, ‖𝓕 f_z ξ‖) ≤
        max 1 C_osc14 * (1 + 2 * Real.pi * 64) ^ k_tail * x ^ (-14 : ℝ) := by
      refine (hz_tail Ξ hΞ_ge1).trans ?_
      have hp : (1 + |α_z|) ^ k_tail ≤ (1 + 2 * Real.pi * 64) ^ k_tail * x ^ (5 * δ₀ * (k_tail : ℝ)) := by
        calc (1 + |α_z|) ^ k_tail ≤ ((1 + 2 * Real.pi * 64) * x ^ (5 * δ₀)) ^ k_tail :=
              pow_le_pow_left₀ (by positivity) h1_αz k_tail
          _ = (1 + 2 * Real.pi * 64) ^ k_tail * (x ^ (5 * δ₀)) ^ k_tail := mul_pow _ _ _
          _ = (1 + 2 * Real.pi * 64) ^ k_tail * x ^ (5 * δ₀ * (k_tail : ℝ)) := by
              rw [← Real.rpow_natCast (x ^ (5 * δ₀)) k_tail, ← Real.rpow_mul hx_pos.le, mul_comm (5 * δ₀)]
      calc C_osc14 * (1 + |α_z|) ^ k_tail * Ξ ^ (1 - (k_tail : ℝ))
          ≤ max 1 C_osc14 * ((1 + 2 * Real.pi * 64) ^ k_tail * x ^ (5 * δ₀ * (k_tail : ℝ))) * Ξ ^ (1 - (k_tail : ℝ)) := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul (le_max_right _ _) hp (by positivity) (by positivity))
              (Real.rpow_nonneg hΞ_pos.le _)
        _ = max 1 C_osc14 * (1 + 2 * Real.pi * 64) ^ k_tail * (x ^ (5 * δ₀ * (k_tail : ℝ)) * Ξ ^ (1 - (k_tail : ℝ))) := by ring
        _ ≤ max 1 C_osc14 * (1 + 2 * Real.pi * 64) ^ k_tail * x ^ (-14 : ℝ) :=
            mul_le_mul_of_nonneg_left hX_pow_neg14 (by positivity)
    -- Now bound `‖term_d_full - term_d_trunc‖` term by term cleanly!
    have hmoeb_bd : ∀ n : ℕ, ‖(ArithmeticFunction.moebius n : ℂ)‖ ≤ 1 := fun n => by
      rw [Complex.norm_intCast, ← Int.cast_abs]
      exact_mod_cast (by
        by_cases hsq : Squarefree n
        · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq, abs_pow, abs_neg, abs_one, one_pow]
        · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq, abs_zero]; norm_num : |ArithmeticFunction.moebius n| ≤ 1)
    have hsub_sum : (∑ j_a ∈ Finset.range 3, ∑ r₃ ∈ R3_set, ∑ r_k ∈ Rk_set r₃, ∑ r_l ∈ Rl_set r₃ r_k,
          ∑ d ∈ D_set r_k r_l r₃,
            ((ArithmeticFunction.moebius r_k * ArithmeticFunction.moebius r_l : ℤ) : ℂ) * term_d_full j_a r₃ r_k r_l d) -
        (∑ j_a ∈ Finset.range 3, ∑ r₃ ∈ R3_set, ∑ r_k ∈ Rk_set r₃, ∑ r_l ∈ Rl_set r₃ r_k,
          ∑ d ∈ D_set r_k r_l r₃,
            ((ArithmeticFunction.moebius r_k * ArithmeticFunction.moebius r_l : ℤ) : ℂ) * term_d_trunc j_a r₃ r_k r_l d) =
        ∑ j_a ∈ Finset.range 3, ∑ r₃ ∈ R3_set, ∑ r_k ∈ Rk_set r₃, ∑ r_l ∈ Rl_set r₃ r_k,
          ∑ d ∈ D_set r_k r_l r₃,
            ((ArithmeticFunction.moebius r_k * ArithmeticFunction.moebius r_l : ℤ) : ℂ) *
              (term_d_full j_a r₃ r_k r_l d - term_d_trunc j_a r₃ r_k r_l d) := by
      simp_rw [← Finset.sum_sub_distrib, ← mul_sub]
    rw [hsub_sum]
    have hx_5d_pow : x ^ (10 * δ₀) * x ^ (10 * δ₀) * x ^ (-14 : ℝ) ≤ x ^ (-13 : ℝ) := by
      rw [← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]
      refine Real.rpow_le_rpow_of_exponent_le hx1 ?_
      linarith [hδ₀_le]
    have h_per_prod5 : ∀ (q_wq q_y q_z q_rz q_D t_wq t_y t_z t_rz t_D : ℂ),
        ‖q_wq‖ ≤ ∫ ξ : ℝ, ‖𝓕 f_wq ξ‖ → ‖t_wq‖ ≤ ∫ ξ : ℝ, ‖𝓕 f_wq ξ‖ →
          ‖q_wq - t_wq‖ ≤ ∫ ξ in {ξ : ℝ | Ξ < |ξ|}, ‖𝓕 f_wq ξ‖ →
        ‖q_y‖ ≤ ∫ ξ : ℝ, ‖𝓕 f_y ξ‖ → ‖t_y‖ ≤ ∫ ξ : ℝ, ‖𝓕 f_y ξ‖ →
          ‖q_y - t_y‖ ≤ ∫ ξ in {ξ : ℝ | Ξ < |ξ|}, ‖𝓕 f_y ξ‖ →
        ‖q_z‖ ≤ ∫ ξ : ℝ, ‖𝓕 f_z ξ‖ → ‖t_z‖ ≤ ∫ ξ : ℝ, ‖𝓕 f_z ξ‖ →
          ‖q_z - t_z‖ ≤ ∫ ξ in {ξ : ℝ | Ξ < |ξ|}, ‖𝓕 f_z ξ‖ →
        ‖q_rz‖ ≤ ∫ ξ : ℝ, ‖𝓕 f_rz ξ‖ → ‖t_rz‖ ≤ ∫ ξ : ℝ, ‖𝓕 f_rz ξ‖ →
          ‖q_rz - t_rz‖ ≤ ∫ ξ in {ξ : ℝ | Ξ < |ξ|}, ‖𝓕 f_rz ξ‖ →
        ‖q_D‖ ≤ ∫ ξ : ℝ, ‖𝓕 f_D ξ‖ →
          ‖q_D - t_D‖ ≤ ∫ ξ in {ξ : ℝ | Ξ < |ξ|}, ‖𝓕 f_D ξ‖ →
        ‖q_wq * q_y * q_z * q_rz * q_D - t_wq * t_y * t_z * t_rz * t_D‖ ≤
          5 * C_four * (1 + 2 * Real.pi * 64) ^ (k_tail + 4) * x ^ (-13 : ℝ) := fun
        q_wq q_y q_z q_rz q_D t_wq t_y t_z t_rz t_D
        h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 => by
      have h5 := norm_prod5_sub_le h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
      have hM_prod : (∫ ξ : ℝ, ‖𝓕 f_y ξ‖) * (∫ ξ : ℝ, ‖𝓕 f_z ξ‖) ≤
          (max 1 C_osc14) ^ 2 * (1 + 2 * Real.pi * 64) ^ 4 * (x ^ (10 * δ₀) * x ^ (10 * δ₀)) := by
        calc _ ≤ (max 1 C_osc14 * (1 + 2 * Real.pi * 64) ^ 2 * x ^ (10 * δ₀)) *
              (max 1 C_osc14 * (1 + 2 * Real.pi * 64) ^ 2 * x ^ (10 * δ₀)) :=
                mul_le_mul hM_y hM_z (by positivity) (by positivity)
          _ = (max 1 C_osc14) ^ 2 * (1 + 2 * Real.pi * 64) ^ 4 * (x ^ (10 * δ₀) * x ^ (10 * δ₀)) := by ring
      have hC_ge1 : (1 : ℝ) ≤ 1 + 2 * Real.pi * 64 := by linarith [Real.pi_pos]
      have h15 : (4 : ℝ) ≤ 15 / δ₀ := by rw [le_div_iff₀ hδ₀]; linarith [hδ₀_le]
      have hceil_ge4 : 4 ≤ ⌈15 / δ₀⌉₊ := by
        exact_mod_cast (h15.trans (Nat.le_ceil (15 / δ₀)))
      have hk_ge4 : 4 ≤ k_tail := by omega
      have hp_le_k : (1 + 2 * Real.pi * 64) ^ 4 ≤ (1 + 2 * Real.pi * 64) ^ (k_tail + 4) :=
        pow_le_pow_right₀ hC_ge1 (by omega)
      have hp2_le_k : (1 + 2 * Real.pi * 64) ^ (2 + k_tail) ≤ (1 + 2 * Real.pi * 64) ^ (k_tail + 4) :=
        pow_le_pow_right₀ hC_ge1 (by omega)
      have hp_1 : (1 + 2 * Real.pi * 64) ^ k_tail ≤ (1 + 2 * Real.pi * 64) ^ (k_tail + 4) :=
        pow_le_pow_right₀ hC_ge1 (by omega)
      have ht_wq_bd : (∫ ξ in {ξ : ℝ | Ξ < |ξ|}, ‖𝓕 f_wq ξ‖) * (∫ ξ : ℝ, ‖𝓕 f_y ξ‖) * (∫ ξ : ℝ, ‖𝓕 f_z ξ‖) *
          (∫ ξ : ℝ, ‖𝓕 f_rz ξ‖) * (∫ ξ : ℝ, ‖𝓕 f_D ξ‖) ≤
          C_four * (1 + 2 * Real.pi * 64) ^ (k_tail + 4) * x ^ (-13 : ℝ) := by
        calc _ ≤ (max 1 C_log * x ^ (-14 : ℝ)) * (max 1 C_osc14 * (1 + 2 * Real.pi * 64) ^ 2 * x ^ (10 * δ₀)) *
              (max 1 C_osc14 * (1 + 2 * Real.pi * 64) ^ 2 * x ^ (10 * δ₀)) * max 1 C_sub14 * max 1 C_D14 := by
                refine mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul hT_wq hM_y (by positivity) (by positivity))
                  hM_z (by positivity) (by positivity)) hM_rz (by positivity) (by positivity)) hM_D (by positivity) (by positivity)
          _ = C_four * (1 + 2 * Real.pi * 64) ^ 4 * (x ^ (10 * δ₀) * x ^ (10 * δ₀) * x ^ (-14 : ℝ)) := by
              dsimp only [C_four]; ring
          _ ≤ C_four * (1 + 2 * Real.pi * 64) ^ (k_tail + 4) * x ^ (-13 : ℝ) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hp_le_k (by positivity)) hx_5d_pow (by positivity) (by positivity)
      have ht_y_bd : (∫ ξ : ℝ, ‖𝓕 f_wq ξ‖) * (∫ ξ in {ξ : ℝ | Ξ < |ξ|}, ‖𝓕 f_y ξ‖) * (∫ ξ : ℝ, ‖𝓕 f_z ξ‖) *
          (∫ ξ : ℝ, ‖𝓕 f_rz ξ‖) * (∫ ξ : ℝ, ‖𝓕 f_D ξ‖) ≤
          C_four * (1 + 2 * Real.pi * 64) ^ (k_tail + 4) * x ^ (-13 : ℝ) := by
        calc _ ≤ max 1 C_log * (max 1 C_osc14 * (1 + 2 * Real.pi * 64) ^ k_tail * x ^ (-14 : ℝ)) *
              (max 1 C_osc14 * (1 + 2 * Real.pi * 64) ^ 2 * x ^ (10 * δ₀)) * max 1 C_sub14 * max 1 C_D14 := by
                refine mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul hM_wq hT_y (by positivity) (by positivity))
                  hM_z (by positivity) (by positivity)) hM_rz (by positivity) (by positivity)) hM_D (by positivity) (by positivity)
          _ = C_four * (1 + 2 * Real.pi * 64) ^ (2 + k_tail) * (x ^ (10 * δ₀) * x ^ (-14 : ℝ)) := by
              dsimp only [C_four]; rw [pow_add]; ring
          _ ≤ C_four * (1 + 2 * Real.pi * 64) ^ (k_tail + 4) * x ^ (-13 : ℝ) := by
              have hxx : x ^ (10 * δ₀) * x ^ (-14 : ℝ) ≤ x ^ (-13 : ℝ) :=
                (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity)
                  (Real.one_le_rpow hx1 (by positivity))) (by positivity)).trans hx_5d_pow
              exact mul_le_mul (mul_le_mul_of_nonneg_left hp2_le_k (by positivity)) hxx (by positivity) (by positivity)
      have ht_z_bd : (∫ ξ : ℝ, ‖𝓕 f_wq ξ‖) * (∫ ξ : ℝ, ‖𝓕 f_y ξ‖) * (∫ ξ in {ξ : ℝ | Ξ < |ξ|}, ‖𝓕 f_z ξ‖) *
          (∫ ξ : ℝ, ‖𝓕 f_rz ξ‖) * (∫ ξ : ℝ, ‖𝓕 f_D ξ‖) ≤
          C_four * (1 + 2 * Real.pi * 64) ^ (k_tail + 4) * x ^ (-13 : ℝ) := by
        calc _ ≤ max 1 C_log * (max 1 C_osc14 * (1 + 2 * Real.pi * 64) ^ 2 * x ^ (10 * δ₀)) *
              (max 1 C_osc14 * (1 + 2 * Real.pi * 64) ^ k_tail * x ^ (-14 : ℝ)) * max 1 C_sub14 * max 1 C_D14 := by
                refine mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul hM_wq hM_y (by positivity) (by positivity))
                  hT_z (by positivity) (by positivity)) hM_rz (by positivity) (by positivity)) hM_D (by positivity) (by positivity)
          _ = C_four * (1 + 2 * Real.pi * 64) ^ (2 + k_tail) * (x ^ (10 * δ₀) * x ^ (-14 : ℝ)) := by
              dsimp only [C_four]; rw [pow_add]; ring
          _ ≤ C_four * (1 + 2 * Real.pi * 64) ^ (k_tail + 4) * x ^ (-13 : ℝ) := by
              have hxx : x ^ (10 * δ₀) * x ^ (-14 : ℝ) ≤ x ^ (-13 : ℝ) :=
                (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hx1 (by positivity))) (by positivity)).trans hx_5d_pow
              exact mul_le_mul (mul_le_mul_of_nonneg_left hp2_le_k (by positivity)) hxx (by positivity) (by positivity)
      have ht_rz_bd : (∫ ξ : ℝ, ‖𝓕 f_wq ξ‖) * (∫ ξ : ℝ, ‖𝓕 f_y ξ‖) * (∫ ξ : ℝ, ‖𝓕 f_z ξ‖) *
          (∫ ξ in {ξ : ℝ | Ξ < |ξ|}, ‖𝓕 f_rz ξ‖) * (∫ ξ : ℝ, ‖𝓕 f_D ξ‖) ≤
          C_four * (1 + 2 * Real.pi * 64) ^ (k_tail + 4) * x ^ (-13 : ℝ) := by
        calc _ ≤ max 1 C_log * (max 1 C_osc14 * (1 + 2 * Real.pi * 64) ^ 2 * x ^ (10 * δ₀)) *
              (max 1 C_osc14 * (1 + 2 * Real.pi * 64) ^ 2 * x ^ (10 * δ₀)) * (max 1 C_sub14 * x ^ (-14 : ℝ)) * max 1 C_D14 := by
                refine mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul hM_wq hM_y (by positivity) (by positivity))
                  hM_z (by positivity) (by positivity)) hT_rz (by positivity) (by positivity)) hM_D (by positivity) (by positivity)
          _ = C_four * (1 + 2 * Real.pi * 64) ^ 4 * (x ^ (10 * δ₀) * x ^ (10 * δ₀) * x ^ (-14 : ℝ)) := by
              dsimp only [C_four]; ring
          _ ≤ C_four * (1 + 2 * Real.pi * 64) ^ (k_tail + 4) * x ^ (-13 : ℝ) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hp_le_k (by positivity)) hx_5d_pow (by positivity) (by positivity)
      have ht_D_bd : (∫ ξ : ℝ, ‖𝓕 f_wq ξ‖) * (∫ ξ : ℝ, ‖𝓕 f_y ξ‖) * (∫ ξ : ℝ, ‖𝓕 f_z ξ‖) *
          (∫ ξ : ℝ, ‖𝓕 f_rz ξ‖) * (∫ ξ in {ξ : ℝ | Ξ < |ξ|}, ‖𝓕 f_D ξ‖) ≤
          C_four * (1 + 2 * Real.pi * 64) ^ (k_tail + 4) * x ^ (-13 : ℝ) := by
        calc _ ≤ max 1 C_log * (max 1 C_osc14 * (1 + 2 * Real.pi * 64) ^ 2 * x ^ (10 * δ₀)) *
              (max 1 C_osc14 * (1 + 2 * Real.pi * 64) ^ 2 * x ^ (10 * δ₀)) * max 1 C_sub14 * (max 1 C_D14 * x ^ (-14 : ℝ)) := by
                refine mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul hM_wq hM_y (by positivity) (by positivity))
                  hM_z (by positivity) (by positivity)) hM_rz (by positivity) (by positivity)) hT_D (by positivity) (by positivity)
          _ = C_four * (1 + 2 * Real.pi * 64) ^ 4 * (x ^ (10 * δ₀) * x ^ (10 * δ₀) * x ^ (-14 : ℝ)) := by
              dsimp only [C_four]; ring
          _ ≤ C_four * (1 + 2 * Real.pi * 64) ^ (k_tail + 4) * x ^ (-13 : ℝ) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hp_le_k (by positivity)) hx_5d_pow (by positivity) (by positivity)
      linarith
    -- Now sum `htail_d` over `(j_a, r₃, r_k, r_l, d, a, k', l', c)`:
    have h_card_R3 : (R3_set.card : ℝ) ≤ x := by
      have h1 : R3_set.card ≤ R := (Finset.card_le_card (Finset.filter_subset _ _)).trans (Nat.card_divisors_le_self R)
      exact (Nat.cast_le (α := ℝ).mpr (h1.trans (Nat.le_of_dvd hh₁_pos_nat hR_dvd_h₁))).trans
        (hh₁_le_h_top.trans
          (hh_hi.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num) |>.trans_eq (Real.rpow_one x))))
    have h_card_Rk : ∀ r₃ : ℕ, ((Rk_set r₃).card : ℝ) ≤ x := fun r₃ => by
      by_cases h0 : R / r₃ = 0
      · simp [Rk_set, h0]; linarith
      · have h1 : (Rk_set r₃).card ≤ R / r₃ :=
          (Finset.card_le_card (Finset.filter_subset _ _)).trans (Nat.card_divisors_le_self (R / r₃))
        exact (Nat.cast_le (α := ℝ).mpr ((h1.trans (Nat.div_le_self R r₃)).trans (Nat.le_of_dvd hh₁_pos_nat hR_dvd_h₁))).trans
          (hh₁_le_h_top.trans
            (hh_hi.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num) |>.trans_eq (Real.rpow_one x))))
    have h_card_Rl : ∀ r₃ r_k : ℕ, ((Rl_set r₃ r_k).card : ℝ) ≤ x := fun r₃ r_k => by
      by_cases h0 : R / r₃ = 0
      · simp [Rl_set, h0]; linarith
      · have h1 : (Rl_set r₃ r_k).card ≤ R / r₃ :=
          (Finset.card_le_card (Finset.filter_subset _ _)).trans (Nat.card_divisors_le_self (R / r₃))
        exact (Nat.cast_le (α := ℝ).mpr ((h1.trans (Nat.div_le_self R r₃)).trans (Nat.le_of_dvd hh₁_pos_nat hR_dvd_h₁))).trans
          (hh₁_le_h_top.trans
            (hh_hi.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num) |>.trans_eq (Real.rpow_one x))))
    have hK_fl_le : (⌊2 * K⌋₊ : ℝ) ≤ 104 * x := (Nat.floor_le (by positivity)).trans (by linarith)
    have hBrCr_x : B_r * C_r ≤ 41 * x := by
      have hBr_bd : B_r ≤ 8 / 5 * p.B := mul_le_mul_of_nonneg_right (scsSubCenter_le ry) hB_pos.le
      have hCr_bd : C_r ≤ 8 / 5 * p.C := mul_le_mul_of_nonneg_right (scsSubCenter_le rz) hC_pos.le
      calc B_r * C_r ≤ (8 / 5 * p.B) * (8 / 5 * p.C) :=
            mul_le_mul hBr_bd hCr_bd hCr_pos.le (by positivity)
        _ = (64 / 25 : ℝ) * (p.B * p.C) := by ring
        _ ≤ (64 / 25 : ℝ) * (16 * x) := mul_le_mul_of_nonneg_left hBC_x (by positivity)
        _ ≤ 41 * x := by linarith [hx_pos]
    have hx_sqrt_x : Real.sqrt x ≤ x := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num) |>.trans_eq (Real.rpow_one x)
    refine (scs_norm_sum5_le _ _ _ _ _ _).trans ?_
    calc ∑ j_a ∈ Finset.range 3, ∑ r₃ ∈ R3_set, ∑ r_k ∈ Rk_set r₃, ∑ r_l ∈ Rl_set r₃ r_k,
          ∑ d ∈ D_set r_k r_l r₃,
            ‖((ArithmeticFunction.moebius r_k * ArithmeticFunction.moebius r_l : ℤ) : ℂ) *
              (term_d_full j_a r₃ r_k r_l d - term_d_trunc j_a r₃ r_k r_l d)‖
        ≤ ∑ _j_a ∈ Finset.range 3, ∑ _r₃ ∈ R3_set, ∑ _r_k ∈ Rk_set _r₃, ∑ _r_l ∈ Rl_set _r₃ _r_k,
            ∑ _d ∈ D_set _r_k _r_l _r₃,
              (10 ^ 22 : ℝ) * C_four * (1 + 2 * Real.pi * 64) ^ (k_tail + 4) * x ^ (-4 : ℝ) := by
          refine Finset.sum_le_sum fun j_a hj_a => Finset.sum_le_sum fun r₃ hr₃ =>
            Finset.sum_le_sum fun r_k hrk => Finset.sum_le_sum fun r_l hrl =>
            Finset.sum_le_sum fun d hd => ?_
          rw [norm_mul]
          have hmu : ‖((ArithmeticFunction.moebius r_k * ArithmeticFunction.moebius r_l : ℤ) : ℂ)‖ ≤ 1 := by
            push_cast; rw [norm_mul]; exact mul_le_one₀ (hmoeb_bd r_k) (norm_nonneg _) (hmoeb_bd r_l)
          refine (mul_le_mul hmu le_rfl (norm_nonneg _) zero_le_one).trans ?_
          rw [one_mul]
          -- Bound `‖term_d_full - term_d_trunc‖` via `norm_sum_le` + `h_per_prod5`!
          have hr₃_pos : 1 ≤ r₃ := Nat.pos_of_mem_divisors (Finset.mem_filter.mp hr₃).1
          have hrk_pos : 1 ≤ r_k := Nat.pos_of_mem_divisors (Finset.mem_filter.mp hrk).1
          have hrl_pos : 1 ≤ r_l := Nat.pos_of_mem_divisors (Finset.mem_filter.mp hrl).1
          have hd_mem := Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1
          have hd_pos : 1 ≤ d := hd_mem.1
          have hrkl_le_x2 : ((r_k * r_l * d : ℕ) : ℝ) ≤ 104 * x ^ 3 := by
            have hr₃_le_R : r₃ ≤ R := Nat.le_of_dvd hR_pos (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hr₃).1)
            have hrk_x : (r_k : ℝ) ≤ x := by
              have hle : r_k ≤ R := (Nat.le_of_dvd (Nat.div_pos hr₃_le_R hr₃_pos) (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hrk).1)).trans (Nat.div_le_self R r₃)
              exact (Nat.cast_le (α := ℝ).mpr (hle.trans (Nat.le_of_dvd hh₁_pos_nat hR_dvd_h₁))).trans
                (hh₁_le_h_top.trans
                  (hh_hi.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num) |>.trans_eq (Real.rpow_one x))))
            have hrl_x : (r_l : ℝ) ≤ x := by
              have hle : r_l ≤ R := (Nat.le_of_dvd (Nat.div_pos hr₃_le_R hr₃_pos) (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hrl).1)).trans (Nat.div_le_self R r₃)
              exact (Nat.cast_le (α := ℝ).mpr (hle.trans (Nat.le_of_dvd hh₁_pos_nat hR_dvd_h₁))).trans
                (hh₁_le_h_top.trans
                  (hh_hi.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num) |>.trans_eq (Real.rpow_one x))))
            have hd_x : (d : ℝ) ≤ 104 * x := (Nat.cast_le (α := ℝ).mpr hd_mem.2).trans hK_fl_le
            push_cast
            calc (r_k : ℝ) * (r_l : ℝ) * (d : ℝ) ≤ x * x * (104 * x) := by
                  exact mul_le_mul (mul_le_mul hrk_x hrl_x (Nat.cast_nonneg _) hx_pos.le) hd_x (Nat.cast_nonneg _) (by positivity)
              _ = 104 * x ^ 3 := by ring
          dsimp only [term_d_full, term_d_trunc]
          rw [← mul_sub, norm_mul, Complex.norm_natCast]
          simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Nat.cast_nonneg _)).trans ?_
          refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ => norm_sum_le _ _) (Nat.cast_nonneg _)).trans ?_
          refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
            norm_sum_le _ _) (Nat.cast_nonneg _)).trans ?_
          refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
            Finset.sum_le_sum fun _ _ => norm_sum_le _ _) (Nat.cast_nonneg _)).trans ?_
          have hA_card : (((scsADyadSlice p.A j_a).filter
              (fun a : ℕ => scsDyadW0 ((a : ℝ) / p.A) ≠ 0 ∧ a.Coprime (r₃ * r_k * r_l * d))).card : ℝ) ≤ 32 * x := by
            have hsub : (scsADyadSlice p.A j_a).filter (fun a : ℕ => scsDyadW0 ((a : ℝ) / p.A) ≠ 0 ∧ a.Coprime (r₃ * r_k * r_l * d)) ⊆
                Finset.Icc 1 ⌊2 * p.A⌋₊ := fun a ha => by
              have ha0 := (A_props j_a hj_a).2.2.2 a (Finset.mem_filter.mp ha).1
              exact Finset.mem_Icc.mpr ⟨ha0.2.2.1, ha0.2.2.2.1⟩
            have hc : (((scsADyadSlice p.A j_a).filter
                (fun a : ℕ => scsDyadW0 ((a : ℝ) / p.A) ≠ 0 ∧ a.Coprime (r₃ * r_k * r_l * d))).card : ℝ) ≤ (⌊2 * p.A⌋₊ : ℝ) := by
              exact_mod_cast (Finset.card_le_card hsub).trans (by simp)
            exact hc.trans ((Nat.floor_le (by positivity)).trans (by linarith only [hA_x]))
          have hF'_le : max 1 (K_r / ((d * r_k : ℕ) : ℝ)) ≤ 100 * x := by
            have hd_1 : (1 : ℝ) ≤ ((d * r_k : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hd_pos hrk_pos
            have hKr_100 : K_r ≤ 100 * x := by
              dsimp only [K_r]; nlinarith only [scsSubCenter_le rk, hK_52, hK, hx_pos]
            exact max_le (by linarith only [hx1]) ((div_le_self hKr_pos.le hd_1).trans hKr_100)
          have hM'_le : max 1 (L_r / ((d * r_l : ℕ) : ℝ)) ≤ 100 * x := by
            have hd_1 : (1 : ℝ) ≤ ((d * r_l : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hd_pos hrl_pos
            have hLr_100 : L_r ≤ 100 * x := by
              dsimp only [L_r]; nlinarith only [scsSubCenter_le rl, hL_52, hL, hx_pos]
            exact max_le (by linarith only [hx1]) ((div_le_self hLr_pos.le hd_1).trans hLr_100)
          have hinner_akl : ∀ a ∈ (scsADyadSlice p.A j_a).filter (fun a : ℕ => scsDyadW0 ((a : ℝ) / p.A) ≠ 0 ∧ a.Coprime (r₃ * r_k * r_l * d)),
              ∀ k' ∈ (Finset.Icc 1 ⌊2 * max 1 (K_r / ((d * r_k : ℕ) : ℝ))⌋₊).filter (fun k' => scsSubW rk (((d * r_k * k' : ℕ) : ℝ) / K_r) ≠ 0),
              ∀ l' ∈ (Finset.Icc 1 ⌊2 * max 1 (L_r / ((d * r_l : ℕ) : ℝ))⌋₊).filter (fun l' => scsSubW rl (((d * r_l * l' : ℕ) : ℝ) / L_r) ≠ 0),
              ∀ c ∈ (C_win (d * r_k * r_l * r₃)).filter (fun c => (a * p.j * r₃).Coprime c),
                ‖((scsDyadW0 ((a : ℝ) / p.A) : ℝ) : ℂ) *
                    (((scsSubW rk (((d * r_k * k' : ℕ) : ℝ) / K_r) *
                      scsSubW rl (((d * r_l * l' : ℕ) : ℝ) / L_r) : ℝ) : ℂ) *
                    (let q' := d * r_k * r_l * r₃ * c
                     let h₁' := h₁ / (r_k * r_l * r₃)
                     let q_geom : ℝ := (c : ℝ) * Real.sqrt ((a * p.j * r₃ : ℕ) : ℝ)
                     let w_geom : ℝ := 4 * Real.pi * Real.sqrt ((h₁' : ℝ) * ((k' * l' : ℕ) : ℝ)) / q_geom
                     (∫ μ : ℝ, 𝓕 f_wq μ * Complex.exp (2 * ↑Real.pi * Complex.I * (μ : ℂ) * ((Real.log ((q' : ℝ) / p.Q₀) : ℝ) : ℂ))) *
                     ((q' : ℂ) ^ 2)⁻¹ * ((scsBumpLog 7 (Real.log (w_geom / X_eval)) : ℝ) : ℂ) * ((p.A / (a : ℝ) : ℝ) : ℂ) *
                     (∫ r₁ in (-1 / 2 : ℝ)..(1 / 2), ∫ v' in V_lo..V_hi,
                       ((scsSubW ry (Real.exp r₁) * scsCutP p.P (p.A * v' / p.Z₀) : ℝ) : ℂ) *
                       (∫ η₁ : ℝ, 𝓕 f_y η₁ * Complex.exp (2 * ↑Real.pi * Complex.I * (η₁ : ℂ) *
                         ((r₁ + Real.log (((d * r_k * k' : ℕ) : ℝ) / K_r) - Real.log ((q' : ℝ) / p.Q₀) : ℝ) : ℂ))) *
                       (∫ η₂ : ℝ, 𝓕 f_z η₂ * Complex.exp (2 * ↑Real.pi * Complex.I * (η₂ : ℂ) *
                         ((Real.log (v' / (B_r * C_r)) - Real.log ((a : ℝ) / p.A) - r₁ +
                           Real.log (((d * r_l * l' : ℕ) : ℝ) / L_r) - Real.log ((q' : ℝ) / p.Q₀) : ℝ) : ℂ))) *
                       (∫ ξ_rz : ℝ, 𝓕 f_rz ξ_rz * Complex.exp (2 * ↑Real.pi * Complex.I * (ξ_rz : ℂ) *
                         ((Real.log (v' / (B_r * C_r)) - Real.log ((a : ℝ) / p.A) - r₁ : ℝ) : ℂ))) *
                       (∫ ξ_D : ℝ, 𝓕 f_D ξ_D * Complex.exp (2 * ↑Real.pi * Complex.I * (ξ_D : ℂ) *
                         ((Real.log (v' / (B_r * C_r)) - Real.log ((q' : ℝ) / p.Q₀) : ℝ) : ℂ)))) *
                     if hc : (a * p.j * r₃).Coprime c ∧ c ≠ 0 then
                       have : NeZero c := ⟨hc.2⟩
                       kloostermanSum c (h₁' : ZMod c)
                         ((↑(ZMod.unitOfCoprime (a * p.j * r₃) hc.1)⁻¹ : ZMod c) * ((ε : ZMod c) * ((k' * l' : ℕ) : ZMod c)))
                     else 0)) -
                  ((scsDyadW0 ((a : ℝ) / p.A) : ℝ) : ℂ) *
                    (((scsSubW rk (((d * r_k * k' : ℕ) : ℝ) / K_r) *
                      scsSubW rl (((d * r_l * l' : ℕ) : ℝ) / L_r) : ℝ) : ℂ) *
                    (let q' := d * r_k * r_l * r₃ * c
                     let h₁' := h₁ / (r_k * r_l * r₃)
                     let q_geom : ℝ := (c : ℝ) * Real.sqrt ((a * p.j * r₃ : ℕ) : ℝ)
                     let w_geom : ℝ := 4 * Real.pi * Real.sqrt ((h₁' : ℝ) * ((k' * l' : ℕ) : ℝ)) / q_geom
                     (∫ μ in (-Ξ)..Ξ, 𝓕 f_wq μ * Complex.exp (2 * ↑Real.pi * Complex.I * (μ : ℂ) * ((Real.log ((q' : ℝ) / p.Q₀) : ℝ) : ℂ))) *
                     ((q' : ℂ) ^ 2)⁻¹ * ((scsBumpLog 7 (Real.log (w_geom / X_eval)) : ℝ) : ℂ) * ((p.A / (a : ℝ) : ℝ) : ℂ) *
                     (∫ r₁ in (-1 / 2 : ℝ)..(1 / 2), ∫ v' in V_lo..V_hi,
                       ((scsSubW ry (Real.exp r₁) * scsCutP p.P (p.A * v' / p.Z₀) : ℝ) : ℂ) *
                       (∫ η₁ in (-Ξ)..Ξ, 𝓕 f_y η₁ * Complex.exp (2 * ↑Real.pi * Complex.I * (η₁ : ℂ) *
                         ((r₁ + Real.log (((d * r_k * k' : ℕ) : ℝ) / K_r) - Real.log ((q' : ℝ) / p.Q₀) : ℝ) : ℂ))) *
                       (∫ η₂ in (-Ξ)..Ξ, 𝓕 f_z η₂ * Complex.exp (2 * ↑Real.pi * Complex.I * (η₂ : ℂ) *
                         ((Real.log (v' / (B_r * C_r)) - Real.log ((a : ℝ) / p.A) - r₁ +
                           Real.log (((d * r_l * l' : ℕ) : ℝ) / L_r) - Real.log ((q' : ℝ) / p.Q₀) : ℝ) : ℂ))) *
                       (∫ ξ_rz in (-Ξ)..Ξ, 𝓕 f_rz ξ_rz * Complex.exp (2 * ↑Real.pi * Complex.I * (ξ_rz : ℂ) *
                         ((Real.log (v' / (B_r * C_r)) - Real.log ((a : ℝ) / p.A) - r₁ : ℝ) : ℂ))) *
                       (∫ ξ_D in (-Ξ)..Ξ, 𝓕 f_D ξ_D * Complex.exp (2 * ↑Real.pi * Complex.I * (ξ_D : ℂ) *
                         ((Real.log (v' / (B_r * C_r)) - Real.log ((q' : ℝ) / p.Q₀) : ℝ) : ℂ)))) *
                     if hc : (a * p.j * r₃).Coprime c ∧ c ≠ 0 then
                       have : NeZero c := ⟨hc.2⟩
                       kloostermanSum c (h₁' : ZMod c)
                         ((↑(ZMod.unitOfCoprime (a * p.j * r₃) hc.1)⁻¹ : ZMod c) * ((ε : ZMod c) * ((k' * l' : ℕ) : ZMod c)))
                     else 0))‖ ≤
                  10 ^ 10 * C_four * (1 + 2 * Real.pi * 64) ^ (k_tail + 4) * x ^ (-11 : ℝ) := by
            intro a ha k' hk' l' hl' c hc
            have ha_mem := (A_props j_a hj_a).2.2.2 a (Finset.mem_filter.mp ha).1
            have hc_win := Finset.mem_filter.mp (Finset.mem_filter.mp hc).1
            have hc1 : 1 ≤ c := (Finset.mem_Icc.mp hc_win.1).1
            have hc_le : c ≤ Q_hi := (Finset.mem_Icc.mp hc_win.1).2
            have hc_cop : (a * p.j * r₃).Coprime c := (Finset.mem_filter.mp hc).2
            have hq'_pos_nat : 1 ≤ d * r_k * r_l * r₃ * c :=
              Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hd_pos hrk_pos) hrl_pos) hr₃_pos) hc1
            set q' := d * r_k * r_l * r₃ * c
            set h₁' := h₁ / (r_k * r_l * r₃)
            haveI : NeZero c := ⟨Nat.ne_of_gt hc1⟩
            have hkl_bd : ‖kloostermanSum c (h₁' : ZMod c)
                ((↑(ZMod.unitOfCoprime (a * p.j * r₃) hc_cop)⁻¹ : ZMod c) * ((ε : ZMod c) * ((k' * l' : ℕ) : ZMod c)))‖ ≤
                10 ^ 6 * x := by
              exact (norm_kloostermanSum_le_self _ _).trans
                ((Nat.cast_le (α := ℝ).mpr hc_le).trans (hQ_hi_lt.trans (mul_le_mul_of_nonneg_left hx_sqrt_x (by positivity))))
            have hsc_bd : ‖((scsDyadW0 ((a : ℝ) / p.A) : ℝ) : ℂ) *
                ((scsSubW rk (((d * r_k * k' : ℕ) : ℝ) / K_r) * scsSubW rl (((d * r_l * l' : ℕ) : ℝ) / L_r) : ℝ) : ℂ)‖ ≤ 1 := by
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs,
                abs_of_nonneg (scsDyadW0_nonneg _), abs_of_nonneg (mul_nonneg (scsSubW_nonneg _ _) (scsSubW_nonneg _ _))]
              exact mul_le_one₀ (scsDyadW0_le_one _) (mul_nonneg (scsSubW_nonneg _ _) (scsSubW_nonneg _ _))
                (mul_le_one₀ (scsSubW_le_one _ _) (scsSubW_nonneg _ _) (scsSubW_le_one _ _))
            have hpa_bd : ∀ s : ℝ, ‖((q' : ℂ) ^ 2)⁻¹ * ((scsBumpLog 7 s : ℝ) : ℂ) * ((p.A / (a : ℝ) : ℝ) : ℂ)‖ ≤ 2 := fun s => by
              rw [norm_mul, norm_mul, norm_inv, norm_pow, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs,
                Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (scsBumpLog_nonneg _ _),
                abs_of_pos (div_pos hA_pos (by exact_mod_cast ha_mem.2.2.1))]
              have hq1 : (1 : ℝ) ≤ (q' : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hq'_pos_nat)
              have ha2 : p.A / (a : ℝ) ≤ 2 := (div_le_iff₀ (by exact_mod_cast ha_mem.2.2.1)).mpr (by linarith [ha_mem.2.2.2.2.1])
              exact mul_le_mul (mul_le_one₀ (inv_le_one_of_one_le₀ hq1) (scsBumpLog_nonneg _ _) (scsBumpLog_le_one _ _))
                ha2 (by positivity) zero_le_one |>.trans_eq (one_mul 2)
            -- Rewrite `I_wq * (∫ r₁, ∫ v', body) - I_wq' * (∫ r₁, ∫ v', body')` as `∫ r₁, ∫ v', wt * (prod5 - prod5')`!
            let wq_f : ℂ := ∫ μ : ℝ, 𝓕 f_wq μ * Complex.exp (2 * ↑Real.pi * Complex.I * (μ : ℂ) * ((Real.log ((q' : ℝ) / p.Q₀) : ℝ) : ℂ))
            let wq_t : ℂ := ∫ μ in (-Ξ)..Ξ, 𝓕 f_wq μ * Complex.exp (2 * ↑Real.pi * Complex.I * (μ : ℂ) * ((Real.log ((q' : ℝ) / p.Q₀) : ℝ) : ℂ))
            let b_fn : ℂ → ℝ → ℝ → ℂ := fun wq r₁ v' =>
              wq * (((scsSubW ry (Real.exp r₁) * scsCutP p.P (p.A * v' / p.Z₀) : ℝ) : ℂ) *
                (∫ η₁ : ℝ, 𝓕 f_y η₁ * Complex.exp (2 * ↑Real.pi * Complex.I * (η₁ : ℂ) *
                  ((r₁ + Real.log (((d * r_k * k' : ℕ) : ℝ) / K_r) - Real.log ((q' : ℝ) / p.Q₀) : ℝ) : ℂ))) *
                (∫ η₂ : ℝ, 𝓕 f_z η₂ * Complex.exp (2 * ↑Real.pi * Complex.I * (η₂ : ℂ) *
                  ((Real.log (v' / (B_r * C_r)) - Real.log ((a : ℝ) / p.A) - r₁ +
                    Real.log (((d * r_l * l' : ℕ) : ℝ) / L_r) - Real.log ((q' : ℝ) / p.Q₀) : ℝ) : ℂ))) *
                (∫ ξ_rz : ℝ, 𝓕 f_rz ξ_rz * Complex.exp (2 * ↑Real.pi * Complex.I * (ξ_rz : ℂ) *
                  ((Real.log (v' / (B_r * C_r)) - Real.log ((a : ℝ) / p.A) - r₁ : ℝ) : ℂ))) *
                (∫ ξ_D : ℝ, 𝓕 f_D ξ_D * Complex.exp (2 * ↑Real.pi * Complex.I * (ξ_D : ℂ) *
                  ((Real.log (v' / (B_r * C_r)) - Real.log ((q' : ℝ) / p.Q₀) : ℝ) : ℂ))))
            have hdiff_eq : ‖(∫ r₁ in (-1 / 2 : ℝ)..(1 / 2), ∫ v' in V_lo..V_hi, b_fn wq_f r₁ v') -
                (∫ r₁ in (-1 / 2 : ℝ)..(1 / 2), ∫ v' in V_lo..V_hi,
                  wq_t * (((scsSubW ry (Real.exp r₁) * scsCutP p.P (p.A * v' / p.Z₀) : ℝ) : ℂ) *
                    (∫ η₁ in (-Ξ)..Ξ, 𝓕 f_y η₁ * Complex.exp (2 * ↑Real.pi * Complex.I * (η₁ : ℂ) *
                      ((r₁ + Real.log (((d * r_k * k' : ℕ) : ℝ) / K_r) - Real.log ((q' : ℝ) / p.Q₀) : ℝ) : ℂ))) *
                    (∫ η₂ in (-Ξ)..Ξ, 𝓕 f_z η₂ * Complex.exp (2 * ↑Real.pi * Complex.I * (η₂ : ℂ) *
                      ((Real.log (v' / (B_r * C_r)) - Real.log ((a : ℝ) / p.A) - r₁ +
                        Real.log (((d * r_l * l' : ℕ) : ℝ) / L_r) - Real.log ((q' : ℝ) / p.Q₀) : ℝ) : ℂ))) *
                    (∫ ξ_rz in (-Ξ)..Ξ, 𝓕 f_rz ξ_rz * Complex.exp (2 * ↑Real.pi * Complex.I * (ξ_rz : ℂ) *
                      ((Real.log (v' / (B_r * C_r)) - Real.log ((a : ℝ) / p.A) - r₁ : ℝ) : ℂ))) *
                    (∫ ξ_D in (-Ξ)..Ξ, 𝓕 f_D ξ_D * Complex.exp (2 * ↑Real.pi * Complex.I * (ξ_D : ℂ) *
                      ((Real.log (v' / (B_r * C_r)) - Real.log ((q' : ℝ) / p.Q₀) : ℝ) : ℂ)))))‖ ≤
                164 * x * (5 * C_four * (1 + 2 * Real.pi * 64) ^ (k_tail + 4) * x ^ (-13 : ℝ)) := by
              have hfour_cont : ∀ (f : ℝ → ℂ), Integrable (𝓕 f) →
                  Continuous (fun w : ℝ => ∫ ξ : ℝ, 𝓕 f ξ * Complex.exp (2 * ↑Real.pi * Complex.I * (ξ : ℂ) * (w : ℂ))) :=
                fun f hf_int => by
                  have h1 : (fun w : ℝ => ∫ ξ : ℝ, 𝓕 f ξ * Complex.exp (2 * ↑Real.pi * Complex.I * (ξ : ℂ) * (w : ℂ))) =
                      fun w : ℝ => 𝓕 (𝓕 f) (-w) := funext fun w => by
                    rw [Real.fourier_eq']; refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
                    dsimp only; rw [smul_eq_mul, mul_comm, RCLike.inner_apply, conj_trivial]; congr 2; push_cast; ring
                  rw [h1]
                  exact (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂ hf_int).comp continuous_neg
              have hc_full : Continuous (fun p_rv : ℝ × ℝ =>
                  ((scsSubW ry (Real.exp p_rv.1) * scsCutP p.P (p.A * p_rv.2 / p.Z₀) : ℝ) : ℂ) *
                  (∫ η₁ : ℝ, 𝓕 f_y η₁ * Complex.exp (2 * ↑Real.pi * Complex.I * (η₁ : ℂ) *
                    ((p_rv.1 + Real.log (((d * r_k * k' : ℕ) : ℝ) / K_r) - Real.log ((q' : ℝ) / p.Q₀) : ℝ) : ℂ))) *
                  (∫ η₂ : ℝ, 𝓕 f_z η₂ * Complex.exp (2 * ↑Real.pi * Complex.I * (η₂ : ℂ) *
                    ((Real.log (max (V_lo / 2) p_rv.2 / (B_r * C_r)) - Real.log ((a : ℝ) / p.A) - p_rv.1 +
                      Real.log (((d * r_l * l' : ℕ) : ℝ) / L_r) - Real.log ((q' : ℝ) / p.Q₀) : ℝ) : ℂ))) *
                  (∫ ξ_rz : ℝ, 𝓕 f_rz ξ_rz * Complex.exp (2 * ↑Real.pi * Complex.I * (ξ_rz : ℂ) *
                    ((Real.log (max (V_lo / 2) p_rv.2 / (B_r * C_r)) - Real.log ((a : ℝ) / p.A) - p_rv.1 : ℝ) : ℂ))) *
                  (∫ ξ_D : ℝ, 𝓕 f_D ξ_D * Complex.exp (2 * ↑Real.pi * Complex.I * (ξ_D : ℂ) *
                    ((Real.log (max (V_lo / 2) p_rv.2 / (B_r * C_r)) - Real.log ((q' : ℝ) / p.Q₀) : ℝ) : ℂ)))) :=
                scsLow_rv_prod5_cont (V_lo := V_lo) (B_r := B_r) (C_r := C_r) (K_r := K_r) (L_r := L_r)
                  (p_A := p.A) (p_Z₀ := p.Z₀) (a_arg := (a : ℝ)) (rk_arg := ((d * r_k * k' : ℕ) : ℝ))
                  (rl_arg := ((d * r_l * l' : ℕ) : ℝ)) (q_arg := (q' : ℝ)) (p_Q₀ := p.Q₀) (P := p.P) (ry := ry)
                  (F1 := fun w : ℝ => ∫ η₁ : ℝ, 𝓕 f_y η₁ * Complex.exp (2 * ↑Real.pi * Complex.I * (η₁ : ℂ) * (w : ℂ)))
                  (F2 := fun w : ℝ => ∫ η₂ : ℝ, 𝓕 f_z η₂ * Complex.exp (2 * ↑Real.pi * Complex.I * (η₂ : ℂ) * (w : ℂ)))
                  (F3 := fun w : ℝ => ∫ ξ_rz : ℝ, 𝓕 f_rz ξ_rz * Complex.exp (2 * ↑Real.pi * Complex.I * (ξ_rz : ℂ) * (w : ℂ)))
                  (F4 := fun w : ℝ => ∫ ξ_D : ℝ, 𝓕 f_D ξ_D * Complex.exp (2 * ↑Real.pi * Complex.I * (ξ_D : ℂ) * (w : ℂ)))
                  (by dsimp only [V_lo]; positivity) hBr_pos hCr_pos
                  (hfour_cont f_y hy_int) (hfour_cont f_z hz_int) (hfour_cont f_rz hrz_int) (hfour_cont f_D hD_int)
              have hc_trunc : Continuous (fun p_rv : ℝ × ℝ =>
                  ((scsSubW ry (Real.exp p_rv.1) * scsCutP p.P (p.A * p_rv.2 / p.Z₀) : ℝ) : ℂ) *
                  (∫ η₁ in (-Ξ)..Ξ, 𝓕 f_y η₁ * Complex.exp (2 * ↑Real.pi * Complex.I * (η₁ : ℂ) *
                    ((p_rv.1 + Real.log (((d * r_k * k' : ℕ) : ℝ) / K_r) - Real.log ((q' : ℝ) / p.Q₀) : ℝ) : ℂ))) *
                  (∫ η₂ in (-Ξ)..Ξ, 𝓕 f_z η₂ * Complex.exp (2 * ↑Real.pi * Complex.I * (η₂ : ℂ) *
                    ((Real.log (max (V_lo / 2) p_rv.2 / (B_r * C_r)) - Real.log ((a : ℝ) / p.A) - p_rv.1 +
                      Real.log (((d * r_l * l' : ℕ) : ℝ) / L_r) - Real.log ((q' : ℝ) / p.Q₀) : ℝ) : ℂ))) *
                  (∫ ξ_rz in (-Ξ)..Ξ, 𝓕 f_rz ξ_rz * Complex.exp (2 * ↑Real.pi * Complex.I * (ξ_rz : ℂ) *
                    ((Real.log (max (V_lo / 2) p_rv.2 / (B_r * C_r)) - Real.log ((a : ℝ) / p.A) - p_rv.1 : ℝ) : ℂ))) *
                  (∫ ξ_D in (-Ξ)..Ξ, 𝓕 f_D ξ_D * Complex.exp (2 * ↑Real.pi * Complex.I * (ξ_D : ℂ) *
                    ((Real.log (max (V_lo / 2) p_rv.2 / (B_r * C_r)) - Real.log ((q' : ℝ) / p.Q₀) : ℝ) : ℂ)))) :=
                scsLow_rv_prod5_cont (V_lo := V_lo) (B_r := B_r) (C_r := C_r) (K_r := K_r) (L_r := L_r)
                  (p_A := p.A) (p_Z₀ := p.Z₀) (a_arg := (a : ℝ)) (rk_arg := ((d * r_k * k' : ℕ) : ℝ))
                  (rl_arg := ((d * r_l * l' : ℕ) : ℝ)) (q_arg := (q' : ℝ)) (p_Q₀ := p.Q₀) (P := p.P) (ry := ry)
                  (F1 := fun w : ℝ => ∫ η₁ in (-Ξ)..Ξ, 𝓕 f_y η₁ * Complex.exp (2 * ↑Real.pi * Complex.I * (η₁ : ℂ) * (w : ℂ)))
                  (F2 := fun w : ℝ => ∫ η₂ in (-Ξ)..Ξ, 𝓕 f_z η₂ * Complex.exp (2 * ↑Real.pi * Complex.I * (η₂ : ℂ) * (w : ℂ)))
                  (F3 := fun w : ℝ => ∫ ξ_rz in (-Ξ)..Ξ, 𝓕 f_rz ξ_rz * Complex.exp (2 * ↑Real.pi * Complex.I * (ξ_rz : ℂ) * (w : ℂ)))
                  (F4 := fun w : ℝ => ∫ ξ_D in (-Ξ)..Ξ, 𝓕 f_D ξ_D * Complex.exp (2 * ↑Real.pi * Complex.I * (ξ_D : ℂ) * (w : ℂ)))
                  (by dsimp only [V_lo]; positivity) hBr_pos hCr_pos
                  (hfour_cont_f f_y (hosc_c α_y)) (hfour_cont_f f_z (hosc_c α_z))
                  (hfour_cont_f f_rz hrz_c) (hfour_cont_f f_D hD_c)
              have hcl_eq : ∀ v' ∈ Set.Icc V_lo V_hi, max (V_lo / 2) v' = v' := fun v' hv' =>
                max_eq_right (by dsimp only [V_lo] at hv' ⊢; linarith only [hv'.1, mul_pos hBr_pos hCr_pos])
              let F_full_rv : ℝ → ℝ → ℂ := fun r₁ v' => wq_f *
                (((scsSubW ry (Real.exp r₁) * scsCutP p.P (p.A * v' / p.Z₀) : ℝ) : ℂ) *
                  (∫ η₁ : ℝ, 𝓕 f_y η₁ * Complex.exp (2 * ↑Real.pi * Complex.I * (η₁ : ℂ) *
                    ((r₁ + Real.log (((d * r_k * k' : ℕ) : ℝ) / K_r) - Real.log ((q' : ℝ) / p.Q₀) : ℝ) : ℂ))) *
                  (∫ η₂ : ℝ, 𝓕 f_z η₂ * Complex.exp (2 * ↑Real.pi * Complex.I * (η₂ : ℂ) *
                    ((Real.log (max (V_lo / 2) v' / (B_r * C_r)) - Real.log ((a : ℝ) / p.A) - r₁ +
                      Real.log (((d * r_l * l' : ℕ) : ℝ) / L_r) - Real.log ((q' : ℝ) / p.Q₀) : ℝ) : ℂ))) *
                  (∫ ξ_rz : ℝ, 𝓕 f_rz ξ_rz * Complex.exp (2 * ↑Real.pi * Complex.I * (ξ_rz : ℂ) *
                    ((Real.log (max (V_lo / 2) v' / (B_r * C_r)) - Real.log ((a : ℝ) / p.A) - r₁ : ℝ) : ℂ))) *
                  (∫ ξ_D : ℝ, 𝓕 f_D ξ_D * Complex.exp (2 * ↑Real.pi * Complex.I * (ξ_D : ℂ) *
                    ((Real.log (max (V_lo / 2) v' / (B_r * C_r)) - Real.log ((q' : ℝ) / p.Q₀) : ℝ) : ℂ))))
              let F_trunc_rv : ℝ → ℝ → ℂ := fun r₁ v' => wq_t *
                (((scsSubW ry (Real.exp r₁) * scsCutP p.P (p.A * v' / p.Z₀) : ℝ) : ℂ) *
                  (∫ η₁ in (-Ξ)..Ξ, 𝓕 f_y η₁ * Complex.exp (2 * ↑Real.pi * Complex.I * (η₁ : ℂ) *
                    ((r₁ + Real.log (((d * r_k * k' : ℕ) : ℝ) / K_r) - Real.log ((q' : ℝ) / p.Q₀) : ℝ) : ℂ))) *
                  (∫ η₂ in (-Ξ)..Ξ, 𝓕 f_z η₂ * Complex.exp (2 * ↑Real.pi * Complex.I * (η₂ : ℂ) *
                    ((Real.log (max (V_lo / 2) v' / (B_r * C_r)) - Real.log ((a : ℝ) / p.A) - r₁ +
                      Real.log (((d * r_l * l' : ℕ) : ℝ) / L_r) - Real.log ((q' : ℝ) / p.Q₀) : ℝ) : ℂ))) *
                  (∫ ξ_rz in (-Ξ)..Ξ, 𝓕 f_rz ξ_rz * Complex.exp (2 * ↑Real.pi * Complex.I * (ξ_rz : ℂ) *
                    ((Real.log (max (V_lo / 2) v' / (B_r * C_r)) - Real.log ((a : ℝ) / p.A) - r₁ : ℝ) : ℂ))) *
                  (∫ ξ_D in (-Ξ)..Ξ, 𝓕 f_D ξ_D * Complex.exp (2 * ↑Real.pi * Complex.I * (ξ_D : ℂ) *
                    ((Real.log (max (V_lo / 2) v' / (B_r * C_r)) - Real.log ((q' : ℝ) / p.Q₀) : ℝ) : ℂ))))
              have hF_full_c : Continuous (Function.uncurry F_full_rv) := continuous_const.mul hc_full
              have hF_trunc_c : Continuous (Function.uncurry F_trunc_rv) := continuous_const.mul hc_trunc
              have h1_eq : (∫ r₁ in (-1 / 2 : ℝ)..(1 / 2), ∫ v' in V_lo..V_hi, b_fn wq_f r₁ v') =
                  ∫ r₁ in (-1 / 2 : ℝ)..(1 / 2), ∫ v' in V_lo..V_hi, F_full_rv r₁ v' := by
                refine intervalIntegral.integral_congr fun r₁ _ => intervalIntegral.integral_congr fun v' hv' => ?_
                rw [Set.uIcc_of_le hV_le] at hv'
                dsimp only [b_fn, F_full_rv]; rw [hcl_eq v' hv']
              have h2_eq : (∫ r₁ in (-1 / 2 : ℝ)..(1 / 2), ∫ v' in V_lo..V_hi,
                    wq_t * (((scsSubW ry (Real.exp r₁) * scsCutP p.P (p.A * v' / p.Z₀) : ℝ) : ℂ) *
                      (∫ η₁ in (-Ξ)..Ξ, 𝓕 f_y η₁ * Complex.exp (2 * ↑Real.pi * Complex.I * (η₁ : ℂ) *
                        ((r₁ + Real.log (((d * r_k * k' : ℕ) : ℝ) / K_r) - Real.log ((q' : ℝ) / p.Q₀) : ℝ) : ℂ))) *
                      (∫ η₂ in (-Ξ)..Ξ, 𝓕 f_z η₂ * Complex.exp (2 * ↑Real.pi * Complex.I * (η₂ : ℂ) *
                        ((Real.log (v' / (B_r * C_r)) - Real.log ((a : ℝ) / p.A) - r₁ +
                          Real.log (((d * r_l * l' : ℕ) : ℝ) / L_r) - Real.log ((q' : ℝ) / p.Q₀) : ℝ) : ℂ))) *
                      (∫ ξ_rz in (-Ξ)..Ξ, 𝓕 f_rz ξ_rz * Complex.exp (2 * ↑Real.pi * Complex.I * (ξ_rz : ℂ) *
                        ((Real.log (v' / (B_r * C_r)) - Real.log ((a : ℝ) / p.A) - r₁ : ℝ) : ℂ))) *
                      (∫ ξ_D in (-Ξ)..Ξ, 𝓕 f_D ξ_D * Complex.exp (2 * ↑Real.pi * Complex.I * (ξ_D : ℂ) *
                        ((Real.log (v' / (B_r * C_r)) - Real.log ((q' : ℝ) / p.Q₀) : ℝ) : ℂ))))) =
                  ∫ r₁ in (-1 / 2 : ℝ)..(1 / 2), ∫ v' in V_lo..V_hi, F_trunc_rv r₁ v' := by
                refine intervalIntegral.integral_congr fun r₁ _ => intervalIntegral.integral_congr fun v' hv' => ?_
                rw [Set.uIcc_of_le hV_le] at hv'
                dsimp only [F_trunc_rv]; rw [hcl_eq v' hv']
              rw [h1_eq, h2_eq]
              have hint1 : IntervalIntegrable (fun r₁ => ∫ v' in V_lo..V_hi, F_full_rv r₁ v') volume (-1 / 2) (1 / 2) :=
                (continuous_intervalIntegral_of_continuous hV_le hF_full_c).intervalIntegrable _ _
              have hint2 : IntervalIntegrable (fun r₁ => ∫ v' in V_lo..V_hi, F_trunc_rv r₁ v') volume (-1 / 2) (1 / 2) :=
                (continuous_intervalIntegral_of_continuous hV_le hF_trunc_c).intervalIntegrable _ _
              rw [← intervalIntegral.integral_sub hint1 hint2]
              refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 164 * x * (5 * C_four * (1 + 2 * Real.pi * 64) ^ (k_tail + 4) * x ^ (-13 : ℝ))) fun r₁ _ => ?_).trans ?_
              · have hiv1 : IntervalIntegrable (F_full_rv r₁) volume V_lo V_hi :=
                  (hF_full_c.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
                have hiv2 : IntervalIntegrable (F_trunc_rv r₁) volume V_lo V_hi :=
                  (hF_trunc_c.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
                rw [← intervalIntegral.integral_sub hiv1 hiv2]
                refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 5 * C_four * (1 + 2 * Real.pi * 64) ^ (k_tail + 4) * x ^ (-13 : ℝ)) fun v' _ => ?_).trans ?_
                · have hsc : ‖((scsSubW ry (Real.exp r₁) * scsCutP p.P (p.A * v' / p.Z₀) : ℝ) : ℂ)‖ ≤ 1 := by
                    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (scsSubW_nonneg _ _) (scsCutP_nonneg _ _))]
                    exact mul_le_one₀ (scsSubW_le_one _ _) (scsCutP_nonneg _ _) (scsCutP_le_one _ _)
                  let sc := ((scsSubW ry (Real.exp r₁) * scsCutP p.P (p.A * v' / p.Z₀) : ℝ) : ℂ)
                  let g1_f := ∫ η₁ : ℝ, 𝓕 f_y η₁ * Complex.exp (2 * ↑Real.pi * Complex.I * (η₁ : ℂ) *
                    ((r₁ + Real.log (((d * r_k * k' : ℕ) : ℝ) / K_r) - Real.log ((q' : ℝ) / p.Q₀) : ℝ) : ℂ))
                  let g2_f := ∫ η₂ : ℝ, 𝓕 f_z η₂ * Complex.exp (2 * ↑Real.pi * Complex.I * (η₂ : ℂ) *
                    ((Real.log (max (V_lo / 2) v' / (B_r * C_r)) - Real.log ((a : ℝ) / p.A) - r₁ +
                      Real.log (((d * r_l * l' : ℕ) : ℝ) / L_r) - Real.log ((q' : ℝ) / p.Q₀) : ℝ) : ℂ))
                  let g3_f := ∫ ξ_rz : ℝ, 𝓕 f_rz ξ_rz * Complex.exp (2 * ↑Real.pi * Complex.I * (ξ_rz : ℂ) *
                    ((Real.log (max (V_lo / 2) v' / (B_r * C_r)) - Real.log ((a : ℝ) / p.A) - r₁ : ℝ) : ℂ))
                  let g4_f := ∫ ξ_D : ℝ, 𝓕 f_D ξ_D * Complex.exp (2 * ↑Real.pi * Complex.I * (ξ_D : ℂ) *
                    ((Real.log (max (V_lo / 2) v' / (B_r * C_r)) - Real.log ((q' : ℝ) / p.Q₀) : ℝ) : ℂ))
                  let g1_t := ∫ η₁ in (-Ξ)..Ξ, 𝓕 f_y η₁ * Complex.exp (2 * ↑Real.pi * Complex.I * (η₁ : ℂ) *
                    ((r₁ + Real.log (((d * r_k * k' : ℕ) : ℝ) / K_r) - Real.log ((q' : ℝ) / p.Q₀) : ℝ) : ℂ))
                  let g2_t := ∫ η₂ in (-Ξ)..Ξ, 𝓕 f_z η₂ * Complex.exp (2 * ↑Real.pi * Complex.I * (η₂ : ℂ) *
                    ((Real.log (max (V_lo / 2) v' / (B_r * C_r)) - Real.log ((a : ℝ) / p.A) - r₁ +
                      Real.log (((d * r_l * l' : ℕ) : ℝ) / L_r) - Real.log ((q' : ℝ) / p.Q₀) : ℝ) : ℂ))
                  let g3_t := ∫ ξ_rz in (-Ξ)..Ξ, 𝓕 f_rz ξ_rz * Complex.exp (2 * ↑Real.pi * Complex.I * (ξ_rz : ℂ) *
                    ((Real.log (max (V_lo / 2) v' / (B_r * C_r)) - Real.log ((a : ℝ) / p.A) - r₁ : ℝ) : ℂ))
                  let g4_t := ∫ ξ_D in (-Ξ)..Ξ, 𝓕 f_D ξ_D * Complex.exp (2 * ↑Real.pi * Complex.I * (ξ_D : ℂ) *
                    ((Real.log (max (V_lo / 2) v' / (B_r * C_r)) - Real.log ((q' : ℝ) / p.Q₀) : ℝ) : ℂ))
                  have hrew_sub : F_full_rv r₁ v' - F_trunc_rv r₁ v' =
                      sc * (wq_f * g1_f * g2_f * g3_f * g4_f - wq_t * g1_t * g2_t * g3_t * g4_t) := by
                    dsimp only [F_full_rv, F_trunc_rv, sc, g1_f, g2_f, g3_f, g4_f, g1_t, g2_t, g3_t, g4_t]; ring
                  rw [hrew_sub, norm_mul]
                  have hb_wq_f := hfull_bd f_wq (Real.log ((q' : ℝ) / p.Q₀))
                  have hb_wq_t := htrunc_bd f_wq hwq_int (Real.log ((q' : ℝ) / p.Q₀))
                  have hb_wq_s := htrunc_sub f_wq hwq_int (Real.log ((q' : ℝ) / p.Q₀))
                  have hb_y_f := hfull_bd f_y (r₁ + Real.log (((d * r_k * k' : ℕ) : ℝ) / K_r) - Real.log ((q' : ℝ) / p.Q₀))
                  have hb_y_t := htrunc_bd f_y hy_int (r₁ + Real.log (((d * r_k * k' : ℕ) : ℝ) / K_r) - Real.log ((q' : ℝ) / p.Q₀))
                  have hb_y_s := htrunc_sub f_y hy_int (r₁ + Real.log (((d * r_k * k' : ℕ) : ℝ) / K_r) - Real.log ((q' : ℝ) / p.Q₀))
                  have hb_z_f := hfull_bd f_z (Real.log (max (V_lo / 2) v' / (B_r * C_r)) - Real.log ((a : ℝ) / p.A) - r₁ +
                    Real.log (((d * r_l * l' : ℕ) : ℝ) / L_r) - Real.log ((q' : ℝ) / p.Q₀))
                  have hb_z_t := htrunc_bd f_z hz_int (Real.log (max (V_lo / 2) v' / (B_r * C_r)) - Real.log ((a : ℝ) / p.A) - r₁ +
                    Real.log (((d * r_l * l' : ℕ) : ℝ) / L_r) - Real.log ((q' : ℝ) / p.Q₀))
                  have hb_z_s := htrunc_sub f_z hz_int (Real.log (max (V_lo / 2) v' / (B_r * C_r)) - Real.log ((a : ℝ) / p.A) - r₁ +
                    Real.log (((d * r_l * l' : ℕ) : ℝ) / L_r) - Real.log ((q' : ℝ) / p.Q₀))
                  have hb_rz_f := hfull_bd f_rz (Real.log (max (V_lo / 2) v' / (B_r * C_r)) - Real.log ((a : ℝ) / p.A) - r₁)
                  have hb_rz_t := htrunc_bd f_rz hrz_int (Real.log (max (V_lo / 2) v' / (B_r * C_r)) - Real.log ((a : ℝ) / p.A) - r₁)
                  have hb_rz_s := htrunc_sub f_rz hrz_int (Real.log (max (V_lo / 2) v' / (B_r * C_r)) - Real.log ((a : ℝ) / p.A) - r₁)
                  have hb_D_f := hfull_bd f_D (Real.log (max (V_lo / 2) v' / (B_r * C_r)) - Real.log ((q' : ℝ) / p.Q₀))
                  have hb_D_s := htrunc_sub f_D hD_int (Real.log (max (V_lo / 2) v' / (B_r * C_r)) - Real.log ((q' : ℝ) / p.Q₀))
                  refine (mul_le_mul hsc (h_per_prod5 wq_f g1_f g2_f g3_f g4_f wq_t g1_t g2_t g3_t g4_t
                    hb_wq_f hb_wq_t hb_wq_s hb_y_f hb_y_t hb_y_s hb_z_f hb_z_t hb_z_s
                    hb_rz_f hb_rz_t hb_rz_s hb_D_f hb_D_s) (norm_nonneg _) zero_le_one).trans ?_
                  rw [one_mul]
                · have hV_len : |V_hi - V_lo| ≤ 164 * x := by
                    rw [abs_of_nonneg (sub_nonneg.mpr hV_le)]
                    calc V_hi - V_lo = (4 - 1 / 4 : ℝ) * (B_r * C_r) := by dsimp only [V_hi, V_lo]; ring
                      _ ≤ 4 * (41 * x) := mul_le_mul (by norm_num) hBrCr_x (mul_pos hBr_pos hCr_pos).le (by norm_num)
                      _ = 164 * x := by ring
                  calc (5 * C_four * (1 + 2 * Real.pi * 64) ^ (k_tail + 4) * x ^ (-13 : ℝ)) * |V_hi - V_lo|
                      ≤ (5 * C_four * (1 + 2 * Real.pi * 64) ^ (k_tail + 4) * x ^ (-13 : ℝ)) * (164 * x) :=
                        mul_le_mul_of_nonneg_left hV_len (by positivity)
                    _ = 164 * x * (5 * C_four * (1 + 2 * Real.pi * 64) ^ (k_tail + 4) * x ^ (-13 : ℝ)) := by ring
              · norm_num
            have hterm_diff : _ := hdiff_eq
            dsimp only
            rw [dif_pos ⟨hc_cop, by omega⟩]
            have hwq_push : wq_t * (∫ r₁ in (-1 / 2 : ℝ)..(1 / 2), ∫ v' in V_lo..V_hi,
                ((scsSubW ry (Real.exp r₁) * scsCutP p.P (p.A * v' / p.Z₀) : ℝ) : ℂ) *
                  (∫ η₁ in (-Ξ)..Ξ, 𝓕 f_y η₁ * Complex.exp (2 * ↑Real.pi * Complex.I * (η₁ : ℂ) *
                    ((r₁ + Real.log (((d * r_k * k' : ℕ) : ℝ) / K_r) - Real.log ((q' : ℝ) / p.Q₀) : ℝ) : ℂ))) *
                  (∫ η₂ in (-Ξ)..Ξ, 𝓕 f_z η₂ * Complex.exp (2 * ↑Real.pi * Complex.I * (η₂ : ℂ) *
                    ((Real.log (v' / (B_r * C_r)) - Real.log ((a : ℝ) / p.A) - r₁ +
                      Real.log (((d * r_l * l' : ℕ) : ℝ) / L_r) - Real.log ((q' : ℝ) / p.Q₀) : ℝ) : ℂ))) *
                  (∫ ξ_rz in (-Ξ)..Ξ, 𝓕 f_rz ξ_rz * Complex.exp (2 * ↑Real.pi * Complex.I * (ξ_rz : ℂ) *
                    ((Real.log (v' / (B_r * C_r)) - Real.log ((a : ℝ) / p.A) - r₁ : ℝ) : ℂ))) *
                  (∫ ξ_D in (-Ξ)..Ξ, 𝓕 f_D ξ_D * Complex.exp (2 * ↑Real.pi * Complex.I * (ξ_D : ℂ) *
                    ((Real.log (v' / (B_r * C_r)) - Real.log ((q' : ℝ) / p.Q₀) : ℝ) : ℂ)))) =
                ∫ r₁ in (-1 / 2 : ℝ)..(1 / 2), ∫ v' in V_lo..V_hi,
                  wq_t * (((scsSubW ry (Real.exp r₁) * scsCutP p.P (p.A * v' / p.Z₀) : ℝ) : ℂ) *
                    (∫ η₁ in (-Ξ)..Ξ, 𝓕 f_y η₁ * Complex.exp (2 * ↑Real.pi * Complex.I * (η₁ : ℂ) *
                      ((r₁ + Real.log (((d * r_k * k' : ℕ) : ℝ) / K_r) - Real.log ((q' : ℝ) / p.Q₀) : ℝ) : ℂ))) *
                    (∫ η₂ in (-Ξ)..Ξ, 𝓕 f_z η₂ * Complex.exp (2 * ↑Real.pi * Complex.I * (η₂ : ℂ) *
                      ((Real.log (v' / (B_r * C_r)) - Real.log ((a : ℝ) / p.A) - r₁ +
                        Real.log (((d * r_l * l' : ℕ) : ℝ) / L_r) - Real.log ((q' : ℝ) / p.Q₀) : ℝ) : ℂ))) *
                    (∫ ξ_rz in (-Ξ)..Ξ, 𝓕 f_rz ξ_rz * Complex.exp (2 * ↑Real.pi * Complex.I * (ξ_rz : ℂ) *
                      ((Real.log (v' / (B_r * C_r)) - Real.log ((a : ℝ) / p.A) - r₁ : ℝ) : ℂ))) *
                    (∫ ξ_D in (-Ξ)..Ξ, 𝓕 f_D ξ_D * Complex.exp (2 * ↑Real.pi * Complex.I * (ξ_D : ℂ) *
                      ((Real.log (v' / (B_r * C_r)) - Real.log ((q' : ℝ) / p.Q₀) : ℝ) : ℂ)))) := by
              rw [← intervalIntegral.integral_const_mul]; refine intervalIntegral.integral_congr fun r₁ _ => ?_
              exact (intervalIntegral.integral_const_mul _ _).symm
            have hwq_push2 : wq_f * (∫ r₁ in (-1 / 2 : ℝ)..(1 / 2), ∫ v' in V_lo..V_hi,
                ((scsSubW ry (Real.exp r₁) * scsCutP p.P (p.A * v' / p.Z₀) : ℝ) : ℂ) *
                  (∫ η₁ : ℝ, 𝓕 f_y η₁ * Complex.exp (2 * ↑Real.pi * Complex.I * (η₁ : ℂ) *
                    ((r₁ + Real.log (((d * r_k * k' : ℕ) : ℝ) / K_r) - Real.log ((q' : ℝ) / p.Q₀) : ℝ) : ℂ))) *
                  (∫ η₂ : ℝ, 𝓕 f_z η₂ * Complex.exp (2 * ↑Real.pi * Complex.I * (η₂ : ℂ) *
                    ((Real.log (v' / (B_r * C_r)) - Real.log ((a : ℝ) / p.A) - r₁ +
                      Real.log (((d * r_l * l' : ℕ) : ℝ) / L_r) - Real.log ((q' : ℝ) / p.Q₀) : ℝ) : ℂ))) *
                  (∫ ξ_rz : ℝ, 𝓕 f_rz ξ_rz * Complex.exp (2 * ↑Real.pi * Complex.I * (ξ_rz : ℂ) *
                    ((Real.log (v' / (B_r * C_r)) - Real.log ((a : ℝ) / p.A) - r₁ : ℝ) : ℂ))) *
                  (∫ ξ_D : ℝ, 𝓕 f_D ξ_D * Complex.exp (2 * ↑Real.pi * Complex.I * (ξ_D : ℂ) *
                    ((Real.log (v' / (B_r * C_r)) - Real.log ((q' : ℝ) / p.Q₀) : ℝ) : ℂ)))) =
                ∫ r₁ in (-1 / 2 : ℝ)..(1 / 2), ∫ v' in V_lo..V_hi, b_fn wq_f r₁ v' := by
              rw [← intervalIntegral.integral_const_mul]; refine intervalIntegral.integral_congr fun r₁ _ => ?_
              exact (intervalIntegral.integral_const_mul _ _).symm
            have h_reassoc : ∀ (wa wkl wq qinv bmp pA intv kl : ℂ),
                wa * (wkl * (wq * qinv * bmp * pA * intv * kl)) = (wa * wkl) * (qinv * bmp * pA) * (wq * intv) * kl :=
              fun _ _ _ _ _ _ _ _ => by ring
            rw [h_reassoc, h_reassoc, hwq_push2, hwq_push, ← sub_mul, ← mul_sub,
              norm_mul, norm_mul, norm_mul]
            have hx_pow_neg11 : x * x ^ (-13 : ℝ) * x = x ^ (-11 : ℝ) := by
              rw [mul_assoc, mul_comm (x ^ (-13 : ℝ)) x, ← mul_assoc]
              have h1 : x * x * x ^ (-13 : ℝ) = x ^ (2 : ℝ) * x ^ (-13 : ℝ) := by
                rw [Real.rpow_two]; ring
              rw [h1, ← Real.rpow_add hx_pos]; congr 1; norm_num
            calc ‖((scsDyadW0 ((a : ℝ) / p.A) : ℝ) : ℂ) *
                  ((scsSubW rk (((d * r_k * k' : ℕ) : ℝ) / K_r) * scsSubW rl (((d * r_l * l' : ℕ) : ℝ) / L_r) : ℝ) : ℂ)‖ *
                ‖((q' : ℂ) ^ 2)⁻¹ * ((scsBumpLog 7 (Real.log (4 * Real.pi * Real.sqrt ((h₁' : ℝ) * ((k' * l' : ℕ) : ℝ)) /
                    ((c : ℝ) * Real.sqrt ((a * p.j * r₃ : ℕ) : ℝ)) / X_eval)) : ℝ) : ℂ) * ((p.A / (a : ℝ) : ℝ) : ℂ)‖ *
                ‖(∫ r₁ in (-1 / 2 : ℝ)..(1 / 2), ∫ v' in V_lo..V_hi, b_fn wq_f r₁ v') - _‖ *
                ‖kloostermanSum c (h₁' : ZMod c) _‖
                ≤ 1 * 2 * (164 * x * (5 * C_four * (1 + 2 * Real.pi * 64) ^ (k_tail + 4) * x ^ (-13 : ℝ))) * (10 ^ 6 * x) := by
                  exact mul_le_mul (mul_le_mul (mul_le_mul hsc_bd (hpa_bd _) (norm_nonneg _) zero_le_one)
                    hterm_diff (norm_nonneg _) (by positivity)) hkl_bd (norm_nonneg _) (by positivity)
              _ = (1640 * 10 ^ 6) * (C_four * (1 + 2 * Real.pi * 64) ^ (k_tail + 4) * x ^ (-11 : ℝ)) := by
                  rw [← hx_pow_neg11]; ring
              _ ≤ 10 ^ 10 * (C_four * (1 + 2 * Real.pi * 64) ^ (k_tail + 4) * x ^ (-11 : ℝ)) :=
                  mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
              _ = _ := by ring
          -- Sum `hinner_akl` over `(a, k', l', c)` and multiply by `hrkl_le_x2`!
          have hC_win_card : ∀ a : ℕ, (((C_win (d * r_k * r_l * r₃)).filter (fun c => (a * p.j * r₃).Coprime c)).card : ℝ) ≤
              10 ^ 6 * Real.sqrt x := fun a => by
            have hsub : (C_win (d * r_k * r_l * r₃)).filter (fun c => (a * p.j * r₃).Coprime c) ⊆ Finset.Icc 1 Q_hi :=
              fun c hc => (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).1
            have hc : (((C_win (d * r_k * r_l * r₃)).filter (fun c => (a * p.j * r₃).Coprime c)).card : ℝ) ≤ (Q_hi : ℝ) := by
              exact_mod_cast (Finset.card_le_card hsub).trans (by simp)
            exact hc.trans hQ_hi_lt
          have hK_card : (((Finset.Icc 1 ⌊2 * max 1 (K_r / ((d * r_k : ℕ) : ℝ))⌋₊).filter
              (fun k' => scsSubW rk (((d * r_k * k' : ℕ) : ℝ) / K_r) ≠ 0)).card : ℝ) ≤ 200 * x := by
            have h1 : (((Finset.Icc 1 ⌊2 * max 1 (K_r / ((d * r_k : ℕ) : ℝ))⌋₊).filter
                (fun k' => scsSubW rk (((d * r_k * k' : ℕ) : ℝ) / K_r) ≠ 0)).card : ℝ) ≤
                (⌊2 * max 1 (K_r / ((d * r_k : ℕ) : ℝ))⌋₊ : ℝ) := by
              exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp)
            exact h1.trans ((Nat.floor_le (by positivity)).trans (by linarith [hF'_le]))
          have hL_card : (((Finset.Icc 1 ⌊2 * max 1 (L_r / ((d * r_l : ℕ) : ℝ))⌋₊).filter
              (fun l' => scsSubW rl (((d * r_l * l' : ℕ) : ℝ) / L_r) ≠ 0)).card : ℝ) ≤ 200 * x := by
            have h1 : (((Finset.Icc 1 ⌊2 * max 1 (L_r / ((d * r_l : ℕ) : ℝ))⌋₊).filter
                (fun l' => scsSubW rl (((d * r_l * l' : ℕ) : ℝ) / L_r) ≠ 0)).card : ℝ) ≤
                (⌊2 * max 1 (L_r / ((d * r_l : ℕ) : ℝ))⌋₊ : ℝ) := by
              exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp)
            exact h1.trans ((Nat.floor_le (by positivity)).trans (by linarith [hM'_le]))
          set B_c : ℝ := 10 ^ 10 * C_four * (1 + 2 * Real.pi * 64) ^ (k_tail + 4) * x ^ (-11 : ℝ)
          have hB_c_nn : 0 ≤ B_c := by positivity
          have hsqrt_512 : (512 : ℝ) ≤ Real.sqrt x := by
            have h1 : (512 : ℝ) ^ 2 ≤ x := by linarith [hx_ge18]
            calc (512 : ℝ) = Real.sqrt ((512 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
              _ ≤ Real.sqrt x := Real.sqrt_le_sqrt h1
          have hx_pow_neg4 : x ^ 3 * (x * x * x * Real.sqrt x * x ^ (-11 : ℝ)) ≤
              (1 / 512 : ℝ) * x ^ (-4 : ℝ) := by
            have hrw : Real.sqrt x = x ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow x
            have h1 : x ^ 3 * (x * x * x * Real.sqrt x * x ^ (-11 : ℝ)) =
                (Real.sqrt x)⁻¹ * x ^ (-4 : ℝ) := by
              have hx6 : x ^ 3 * (x * x * x) = x ^ (6 : ℝ) := by
                rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
              rw [hrw]
              calc x ^ 3 * (x * x * x * x ^ (1 / 2 : ℝ) * x ^ (-11 : ℝ))
                  = (x ^ 3 * (x * x * x)) * x ^ (1 / 2 : ℝ) * x ^ (-11 : ℝ) := by ring
                _ = x ^ (6 : ℝ) * x ^ (1 / 2 : ℝ) * x ^ (-11 : ℝ) := by rw [hx6]
                _ = x ^ (-(1 / 2 : ℝ)) * x ^ (-4 : ℝ) := by
                    rw [← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]
                    congr 1; norm_num
                _ = (x ^ (1 / 2 : ℝ))⁻¹ * x ^ (-4 : ℝ) := by rw [Real.rpow_neg hx_pos.le]
            rw [h1]
            exact mul_le_mul_of_nonneg_right ((inv_le_comm₀ (by positivity) (by norm_num)).mpr (by linarith)) (by positivity)
          have hsum_c_le : ∀ a ∈ (scsADyadSlice p.A j_a).filter
              (fun a : ℕ => scsDyadW0 ((a : ℝ) / p.A) ≠ 0 ∧ a.Coprime (r₃ * r_k * r_l * d)),
              ∀ k' ∈ (Finset.Icc 1 ⌊2 * max 1 (K_r / ((d * r_k : ℕ) : ℝ))⌋₊).filter
                (fun k' => scsSubW rk (((d * r_k * k' : ℕ) : ℝ) / K_r) ≠ 0),
              ∀ l' ∈ (Finset.Icc 1 ⌊2 * max 1 (L_r / ((d * r_l : ℕ) : ℝ))⌋₊).filter
                (fun l' => scsSubW rl (((d * r_l * l' : ℕ) : ℝ) / L_r) ≠ 0),
              (∑ _c ∈ (C_win (d * r_k * r_l * r₃)).filter (fun c => (a * p.j * r₃).Coprime c), B_c) ≤
                (10 ^ 6 * Real.sqrt x) * B_c := fun a _ _ _ _ _ => by
            rw [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (hC_win_card a) hB_c_nn
          refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun k' hk' =>
            Finset.sum_le_sum fun l' hl' =>
              (Finset.sum_le_sum fun c hc => hinner_akl a ha k' hk' l' hl' c hc).trans
                (hsum_c_le a ha k' hk' l' hl'))
            (by positivity)).trans ?_
          simp only [Finset.sum_const, nsmul_eq_mul]
          have h_akl_prod : ((((scsADyadSlice p.A j_a).filter
              (fun a : ℕ => scsDyadW0 ((a : ℝ) / p.A) ≠ 0 ∧ a.Coprime (r₃ * r_k * r_l * d))).card : ℝ) *
              ((((Finset.Icc 1 ⌊2 * max 1 (K_r / ((d * r_k : ℕ) : ℝ))⌋₊).filter
                (fun k' => scsSubW rk (((d * r_k * k' : ℕ) : ℝ) / K_r) ≠ 0)).card : ℝ) *
              ((((Finset.Icc 1 ⌊2 * max 1 (L_r / ((d * r_l : ℕ) : ℝ))⌋₊).filter
                (fun l' => scsSubW rl (((d * r_l * l' : ℕ) : ℝ) / L_r) ≠ 0)).card : ℝ) *
                ((10 ^ 6 * Real.sqrt x) * B_c)))) ≤
              (32 * x) * (200 * x) * (200 * x) * (10 ^ 6 * Real.sqrt x) * B_c := by
            refine (mul_le_mul hA_card (mul_le_mul hK_card (mul_le_mul_of_nonneg_right hL_card (by positivity))
              (by positivity) (by positivity)) (by positivity) (by positivity)).trans_eq (by ring)
          refine (mul_le_mul hrkl_le_x2 h_akl_prod (by positivity) (by positivity)).trans ?_
          calc (104 * x ^ 3) * ((32 * x) * (200 * x) * (200 * x) * (10 ^ 6 * Real.sqrt x) * B_c)
              = (104 * 32 * 200 * 200 * 10 ^ 16) * C_four * (1 + 2 * Real.pi * 64) ^ (k_tail + 4) *
                  (x ^ 3 * (x * x * x * Real.sqrt x * x ^ (-11 : ℝ))) := by
                dsimp only [B_c]; ring
            _ ≤ (104 * 32 * 200 * 200 * 10 ^ 16) * C_four * (1 + 2 * Real.pi * 64) ^ (k_tail + 4) *
                  ((1 / 512 : ℝ) * x ^ (-4 : ℝ)) :=
                mul_le_mul_of_nonneg_left hx_pow_neg4 (by positivity)
            _ ≤ (10 ^ 22 : ℝ) * C_four * (1 + 2 * Real.pi * 64) ^ (k_tail + 4) * x ^ (-4 : ℝ) := by
                have hnum : (104 * 32 * 200 * 200 * 10 ^ 16 : ℝ) * (1 / 512) ≤ 10 ^ 22 := by norm_num
                calc _ = ((104 * 32 * 200 * 200 * 10 ^ 16 : ℝ) * (1 / 512)) * C_four *
                        (1 + 2 * Real.pi * 64) ^ (k_tail + 4) * x ^ (-4 : ℝ) := by ring
                  _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                        (mul_le_mul_of_nonneg_right hnum (by positivity)) (by positivity)) (by positivity)
        _ ≤ C_tail_tot * x ^ ((8 : ℝ) / 9) := by
          set T_d : ℝ := (10 ^ 22 : ℝ) * C_four * (1 + 2 * Real.pi * 64) ^ (k_tail + 4) * x ^ (-4 : ℝ)
          have hT_nn : 0 ≤ T_d := by positivity
          have hD_card : ∀ r_k r_l r₃, ((D_set r_k r_l r₃).card : ℝ) ≤ 104 * x := fun r_k r_l r₃ => by
            have h1 : ((D_set r_k r_l r₃).card : ℝ) ≤ (⌊2 * K⌋₊ : ℝ) := by
              exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp)
            exact h1.trans hK_fl_le
          have h5sum : ∑ _j_a ∈ Finset.range 3, ∑ _r₃ ∈ R3_set, ∑ _r_k ∈ Rk_set _r₃, ∑ _r_l ∈ Rl_set _r₃ _r_k,
                ∑ _d ∈ D_set _r_k _r_l _r₃, T_d ≤ 3 * x * x * x * (104 * x) * T_d := by
            calc ∑ _j_a ∈ Finset.range 3, ∑ _r₃ ∈ R3_set, ∑ _r_k ∈ Rk_set _r₃, ∑ _r_l ∈ Rl_set _r₃ _r_k,
                  ∑ _d ∈ D_set _r_k _r_l _r₃, T_d
                ≤ ∑ _j_a ∈ Finset.range 3, ∑ _r₃ ∈ R3_set, ∑ _r_k ∈ Rk_set _r₃, ∑ _r_l ∈ Rl_set _r₃ _r_k,
                    (104 * x) * T_d := by
                  refine Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
                    Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => ?_
                  rw [Finset.sum_const, nsmul_eq_mul]
                  exact mul_le_mul_of_nonneg_right (hD_card _ _ _) hT_nn
              _ ≤ ∑ _j_a ∈ Finset.range 3, ∑ _r₃ ∈ R3_set, ∑ _r_k ∈ Rk_set _r₃, x * ((104 * x) * T_d) := by
                  refine Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => ?_
                  rw [Finset.sum_const, nsmul_eq_mul]
                  exact mul_le_mul_of_nonneg_right (h_card_Rl _ _) (by positivity)
              _ ≤ ∑ _j_a ∈ Finset.range 3, ∑ _r₃ ∈ R3_set, x * (x * ((104 * x) * T_d)) := by
                  refine Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => ?_
                  rw [Finset.sum_const, nsmul_eq_mul]
                  exact mul_le_mul_of_nonneg_right (h_card_Rk _) (by positivity)
              _ ≤ ∑ _j_a ∈ Finset.range 3, x * (x * (x * ((104 * x) * T_d))) := by
                  refine Finset.sum_le_sum fun _ _ => ?_
                  rw [Finset.sum_const, nsmul_eq_mul]
                  exact mul_le_mul_of_nonneg_right h_card_R3 (by positivity)
              _ = 3 * x * x * x * (104 * x) * T_d := by
                  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; norm_num; ring
          have hx4 : x * x * x * x * x ^ (-4 : ℝ) = 1 := by
            have h1 : x * x * x * x = x ^ (4 : ℝ) := by
              rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
            rw [h1, ← Real.rpow_add hx_pos, show (4 : ℝ) + (-4 : ℝ) = 0 by norm_num, Real.rpow_zero]
          have hx89 : (1 : ℝ) ≤ x ^ ((8 : ℝ) / 9) := Real.one_le_rpow hx1 (by norm_num)
          calc _ ≤ 3 * x * x * x * (104 * x) * T_d := h5sum
            _ = (312 * 10 ^ 22 : ℝ) * C_four * (1 + 2 * Real.pi * 64) ^ (k_tail + 4) * (x * x * x * x * x ^ (-4 : ℝ)) := by
                dsimp only [T_d]; ring
            _ = (312 * 10 ^ 22 : ℝ) * C_four * (1 + 2 * Real.pi * 64) ^ (k_tail + 4) * 1 := by rw [hx4]
            _ ≤ C_tail_tot * x ^ ((8 : ℝ) / 9) := by
                dsimp only [C_tail_tot]
                exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (by positivity))
                  hx89 zero_le_one (by positivity)

  have hmain_eq : scsLowMainSum x p K L sk sl ry rz rk rl (x ^ (6 * δ₀)) X_eval_arg =
      ∑ j_a ∈ Finset.range 3, ∑ r₃ ∈ R3_set, ∑ r_k ∈ Rk_set r₃, ∑ r_l ∈ Rl_set r₃ r_k,
        ∑ d ∈ D_set r_k r_l r₃,
          ((ArithmeticFunction.moebius r_k * ArithmeticFunction.moebius r_l : ℤ) : ℂ) * term_d_trunc j_a r₃ r_k r_l d := rfl
  rw [hselberg_eq, hmain_eq]
  exact htail_tot

end Bfi47Scs
