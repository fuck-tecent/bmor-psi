import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.ScsPoisson2DHighCov

/-!
Part 2 (`τ₃ * d` shifted convolution at `x^(8/9 + ε)`, `1 ≤ h ≤ x^(2/3)`):
High-Oscillation Fourier Truncation (`ScsPoisson2DHighCore`).
-/

noncomputable section

namespace Bfi47Scs

open Complex Finset Filter MeasureTheory Set
open scoped FourierTransform BigOperators ContDiff Topology
open Goldbach.Dyadic2k.HighModulus
open Goldbach.Dyadic2k.HighModulus.BilateralLocal

/-- Truncated per-`d` High-Oscillation term (`μ`, `η_y`, `η_z`, `ξ_D` truncated to `[-Ξ, Ξ]`). -/
def scsHighTermDTrunc {x : ℝ} {h : ℕ} (p : ScsSmoothBoxParams x h) (K L : ℝ)
    (sk sl : ℤ) (ry rz rk rl : Fin 3) (Ξ X_eval : ℝ) (j_a r₃ r_k r_l d : ℕ) : ℂ :=
  let B_r : ℝ := scsSubCenter ry * p.B
  let C_r : ℝ := scsSubCenter rz * p.C
  let K_r : ℝ := scsSubCenter rk * K
  let L_r : ℝ := scsSubCenter rl * L
  let V_a : ℝ := B_r * C_r / 32
  let V_b : ℝ := 32 * B_r * C_r
  let T₀ : ℝ := Real.sqrt (K_r * B_r / (L_r * C_r))
  let sgn : ℝ := -(sk : ℝ)
  let c_lam : ℝ := 2 * Real.pi * Real.sqrt (K_r * L_r) / p.Q₀
  let h₁ : ℕ := p.h₁
  let ε : ℤ := -(sk * sl)
  let t_D : ℝ := Real.log (2 * (p.j : ℝ) * p.A * B_r * C_r / (p.Q₀ * Real.sqrt x))
  let f_wq : ℝ → ℂ := scsWqLog p.α_q
  let f_ry : ℝ → ℂ := scsSubWLog14 ry
  let f_rz : ℝ → ℂ := scsSubWLog14 rz
  let f_D : ℝ → ℂ := if p.isSum2 then scsStepSep14 t_D else scsBumpLog14Osc 0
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
          let h₁' := h₁ / (r_k * r_l * r₃)
          let q_geom : ℝ := (c : ℝ) * Real.sqrt ((a * p.j * r₃ : ℕ) : ℝ)
          let w_geom : ℝ := 4 * Real.pi * Real.sqrt ((h₁' : ℝ) * ((k' * l' : ℕ) : ℝ)) / q_geom
          let u_geom : ℝ := (1 / 2 : ℝ) * Real.log (((d * r_k * k' : ℕ) : ℝ) / K_r) +
            (1 / 2 : ℝ) * Real.log (((d * r_l * l' : ℕ) : ℝ) / L_r) +
            (1 / 2 : ℝ) * Real.log (p.A / (a : ℝ)) - Real.log ((q' : ℝ) / p.Q₀)
          (∫ μ in (-Ξ)..Ξ, 𝓕 f_wq μ * Complex.exp (2 * ↑Real.pi * Complex.I * (μ : ℂ) * ((Real.log ((q' : ℝ) / p.Q₀) : ℝ) : ℂ))) *
          ((q' : ℂ) ^ 2)⁻¹ * ((scsBumpLog 7 (Real.log (w_geom / X_eval)) : ℝ) : ℂ) *
          ((p.A / (a : ℝ) : ℝ) : ℂ) *
          (∫ v' in V_a..V_b, ∫ t in (1 / 100 : ℝ)..(100 : ℝ),
            ((scsBumpPos (B_r * C_r / 16) (16 * B_r * C_r) v' * scsCutP p.P (p.A * v' / p.Z₀) *
              scsBumpPos (T₀ / 8) (8 * T₀) t * t⁻¹ : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((sgn * 2 * (c_lam * Real.sqrt v') * Real.exp u_geom : ℝ) : ℂ)) *
            Complex.exp (Complex.I * ((sgn * (c_lam * Real.sqrt v' * Real.exp u_geom) * (t - 1) ^ 2 / t : ℝ) : ℂ)) *
            (∫ η_y in (-Ξ)..Ξ, 𝓕 f_ry η_y * Complex.exp (2 * ↑Real.pi * Complex.I * (η_y : ℂ) *
              ((1 / 2 * Real.log (v' / (B_r * C_r)) - 1 / 2 * Real.log ((a : ℝ) / p.A) + Real.log (t / T₀) +
                1 / 2 * Real.log (((d * r_l * l' : ℕ) : ℝ) / L_r) - 1 / 2 * Real.log (((d * r_k * k' : ℕ) : ℝ) / K_r) : ℝ) : ℂ))) *
            (∫ η_z in (-Ξ)..Ξ, 𝓕 f_rz η_z * Complex.exp (2 * ↑Real.pi * Complex.I * (η_z : ℂ) *
              ((1 / 2 * Real.log (v' / (B_r * C_r)) - 1 / 2 * Real.log ((a : ℝ) / p.A) - Real.log (t / T₀) +
                1 / 2 * Real.log (((d * r_k * k' : ℕ) : ℝ) / K_r) - 1 / 2 * Real.log (((d * r_l * l' : ℕ) : ℝ) / L_r) : ℝ) : ℂ))) *
            (∫ ξ_D in (-Ξ)..Ξ, 𝓕 f_D ξ_D * Complex.exp (2 * ↑Real.pi * Complex.I * (ξ_D : ℂ) *
              ((Real.log (v' / (B_r * C_r)) - Real.log ((q' : ℝ) / p.Q₀) : ℝ) : ℂ)))) *
          if hc : (a * p.j * r₃).Coprime c ∧ c ≠ 0 then
            have : NeZero c := ⟨hc.2⟩
            kloostermanSum c (h₁' : ZMod c)
              ((↑(ZMod.unitOfCoprime (a * p.j * r₃) hc.1)⁻¹ : ZMod c) * ((ε : ZMod c) * ((k' * l' : ℕ) : ZMod c)))
          else 0

/-- Full truncated High-Oscillation main sum over `(j_a, r₃, r_k, r_l, d)`. -/
def scsHighMainSum {x : ℝ} {h : ℕ} (p : ScsSmoothBoxParams x h) (K L : ℝ)
    (sk sl : ℤ) (ry rz rk rl : Fin 3) (Ξ X_eval : ℝ) : ℂ :=
  let h₁ : ℕ := p.h₁
  let R : ℕ := ∏ pr ∈ h₁.primeFactors, pr
  let K_r : ℝ := scsSubCenter rk * K
  let L_r : ℝ := scsSubCenter rl * L
  let R3_set := R.divisors.filter (fun r₃ => r₃.Coprime p.j)
  let Rk_set := fun r₃ : ℕ => (R / r₃).divisors.filter (fun r_k => r_k.Coprime p.j)
  let Rl_set := fun r₃ r_k : ℕ => (R / r₃).divisors.filter (fun r_l => r_l.Coprime p.j ∧ r_k * r_l ∣ h₁ / r₃)
  let D_set := fun r_k r_l r₃ : ℕ => (Finset.Icc 1 ⌊2 * K⌋₊).filter (fun d =>
    d.Coprime (p.j * r₃) ∧ ((d * r_k : ℕ) : ℝ) ≤ 4 / 3 * K_r ∧ ((d * r_l : ℕ) : ℝ) ≤ 4 / 3 * L_r)
  ∑ j_a ∈ Finset.range 3, ∑ r₃ ∈ R3_set, ∑ r_k ∈ Rk_set r₃, ∑ r_l ∈ Rl_set r₃ r_k,
    ∑ d ∈ D_set r_k r_l r₃,
      ((ArithmeticFunction.moebius r_k * ArithmeticFunction.moebius r_l : ℤ) : ℂ) *
        scsHighTermDTrunc p K L sk sl ry rz rk rl Ξ X_eval j_a r₃ r_k r_l d

/-- Continuity of the 4 Fourier transforms (`f_wq`, `scsSubWLog14 r`, `f_D`) used in `ScsPoisson2DHigh`. -/
theorem scsHigh_fourier_cont {x : ℝ} {h : ℕ} (p : ScsSmoothBoxParams x h) (ry rz : Fin 3) (t_D : ℝ) :
    Continuous (𝓕 (scsWqLog p.α_q)) ∧
    Continuous (𝓕 (scsSubWLog14 ry)) ∧
    Continuous (𝓕 (scsSubWLog14 rz)) ∧
    Continuous (𝓕 (if p.isSum2 then scsStepSep14 t_D else scsBumpLog14Osc 0)) := by
  have h_int_f : ∀ (f : ℝ → ℂ), Continuous f → (∀ w ∉ Set.Icc (-15 : ℝ) 15, f w = 0) →
      Continuous (𝓕 f) := fun f hf_c hf_s =>
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂
      (hf_c.integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact isCompact_Icc
        (fun w hw => by by_contra hnot; exact hw (hf_s w hnot))))
  have hf_wq_cont : Continuous (𝓕 (scsWqLog p.α_q)) :=
    h_int_f _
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
  have hsub_c : ∀ r : Fin 3, Continuous (𝓕 (scsSubWLog14 r)) := fun r =>
    h_int_f _ (Complex.continuous_ofReal.comp (((scsBumpLog_contDiff 14).continuous).mul
      ((scsSubW_contDiff r).continuous.comp Real.continuous_exp)))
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
    · simp only [hsum, Bool.false_eq_true, ↓reduceIte]
      exact h_int_f _ ((Complex.continuous_ofReal.comp (scsBumpLog_contDiff 14).continuous).mul
        (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_const.mul Real.continuous_exp)))))
        fun w hw => by
          dsimp only [scsBumpLog14Osc]
          rw [scsBumpLog_eq_zero_of_not_mem (fun h => hw ⟨by linarith [h.1], by linarith [h.2]⟩),
            Complex.ofReal_zero, zero_mul]
  exact ⟨hf_wq_cont, hsub_c ry, hsub_c rz, hD_c⟩

private lemma scsHigh_vt_diff_le {x V_a V_b C_four Ξ : ℝ}
    (_hV_le : V_a ≤ V_b) (hV_len : |V_b - V_a| ≤ 1400 * x)
    {f_ry f_rz f_D : ℝ → ℂ}
    (hry_int : Integrable (𝓕 f_ry)) (hrz_int : Integrable (𝓕 f_rz)) (hD_int : Integrable (𝓕 f_D))
    (hry_c : Continuous (𝓕 f_ry)) (hrz_c : Continuous (𝓕 f_rz)) (hD_c : Continuous (𝓕 f_D))
    (hfour_cont_f : ∀ (f : ℝ → ℂ), Continuous (𝓕 f) →
      Continuous (fun w : ℝ => ∫ ξ in (-Ξ)..Ξ, 𝓕 f ξ * Complex.exp (2 * ↑Real.pi * Complex.I * (ξ : ℂ) * (w : ℂ))))
    (wt_vt : ℝ → ℝ → ℂ)
    (hwt_cont : Continuous (fun pt : ℝ × ℝ => wt_vt pt.1 (max (1 / 200 : ℝ) pt.2)))
    (arg_y arg_z : ℝ → ℝ → ℝ) (arg_D : ℝ → ℝ)
    (harg_y_c : Continuous (fun pt : ℝ × ℝ => arg_y pt.1 pt.2))
    (harg_z_c : Continuous (fun pt : ℝ × ℝ => arg_z pt.1 pt.2))
    (harg_D_c : Continuous (fun pt : ℝ × ℝ => arg_D pt.1))
    (wq_f wq_t : ℂ)
    (h_prod : ∀ (v' t : ℝ),
      ‖wq_f * (wt_vt v' (max (1 / 200 : ℝ) t) *
        (∫ η_y : ℝ, 𝓕 f_ry η_y * Complex.exp (2 * ↑Real.pi * Complex.I * (η_y : ℂ) * (arg_y v' t : ℂ))) *
        (∫ η_z : ℝ, 𝓕 f_rz η_z * Complex.exp (2 * ↑Real.pi * Complex.I * (η_z : ℂ) * (arg_z v' t : ℂ))) *
        (∫ ξ_D : ℝ, 𝓕 f_D ξ_D * Complex.exp (2 * ↑Real.pi * Complex.I * (ξ_D : ℂ) * (arg_D v' : ℂ)))) -
       wq_t * (wt_vt v' (max (1 / 200 : ℝ) t) *
        (∫ η_y in (-Ξ)..Ξ, 𝓕 f_ry η_y * Complex.exp (2 * ↑Real.pi * Complex.I * (η_y : ℂ) * (arg_y v' t : ℂ))) *
        (∫ η_z in (-Ξ)..Ξ, 𝓕 f_rz η_z * Complex.exp (2 * ↑Real.pi * Complex.I * (η_z : ℂ) * (arg_z v' t : ℂ))) *
        (∫ ξ_D in (-Ξ)..Ξ, 𝓕 f_D ξ_D * Complex.exp (2 * ↑Real.pi * Complex.I * (ξ_D : ℂ) * (arg_D v' : ℂ))))‖ ≤
        100 * (4 * C_four * x ^ (-16 : ℝ)))
    (hC_nn : 0 ≤ 4 * C_four * x ^ (-16 : ℝ)) :
    ‖(∫ v' in V_a..V_b, ∫ t in (1 / 100 : ℝ)..(100 : ℝ),
        wq_f * (wt_vt v' (max (1 / 200 : ℝ) t) *
          (∫ η_y : ℝ, 𝓕 f_ry η_y * Complex.exp (2 * ↑Real.pi * Complex.I * (η_y : ℂ) * (arg_y v' t : ℂ))) *
          (∫ η_z : ℝ, 𝓕 f_rz η_z * Complex.exp (2 * ↑Real.pi * Complex.I * (η_z : ℂ) * (arg_z v' t : ℂ))) *
          (∫ ξ_D : ℝ, 𝓕 f_D ξ_D * Complex.exp (2 * ↑Real.pi * Complex.I * (ξ_D : ℂ) * (arg_D v' : ℂ))))) -
      (∫ v' in V_a..V_b, ∫ t in (1 / 100 : ℝ)..(100 : ℝ),
        wq_t * (wt_vt v' (max (1 / 200 : ℝ) t) *
          (∫ η_y in (-Ξ)..Ξ, 𝓕 f_ry η_y * Complex.exp (2 * ↑Real.pi * Complex.I * (η_y : ℂ) * (arg_y v' t : ℂ))) *
          (∫ η_z in (-Ξ)..Ξ, 𝓕 f_rz η_z * Complex.exp (2 * ↑Real.pi * Complex.I * (η_z : ℂ) * (arg_z v' t : ℂ))) *
          (∫ ξ_D in (-Ξ)..Ξ, 𝓕 f_D ξ_D * Complex.exp (2 * ↑Real.pi * Complex.I * (ξ_D : ℂ) * (arg_D v' : ℂ)))))‖ ≤
      14 * 10 ^ 6 * x * (4 * C_four * x ^ (-16 : ℝ)) := by
  let F_full_vt : ℝ → ℝ → ℂ := fun v' t => wq_f * (wt_vt v' (max (1 / 200 : ℝ) t) *
    (∫ η_y : ℝ, 𝓕 f_ry η_y * Complex.exp (2 * ↑Real.pi * Complex.I * (η_y : ℂ) * (arg_y v' t : ℂ))) *
    (∫ η_z : ℝ, 𝓕 f_rz η_z * Complex.exp (2 * ↑Real.pi * Complex.I * (η_z : ℂ) * (arg_z v' t : ℂ))) *
    (∫ ξ_D : ℝ, 𝓕 f_D ξ_D * Complex.exp (2 * ↑Real.pi * Complex.I * (ξ_D : ℂ) * (arg_D v' : ℂ))))
  let F_trunc_vt : ℝ → ℝ → ℂ := fun v' t => wq_t * (wt_vt v' (max (1 / 200 : ℝ) t) *
    (∫ η_y in (-Ξ)..Ξ, 𝓕 f_ry η_y * Complex.exp (2 * ↑Real.pi * Complex.I * (η_y : ℂ) * (arg_y v' t : ℂ))) *
    (∫ η_z in (-Ξ)..Ξ, 𝓕 f_rz η_z * Complex.exp (2 * ↑Real.pi * Complex.I * (η_z : ℂ) * (arg_z v' t : ℂ))) *
    (∫ ξ_D in (-Ξ)..Ξ, 𝓕 f_D ξ_D * Complex.exp (2 * ↑Real.pi * Complex.I * (ξ_D : ℂ) * (arg_D v' : ℂ))))
  have hfour_cont : ∀ (f : ℝ → ℂ), Integrable (𝓕 f) →
      Continuous (fun w : ℝ => ∫ ξ : ℝ, 𝓕 f ξ * Complex.exp (2 * ↑Real.pi * Complex.I * (ξ : ℂ) * (w : ℂ))) :=
    fun f hf_int => by
      have h1 : (fun w : ℝ => ∫ ξ : ℝ, 𝓕 f ξ * Complex.exp (2 * ↑Real.pi * Complex.I * (ξ : ℂ) * (w : ℂ))) =
          fun w : ℝ => 𝓕 (𝓕 f) (-w) := funext fun w => by
        rw [Real.fourier_eq']; refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
        dsimp only; rw [smul_eq_mul, mul_comm, RCLike.inner_apply, conj_trivial]; congr 2; push_cast; ring
      rw [h1]
      exact (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂ hf_int).comp continuous_neg
  have hF_full_c : Continuous (Function.uncurry F_full_vt) :=
    continuous_const.mul (((hwt_cont.mul ((hfour_cont f_ry hry_int).comp harg_y_c)).mul
      ((hfour_cont f_rz hrz_int).comp harg_z_c)).mul ((hfour_cont f_D hD_int).comp harg_D_c))
  have hF_trunc_c : Continuous (Function.uncurry F_trunc_vt) :=
    continuous_const.mul (((hwt_cont.mul ((hfour_cont_f f_ry hry_c).comp harg_y_c)).mul
      ((hfour_cont_f f_rz hrz_c).comp harg_z_c)).mul ((hfour_cont_f f_D hD_c).comp harg_D_c))
  have h100_le : (1 / 100 : ℝ) ≤ 100 := by norm_num
  have hint1 : IntervalIntegrable (fun v' => ∫ t in (1 / 100 : ℝ)..(100 : ℝ), F_full_vt v' t) volume V_a V_b :=
    (continuous_intervalIntegral_of_continuous h100_le hF_full_c).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun v' => ∫ t in (1 / 100 : ℝ)..(100 : ℝ), F_trunc_vt v' t) volume V_a V_b :=
    (continuous_intervalIntegral_of_continuous h100_le hF_trunc_c).intervalIntegrable _ _
  rw [show (∫ v' in V_a..V_b, ∫ t in (1 / 100 : ℝ)..(100 : ℝ), _) -
      (∫ v' in V_a..V_b, ∫ t in (1 / 100 : ℝ)..(100 : ℝ), _) =
      (∫ v' in V_a..V_b, ∫ t in (1 / 100 : ℝ)..(100 : ℝ), F_full_vt v' t) -
      (∫ v' in V_a..V_b, ∫ t in (1 / 100 : ℝ)..(100 : ℝ), F_trunc_vt v' t) from rfl]
  rw [← intervalIntegral.integral_sub hint1 hint2]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 10000 * (4 * C_four * x ^ (-16 : ℝ))) fun v' _ => ?_).trans ?_
  · have hit1 : IntervalIntegrable (F_full_vt v') volume (1 / 100) 100 :=
      (hF_full_c.comp ((continuous_const (y := v')).prodMk continuous_id)).intervalIntegrable _ _
    have hit2 : IntervalIntegrable (F_trunc_vt v') volume (1 / 100) 100 :=
      (hF_trunc_c.comp ((continuous_const (y := v')).prodMk continuous_id)).intervalIntegrable _ _
    rw [← intervalIntegral.integral_sub hit1 hit2]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 100 * (4 * C_four * x ^ (-16 : ℝ))) fun t _ =>
      h_prod v' t).trans ?_
    have hlen : |(100 : ℝ) - 1 / 100| ≤ 100 := by norm_num
    calc 100 * (4 * C_four * x ^ (-16 : ℝ)) * |(100 : ℝ) - 1 / 100|
        ≤ 100 * (4 * C_four * x ^ (-16 : ℝ)) * 100 := mul_le_mul_of_nonneg_left hlen (by positivity)
      _ = 10000 * (4 * C_four * x ^ (-16 : ℝ)) := by ring
  · calc 10000 * (4 * C_four * x ^ (-16 : ℝ)) * |V_b - V_a|
        ≤ 10000 * (4 * C_four * x ^ (-16 : ℝ)) * (1400 * x) := mul_le_mul_of_nonneg_left hV_len (by positivity)
      _ = 14 * 10 ^ 6 * x * (4 * C_four * x ^ (-16 : ℝ)) := by ring

set_option maxHeartbeats 12800000 in
private lemma scsHigh_akl_diff_le {x : ℝ} {h : ℕ} (p : ScsSmoothBoxParams x h)
    {K L : ℝ} {sk sl : ℤ} {ry rz rk rl : Fin 3}
    {Ξ X_eval C_four : ℝ} (hCfour_nn : 0 ≤ C_four)
    (hx1 : 1 ≤ x) (hx_pos : 0 < x) (hx_sqrt_x : Real.sqrt x ≤ x)
    (hA_pos : 0 < p.A) (hB_pos : 0 < p.B) (hC_pos : 0 < p.C) (hQ₀_pos : 0 < p.Q₀)
    (hT0_lo : (1 / 6 : ℝ) ≤ scsSubCenter rk * K * (scsSubCenter ry * p.B) / (scsSubCenter rl * L * (scsSubCenter rz * p.C)))
    (hT0_hi : scsSubCenter rk * K * (scsSubCenter ry * p.B) / (scsSubCenter rl * L * (scsSubCenter rz * p.C)) ≤ 6)
    (hBrCr_x : (scsSubCenter ry * p.B) * (scsSubCenter rz * p.C) ≤ 41 * x)
    (hQ_hi_lt : ((⌊Real.exp 9 * p.Q₀⌋₊ + ⌊2 * p.Q₀⌋₊ + 1 : ℕ) : ℝ) ≤ 10 ^ 6 * Real.sqrt x)
    (hV_le : (scsSubCenter ry * p.B) * (scsSubCenter rz * p.C) / 32 ≤ 32 * (scsSubCenter ry * p.B) * (scsSubCenter rz * p.C))
    (hBr_pos : 0 < scsSubCenter ry * p.B) (hCr_pos : 0 < scsSubCenter rz * p.C)
    (hBCr_pos : 0 < (scsSubCenter ry * p.B) * (scsSubCenter rz * p.C))
    (hKr_pos : 0 < scsSubCenter rk * K) (hLr_pos : 0 < scsSubCenter rl * L)
    {j_a r₃ r_k r_l d : ℕ} (hj_a : j_a ∈ Finset.range 3)
    (hr₃_pos : 1 ≤ r₃) (hrk_pos : 1 ≤ r_k) (hrl_pos : 1 ≤ r_l) (hd_pos : 1 ≤ d)
    (A_props : ∀ j ∈ Finset.range 3,
      let A_lo := 2 ^ j * max 1 ⌊p.A / 2⌋₊
      1 ≤ A_lo ∧ p.A / 4 ≤ (A_lo : ℝ) ∧ (A_lo : ℝ) ≤ 4 * p.A ∧
        ∀ a ∈ scsADyadSlice p.A j, A_lo ≤ a ∧ a ≤ 2 * A_lo ∧ 1 ≤ a ∧ a ≤ ⌊2 * p.A⌋₊ ∧ p.A / 2 ≤ (a : ℝ) ∧ (a : ℝ) ≤ 2 * p.A)
    {f_wq f_ry f_rz f_D : ℝ → ℂ}
    (hwq_int : Integrable (𝓕 f_wq)) (hry_int : Integrable (𝓕 f_ry))
    (hrz_int : Integrable (𝓕 f_rz)) (hD_int : Integrable (𝓕 f_D))
    (hry_c : Continuous (𝓕 f_ry)) (hrz_c : Continuous (𝓕 f_rz)) (hD_c : Continuous (𝓕 f_D))
    (hfour_cont_f : ∀ (f : ℝ → ℂ), Continuous (𝓕 f) →
      Continuous (fun w : ℝ => ∫ ξ in (-Ξ)..Ξ, 𝓕 f ξ * Complex.exp (2 * ↑Real.pi * Complex.I * (ξ : ℂ) * (w : ℂ))))
    (hfull_bd : ∀ (f : ℝ → ℂ) (w : ℝ),
      ‖∫ ξ : ℝ, 𝓕 f ξ * Complex.exp (2 * ↑Real.pi * Complex.I * (ξ : ℂ) * (w : ℂ))‖ ≤ ∫ ξ : ℝ, ‖𝓕 f ξ‖)
    (htrunc_bd : ∀ (f : ℝ → ℂ), Integrable (𝓕 f) → ∀ (w : ℝ),
      ‖∫ ξ in (-Ξ)..Ξ, 𝓕 f ξ * Complex.exp (2 * ↑Real.pi * Complex.I * (ξ : ℂ) * (w : ℂ))‖ ≤ ∫ ξ : ℝ, ‖𝓕 f ξ‖)
    (htrunc_sub : ∀ (f : ℝ → ℂ), Integrable (𝓕 f) → ∀ (w : ℝ),
      ‖(∫ ξ : ℝ, 𝓕 f ξ * Complex.exp (2 * ↑Real.pi * Complex.I * (ξ : ℂ) * (w : ℂ))) -
        ∫ ξ in (-Ξ)..Ξ, 𝓕 f ξ * Complex.exp (2 * ↑Real.pi * Complex.I * (ξ : ℂ) * (w : ℂ))‖ ≤
        ∫ ξ in {ξ : ℝ | Ξ < |ξ|}, ‖𝓕 f ξ‖)
    (h_per_prod4 : ∀ (q_wq q_ry q_rz q_D t_wq t_ry t_rz t_D : ℂ),
      ‖q_wq‖ ≤ ∫ ξ : ℝ, ‖𝓕 f_wq ξ‖ → ‖t_wq‖ ≤ ∫ ξ : ℝ, ‖𝓕 f_wq ξ‖ →
        ‖q_wq - t_wq‖ ≤ ∫ ξ in {ξ : ℝ | Ξ < |ξ|}, ‖𝓕 f_wq ξ‖ →
      ‖q_ry‖ ≤ ∫ ξ : ℝ, ‖𝓕 f_ry ξ‖ → ‖t_ry‖ ≤ ∫ ξ : ℝ, ‖𝓕 f_ry ξ‖ →
        ‖q_ry - t_ry‖ ≤ ∫ ξ in {ξ : ℝ | Ξ < |ξ|}, ‖𝓕 f_ry ξ‖ →
      ‖q_rz‖ ≤ ∫ ξ : ℝ, ‖𝓕 f_rz ξ‖ → ‖t_rz‖ ≤ ∫ ξ : ℝ, ‖𝓕 f_rz ξ‖ →
        ‖q_rz - t_rz‖ ≤ ∫ ξ in {ξ : ℝ | Ξ < |ξ|}, ‖𝓕 f_rz ξ‖ →
      ‖q_D‖ ≤ ∫ ξ : ℝ, ‖𝓕 f_D ξ‖ → ‖t_D‖ ≤ ∫ ξ : ℝ, ‖𝓕 f_D ξ‖ →
        ‖q_D - t_D‖ ≤ ∫ ξ in {ξ : ℝ | Ξ < |ξ|}, ‖𝓕 f_D ξ‖ →
      ‖q_wq * q_ry * q_rz * q_D - t_wq * t_ry * t_rz * t_D‖ ≤ 4 * C_four * x ^ (-16 : ℝ)) :
    let B_r : ℝ := scsSubCenter ry * p.B
    let C_r : ℝ := scsSubCenter rz * p.C
    let K_r : ℝ := scsSubCenter rk * K
    let L_r : ℝ := scsSubCenter rl * L
    let V_a : ℝ := B_r * C_r / 32
    let V_b : ℝ := 32 * B_r * C_r
    let T₀ : ℝ := Real.sqrt (K_r * B_r / (L_r * C_r))
    let sgn : ℝ := -(sk : ℝ)
    let c_lam : ℝ := 2 * Real.pi * Real.sqrt (K_r * L_r) / p.Q₀
    let h₁ : ℕ := p.h₁
    let ε : ℤ := -(sk * sl)
    let Q_hi : ℕ := ⌊Real.exp 9 * p.Q₀⌋₊ + ⌊2 * p.Q₀⌋₊ + 1
    let C_win := fun q_pre : ℕ => (Finset.Icc 1 Q_hi).filter (fun c =>
      Real.exp (-9) ≤ ((q_pre * c : ℕ) : ℝ) / p.Q₀ ∧ ((q_pre * c : ℕ) : ℝ) / p.Q₀ ≤ Real.exp 9)
    ∀ a ∈ (scsADyadSlice p.A j_a).filter (fun a : ℕ => scsDyadW0 ((a : ℝ) / p.A) ≠ 0 ∧ a.Coprime (r₃ * r_k * r_l * d)),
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
             let u_geom : ℝ := (1 / 2 : ℝ) * Real.log (((d * r_k * k' : ℕ) : ℝ) / K_r) +
               (1 / 2 : ℝ) * Real.log (((d * r_l * l' : ℕ) : ℝ) / L_r) +
               (1 / 2 : ℝ) * Real.log (p.A / (a : ℝ)) - Real.log ((q' : ℝ) / p.Q₀)
             (∫ μ : ℝ, 𝓕 f_wq μ * Complex.exp (2 * ↑Real.pi * Complex.I * (μ : ℂ) * ((Real.log ((q' : ℝ) / p.Q₀) : ℝ) : ℂ))) *
             ((q' : ℂ) ^ 2)⁻¹ * ((scsBumpLog 7 (Real.log (w_geom / X_eval)) : ℝ) : ℂ) * ((p.A / (a : ℝ) : ℝ) : ℂ) *
             (∫ v' in V_a..V_b, ∫ t in (1 / 100 : ℝ)..(100 : ℝ),
               ((scsBumpPos (B_r * C_r / 16) (16 * B_r * C_r) v' * scsCutP p.P (p.A * v' / p.Z₀) *
                 scsBumpPos (T₀ / 8) (8 * T₀) t * t⁻¹ : ℝ) : ℂ) *
               Complex.exp (Complex.I * ((sgn * 2 * (c_lam * Real.sqrt v') * Real.exp u_geom : ℝ) : ℂ)) *
               Complex.exp (Complex.I * ((sgn * (c_lam * Real.sqrt v' * Real.exp u_geom) * (t - 1) ^ 2 / t : ℝ) : ℂ)) *
               (∫ η_y : ℝ, 𝓕 f_ry η_y * Complex.exp (2 * ↑Real.pi * Complex.I * (η_y : ℂ) *
                 ((1 / 2 * Real.log (v' / (B_r * C_r)) - 1 / 2 * Real.log ((a : ℝ) / p.A) + Real.log (t / T₀) +
                   1 / 2 * Real.log (((d * r_l * l' : ℕ) : ℝ) / L_r) - 1 / 2 * Real.log (((d * r_k * k' : ℕ) : ℝ) / K_r) : ℝ) : ℂ))) *
               (∫ η_z : ℝ, 𝓕 f_rz η_z * Complex.exp (2 * ↑Real.pi * Complex.I * (η_z : ℂ) *
                 ((1 / 2 * Real.log (v' / (B_r * C_r)) - 1 / 2 * Real.log ((a : ℝ) / p.A) - Real.log (t / T₀) +
                   1 / 2 * Real.log (((d * r_k * k' : ℕ) : ℝ) / K_r) - 1 / 2 * Real.log (((d * r_l * l' : ℕ) : ℝ) / L_r) : ℝ) : ℂ))) *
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
             let u_geom : ℝ := (1 / 2 : ℝ) * Real.log (((d * r_k * k' : ℕ) : ℝ) / K_r) +
               (1 / 2 : ℝ) * Real.log (((d * r_l * l' : ℕ) : ℝ) / L_r) +
               (1 / 2 : ℝ) * Real.log (p.A / (a : ℝ)) - Real.log ((q' : ℝ) / p.Q₀)
             (∫ μ in (-Ξ)..Ξ, 𝓕 f_wq μ * Complex.exp (2 * ↑Real.pi * Complex.I * (μ : ℂ) * ((Real.log ((q' : ℝ) / p.Q₀) : ℝ) : ℂ))) *
             ((q' : ℂ) ^ 2)⁻¹ * ((scsBumpLog 7 (Real.log (w_geom / X_eval)) : ℝ) : ℂ) * ((p.A / (a : ℝ) : ℝ) : ℂ) *
             (∫ v' in V_a..V_b, ∫ t in (1 / 100 : ℝ)..(100 : ℝ),
               ((scsBumpPos (B_r * C_r / 16) (16 * B_r * C_r) v' * scsCutP p.P (p.A * v' / p.Z₀) *
                 scsBumpPos (T₀ / 8) (8 * T₀) t * t⁻¹ : ℝ) : ℂ) *
               Complex.exp (Complex.I * ((sgn * 2 * (c_lam * Real.sqrt v') * Real.exp u_geom : ℝ) : ℂ)) *
               Complex.exp (Complex.I * ((sgn * (c_lam * Real.sqrt v' * Real.exp u_geom) * (t - 1) ^ 2 / t : ℝ) : ℂ)) *
               (∫ η_y in (-Ξ)..Ξ, 𝓕 f_ry η_y * Complex.exp (2 * ↑Real.pi * Complex.I * (η_y : ℂ) *
                 ((1 / 2 * Real.log (v' / (B_r * C_r)) - 1 / 2 * Real.log ((a : ℝ) / p.A) + Real.log (t / T₀) +
                   1 / 2 * Real.log (((d * r_l * l' : ℕ) : ℝ) / L_r) - 1 / 2 * Real.log (((d * r_k * k' : ℕ) : ℝ) / K_r) : ℝ) : ℂ))) *
               (∫ η_z in (-Ξ)..Ξ, 𝓕 f_rz η_z * Complex.exp (2 * ↑Real.pi * Complex.I * (η_z : ℂ) *
                 ((1 / 2 * Real.log (v' / (B_r * C_r)) - 1 / 2 * Real.log ((a : ℝ) / p.A) - Real.log (t / T₀) +
                   1 / 2 * Real.log (((d * r_k * k' : ℕ) : ℝ) / K_r) - 1 / 2 * Real.log (((d * r_l * l' : ℕ) : ℝ) / L_r) : ℝ) : ℂ))) *
               (∫ ξ_D in (-Ξ)..Ξ, 𝓕 f_D ξ_D * Complex.exp (2 * ↑Real.pi * Complex.I * (ξ_D : ℂ) *
                 ((Real.log (v' / (B_r * C_r)) - Real.log ((q' : ℝ) / p.Q₀) : ℝ) : ℂ)))) *
             if hc : (a * p.j * r₃).Coprime c ∧ c ≠ 0 then
               have : NeZero c := ⟨hc.2⟩
               kloostermanSum c (h₁' : ZMod c)
                 ((↑(ZMod.unitOfCoprime (a * p.j * r₃) hc.1)⁻¹ : ZMod c) * ((ε : ZMod c) * ((k' * l' : ℕ) : ZMod c)))
             else 0))‖ ≤ 10 ^ 15 * C_four * x ^ (-14 : ℝ) := by
  intro B_r C_r K_r L_r V_a V_b T₀ sgn c_lam h₁ ε Q_hi C_win a ha k' hk' l' hl' c hc
  have ha_mem := (A_props j_a hj_a).2.2.2 a (Finset.mem_filter.mp ha).1
  have hc_win := Finset.mem_filter.mp (Finset.mem_filter.mp hc).1
  have hc1 : 1 ≤ c := (Finset.mem_Icc.mp hc_win.1).1
  have hc_le : c ≤ Q_hi := (Finset.mem_Icc.mp hc_win.1).2
  have hc_cop : (a * p.j * r₃).Coprime c := (Finset.mem_filter.mp hc).2
  have hq'_pos_nat : 1 ≤ d * r_k * r_l * r₃ * c :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hd_pos hrk_pos) hrl_pos) hr₃_pos) hc1
  set q' := d * r_k * r_l * r₃ * c
  set h₁' := h₁ / (r_k * r_l * r₃)
  have : NeZero c := ⟨Nat.ne_of_gt hc1⟩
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
  let u_geom : ℝ := (1 / 2 : ℝ) * Real.log (((d * r_k * k' : ℕ) : ℝ) / K_r) +
    (1 / 2 : ℝ) * Real.log (((d * r_l * l' : ℕ) : ℝ) / L_r) +
    (1 / 2 : ℝ) * Real.log (p.A / (a : ℝ)) - Real.log ((q' : ℝ) / p.Q₀)
  let wq_f : ℂ := ∫ μ : ℝ, 𝓕 f_wq μ * Complex.exp (2 * ↑Real.pi * Complex.I * (μ : ℂ) * ((Real.log ((q' : ℝ) / p.Q₀) : ℝ) : ℂ))
  let wq_t : ℂ := ∫ μ in (-Ξ)..Ξ, 𝓕 f_wq μ * Complex.exp (2 * ↑Real.pi * Complex.I * (μ : ℂ) * ((Real.log ((q' : ℝ) / p.Q₀) : ℝ) : ℂ))
  let arg_y : ℝ → ℝ → ℝ := fun v' t => 1 / 2 * Real.log (max (V_a / 2) v' / (B_r * C_r)) -
    1 / 2 * Real.log ((a : ℝ) / p.A) + Real.log (max (1 / 200 : ℝ) t / T₀) +
    1 / 2 * Real.log (((d * r_l * l' : ℕ) : ℝ) / L_r) - 1 / 2 * Real.log (((d * r_k * k' : ℕ) : ℝ) / K_r)
  let arg_z : ℝ → ℝ → ℝ := fun v' t => 1 / 2 * Real.log (max (V_a / 2) v' / (B_r * C_r)) -
    1 / 2 * Real.log ((a : ℝ) / p.A) - Real.log (max (1 / 200 : ℝ) t / T₀) +
    1 / 2 * Real.log (((d * r_k * k' : ℕ) : ℝ) / K_r) - 1 / 2 * Real.log (((d * r_l * l' : ℕ) : ℝ) / L_r)
  let arg_D : ℝ → ℝ := fun v' => Real.log (max (V_a / 2) v' / (B_r * C_r)) - Real.log ((q' : ℝ) / p.Q₀)
  let wt_vt : ℝ → ℝ → ℂ := fun v' t =>
    ((scsBumpPos (B_r * C_r / 16) (16 * B_r * C_r) v' * scsCutP p.P (p.A * v' / p.Z₀) *
      scsBumpPos (T₀ / 8) (8 * T₀) t * t⁻¹ : ℝ) : ℂ) *
    Complex.exp (Complex.I * ((sgn * 2 * (c_lam * Real.sqrt v') * Real.exp u_geom : ℝ) : ℂ)) *
    Complex.exp (Complex.I * ((sgn * (c_lam * Real.sqrt v' * Real.exp u_geom) * (t - 1) ^ 2 / t : ℝ) : ℂ))
  let F_full_vt : ℝ → ℝ → ℂ := fun v' t => wq_f * (wt_vt v' (max (1 / 200 : ℝ) t) *
    (∫ η_y : ℝ, 𝓕 f_ry η_y * Complex.exp (2 * ↑Real.pi * Complex.I * (η_y : ℂ) * (arg_y v' t : ℂ))) *
    (∫ η_z : ℝ, 𝓕 f_rz η_z * Complex.exp (2 * ↑Real.pi * Complex.I * (η_z : ℂ) * (arg_z v' t : ℂ))) *
    (∫ ξ_D : ℝ, 𝓕 f_D ξ_D * Complex.exp (2 * ↑Real.pi * Complex.I * (ξ_D : ℂ) * (arg_D v' : ℂ))))
  let F_trunc_vt : ℝ → ℝ → ℂ := fun v' t => wq_t * (wt_vt v' (max (1 / 200 : ℝ) t) *
    (∫ η_y in (-Ξ)..Ξ, 𝓕 f_ry η_y * Complex.exp (2 * ↑Real.pi * Complex.I * (η_y : ℂ) * (arg_y v' t : ℂ))) *
    (∫ η_z in (-Ξ)..Ξ, 𝓕 f_rz η_z * Complex.exp (2 * ↑Real.pi * Complex.I * (η_z : ℂ) * (arg_z v' t : ℂ))) *
    (∫ ξ_D in (-Ξ)..Ξ, 𝓕 f_D ξ_D * Complex.exp (2 * ↑Real.pi * Complex.I * (ξ_D : ℂ) * (arg_D v' : ℂ))))
  have hT0_pos : 0 < T₀ := Real.sqrt_pos.mpr (by positivity)
  have hdiff_eq : ‖(∫ v' in V_a..V_b, ∫ t in (1 / 100 : ℝ)..(100 : ℝ), F_full_vt v' t) -
      (∫ v' in V_a..V_b, ∫ t in (1 / 100 : ℝ)..(100 : ℝ), F_trunc_vt v' t)‖ ≤
      14 * 10 ^ 6 * x * (4 * C_four * x ^ (-16 : ℝ)) := by
    have hcl_v : Continuous (fun pt : ℝ × ℝ => max (V_a / 2) pt.1 / (B_r * C_r)) :=
      (continuous_const.max continuous_fst).div_const _
    have hcl_v_ne : ∀ pt : ℝ × ℝ, max (V_a / 2) pt.1 / (B_r * C_r) ≠ 0 := fun pt =>
      (div_pos (lt_of_lt_of_le (by dsimp only [V_a]; positivity) (le_max_left _ _)) hBCr_pos).ne'
    have hcl_t : Continuous (fun pt : ℝ × ℝ => max (1 / 200 : ℝ) pt.2 / T₀) :=
      (continuous_const.max continuous_snd).div_const _
    have hcl_t_ne : ∀ pt : ℝ × ℝ, max (1 / 200 : ℝ) pt.2 / T₀ ≠ 0 := fun pt =>
      (div_pos (lt_of_lt_of_le (by norm_num) (le_max_left _ _)) hT0_pos).ne'
    have hlog_v : Continuous (fun pt : ℝ × ℝ => Real.log (max (V_a / 2) pt.1 / (B_r * C_r))) :=
      hcl_v.log hcl_v_ne
    have hlog_t : Continuous (fun pt : ℝ × ℝ => Real.log (max (1 / 200 : ℝ) pt.2 / T₀)) :=
      hcl_t.log hcl_t_ne
    have hwt_cont : Continuous (fun pt : ℝ × ℝ => wt_vt pt.1 (max (1 / 200 : ℝ) pt.2)) := by
      have ht_m : Continuous (fun pt : ℝ × ℝ => max (1 / 200 : ℝ) pt.2) := continuous_const.max continuous_snd
      have ht_ne : ∀ pt : ℝ × ℝ, max (1 / 200 : ℝ) pt.2 ≠ 0 := fun pt =>
        (lt_of_lt_of_le (by norm_num) (le_max_left _ _)).ne'
      have hsc : Continuous (fun pt : ℝ × ℝ => ((scsBumpPos (B_r * C_r / 16) (16 * B_r * C_r) pt.1 *
          scsCutP p.P (p.A * pt.1 / p.Z₀) * scsBumpPos (T₀ / 8) (8 * T₀) (max (1 / 200 : ℝ) pt.2) *
          (max (1 / 200 : ℝ) pt.2)⁻¹ : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp ((((scsBumpPos_contDiff _ _).continuous.comp continuous_fst).mul
          ((scsCutP_contDiff p.P).continuous.comp ((continuous_const.mul continuous_fst).div_const _))).mul
          ((scsBumpPos_contDiff _ _).continuous.comp ht_m) |>.mul (ht_m.inv₀ ht_ne))
      have he1 : Continuous (fun pt : ℝ × ℝ => Complex.exp (Complex.I *
          ((sgn * 2 * (c_lam * Real.sqrt pt.1) * Real.exp u_geom : ℝ) : ℂ))) :=
        Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
          (((continuous_const.mul (continuous_const.mul (Real.continuous_sqrt.comp continuous_fst))).mul continuous_const))))
      have he2 : Continuous (fun pt : ℝ × ℝ => Complex.exp (Complex.I *
          ((sgn * (c_lam * Real.sqrt pt.1 * Real.exp u_geom) * (max (1 / 200 : ℝ) pt.2 - 1) ^ 2 /
            max (1 / 200 : ℝ) pt.2 : ℝ) : ℂ))) :=
        Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
          (((continuous_const.mul ((continuous_const.mul (Real.continuous_sqrt.comp continuous_fst)).mul continuous_const)).mul
            ((ht_m.sub continuous_const).pow 2)).div ht_m ht_ne)))
      exact (hsc.mul he1).mul he2
    have harg_y_c : Continuous (fun pt : ℝ × ℝ => arg_y pt.1 pt.2) :=
      ((((hlog_v.const_mul (1 / 2)).sub continuous_const).add hlog_t).add continuous_const).sub continuous_const
    have harg_z_c : Continuous (fun pt : ℝ × ℝ => arg_z pt.1 pt.2) :=
      ((((hlog_v.const_mul (1 / 2)).sub continuous_const).sub hlog_t).add continuous_const).sub continuous_const
    have harg_D_c : Continuous (fun pt : ℝ × ℝ => arg_D pt.1) := hlog_v.sub continuous_const
    have hV_len : |V_b - V_a| ≤ 1400 * x := by
      rw [abs_of_nonneg (by dsimp only [V_b, V_a]; linarith [hV_le])]
      calc V_b - V_a = (32 - 1 / 32 : ℝ) * (B_r * C_r) := by dsimp only [V_b, V_a]; ring
        _ ≤ (32 - 1 / 32 : ℝ) * (41 * x) := mul_le_mul_of_nonneg_left hBrCr_x (by norm_num)
        _ ≤ 1400 * x := by linarith only [hx_pos]
    have hwt_bd : ∀ v' ∈ Set.Icc V_a V_b, ∀ t ∈ Set.Icc (1 / 100 : ℝ) 100,
        ‖wt_vt v' (max (1 / 200 : ℝ) t)‖ ≤ 100 := fun v' hv' t ht => by
      rw [max_eq_right (by linarith [ht.1])]
      dsimp only [wt_vt]
      have he1 : ‖Complex.exp (Complex.I * ((sgn * 2 * (c_lam * Real.sqrt v') * Real.exp u_geom : ℝ) : ℂ))‖ = 1 := by
        rw [mul_comm Complex.I]; exact Complex.norm_exp_ofReal_mul_I _
      have he2 : ‖Complex.exp (Complex.I * ((sgn * (c_lam * Real.sqrt v' * Real.exp u_geom) * (t - 1) ^ 2 / t : ℝ) : ℂ))‖ = 1 := by
        rw [show Complex.I * ((sgn * (c_lam * Real.sqrt v' * Real.exp u_geom) * (t - 1) ^ 2 / t : ℝ) : ℂ) =
          ((sgn * (c_lam * Real.sqrt v' * Real.exp u_geom) * (t - 1) ^ 2 / t : ℝ) : ℂ) * Complex.I by ring]
        exact Complex.norm_exp_ofReal_mul_I _
      rw [norm_mul, norm_mul, he1, he2, mul_one, mul_one, Complex.norm_real, Real.norm_eq_abs]
      have ht_pos : 0 < t := lt_of_lt_of_le (by norm_num) ht.1
      have hnn : 0 ≤ scsBumpPos (B_r * C_r / 16) (16 * B_r * C_r) v' * scsCutP p.P (p.A * v' / p.Z₀) *
          scsBumpPos (T₀ / 8) (8 * T₀) t * t⁻¹ :=
        mul_nonneg (mul_nonneg (mul_nonneg (scsBumpPos_nonneg _ _ _) (scsCutP_nonneg _ _))
          (scsBumpPos_nonneg _ _ _)) (inv_nonneg.mpr ht_pos.le)
      rw [abs_of_nonneg hnn]
      have h1 : scsBumpPos (B_r * C_r / 16) (16 * B_r * C_r) v' * scsCutP p.P (p.A * v' / p.Z₀) *
          scsBumpPos (T₀ / 8) (8 * T₀) t ≤ 1 :=
        mul_le_one₀ (mul_le_one₀ (scsBumpPos_le_one _ _ _) (scsCutP_nonneg _ _) (scsCutP_le_one _ _))
          (scsBumpPos_nonneg _ _ _) (scsBumpPos_le_one _ _ _)
      have ht_inv : t⁻¹ ≤ 100 := (inv_le_comm₀ ht_pos (by norm_num)).mpr (by linarith [ht.1])
      exact (mul_le_mul h1 ht_inv (inv_nonneg.mpr ht_pos.le) zero_le_one).trans_eq (one_mul 100)
    have h_prod_vt : ∀ (v' t : ℝ),
        ‖wq_f * (wt_vt v' (max (1 / 200 : ℝ) t) *
          (∫ η_y : ℝ, 𝓕 f_ry η_y * Complex.exp (2 * ↑Real.pi * Complex.I * (η_y : ℂ) * (arg_y v' t : ℂ))) *
          (∫ η_z : ℝ, 𝓕 f_rz η_z * Complex.exp (2 * ↑Real.pi * Complex.I * (η_z : ℂ) * (arg_z v' t : ℂ))) *
          (∫ ξ_D : ℝ, 𝓕 f_D ξ_D * Complex.exp (2 * ↑Real.pi * Complex.I * (ξ_D : ℂ) * (arg_D v' : ℂ)))) -
         wq_t * (wt_vt v' (max (1 / 200 : ℝ) t) *
          (∫ η_y in (-Ξ)..Ξ, 𝓕 f_ry η_y * Complex.exp (2 * ↑Real.pi * Complex.I * (η_y : ℂ) * (arg_y v' t : ℂ))) *
          (∫ η_z in (-Ξ)..Ξ, 𝓕 f_rz η_z * Complex.exp (2 * ↑Real.pi * Complex.I * (η_z : ℂ) * (arg_z v' t : ℂ))) *
          (∫ ξ_D in (-Ξ)..Ξ, 𝓕 f_D ξ_D * Complex.exp (2 * ↑Real.pi * Complex.I * (ξ_D : ℂ) * (arg_D v' : ℂ))))‖ ≤
          100 * (4 * C_four * x ^ (-16 : ℝ)) := by
      intro v' t
      by_cases hv : v' ∈ Set.Icc V_a V_b
      · by_cases ht : t ∈ Set.Icc (1 / 100 : ℝ) 100
        · rw [show ∀ (w a b c w' a' b' c' t : ℂ),
              w * (t * a * b * c) - w' * (t * a' * b' * c') =
              t * (w * a * b * c - w' * a' * b' * c') from fun _ _ _ _ _ _ _ _ _ => by ring,
            norm_mul]
          exact mul_le_mul (hwt_bd v' hv t ht) (h_per_prod4 _ _ _ _ _ _ _ _
            (hfull_bd f_wq _) (htrunc_bd f_wq hwq_int _) (htrunc_sub f_wq hwq_int _)
            (hfull_bd f_ry _) (htrunc_bd f_ry hry_int _) (htrunc_sub f_ry hry_int _)
            (hfull_bd f_rz _) (htrunc_bd f_rz hrz_int _) (htrunc_sub f_rz hrz_int _)
            (hfull_bd f_D _) (htrunc_bd f_D hD_int _) (htrunc_sub f_D hD_int _)) (norm_nonneg _) (by norm_num)
        · have h0 : wt_vt v' (max (1 / 200 : ℝ) t) = 0 := by
            dsimp only [wt_vt]
            have hnt : max (1 / 200 : ℝ) t ∉ Set.Icc (T₀ / 8 / 2) (2 * (8 * T₀)) := fun hm => ht ?_
            · rw [scsBumpPos_eq_zero_of_not_mem (div_pos hT0_pos (by norm_num)) (mul_pos (by norm_num) hT0_pos) hnt]; simp
            · refine ⟨?_, ?_⟩
              · have : (1 / 6 : ℝ) ≤ T₀ := by
                  dsimp only [T₀]; rw [Real.le_sqrt (by norm_num) (by positivity)]
                  calc (1 / 6 : ℝ) ^ 2 = 1 / 36 := by norm_num
                    _ ≤ 1 / 6 := by norm_num
                    _ ≤ K_r * B_r / (L_r * C_r) := hT0_lo
                have : (1 / 100 : ℝ) < T₀ / 8 / 2 := by linarith
                have hm1 := hm.1
                by_cases hlt : t ≤ 1 / 200
                · rw [max_eq_left hlt] at hm1; linarith
                · rw [max_eq_right (le_of_not_ge hlt)] at hm1; linarith
              · have : T₀ ≤ 3 := by
                  dsimp only [T₀]; exact (Real.sqrt_le_sqrt hT0_hi).trans (by
                    rw [Real.sqrt_le_iff]; exact ⟨by norm_num, by norm_num⟩)
                have hm2 := hm.2
                have : 2 * (8 * T₀) ≤ 48 := by linarith
                exact le_trans (le_max_right (1 / 200 : ℝ) t) (hm2.trans (by linarith))
          rw [h0]; simp; positivity
      · have h0 : wt_vt v' (max (1 / 200 : ℝ) t) = 0 := by
          dsimp only [wt_vt]
          have hnv : v' ∉ Set.Icc (B_r * C_r / 16 / 2) (2 * (16 * B_r * C_r)) := fun hm => hv ⟨?_, ?_⟩
          · rw [scsBumpPos_eq_zero_of_not_mem (div_pos hBCr_pos (by norm_num)) (mul_pos (mul_pos (by norm_num) hBr_pos) hCr_pos) hnv]; simp
          · dsimp only [V_a]; linarith [hm.1, hBCr_pos]
          · dsimp only [V_b]; linarith [hm.2, hBCr_pos]
        rw [h0]; simp; positivity
    exact scsHigh_vt_diff_le hV_le hV_len hry_int hrz_int hD_int hry_c hrz_c hD_c
      hfour_cont_f wt_vt hwt_cont
      arg_y arg_z arg_D harg_y_c harg_z_c harg_D_c wq_f wq_t h_prod_vt (by positivity)
  have hmax_v : ∀ v' ∈ Set.Icc V_a V_b, max (V_a / 2) v' = v' := fun v' hv' =>
    max_eq_right (by dsimp only [V_a] at hv' ⊢; linarith only [hv'.1, hBCr_pos])
  have hmax_t : ∀ t ∈ Set.Icc (1 / 100 : ℝ) 100, max (1 / 200 : ℝ) t = t := fun t ht =>
    max_eq_right (by linarith [ht.1])
  have hfull_eq_F : (wq_f * (∫ v' in V_a..V_b, ∫ t in (1 / 100 : ℝ)..(100 : ℝ),
        ((scsBumpPos (B_r * C_r / 16) (16 * B_r * C_r) v' * scsCutP p.P (p.A * v' / p.Z₀) *
          scsBumpPos (T₀ / 8) (8 * T₀) t * t⁻¹ : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((sgn * 2 * (c_lam * Real.sqrt v') * Real.exp u_geom : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((sgn * (c_lam * Real.sqrt v' * Real.exp u_geom) * (t - 1) ^ 2 / t : ℝ) : ℂ)) *
        (∫ η_y : ℝ, 𝓕 f_ry η_y * Complex.exp (2 * ↑Real.pi * Complex.I * (η_y : ℂ) *
          ((1 / 2 * Real.log (v' / (B_r * C_r)) - 1 / 2 * Real.log ((a : ℝ) / p.A) + Real.log (t / T₀) +
            1 / 2 * Real.log (((d * r_l * l' : ℕ) : ℝ) / L_r) - 1 / 2 * Real.log (((d * r_k * k' : ℕ) : ℝ) / K_r) : ℝ) : ℂ))) *
        (∫ η_z : ℝ, 𝓕 f_rz η_z * Complex.exp (2 * ↑Real.pi * Complex.I * (η_z : ℂ) *
          ((1 / 2 * Real.log (v' / (B_r * C_r)) - 1 / 2 * Real.log ((a : ℝ) / p.A) - Real.log (t / T₀) +
            1 / 2 * Real.log (((d * r_k * k' : ℕ) : ℝ) / K_r) - 1 / 2 * Real.log (((d * r_l * l' : ℕ) : ℝ) / L_r) : ℝ) : ℂ))) *
        (∫ ξ_D : ℝ, 𝓕 f_D ξ_D * Complex.exp (2 * ↑Real.pi * Complex.I * (ξ_D : ℂ) *
          ((Real.log (v' / (B_r * C_r)) - Real.log ((q' : ℝ) / p.Q₀) : ℝ) : ℂ))))) =
      ∫ v' in V_a..V_b, ∫ t in (1 / 100 : ℝ)..(100 : ℝ), F_full_vt v' t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun v' hv' => ?_
    rw [Set.uIcc_of_le hV_le] at hv'
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le (by norm_num : (1 / 100 : ℝ) ≤ 100)] at ht
    dsimp only [F_full_vt, wt_vt, arg_y, arg_z, arg_D]
    rw [hmax_v v' hv', hmax_t t ht]
  have htrunc_eq_F : (wq_t * (∫ v' in V_a..V_b, ∫ t in (1 / 100 : ℝ)..(100 : ℝ),
        ((scsBumpPos (B_r * C_r / 16) (16 * B_r * C_r) v' * scsCutP p.P (p.A * v' / p.Z₀) *
          scsBumpPos (T₀ / 8) (8 * T₀) t * t⁻¹ : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((sgn * 2 * (c_lam * Real.sqrt v') * Real.exp u_geom : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((sgn * (c_lam * Real.sqrt v' * Real.exp u_geom) * (t - 1) ^ 2 / t : ℝ) : ℂ)) *
        (∫ η_y in (-Ξ)..Ξ, 𝓕 f_ry η_y * Complex.exp (2 * ↑Real.pi * Complex.I * (η_y : ℂ) *
          ((1 / 2 * Real.log (v' / (B_r * C_r)) - 1 / 2 * Real.log ((a : ℝ) / p.A) + Real.log (t / T₀) +
            1 / 2 * Real.log (((d * r_l * l' : ℕ) : ℝ) / L_r) - 1 / 2 * Real.log (((d * r_k * k' : ℕ) : ℝ) / K_r) : ℝ) : ℂ))) *
        (∫ η_z in (-Ξ)..Ξ, 𝓕 f_rz η_z * Complex.exp (2 * ↑Real.pi * Complex.I * (η_z : ℂ) *
          ((1 / 2 * Real.log (v' / (B_r * C_r)) - 1 / 2 * Real.log ((a : ℝ) / p.A) - Real.log (t / T₀) +
            1 / 2 * Real.log (((d * r_k * k' : ℕ) : ℝ) / K_r) - 1 / 2 * Real.log (((d * r_l * l' : ℕ) : ℝ) / L_r) : ℝ) : ℂ))) *
        (∫ ξ_D in (-Ξ)..Ξ, 𝓕 f_D ξ_D * Complex.exp (2 * ↑Real.pi * Complex.I * (ξ_D : ℂ) *
          ((Real.log (v' / (B_r * C_r)) - Real.log ((q' : ℝ) / p.Q₀) : ℝ) : ℂ))))) =
      ∫ v' in V_a..V_b, ∫ t in (1 / 100 : ℝ)..(100 : ℝ), F_trunc_vt v' t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun v' hv' => ?_
    rw [Set.uIcc_of_le hV_le] at hv'
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le (by norm_num : (1 / 100 : ℝ) ≤ 100)] at ht
    dsimp only [F_trunc_vt, wt_vt, arg_y, arg_z, arg_D]
    rw [hmax_v v' hv', hmax_t t ht]
  dsimp only
  rw [dif_pos ⟨hc_cop, by omega⟩]
  have h_reassoc : ∀ (wa wkl wq qinv bmp pA intv kl : ℂ),
      wa * (wkl * (wq * qinv * bmp * pA * intv * kl)) = (wa * wkl) * (qinv * bmp * pA) * (wq * intv) * kl :=
    fun _ _ _ _ _ _ _ _ => by ring
  rw [h_reassoc, h_reassoc, hfull_eq_F, htrunc_eq_F, ← sub_mul, ← mul_sub,
    norm_mul, norm_mul, norm_mul]
  have hx_pow_neg14 : x * x ^ (-16 : ℝ) * x = x ^ (-14 : ℝ) := by
    rw [mul_assoc, mul_comm (x ^ (-16 : ℝ)) x, ← mul_assoc]
    have h1 : x * x * x ^ (-16 : ℝ) = x ^ (2 : ℝ) * x ^ (-16 : ℝ) := by rw [Real.rpow_two]; ring
    rw [h1, ← Real.rpow_add hx_pos]; congr 1; norm_num
  refine (mul_le_mul (mul_le_mul (mul_le_mul hsc_bd (hpa_bd _) (norm_nonneg _) zero_le_one)
    hdiff_eq (norm_nonneg _) (by positivity)) hkl_bd (norm_nonneg _) (by positivity)).trans ?_
  calc 1 * 2 * (14 * 10 ^ 6 * x * (4 * C_four * x ^ (-16 : ℝ))) * (10 ^ 6 * x)
      = (112 * 10 ^ 12 : ℝ) * (C_four * x ^ (-14 : ℝ)) := by rw [← hx_pow_neg14]; ring
    _ ≤ 10 ^ 15 * (C_four * x ^ (-14 : ℝ)) :=
        mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = 10 ^ 15 * C_four * x ^ (-14 : ℝ) := by ring

set_option maxHeartbeats 12800000 in
/-- **High-Oscillation Shell Core Tail Bound**:
bounds `‖scsShellSum - scsHighMainSum‖ ≤ C_tail_tot * x ^ (8 / 9)` whenever `sk * sl = 1`,
`1/6 ≤ (K_r * B_r) / (L_r * C_r) ≤ 6`, `F₀ ≤ x ^ (1 / 9 + 5 * δ₀)`. -/
theorem scsHigh_tail_le {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hδ₀_le : δ₀ ≤ 1 / 100) :
    ∃ C_tail_tot : ℝ, 0 < C_tail_tot ∧
      ∀ {x : ℝ} {h : ℕ} (p : ScsSmoothBoxParams x h) {K L : ℝ} {sk sl : ℤ} {ry rz rk rl : Fin 3},
        2 ^ 18 ≤ x → 1 ≤ h → (h : ℝ) ≤ x ^ ((2 : ℝ) / 3) →
        1 ≤ K → 1 ≤ L → |sk| = 1 → |sl| = 1 → sk * sl = 1 →
        let B_r := scsSubCenter ry * p.B
        let C_r := scsSubCenter rz * p.C
        let K_r := scsSubCenter rk * K
        let L_r := scsSubCenter rl * L
        let F₀ := max (K_r * B_r / p.Q₀) (L_r * C_r / p.Q₀)
        (1 / 6 : ℝ) ≤ K_r * B_r / (L_r * C_r) → K_r * B_r / (L_r * C_r) ≤ 6 →
        F₀ ≤ x ^ ((1 : ℝ) / 9 + 5 * δ₀) →
        let T_orig := (2 * K_r) * (2 * L_r) * (p.h₁ : ℝ) / (p.A * (p.j : ℝ))
        ∀ X_eval_arg : ℝ,
          X_eval_arg = 2 * Real.pi * Real.sqrt T_orig / p.Q₀ →
          ‖scsShellSum x p K L sk sl ry rz rk rl -
            scsHighMainSum p K L sk sl ry rz rk rl (x ^ (4 * δ₀)) X_eval_arg‖ ≤
            C_tail_tot * x ^ ((8 : ℝ) / 9) := by
  let k_tail : ℕ := Nat.ceil (4 / δ₀) + 3
  have hk_tail_ge2 : 2 ≤ k_tail := by omega
  obtain ⟨C_log, hClog_pos, _, _, hlog_wq⟩ := scs_log_fourier_uniform k_tail hk_tail_ge2
  obtain ⟨C_step14, hCstep14_pos, hstep14_props⟩ := scsStepSep14_fourier_uniform k_tail hk_tail_ge2
  obtain ⟨C_sub14, hCsub14_pos, hsub14_props⟩ := scsSubWLog14_fourier_uniform k_tail hk_tail_ge2
  obtain ⟨C_osc14, hCosc14_pos, hosc14_props⟩ := scsBumpLog14Osc_fourier_uniform k_tail hk_tail_ge2
  set C_D14 : ℝ := max C_step14 C_osc14
  set C_four : ℝ := max 1 C_log * (max 1 C_sub14) ^ 2 * max 1 C_D14
  set C_tail_tot : ℝ := 10 ^ 33 * C_four
  refine ⟨C_tail_tot, by positivity, ?_⟩
  intro x h p K L sk sl ry rz rk rl hx_ge18 hh hh_hi hK hL hsk hsl hskl
    B_r C_r K_r L_r F₀ hT0_lo hT0_hi hF₀ T_orig X_eval_arg hX_arg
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
  have hBCr_pos : 0 < B_r * C_r := mul_pos hBr_pos hCr_pos
  have hKr_pos : 0 < K_r := mul_pos (scsSubCenter_pos rk) (by linarith)
  have hLr_pos : 0 < L_r := mul_pos (scsSubCenter_pos rl) (by linarith)
  have hj_pos : (0 : ℝ) < (p.j : ℝ) := by exact_mod_cast p.hj_pos
  have hgj_ge1 : (1 : ℝ) ≤ ((p.g * p.j : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos p.hg_pos p.hj_pos
  have hh₁_pos_nat : 1 ≤ p.h₁ := Nat.div_pos (Nat.le_of_dvd hh p.hg_dvd) p.hg_pos
  have hh₁_pos : (0 : ℝ) < (p.h₁ : ℝ) := by exact_mod_cast hh₁_pos_nat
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
  have hx_pow_le1 : Real.sqrt x * x ^ ((1 : ℝ) / 9 + 5 * δ₀) ≤ x := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx_pos]
    exact (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [hδ₀_le])).trans_eq (Real.rpow_one x)
  have hK_52 : K ≤ 52 * x := by
    have hBr_ge : (5 / 8 : ℝ) ≤ B_r :=
      (by norm_num : (5 / 8 : ℝ) = (5 / 8) * 1).trans_le (mul_le_mul (scsSubCenter_ge ry) hB_ge1 zero_le_one (scsSubCenter_pos ry).le)
    have hKB_F₀ : K_r * B_r / p.Q₀ ≤ x ^ ((1 : ℝ) / 9 + 5 * δ₀) := (le_max_left _ _).trans hF₀
    have hKr_le : K_r ≤ (8 / 5 : ℝ) * p.Q₀ * x ^ ((1 : ℝ) / 9 + 5 * δ₀) := by
      have h1 : K_r ≤ (8 / 5 : ℝ) * (K_r * B_r) := by nlinarith
      have h2 : K_r * B_r ≤ p.Q₀ * x ^ ((1 : ℝ) / 9 + 5 * δ₀) := by
        calc K_r * B_r = (K_r * B_r / p.Q₀) * p.Q₀ := by field_simp [hQ₀_pos.ne']
          _ ≤ x ^ ((1 : ℝ) / 9 + 5 * δ₀) * p.Q₀ := mul_le_mul_of_nonneg_right hKB_F₀ hQ₀_pos.le
          _ = p.Q₀ * x ^ ((1 : ℝ) / 9 + 5 * δ₀) := by ring
      linarith
    have hK_le : K ≤ (8 / 5 : ℝ) * K_r := by nlinarith [scsSubCenter_ge rk, hK]
    have hKr_x : K_r ≤ (8 / 5 : ℝ) * 8 * (Real.sqrt x * x ^ ((1 : ℝ) / 9 + 5 * δ₀)) := by
      have h0 : 0 ≤ (8 / 5 : ℝ) * x ^ ((1 : ℝ) / 9 + 5 * δ₀) := by positivity
      calc K_r ≤ (8 / 5 : ℝ) * p.Q₀ * x ^ ((1 : ℝ) / 9 + 5 * δ₀) := hKr_le
        _ = ((8 / 5 : ℝ) * x ^ ((1 : ℝ) / 9 + 5 * δ₀)) * p.Q₀ := by ring
        _ ≤ ((8 / 5 : ℝ) * x ^ ((1 : ℝ) / 9 + 5 * δ₀)) * (8 * Real.sqrt x) := mul_le_mul_of_nonneg_left hQ₀_x h0
        _ = (8 / 5 : ℝ) * 8 * (Real.sqrt x * x ^ ((1 : ℝ) / 9 + 5 * δ₀)) := by ring
    linarith [hK_le, hKr_x, hx_pow_le1]
  have hL_52 : L ≤ 52 * x := by
    have hCr_ge : (5 / 8 : ℝ) ≤ C_r :=
      (by norm_num : (5 / 8 : ℝ) = (5 / 8) * 1).trans_le (mul_le_mul (scsSubCenter_ge rz) hC_ge1 zero_le_one (scsSubCenter_pos rz).le)
    have hLC_F₀ : L_r * C_r / p.Q₀ ≤ x ^ ((1 : ℝ) / 9 + 5 * δ₀) := (le_max_right _ _).trans hF₀
    have hLr_le : L_r ≤ (8 / 5 : ℝ) * p.Q₀ * x ^ ((1 : ℝ) / 9 + 5 * δ₀) := by
      have h1 : L_r ≤ (8 / 5 : ℝ) * (L_r * C_r) := by nlinarith
      have h2 : L_r * C_r ≤ p.Q₀ * x ^ ((1 : ℝ) / 9 + 5 * δ₀) := by
        calc L_r * C_r = (L_r * C_r / p.Q₀) * p.Q₀ := by field_simp [hQ₀_pos.ne']
          _ ≤ x ^ ((1 : ℝ) / 9 + 5 * δ₀) * p.Q₀ := mul_le_mul_of_nonneg_right hLC_F₀ hQ₀_pos.le
          _ = p.Q₀ * x ^ ((1 : ℝ) / 9 + 5 * δ₀) := by ring
      linarith
    have hL_le : L ≤ (8 / 5 : ℝ) * L_r := by nlinarith [scsSubCenter_ge rl, hL]
    have hLr_x : L_r ≤ (8 / 5 : ℝ) * 8 * (Real.sqrt x * x ^ ((1 : ℝ) / 9 + 5 * δ₀)) := by
      have h0 : 0 ≤ (8 / 5 : ℝ) * x ^ ((1 : ℝ) / 9 + 5 * δ₀) := by positivity
      calc L_r ≤ (8 / 5 : ℝ) * p.Q₀ * x ^ ((1 : ℝ) / 9 + 5 * δ₀) := hLr_le
        _ = ((8 / 5 : ℝ) * x ^ ((1 : ℝ) / 9 + 5 * δ₀)) * p.Q₀ := by ring
        _ ≤ ((8 / 5 : ℝ) * x ^ ((1 : ℝ) / 9 + 5 * δ₀)) * (8 * Real.sqrt x) := mul_le_mul_of_nonneg_left hQ₀_x h0
        _ = (8 / 5 : ℝ) * 8 * (Real.sqrt x * x ^ ((1 : ℝ) / 9 + 5 * δ₀)) := by ring
    linarith [hL_le, hLr_x, hx_pow_le1]
  rw [scsShellSum_selberg_eq p ry rz rk rl hh hK hL hsk hsl]
  set h₁ : ℕ := p.h₁
  set R : ℕ := ∏ pr ∈ h₁.primeFactors, pr
  set ε : ℤ := -(sk * sl)
  have hR_dvd_h₁ : R ∣ h₁ := by dsimp only [R]; exact Nat.prod_primeFactors_dvd h₁
  have hR_pos : 1 ≤ R := Nat.pos_of_dvd_of_pos hR_dvd_h₁ hh₁_pos_nat
  obtain ⟨A_props, _⟩ := scsADyadSlice_props hA_ge1
  let R3_set := R.divisors.filter (fun r₃ => r₃.Coprime p.j)
  let Rk_set := fun r₃ : ℕ => (R / r₃).divisors.filter (fun r_k => r_k.Coprime p.j)
  let Rl_set := fun r₃ r_k : ℕ => (R / r₃).divisors.filter (fun r_l => r_l.Coprime p.j ∧ r_k * r_l ∣ h₁ / r₃)
  let D_set := fun r_k r_l r₃ : ℕ => (Finset.Icc 1 ⌊2 * K⌋₊).filter (fun d =>
    d.Coprime (p.j * r₃) ∧ ((d * r_k : ℕ) : ℝ) ≤ 4 / 3 * K_r ∧ ((d * r_l : ℕ) : ℝ) ≤ 4 / 3 * L_r)
  let X_eval : ℝ := 2 * Real.pi * Real.sqrt ((2 * K_r) * (2 * L_r) * (h₁ : ℝ) / (p.A * (p.j : ℝ))) / p.Q₀
  have hX_eval_eq : X_eval_arg = X_eval := hX_arg
  rw [hX_eval_eq]
  let Ξ : ℝ := x ^ (4 * δ₀)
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
  let V_a : ℝ := B_r * C_r / 32
  let V_b : ℝ := 32 * B_r * C_r
  have hV_le : V_a ≤ V_b := by dsimp only [V_a, V_b]; linarith
  let T₀ : ℝ := Real.sqrt (K_r * B_r / (L_r * C_r))
  let sgn : ℝ := -(sk : ℝ)
  let c_lam : ℝ := 2 * Real.pi * Real.sqrt (K_r * L_r) / p.Q₀
  let t_D : ℝ := Real.log (2 * (p.j : ℝ) * p.A * B_r * C_r / (p.Q₀ * Real.sqrt x))
  let f_wq : ℝ → ℂ := scsWqLog p.α_q
  let f_ry : ℝ → ℂ := scsSubWLog14 ry
  let f_rz : ℝ → ℂ := scsSubWLog14 rz
  let f_D : ℝ → ℂ := if p.isSum2 then scsStepSep14 t_D else scsBumpLog14Osc 0
  obtain ⟨hwq_int, hwq_inv, hwq_L1, hwq_tail⟩ := hlog_wq p.α_q p.hα_nn p.hα_le
  obtain ⟨hry_int, _, hry_L1, hry_tail⟩ := hsub14_props ry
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
  obtain ⟨hf_wq_cont, hry_c, hrz_c, hD_c⟩ := scsHigh_fourier_cont p ry rz t_D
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
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    have hexp_n : ‖Complex.exp (2 * ↑Real.pi * Complex.I * (ξ : ℂ) * (w : ℂ))‖ = 1 := by
      rw [show (2 * ↑Real.pi * Complex.I * (ξ : ℂ) * (w : ℂ)) =
        ((2 * Real.pi * ξ * w : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    dsimp only; rw [norm_mul, hexp_n, mul_one]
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
            let u_geom : ℝ := (1 / 2 : ℝ) * Real.log (((d * r_k * k' : ℕ) : ℝ) / K_r) +
              (1 / 2 : ℝ) * Real.log (((d * r_l * l' : ℕ) : ℝ) / L_r) +
              (1 / 2 : ℝ) * Real.log (p.A / (a : ℝ)) - Real.log ((q' : ℝ) / p.Q₀)
            (∫ μ : ℝ, 𝓕 f_wq μ * Complex.exp (2 * ↑Real.pi * Complex.I * (μ : ℂ) * ((Real.log ((q' : ℝ) / p.Q₀) : ℝ) : ℂ))) *
            ((q' : ℂ) ^ 2)⁻¹ * ((scsBumpLog 7 (Real.log (w_geom / X_eval)) : ℝ) : ℂ) *
            ((p.A / (a : ℝ) : ℝ) : ℂ) *
            (∫ v' in V_a..V_b, ∫ t in (1 / 100 : ℝ)..(100 : ℝ),
              ((scsBumpPos (B_r * C_r / 16) (16 * B_r * C_r) v' * scsCutP p.P (p.A * v' / p.Z₀) *
                scsBumpPos (T₀ / 8) (8 * T₀) t * t⁻¹ : ℝ) : ℂ) *
              Complex.exp (Complex.I * ((sgn * 2 * (c_lam * Real.sqrt v') * Real.exp u_geom : ℝ) : ℂ)) *
              Complex.exp (Complex.I * ((sgn * (c_lam * Real.sqrt v' * Real.exp u_geom) * (t - 1) ^ 2 / t : ℝ) : ℂ)) *
              (∫ η_y : ℝ, 𝓕 f_ry η_y * Complex.exp (2 * ↑Real.pi * Complex.I * (η_y : ℂ) *
                ((1 / 2 * Real.log (v' / (B_r * C_r)) - 1 / 2 * Real.log ((a : ℝ) / p.A) + Real.log (t / T₀) +
                  1 / 2 * Real.log (((d * r_l * l' : ℕ) : ℝ) / L_r) - 1 / 2 * Real.log (((d * r_k * k' : ℕ) : ℝ) / K_r) : ℝ) : ℂ))) *
              (∫ η_z : ℝ, 𝓕 f_rz η_z * Complex.exp (2 * ↑Real.pi * Complex.I * (η_z : ℂ) *
                ((1 / 2 * Real.log (v' / (B_r * C_r)) - 1 / 2 * Real.log ((a : ℝ) / p.A) - Real.log (t / T₀) +
                  1 / 2 * Real.log (((d * r_k * k' : ℕ) : ℝ) / K_r) - 1 / 2 * Real.log (((d * r_l * l' : ℕ) : ℝ) / L_r) : ℝ) : ℂ))) *
              (∫ ξ_D : ℝ, 𝓕 f_D ξ_D * Complex.exp (2 * ↑Real.pi * Complex.I * (ξ_D : ℂ) *
                ((Real.log (v' / (B_r * C_r)) - Real.log ((q' : ℝ) / p.Q₀) : ℝ) : ℂ)))) *
            if hc : (a * p.j * r₃).Coprime c ∧ c ≠ 0 then
              have : NeZero c := ⟨hc.2⟩
              kloostermanSum c (h₁' : ZMod c)
                ((↑(ZMod.unitOfCoprime (a * p.j * r₃) hc.1)⁻¹ : ZMod c) * ((ε : ZMod c) * ((k' * l' : ℕ) : ZMod c)))
            else 0
  let term_d_trunc : ℕ → ℕ → ℕ → ℕ → ℕ → ℂ := fun j_a r₃ r_k r_l d =>
    scsHighTermDTrunc p K L sk sl ry rz rk rl Ξ X_eval j_a r₃ r_k r_l d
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
            exact this.trans (Real.exp_le_exp.mpr (by norm_num))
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
        ∫ v' in V_a..V_b, ∫ t in (1 / 100 : ℝ)..(100 : ℝ),
          ((scsBumpPos (B_r * C_r / 16) (16 * B_r * C_r) v' * scsCutP p.P (p.A * v' / p.Z₀) *
            scsBumpPos (T₀ / 8) (8 * T₀) t * t⁻¹ : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((sgn * 2 * (c_lam * Real.sqrt v') *
            Real.exp ((1 / 2 : ℝ) * Real.log (((d * r_k * k' : ℕ) : ℝ) / K_r) +
              (1 / 2 : ℝ) * Real.log (((d * r_l * l' : ℕ) : ℝ) / L_r) +
              (1 / 2 : ℝ) * Real.log (p.A / (a : ℝ)) - Real.log (((d * r_k * r_l * r₃ * c : ℕ) : ℝ) / p.Q₀)) : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((sgn * (c_lam * Real.sqrt v' *
            Real.exp ((1 / 2 : ℝ) * Real.log (((d * r_k * k' : ℕ) : ℝ) / K_r) +
              (1 / 2 : ℝ) * Real.log (((d * r_l * l' : ℕ) : ℝ) / L_r) +
              (1 / 2 : ℝ) * Real.log (p.A / (a : ℝ)) - Real.log (((d * r_k * r_l * r₃ * c : ℕ) : ℝ) / p.Q₀))) *
            (t - 1) ^ 2 / t : ℝ) : ℂ)) *
          (∫ η_y : ℝ, 𝓕 f_ry η_y * Complex.exp (2 * ↑Real.pi * Complex.I * (η_y : ℂ) *
            ((1 / 2 * Real.log (v' / (B_r * C_r)) - 1 / 2 * Real.log ((a : ℝ) / p.A) + Real.log (t / T₀) +
              1 / 2 * Real.log (((d * r_l * l' : ℕ) : ℝ) / L_r) - 1 / 2 * Real.log (((d * r_k * k' : ℕ) : ℝ) / K_r) : ℝ) : ℂ))) *
          (∫ η_z : ℝ, 𝓕 f_rz η_z * Complex.exp (2 * ↑Real.pi * Complex.I * (η_z : ℂ) *
            ((1 / 2 * Real.log (v' / (B_r * C_r)) - 1 / 2 * Real.log ((a : ℝ) / p.A) - Real.log (t / T₀) +
              1 / 2 * Real.log (((d * r_k * k' : ℕ) : ℝ) / K_r) - 1 / 2 * Real.log (((d * r_l * l' : ℕ) : ℝ) / L_r) : ℝ) : ℂ))) *
          (∫ ξ_D : ℝ, 𝓕 f_D ξ_D * Complex.exp (2 * ↑Real.pi * Complex.I * (ξ_D : ℂ) *
            ((Real.log (v' / (B_r * C_r)) - Real.log (((d * r_k * r_l * r₃ * c : ℕ) : ℝ) / p.Q₀) : ℝ) : ℂ))) :=
      scsFhat2D_boxSubF_cov_high_osc p (ry := ry) (rz := rz) (sk := sk) (sl := sl)
        hx_pos hKr_pos hLr_pos ha_dy hq_lo hq_hi hk_dy hl_dy hsk hsl hskl hT0_lo hT0_hi k_tail hk_tail_ge2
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
  -- Step 2: Bound `‖∑ (term_d_full - term_d_trunc)‖ ≤ C_tail_tot * x^(8/9)`!
  have hfour_cont_f : ∀ (f : ℝ → ℂ), Continuous (𝓕 f) →
      Continuous (fun w : ℝ => ∫ ξ in (-Ξ)..Ξ, 𝓕 f ξ * Complex.exp (2 * ↑Real.pi * Complex.I * (ξ : ℂ) * (w : ℂ))) :=
    fun f hf_cont => continuous_intervalIntegral_of_continuous (by linarith)
      ((hf_cont.comp continuous_snd).mul (Complex.continuous_exp.comp
        ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)).mul
          (Complex.continuous_ofReal.comp continuous_fst))))
  have htail_tot : ‖(∑ j_a ∈ Finset.range 3, ∑ r₃ ∈ R3_set, ∑ r_k ∈ Rk_set r₃, ∑ r_l ∈ Rl_set r₃ r_k,
        ∑ d ∈ D_set r_k r_l r₃,
          ((ArithmeticFunction.moebius r_k * ArithmeticFunction.moebius r_l : ℤ) : ℂ) * term_d_full j_a r₃ r_k r_l d) -
      (∑ j_a ∈ Finset.range 3, ∑ r₃ ∈ R3_set, ∑ r_k ∈ Rk_set r₃, ∑ r_l ∈ Rl_set r₃ r_k,
        ∑ d ∈ D_set r_k r_l r₃,
          ((ArithmeticFunction.moebius r_k * ArithmeticFunction.moebius r_l : ℤ) : ℂ) * term_d_trunc j_a r₃ r_k r_l d)‖ ≤
      C_tail_tot * x ^ ((8 : ℝ) / 9) := by
    have hM_wq : (∫ ξ : ℝ, ‖𝓕 f_wq ξ‖) ≤ max 1 C_log := hwq_L1.trans (le_max_right _ _)
    have hM_ry : (∫ ξ : ℝ, ‖𝓕 f_ry ξ‖) ≤ max 1 C_sub14 := hry_L1.trans (le_max_right _ _)
    have hM_rz : (∫ ξ : ℝ, ‖𝓕 f_rz ξ‖) ≤ max 1 C_sub14 := hrz_L1.trans (le_max_right _ _)
    have hM_D : (∫ ξ : ℝ, ‖𝓕 f_D ξ‖) ≤ max 1 C_D14 := hD_L1.trans (le_max_right _ _)
    have hX_pow_neg16 : Ξ ^ (1 - (k_tail : ℝ)) ≤ x ^ (-16 : ℝ) := by
      have hΞ_eq : Ξ ^ (1 - (k_tail : ℝ)) = x ^ (4 * δ₀ * (1 - (k_tail : ℝ))) := by
        dsimp only [Ξ]; rw [← Real.rpow_mul hx_pos.le]
      rw [hΞ_eq]
      refine Real.rpow_le_rpow_of_exponent_le hx1 ?_
      have hk_ge : 4 / δ₀ ≤ ((k_tail : ℝ) - 3) := by
        have h1 := Nat.le_ceil (4 / δ₀)
        have hkn : Nat.ceil (4 / δ₀) + 3 = k_tail := rfl
        have h2 : (Nat.ceil (4 / δ₀) : ℝ) + 3 ≤ (k_tail : ℝ) := by exact_mod_cast hkn.le
        linarith only [h1, h2]
      have hkδ : 4 ≤ ((k_tail : ℝ) - 3) * δ₀ := by
        calc (4 : ℝ) = (4 / δ₀) * δ₀ := by field_simp [hδ₀.ne']
          _ ≤ ((k_tail : ℝ) - 3) * δ₀ := mul_le_mul_of_nonneg_right hk_ge hδ₀.le
      linarith [hδ₀.le]
    have hT_wq : (∫ ξ in {ξ : ℝ | Ξ < |ξ|}, ‖𝓕 f_wq ξ‖) ≤ max 1 C_log * x ^ (-16 : ℝ) :=
      (hwq_tail Ξ hΞ_ge1).trans (mul_le_mul (le_max_right _ _) hX_pow_neg16 (Real.rpow_nonneg hΞ_pos.le _) (by positivity))
    have hT_ry : (∫ ξ in {ξ : ℝ | Ξ < |ξ|}, ‖𝓕 f_ry ξ‖) ≤ max 1 C_sub14 * x ^ (-16 : ℝ) :=
      (hry_tail Ξ hΞ_ge1).trans (mul_le_mul (le_max_right _ _) hX_pow_neg16 (Real.rpow_nonneg hΞ_pos.le _) (by positivity))
    have hT_rz : (∫ ξ in {ξ : ℝ | Ξ < |ξ|}, ‖𝓕 f_rz ξ‖) ≤ max 1 C_sub14 * x ^ (-16 : ℝ) :=
      (hrz_tail Ξ hΞ_ge1).trans (mul_le_mul (le_max_right _ _) hX_pow_neg16 (Real.rpow_nonneg hΞ_pos.le _) (by positivity))
    have hT_D : (∫ ξ in {ξ : ℝ | Ξ < |ξ|}, ‖𝓕 f_D ξ‖) ≤ max 1 C_D14 * x ^ (-16 : ℝ) :=
      (hD_tail Ξ hΞ_ge1).trans (mul_le_mul (le_max_right _ _) hX_pow_neg16 (Real.rpow_nonneg hΞ_pos.le _) (by positivity))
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
    have h_per_prod4 : ∀ (q_wq q_ry q_rz q_D t_wq t_ry t_rz t_D : ℂ),
        ‖q_wq‖ ≤ ∫ ξ : ℝ, ‖𝓕 f_wq ξ‖ → ‖t_wq‖ ≤ ∫ ξ : ℝ, ‖𝓕 f_wq ξ‖ →
          ‖q_wq - t_wq‖ ≤ ∫ ξ in {ξ : ℝ | Ξ < |ξ|}, ‖𝓕 f_wq ξ‖ →
        ‖q_ry‖ ≤ ∫ ξ : ℝ, ‖𝓕 f_ry ξ‖ → ‖t_ry‖ ≤ ∫ ξ : ℝ, ‖𝓕 f_ry ξ‖ →
          ‖q_ry - t_ry‖ ≤ ∫ ξ in {ξ : ℝ | Ξ < |ξ|}, ‖𝓕 f_ry ξ‖ →
        ‖q_rz‖ ≤ ∫ ξ : ℝ, ‖𝓕 f_rz ξ‖ → ‖t_rz‖ ≤ ∫ ξ : ℝ, ‖𝓕 f_rz ξ‖ →
          ‖q_rz - t_rz‖ ≤ ∫ ξ in {ξ : ℝ | Ξ < |ξ|}, ‖𝓕 f_rz ξ‖ →
        ‖q_D‖ ≤ ∫ ξ : ℝ, ‖𝓕 f_D ξ‖ → ‖t_D‖ ≤ ∫ ξ : ℝ, ‖𝓕 f_D ξ‖ →
          ‖q_D - t_D‖ ≤ ∫ ξ in {ξ : ℝ | Ξ < |ξ|}, ‖𝓕 f_D ξ‖ →
        ‖q_wq * q_ry * q_rz * q_D - t_wq * t_ry * t_rz * t_D‖ ≤
          4 * C_four * x ^ (-16 : ℝ) := fun
        q_wq q_ry q_rz q_D t_wq t_ry t_rz t_D
        h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 _htD h11 => by
      have h4p : ‖q_wq * q_ry * q_rz * q_D - t_wq * t_ry * t_rz * t_D‖ ≤
          (∫ ξ in {ξ : ℝ | Ξ < |ξ|}, ‖𝓕 f_wq ξ‖) * (∫ ξ : ℝ, ‖𝓕 f_ry ξ‖) *
              (∫ ξ : ℝ, ‖𝓕 f_rz ξ‖) * (∫ ξ : ℝ, ‖𝓕 f_D ξ‖) +
            (∫ ξ : ℝ, ‖𝓕 f_wq ξ‖) * (∫ ξ in {ξ : ℝ | Ξ < |ξ|}, ‖𝓕 f_ry ξ‖) *
              (∫ ξ : ℝ, ‖𝓕 f_rz ξ‖) * (∫ ξ : ℝ, ‖𝓕 f_D ξ‖) +
            (∫ ξ : ℝ, ‖𝓕 f_wq ξ‖) * (∫ ξ : ℝ, ‖𝓕 f_ry ξ‖) *
              (∫ ξ in {ξ : ℝ | Ξ < |ξ|}, ‖𝓕 f_rz ξ‖) * (∫ ξ : ℝ, ‖𝓕 f_D ξ‖) +
            (∫ ξ : ℝ, ‖𝓕 f_wq ξ‖) * (∫ ξ : ℝ, ‖𝓕 f_ry ξ‖) *
              (∫ ξ : ℝ, ‖𝓕 f_rz ξ‖) * (∫ ξ in {ξ : ℝ | Ξ < |ξ|}, ‖𝓕 f_D ξ‖) := by
        have hsplit : q_wq * q_ry * q_rz * q_D - t_wq * t_ry * t_rz * t_D =
            (q_wq - t_wq) * q_ry * q_rz * q_D + t_wq * (q_ry - t_ry) * q_rz * q_D +
            t_wq * t_ry * (q_rz - t_rz) * q_D + t_wq * t_ry * t_rz * (q_D - t_D) := by ring
        rw [hsplit]
        have ht_nn : ∀ f : ℝ → ℂ, 0 ≤ ∫ ξ : ℝ, ‖𝓕 f ξ‖ := fun f => integral_nonneg fun _ => norm_nonneg _
        have h0_wq : 0 ≤ ∫ ξ in {ξ : ℝ | Ξ < |ξ|}, ‖𝓕 f_wq ξ‖ := integral_nonneg fun _ => norm_nonneg _
        have h0_ry : 0 ≤ ∫ ξ in {ξ : ℝ | Ξ < |ξ|}, ‖𝓕 f_ry ξ‖ := integral_nonneg fun _ => norm_nonneg _
        have h0_rz : 0 ≤ ∫ ξ in {ξ : ℝ | Ξ < |ξ|}, ‖𝓕 f_rz ξ‖ := integral_nonneg fun _ => norm_nonneg _
        have hn1 : ‖(q_wq - t_wq) * q_ry * q_rz * q_D‖ ≤ (∫ ξ in {ξ : ℝ | Ξ < |ξ|}, ‖𝓕 f_wq ξ‖) * (∫ ξ : ℝ, ‖𝓕 f_ry ξ‖) * (∫ ξ : ℝ, ‖𝓕 f_rz ξ‖) * (∫ ξ : ℝ, ‖𝓕 f_D ξ‖) := by
          rw [norm_mul, norm_mul, norm_mul]
          exact mul_le_mul (mul_le_mul (mul_le_mul h3 h4 (norm_nonneg _) h0_wq) h7 (norm_nonneg _) (mul_nonneg h0_wq (ht_nn _))) h10 (norm_nonneg _) (mul_nonneg (mul_nonneg h0_wq (ht_nn _)) (ht_nn _))
        have hn2 : ‖t_wq * (q_ry - t_ry) * q_rz * q_D‖ ≤ (∫ ξ : ℝ, ‖𝓕 f_wq ξ‖) * (∫ ξ in {ξ : ℝ | Ξ < |ξ|}, ‖𝓕 f_ry ξ‖) * (∫ ξ : ℝ, ‖𝓕 f_rz ξ‖) * (∫ ξ : ℝ, ‖𝓕 f_D ξ‖) := by
          rw [norm_mul, norm_mul, norm_mul]
          exact mul_le_mul (mul_le_mul (mul_le_mul h2 h6 (norm_nonneg _) (ht_nn _)) h7 (norm_nonneg _) (mul_nonneg (ht_nn _) h0_ry)) h10 (norm_nonneg _) (mul_nonneg (mul_nonneg (ht_nn _) h0_ry) (ht_nn _))
        have hn3 : ‖t_wq * t_ry * (q_rz - t_rz) * q_D‖ ≤ (∫ ξ : ℝ, ‖𝓕 f_wq ξ‖) * (∫ ξ : ℝ, ‖𝓕 f_ry ξ‖) * (∫ ξ in {ξ : ℝ | Ξ < |ξ|}, ‖𝓕 f_rz ξ‖) * (∫ ξ : ℝ, ‖𝓕 f_D ξ‖) := by
          rw [norm_mul, norm_mul, norm_mul]
          exact mul_le_mul (mul_le_mul (mul_le_mul h2 h5 (norm_nonneg _) (ht_nn _)) h9 (norm_nonneg _) (mul_nonneg (ht_nn _) (ht_nn _))) h10 (norm_nonneg _) (mul_nonneg (mul_nonneg (ht_nn _) (ht_nn _)) h0_rz)
        have hn4 : ‖t_wq * t_ry * t_rz * (q_D - t_D)‖ ≤ (∫ ξ : ℝ, ‖𝓕 f_wq ξ‖) * (∫ ξ : ℝ, ‖𝓕 f_ry ξ‖) * (∫ ξ : ℝ, ‖𝓕 f_rz ξ‖) * (∫ ξ in {ξ : ℝ | Ξ < |ξ|}, ‖𝓕 f_D ξ‖) := by
          rw [norm_mul, norm_mul, norm_mul]
          exact mul_le_mul (mul_le_mul (mul_le_mul h2 h5 (norm_nonneg _) (ht_nn _)) h8 (norm_nonneg _) (mul_nonneg (ht_nn _) (ht_nn _))) h11 (norm_nonneg _) (mul_nonneg (mul_nonneg (ht_nn _) (ht_nn _)) (ht_nn _))
        exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hn1 hn2)) hn3)) hn4)
      have ht1 : (∫ ξ in {ξ : ℝ | Ξ < |ξ|}, ‖𝓕 f_wq ξ‖) * (∫ ξ : ℝ, ‖𝓕 f_ry ξ‖) *
          (∫ ξ : ℝ, ‖𝓕 f_rz ξ‖) * (∫ ξ : ℝ, ‖𝓕 f_D ξ‖) ≤ C_four * x ^ (-16 : ℝ) := by
        calc _ ≤ (max 1 C_log * x ^ (-16 : ℝ)) * max 1 C_sub14 * max 1 C_sub14 * max 1 C_D14 :=
              mul_le_mul (mul_le_mul (mul_le_mul hT_wq hM_ry (by positivity) (by positivity))
                hM_rz (by positivity) (by positivity)) hM_D (by positivity) (by positivity)
          _ = C_four * x ^ (-16 : ℝ) := by dsimp only [C_four]; ring
      have ht2 : (∫ ξ : ℝ, ‖𝓕 f_wq ξ‖) * (∫ ξ in {ξ : ℝ | Ξ < |ξ|}, ‖𝓕 f_ry ξ‖) *
          (∫ ξ : ℝ, ‖𝓕 f_rz ξ‖) * (∫ ξ : ℝ, ‖𝓕 f_D ξ‖) ≤ C_four * x ^ (-16 : ℝ) := by
        calc _ ≤ max 1 C_log * (max 1 C_sub14 * x ^ (-16 : ℝ)) * max 1 C_sub14 * max 1 C_D14 :=
              mul_le_mul (mul_le_mul (mul_le_mul hM_wq hT_ry (by positivity) (by positivity))
                hM_rz (by positivity) (by positivity)) hM_D (by positivity) (by positivity)
          _ = C_four * x ^ (-16 : ℝ) := by dsimp only [C_four]; ring
      have ht3 : (∫ ξ : ℝ, ‖𝓕 f_wq ξ‖) * (∫ ξ : ℝ, ‖𝓕 f_ry ξ‖) *
          (∫ ξ in {ξ : ℝ | Ξ < |ξ|}, ‖𝓕 f_rz ξ‖) * (∫ ξ : ℝ, ‖𝓕 f_D ξ‖) ≤ C_four * x ^ (-16 : ℝ) := by
        calc _ ≤ max 1 C_log * max 1 C_sub14 * (max 1 C_sub14 * x ^ (-16 : ℝ)) * max 1 C_D14 :=
              mul_le_mul (mul_le_mul (mul_le_mul hM_wq hM_ry (by positivity) (by positivity))
                hT_rz (by positivity) (by positivity)) hM_D (by positivity) (by positivity)
          _ = C_four * x ^ (-16 : ℝ) := by dsimp only [C_four]; ring
      have ht4 : (∫ ξ : ℝ, ‖𝓕 f_wq ξ‖) * (∫ ξ : ℝ, ‖𝓕 f_ry ξ‖) *
          (∫ ξ : ℝ, ‖𝓕 f_rz ξ‖) * (∫ ξ in {ξ : ℝ | Ξ < |ξ|}, ‖𝓕 f_D ξ‖) ≤ C_four * x ^ (-16 : ℝ) := by
        calc _ ≤ max 1 C_log * max 1 C_sub14 * max 1 C_sub14 * (max 1 C_D14 * x ^ (-16 : ℝ)) :=
              mul_le_mul (mul_le_mul (mul_le_mul hM_wq hM_ry (by positivity) (by positivity))
                hM_rz (by positivity) (by positivity)) hT_D (by positivity) (by positivity)
          _ = C_four * x ^ (-16 : ℝ) := by dsimp only [C_four]; ring
      linarith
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
    refine (scs_norm_sum5_le_high _ _ _ _ _ _).trans ?_
    calc ∑ j_a ∈ Finset.range 3, ∑ r₃ ∈ R3_set, ∑ r_k ∈ Rk_set r₃, ∑ r_l ∈ Rl_set r₃ r_k,
          ∑ d ∈ D_set r_k r_l r₃,
            ‖((ArithmeticFunction.moebius r_k * ArithmeticFunction.moebius r_l : ℤ) : ℂ) *
              (term_d_full j_a r₃ r_k r_l d - term_d_trunc j_a r₃ r_k r_l d)‖
        ≤ ∑ _j_a ∈ Finset.range 3, ∑ _r₃ ∈ R3_set, ∑ _r_k ∈ Rk_set _r₃, ∑ _r_l ∈ Rl_set _r₃ _r_k,
            ∑ _d ∈ D_set _r_k _r_l _r₃,
              (10 ^ 30 : ℝ) * C_four * x ^ (-4 : ℝ) := by
          refine Finset.sum_le_sum fun j_a hj_a => Finset.sum_le_sum fun r₃ hr₃ =>
            Finset.sum_le_sum fun r_k hrk => Finset.sum_le_sum fun r_l hrl =>
            Finset.sum_le_sum fun d hd => ?_
          rw [norm_mul]
          have hmu : ‖((ArithmeticFunction.moebius r_k * ArithmeticFunction.moebius r_l : ℤ) : ℂ)‖ ≤ 1 := by
            push_cast; rw [norm_mul]; exact mul_le_one₀ (hmoeb_bd r_k) (norm_nonneg _) (hmoeb_bd r_l)
          refine (mul_le_mul hmu le_rfl (norm_nonneg _) zero_le_one).trans ?_
          rw [one_mul]
          have hr₃_pos : 1 ≤ r₃ := Nat.pos_of_mem_divisors (Finset.mem_filter.mp hr₃).1
          have hrk_pos : 1 ≤ r_k := Nat.pos_of_mem_divisors (Finset.mem_filter.mp hrk).1
          have hrl_pos : 1 ≤ r_l := Nat.pos_of_mem_divisors (Finset.mem_filter.mp hrl).1
          have hd_mem := Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1
          have hd_pos : 1 ≤ d := hd_mem.1
          have hr₃_le_R : r₃ ≤ R := Nat.le_of_dvd hR_pos (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hr₃).1)
          have hrkl_le_x2 : ((r_k * r_l * d : ℕ) : ℝ) ≤ 104 * x ^ 3 := by
            have hrk_x : (r_k : ℝ) ≤ x := by
              have hle : r_k ≤ R := (Nat.le_of_dvd (Nat.div_pos hr₃_le_R hr₃_pos)
                (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hrk).1)).trans (Nat.div_le_self R r₃)
              exact (Nat.cast_le (α := ℝ).mpr (hle.trans (Nat.le_of_dvd hh₁_pos_nat hR_dvd_h₁))).trans
                (hh₁_le_h_top.trans
                  (hh_hi.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num) |>.trans_eq (Real.rpow_one x))))
            have hrl_x : (r_l : ℝ) ≤ x := by
              have hle : r_l ≤ R := (Nat.le_of_dvd (Nat.div_pos hr₃_le_R hr₃_pos)
                (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hrl).1)).trans (Nat.div_le_self R r₃)
              exact (Nat.cast_le (α := ℝ).mpr (hle.trans (Nat.le_of_dvd hh₁_pos_nat hR_dvd_h₁))).trans
                (hh₁_le_h_top.trans
                  (hh_hi.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num) |>.trans_eq (Real.rpow_one x))))
            have hd_x : (d : ℝ) ≤ 104 * x := (Nat.cast_le (α := ℝ).mpr hd_mem.2).trans hK_fl_le
            push_cast
            calc (r_k : ℝ) * (r_l : ℝ) * (d : ℝ) ≤ x * x * (104 * x) :=
                  mul_le_mul (mul_le_mul hrk_x hrl_x (Nat.cast_nonneg _) hx_pos.le) hd_x (Nat.cast_nonneg _) (by positivity)
              _ = 104 * x ^ 3 := by ring
          have hterm_trunc_eq : term_d_trunc j_a r₃ r_k r_l d =
              (let F' : ℝ := max 1 (K_r / ((d * r_k : ℕ) : ℝ))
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
                       let u_geom : ℝ := (1 / 2 : ℝ) * Real.log (((d * r_k * k' : ℕ) : ℝ) / K_r) +
                         (1 / 2 : ℝ) * Real.log (((d * r_l * l' : ℕ) : ℝ) / L_r) +
                         (1 / 2 : ℝ) * Real.log (p.A / (a : ℝ)) - Real.log ((q' : ℝ) / p.Q₀)
                       (∫ μ in (-Ξ)..Ξ, 𝓕 f_wq μ * Complex.exp (2 * ↑Real.pi * Complex.I * (μ : ℂ) * ((Real.log ((q' : ℝ) / p.Q₀) : ℝ) : ℂ))) *
                       ((q' : ℂ) ^ 2)⁻¹ * ((scsBumpLog 7 (Real.log (w_geom / X_eval)) : ℝ) : ℂ) *
                       ((p.A / (a : ℝ) : ℝ) : ℂ) *
                       (∫ v' in V_a..V_b, ∫ t in (1 / 100 : ℝ)..(100 : ℝ),
                         ((scsBumpPos (B_r * C_r / 16) (16 * B_r * C_r) v' * scsCutP p.P (p.A * v' / p.Z₀) *
                           scsBumpPos (T₀ / 8) (8 * T₀) t * t⁻¹ : ℝ) : ℂ) *
                         Complex.exp (Complex.I * ((sgn * 2 * (c_lam * Real.sqrt v') * Real.exp u_geom : ℝ) : ℂ)) *
                         Complex.exp (Complex.I * ((sgn * (c_lam * Real.sqrt v' * Real.exp u_geom) * (t - 1) ^ 2 / t : ℝ) : ℂ)) *
                         (∫ η_y in (-Ξ)..Ξ, 𝓕 f_ry η_y * Complex.exp (2 * ↑Real.pi * Complex.I * (η_y : ℂ) *
                           ((1 / 2 * Real.log (v' / (B_r * C_r)) - 1 / 2 * Real.log ((a : ℝ) / p.A) + Real.log (t / T₀) +
                             1 / 2 * Real.log (((d * r_l * l' : ℕ) : ℝ) / L_r) - 1 / 2 * Real.log (((d * r_k * k' : ℕ) : ℝ) / K_r) : ℝ) : ℂ))) *
                         (∫ η_z in (-Ξ)..Ξ, 𝓕 f_rz η_z * Complex.exp (2 * ↑Real.pi * Complex.I * (η_z : ℂ) *
                           ((1 / 2 * Real.log (v' / (B_r * C_r)) - 1 / 2 * Real.log ((a : ℝ) / p.A) - Real.log (t / T₀) +
                             1 / 2 * Real.log (((d * r_k * k' : ℕ) : ℝ) / K_r) - 1 / 2 * Real.log (((d * r_l * l' : ℕ) : ℝ) / L_r) : ℝ) : ℂ))) *
                         (∫ ξ_D in (-Ξ)..Ξ, 𝓕 f_D ξ_D * Complex.exp (2 * ↑Real.pi * Complex.I * (ξ_D : ℂ) *
                           ((Real.log (v' / (B_r * C_r)) - Real.log ((q' : ℝ) / p.Q₀) : ℝ) : ℂ)))) *
                       if hc : (a * p.j * r₃).Coprime c ∧ c ≠ 0 then
                         have : NeZero c := ⟨hc.2⟩
                         kloostermanSum c (h₁' : ZMod c)
                           ((↑(ZMod.unitOfCoprime (a * p.j * r₃) hc.1)⁻¹ : ZMod c) * ((ε : ZMod c) * ((k' * l' : ℕ) : ZMod c)))
                       else 0) := rfl
          rw [hterm_trunc_eq]
          dsimp only [term_d_full]
          rw [← mul_sub, norm_mul, Complex.norm_natCast]
          simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine (mul_le_mul_of_nonneg_left (norm_sum_le (E := ℂ) _ _) (Nat.cast_nonneg _)).trans ?_
          refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ => norm_sum_le (E := ℂ) _ _) (Nat.cast_nonneg _)).trans ?_
          refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
            norm_sum_le (E := ℂ) _ _) (Nat.cast_nonneg _)).trans ?_
          refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
            Finset.sum_le_sum fun _ _ => norm_sum_le (E := ℂ) _ _) (Nat.cast_nonneg _)).trans ?_
          have hA_card : (((scsADyadSlice p.A j_a).filter (fun a : ℕ => scsDyadW0 ((a : ℝ) / p.A) ≠ 0 ∧ a.Coprime (r₃ * r_k * r_l * d))).card : ℝ) ≤ 32 * x := by
            have hsub : (scsADyadSlice p.A j_a).filter (fun a : ℕ => scsDyadW0 ((a : ℝ) / p.A) ≠ 0 ∧ a.Coprime (r₃ * r_k * r_l * d)) ⊆
                Finset.Icc 1 ⌊2 * p.A⌋₊ := fun a ha => by
              have ha0 := (A_props j_a hj_a).2.2.2 a (Finset.mem_filter.mp ha).1
              exact Finset.mem_Icc.mpr ⟨ha0.2.2.1, ha0.2.2.2.1⟩
            have hc : (((scsADyadSlice p.A j_a).filter (fun a : ℕ => scsDyadW0 ((a : ℝ) / p.A) ≠ 0 ∧ a.Coprime (r₃ * r_k * r_l * d))).card : ℝ) ≤ (⌊2 * p.A⌋₊ : ℝ) := by
              exact_mod_cast (Finset.card_le_card hsub).trans (by simp)
            exact hc.trans ((Nat.floor_le (by positivity)).trans (by linarith only [hA_x]))
          have hF'_le : max 1 (K_r / ((d * r_k : ℕ) : ℝ)) ≤ 100 * x := by
            have hd_1 : (1 : ℝ) ≤ ((d * r_k : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hd_pos hrk_pos
            have hKr_100 : K_r ≤ 100 * x := by
              have h1 : K_r ≤ (8 / 5 : ℝ) * K := mul_le_mul_of_nonneg_right (scsSubCenter_le rk) (by linarith only [hK])
              linarith only [h1, hK_52, hx_pos]
            exact max_le (by linarith only [hx1]) ((div_le_self hKr_pos.le hd_1).trans hKr_100)
          have hM'_le : max 1 (L_r / ((d * r_l : ℕ) : ℝ)) ≤ 100 * x := by
            have hd_1 : (1 : ℝ) ≤ ((d * r_l : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hd_pos hrl_pos
            have hLr_100 : L_r ≤ 100 * x := by
              have h1 : L_r ≤ (8 / 5 : ℝ) * L := mul_le_mul_of_nonneg_right (scsSubCenter_le rl) (by linarith only [hL])
              linarith only [h1, hL_52, hx_pos]
            exact max_le (by linarith only [hx1]) ((div_le_self hLr_pos.le hd_1).trans hLr_100)
          change Integrable (𝓕 f_wq) at hwq_int
          change Integrable (𝓕 f_ry) at hry_int
          change Integrable (𝓕 f_rz) at hrz_int
          have hinner_akl := scsHigh_akl_diff_le p (K := K) (L := L) (sk := sk) (sl := sl)
            (ry := ry) (rz := rz) (rk := rk) (rl := rl) (Ξ := Ξ) (X_eval := X_eval) (C_four := C_four)
            (by positivity : 0 ≤ C_four) hx1 hx_pos hx_sqrt_x
            hA_pos hB_pos hC_pos hQ₀_pos hT0_lo hT0_hi hBrCr_x hQ_hi_lt hV_le hBr_pos hCr_pos hBCr_pos hKr_pos hLr_pos
            hj_a hr₃_pos hrk_pos hrl_pos hd_pos A_props hwq_int hry_int hrz_int hD_int hry_c hrz_c hD_c
            hfour_cont_f hfull_bd htrunc_bd htrunc_sub h_per_prod4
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
          set B_c : ℝ := 10 ^ 15 * C_four * x ^ (-14 : ℝ)
          have hB_c_nn : 0 ≤ B_c := by positivity
          have hx_pow_neg4 : x ^ 3 * (x * x * x * Real.sqrt x * x ^ (-14 : ℝ)) ≤ x ^ (-4 : ℝ) := by
            have hx_s : Real.sqrt x ≤ x := hx_sqrt_x
            have hx_p : x ^ 3 * (x * x * x * Real.sqrt x * x ^ (-14 : ℝ)) ≤ x ^ 3 * (x * x * x * x * x ^ (-14 : ℝ)) := by
              refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hx_s (by positivity)) (by positivity)) (by positivity)
            refine hx_p.trans ?_
            have h1 : x ^ 3 * (x * x * x * x) = x ^ (7 : ℝ) := by
              rw [show (7 : ℝ) = ((7 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
            calc x ^ 3 * (x * x * x * x * x ^ (-14 : ℝ))
                = (x ^ 3 * (x * x * x * x)) * x ^ (-14 : ℝ) := by ring
              _ = x ^ (7 : ℝ) * x ^ (-14 : ℝ) := by rw [h1]
              _ = x ^ (-7 : ℝ) := by rw [← Real.rpow_add hx_pos]; congr 1; norm_num
              _ ≤ x ^ (-4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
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
              = (104 * 32 * 200 * 200 * 10 ^ 21 : ℝ) * C_four *
                  (x ^ 3 * (x * x * x * Real.sqrt x * x ^ (-14 : ℝ))) := by dsimp only [B_c]; ring
            _ ≤ (104 * 32 * 200 * 200 * 10 ^ 21 : ℝ) * C_four * x ^ (-4 : ℝ) :=
                mul_le_mul_of_nonneg_left hx_pow_neg4 (by positivity)
            _ ≤ 10 ^ 30 * C_four * x ^ (-4 : ℝ) := by
                exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (by positivity)
        _ ≤ C_tail_tot * x ^ ((8 : ℝ) / 9) := by
          set T_d : ℝ := (10 ^ 30 : ℝ) * C_four * x ^ (-4 : ℝ)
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
            _ = (312 * 10 ^ 30 : ℝ) * C_four * (x * x * x * x * x ^ (-4 : ℝ)) := by
                dsimp only [T_d]; ring
            _ = (312 * 10 ^ 30 : ℝ) * C_four * 1 := by rw [hx4]
            _ ≤ C_tail_tot * x ^ ((8 : ℝ) / 9) := by
                dsimp only [C_tail_tot]
                exact mul_le_mul (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
                  hx89 zero_le_one (by positivity)
  rw [hselberg_eq]
  exact htail_tot

lemma scsHigh_fm_le {x δ₀ U_r V_r Q₀ V : ℝ} {d_nat : ℕ} (rv : Fin 3)
    (hx_pos : 0 < x) (hx1 : 1 ≤ x) (hδ₀_nonneg : 0 ≤ δ₀)
    (hV_ge1 : 1 ≤ V) (hVr : V_r = scsSubCenter rv * V)
    (hUr_pos : 0 < U_r) (hQ₀_pos : 0 < Q₀) (hQ₀_x : Q₀ ≤ 8 * Real.sqrt x)
    (hd_pos : 1 ≤ d_nat)
    (hUV_F₀ : U_r * V_r / Q₀ ≤ x ^ ((1 : ℝ) / 9 + 5 * δ₀)) :
    max 1 (U_r / (d_nat : ℝ)) ≤ 13 * x ^ ((11 : ℝ) / 18 + 5 * δ₀) := by
  have hUr_le : U_r ≤ (8 / 5 : ℝ) * 8 * Real.sqrt x * x ^ ((1 : ℝ) / 9 + 5 * δ₀) := by
    have h1 : U_r ≤ (8 / 5 : ℝ) * (U_r * V_r) := by
      have hVr_ge : (5 / 8 : ℝ) ≤ V_r := by
        rw [hVr]
        exact (by norm_num : (5 / 8 : ℝ) = (5 / 8) * 1).trans_le
          (mul_le_mul (scsSubCenter_ge rv) hV_ge1 zero_le_one (scsSubCenter_pos rv).le)
      nlinarith only [hUr_pos, hVr_ge]
    have h2 : U_r * V_r ≤ Q₀ * x ^ ((1 : ℝ) / 9 + 5 * δ₀) := by
      calc U_r * V_r = (U_r * V_r / Q₀) * Q₀ := by field_simp [hQ₀_pos.ne']
        _ ≤ x ^ ((1 : ℝ) / 9 + 5 * δ₀) * Q₀ := mul_le_mul_of_nonneg_right hUV_F₀ hQ₀_pos.le
        _ = Q₀ * x ^ ((1 : ℝ) / 9 + 5 * δ₀) := by ring
    have h3 : Q₀ * x ^ ((1 : ℝ) / 9 + 5 * δ₀) ≤ (8 * Real.sqrt x) * x ^ ((1 : ℝ) / 9 + 5 * δ₀) :=
      mul_le_mul_of_nonneg_right hQ₀_x (by positivity)
    nlinarith only [h1, h2, h3]
  have hUo : U_r / (d_nat : ℝ) ≤ 13 * x ^ ((11 : ℝ) / 18 + 5 * δ₀) := by
    have h1 : U_r / (d_nat : ℝ) ≤ U_r := div_le_self hUr_pos.le (by exact_mod_cast hd_pos)
    have hur' : U_r ≤ 13 * x ^ ((11 : ℝ) / 18 + 5 * δ₀) := by
      rw [Real.sqrt_eq_rpow] at hUr_le
      calc U_r ≤ (8 / 5 : ℝ) * 8 * (x ^ ((1 : ℝ) / 2) * x ^ ((1 : ℝ) / 9 + 5 * δ₀)) := by
            simpa [mul_assoc] using hUr_le
        _ = (64 / 5 : ℝ) * x ^ ((11 : ℝ) / 18 + 5 * δ₀) := by
            rw [← Real.rpow_add hx_pos, show (1 : ℝ) / 2 + ((1 : ℝ) / 9 + 5 * δ₀) = (11 : ℝ) / 18 + 5 * δ₀ by ring]; norm_num
        _ ≤ 13 * x ^ ((11 : ℝ) / 18 + 5 * δ₀) :=
            mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    exact h1.trans hur'
  exact max_le ((by norm_num : (1 : ℝ) ≤ 13).trans
    (le_mul_of_one_le_right (by norm_num) (Real.one_le_rpow hx1 (by positivity)))) hUo

lemma scsHigh_taux_le {x δ δ₀ : ℝ} {h : ℕ} (p : ScsSmoothBoxParams x h)
    (ry rz rk rl : Fin 3) {K L : ℝ} (r_k r_l r₃ d A_lo : ℕ)
    (hx_pos : 0 < x) (hx1 : 1 ≤ x) (hδ : 0 < δ) (hδ10 : δ ≤ 1 / 10)
    (hδ₀_nonneg : 0 ≤ δ₀) (hδ₀_le : δ₀ ≤ 1 / 400)
    (hA_pos : 0 < p.A) (hB_ge1 : 1 ≤ p.B) (hC_ge1 : 1 ≤ p.C)
    (hQ₀_pos : 0 < p.Q₀) (hQ₀_x : p.Q₀ ≤ 8 * Real.sqrt x)
    (hj_pos : 0 < (p.j : ℝ)) (hgj_ge1 : (1 : ℝ) ≤ ((p.g * p.j : ℕ) : ℝ))
    (hh₁_pos_nat : 1 ≤ p.h₁) (hh₁_le_h_top : (p.h₁ : ℝ) ≤ (h : ℝ)) (hh_hi : (h : ℝ) ≤ x ^ ((2 : ℝ) / 3))
    (hK : 1 ≤ K) (hL : 1 ≤ L)
    (hr₃_dvd_h₁ : r₃ ∣ p.h₁) (hd_pos : 1 ≤ d) (hrk_pos : 1 ≤ r_k) (hrl_pos : 1 ≤ r_l)
    (hA_lo_le : (A_lo : ℝ) ≤ 4 * p.A)
    (hF₀_hi_single : max (scsSubCenter rk * K * (scsSubCenter ry * p.B) / p.Q₀)
      (scsSubCenter rl * L * (scsSubCenter rz * p.C) / p.Q₀) ≤ x ^ ((1 : ℝ) / 9 + 5 * δ₀)) :
    let B_r := scsSubCenter ry * p.B
    let C_r := scsSubCenter rz * p.C
    let K_r := scsSubCenter rk * K
    let L_r := scsSubCenter rl * L
    let F' := max 1 (K_r / ((d * r_k : ℕ) : ℝ))
    let M' := max 1 (L_r / ((d * r_l : ℕ) : ℝ))
    (max 16 (((A_lo * (p.j * r₃) : ℕ) : ℝ) * F' * M')) ^ (24 * δ) ≤ 10 ^ 18 * x ^ (70 * δ) := by
  intro B_r C_r K_r L_r F' M'
  let h₁ := p.h₁
  have hKr_pos : 0 < K_r := mul_pos (scsSubCenter_pos rk) (by linarith)
  have hLr_pos : 0 < L_r := mul_pos (scsSubCenter_pos rl) (by linarith)
  have hQr_le : ((A_lo * (p.j * r₃) : ℕ) : ℝ) ≤ 64 * x * x ^ (2 / 3 : ℝ) := by
    have h1 : (A_lo : ℝ) * (p.j : ℝ) ≤ 64 * x := by
      have hAj : p.A * (p.j : ℝ) ≤ 16 * x := by
        have hg1 : (1 : ℝ) ≤ (p.g : ℝ) := by exact_mod_cast p.hg_pos
        have h1 : p.A * (p.j : ℝ) ≤ p.A * p.B * p.C * ((p.g * p.j : ℕ) : ℝ) := by
          push_cast
          calc p.A * (p.j : ℝ) = p.A * 1 * 1 * (1 * (p.j : ℝ)) := by ring
            _ ≤ p.A * p.B * p.C * ((p.g : ℝ) * (p.j : ℝ)) :=
                mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hB_ge1 hA_pos.le) hC_ge1 zero_le_one (by positivity))
                  (mul_le_mul_of_nonneg_right hg1 hj_pos.le) (by positivity) (by positivity)
        refine h1.trans ?_
        calc (p.A * p.B * p.C) * ((p.g * p.j : ℕ) : ℝ) ≤ (16 * (x / ((p.g * p.j : ℕ) : ℝ))) * ((p.g * p.j : ℕ) : ℝ) :=
              mul_le_mul_of_nonneg_right p.hABC_hi (by positivity)
          _ = 16 * x := by field_simp [(by linarith only [hgj_ge1] : ((p.g * p.j : ℕ) : ℝ) ≠ 0)]
      calc (A_lo : ℝ) * (p.j : ℝ) ≤ (4 * p.A) * (p.j : ℝ) := mul_le_mul_of_nonneg_right hA_lo_le hj_pos.le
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
  have hF'_le : F' ≤ 13 * x ^ ((11 : ℝ) / 18 + 5 * δ₀) :=
    scsHigh_fm_le ry hx_pos hx1 hδ₀_nonneg hB_ge1 rfl hKr_pos hQ₀_pos hQ₀_x
      (Nat.mul_pos hd_pos hrk_pos) ((le_max_left _ _).trans hF₀_hi_single)
  have hM'_le : M' ≤ 13 * x ^ ((11 : ℝ) / 18 + 5 * δ₀) :=
    scsHigh_fm_le rz hx_pos hx1 hδ₀_nonneg hC_ge1 rfl hLr_pos hQ₀_pos hQ₀_x
      (Nat.mul_pos hd_pos hrl_pos) ((le_max_right _ _).trans hF₀_hi_single)
  have hT_arg : max 16 (((A_lo * (p.j * r₃) : ℕ) : ℝ) * F' * M') ≤ 10 ^ 6 * x ^ ((35 : ℝ) / 12) := by
    have hpow : x * x ^ (2 / 3 : ℝ) * (x ^ ((11 : ℝ) / 18 + 5 * δ₀) * x ^ ((11 : ℝ) / 18 + 5 * δ₀)) ≤
        x ^ ((35 : ℝ) / 12) := by
      rw [← Real.rpow_add hx_pos, show x * x ^ (2 / 3 : ℝ) = x ^ (1 : ℝ) * x ^ (2 / 3 : ℝ) by rw [Real.rpow_one],
        ← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hδ₀_le])
    have hprod : ((A_lo * (p.j * r₃) : ℕ) : ℝ) * F' * M' ≤ 10 ^ 6 * x ^ ((35 : ℝ) / 12) := by
      calc ((A_lo * (p.j * r₃) : ℕ) : ℝ) * F' * M'
          ≤ (64 * x * x ^ (2 / 3 : ℝ)) * (13 * x ^ ((11 : ℝ) / 18 + 5 * δ₀)) * (13 * x ^ ((11 : ℝ) / 18 + 5 * δ₀)) :=
            mul_le_mul (mul_le_mul hQr_le hF'_le (by positivity) (by positivity)) hM'_le (by positivity) (by positivity)
        _ = 10816 * (x * x ^ (2 / 3 : ℝ) * (x ^ ((11 : ℝ) / 18 + 5 * δ₀) * x ^ ((11 : ℝ) / 18 + 5 * δ₀))) := by ring
        _ ≤ 10 ^ 6 * x ^ ((35 : ℝ) / 12) :=
            mul_le_mul (by norm_num) hpow (by positivity) (by positivity)
    exact max_le ((by norm_num : (16 : ℝ) ≤ 10 ^ 6).trans
      (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hx1 (by norm_num)))) hprod
  calc (max 16 (((A_lo * (p.j * r₃) : ℕ) : ℝ) * F' * M')) ^ (24 * δ)
      ≤ (10 ^ 6 * x ^ ((35 : ℝ) / 12)) ^ (24 * δ) := Real.rpow_le_rpow (by positivity) hT_arg (by positivity)
    _ = (10 ^ 6 : ℝ) ^ (24 * δ) * (x ^ ((35 : ℝ) / 12)) ^ (24 * δ) := Real.mul_rpow (by positivity) (by positivity)
    _ ≤ (10 ^ 6 : ℝ) ^ (3 : ℝ) * x ^ (70 * δ) := by
        have h1 : (10 ^ 6 : ℝ) ^ (24 * δ) ≤ (10 ^ 6 : ℝ) ^ (3 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hδ10])
        have h2 : (x ^ ((35 : ℝ) / 12)) ^ (24 * δ) ≤ x ^ (70 * δ) := by
          rw [← Real.rpow_mul hx_pos.le]
          exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hδ.le])
        exact mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = 10 ^ 18 * x ^ (70 * δ) := by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num

end Bfi47Scs
