import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.ScsPoisson2DHighCore
import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.ScsMasterBilin
import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.ScsSelbergCoprime
import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.ScsPoisson2DExp

/-!
Part 2 (`τ₃ * d` shifted convolution at `x^(8/9 + ε)`, `1 ≤ h ≤ x^(2/3)`):
High-Oscillation Shell Bound (`ScsPoisson2DHigh`).

Exports `scsShellSum_high_osc_le` bounding `scsShellSum x p K L sk sl ry rz rk rl`
whenever `sk * sl = 1`, `1/6 ≤ K_r * B_r / (L_r * C_r) ≤ 6`, `2 * x^(5 * δ₀) < F₀`,
`2 * F₀ ≤ x^(1/9 + 5 * δ₀)`, and `p.Z₀ / 16 < p.A * p.B * p.C`.
-/

noncomputable section

namespace Bfi47Scs

open Complex Finset Filter MeasureTheory Set
open scoped FourierTransform BigOperators ContDiff Topology
open Goldbach.Dyadic2k.HighModulus
open Goldbach.Dyadic2k.HighModulus.BilateralLocal

set_option maxHeartbeats 1600000 in
/-- **High-Oscillation Shell Bound**:
bounds `‖scsShellSum x p K L sk sl ry rz rk rl‖ ≤ C_high * x ^ (8 / 9 + 100 * δ + 150 * δ₀)`
whenever `sk * sl = 1`, `1/6 ≤ K_r * B_r / (L_r * C_r) ≤ 6`, `2 * x^(5*δ₀) < F₀`,
`2 * F₀ ≤ x^(1/9 + 5*δ₀)`, and `p.Z₀ / 16 < p.A * p.B * p.C`. -/
private lemma scsHigh_bump_vanish_Cwin {x : ℝ} {h : ℕ} (p : ScsSmoothBoxParams x h)
    (d r_k r_l r₃ Q_hi a k' l' c : ℕ) (K_r L_r : ℝ)
    (hA_pos : 0 < p.A) (hj_pos : 0 < (p.j : ℝ)) (hQ₀_pos : 0 < p.Q₀)
    (hKr_pos : 0 < K_r) (hLr_pos : 0 < L_r)
    (hh₁_pos_nat : 1 ≤ p.h₁) (hd_pos : 1 ≤ d) (hrk_pos : 1 ≤ r_k) (hrl_pos : 1 ≤ r_l) (hr₃_pos : 1 ≤ r₃)
    (ha1 : 1 ≤ a) (hk'1 : 1 ≤ k') (hl'1 : 1 ≤ l') (hc1 : 1 ≤ c)
    (hrkl3_dvd : r_k * r_l * r₃ ∣ p.h₁)
    (ha_dy : (a : ℝ) / p.A ∈ Set.Icc (1 / 2 : ℝ) 2)
    (hk_dy : ((d * r_k * k' : ℕ) : ℝ) / K_r ∈ Set.Icc (3 / 4 : ℝ) (4 / 3))
    (hl_dy : ((d * r_l * l' : ℕ) : ℝ) / L_r ∈ Set.Icc (3 / 4 : ℝ) (4 / 3))
    (hQhi : ⌊Real.exp 9 * p.Q₀⌋₊ ≤ Q_hi)
    (hc_not : c ∉ (Finset.Icc 1 Q_hi).filter (fun c =>
      Real.exp (-9) ≤ ((d * r_k * r_l * r₃ * c : ℕ) : ℝ) / p.Q₀ ∧
      ((d * r_k * r_l * r₃ * c : ℕ) : ℝ) / p.Q₀ ≤ Real.exp 9)) :
    let h₁' := p.h₁ / (r_k * r_l * r₃)
    let X_eval := 2 * Real.pi * Real.sqrt ((2 * K_r) * (2 * L_r) * (p.h₁ : ℝ) / (p.A * (p.j : ℝ))) / p.Q₀
    scsBumpLog 7 (Real.log (4 * Real.pi * Real.sqrt ((h₁' : ℝ) * ((k' * l' : ℕ) : ℝ)) /
      (((1 * c : ℕ) : ℝ) * Real.sqrt ((a * (p.j * r₃) : ℕ) : ℝ)) / X_eval)) = 0 := by
  intro h₁' X_eval
  let h₁ := p.h₁
  let F_tot := 2 * K_r
  let M_tot := 2 * L_r
  have ha_pos' : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha1
  by_contra hnz
  have hlog_mem : Real.log (4 * Real.pi * Real.sqrt ((h₁' : ℝ) * ((k' * l' : ℕ) : ℝ)) /
      (((1 * c : ℕ) : ℝ) * Real.sqrt ((a * (p.j * r₃) : ℕ) : ℝ)) / X_eval) ∈ Set.Icc (-8 : ℝ) 8 := by
    by_contra hnot; exact hnz (scsBumpLog_eq_zero_of_not_mem (by
      simpa only [show (-7 - 1 : ℝ) = -8 by norm_num, show (7 + 1 : ℝ) = 8 by norm_num] using hnot))
  have hw_rat := scs_low_osc_w_geom_ratio_exact hA_pos hj_pos hQ₀_pos hKr_pos hLr_pos
    hh₁_pos_nat hd_pos hrk_pos hrl_pos hr₃_pos ha1 hk'1 hl'1 hc1 hrkl3_dvd
  have harg_eq : 4 * Real.pi * Real.sqrt ((h₁' : ℝ) * ((k' * l' : ℕ) : ℝ)) /
      (((1 * c : ℕ) : ℝ) * Real.sqrt ((a * (p.j * r₃) : ℕ) : ℝ)) / X_eval =
      (p.Q₀ / ((d * r_k * r_l * r₃ * c : ℕ) : ℝ)) *
        Real.sqrt (((d * r_k * k' : ℕ) : ℝ) / K_r) *
        Real.sqrt (((d * r_l * l' : ℕ) : ℝ) / L_r) * Real.sqrt (p.A / (a : ℝ)) := by
    rw [show ((1 * c : ℕ) : ℝ) = (c : ℝ) by simp, show a * (p.j * r₃) = a * p.j * r₃ by ring]
    convert hw_rat using 2; push_cast; rfl
  rw [harg_eq] at hlog_mem
  have hq'_pos : (0 : ℝ) < ((d * r_k * r_l * r₃ * c : ℕ) : ℝ) := by positivity
  have hlog_q9 : |Real.log (((d * r_k * r_l * r₃ * c : ℕ) : ℝ) / p.Q₀)| ≤ 9 := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_div hQ₀_pos.ne' hq'_pos.ne',
      Real.log_sqrt (by positivity), Real.log_sqrt (by positivity), Real.log_sqrt (by positivity),
      show p.A / (a : ℝ) = ((a : ℝ) / p.A)⁻¹ by rw [inv_div], Real.log_inv] at hlog_mem
    have h8 : |Real.log p.Q₀ - Real.log ((d * r_k * r_l * r₃ * c : ℕ) : ℝ) +
        Real.log (((d * r_k * k' : ℕ) : ℝ) / K_r) / 2 +
        Real.log (((d * r_l * l' : ℕ) : ℝ) / L_r) / 2 +
        (-Real.log ((a : ℝ) / p.A)) / 2| ≤ 8 := abs_le.mpr hlog_mem
    have hk_l := abs_log_le_of_mem_sub hk_dy
    have hl_l := abs_log_le_of_mem_sub hl_dy
    have ha_l := abs_log_le_of_mem_dyad ha_dy
    have hrew : Real.log (((d * r_k * r_l * r₃ * c : ℕ) : ℝ) / p.Q₀) =
        -(Real.log p.Q₀ - Real.log ((d * r_k * r_l * r₃ * c : ℕ) : ℝ)) := by
      rw [Real.log_div hq'_pos.ne' hQ₀_pos.ne']; ring
    rw [hrew, abs_neg]
    have h1 := abs_sub_abs_le_abs_add (Real.log p.Q₀ - Real.log ((d * r_k * r_l * r₃ * c : ℕ) : ℝ))
      (Real.log (((d * r_k * k' : ℕ) : ℝ) / K_r) / 2 +
        Real.log (((d * r_l * l' : ℕ) : ℝ) / L_r) / 2 +
        (-Real.log ((a : ℝ) / p.A)) / 2)
    rw [← add_assoc, ← add_assoc] at h1
    have ha1 := abs_add_le (Real.log (((d * r_k * k' : ℕ) : ℝ) / K_r) / 2 +
      Real.log (((d * r_l * l' : ℕ) : ℝ) / L_r) / 2) ((-Real.log ((a : ℝ) / p.A)) / 2)
    have ha2 := abs_add_le (Real.log (((d * r_k * k' : ℕ) : ℝ) / K_r) / 2)
      (Real.log (((d * r_l * l' : ℕ) : ℝ) / L_r) / 2)
    simp only [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_neg] at ha1 ha2
    linarith only [h8, hk_l, hl_l, ha_l, h1, ha1, ha2]
  have hq_rng : Real.exp (-9) ≤ ((d * r_k * r_l * r₃ * c : ℕ) : ℝ) / p.Q₀ ∧
      ((d * r_k * r_l * r₃ * c : ℕ) : ℝ) / p.Q₀ ≤ Real.exp 9 := by
    have h9 := abs_le.mp hlog_q9
    exact ⟨by rw [← Real.exp_log (div_pos hq'_pos hQ₀_pos)]; exact Real.exp_le_exp.mpr h9.1,
           by rw [← Real.exp_log (div_pos hq'_pos hQ₀_pos)]; exact Real.exp_le_exp.mpr h9.2⟩
  have hc_le_Q : c ≤ Q_hi := by
    have hq_le : ((d * r_k * r_l * r₃ * c : ℕ) : ℝ) ≤ Real.exp 9 * p.Q₀ :=
      (div_le_iff₀ hQ₀_pos).mp hq_rng.2
    have hc_le_q : c ≤ d * r_k * r_l * r₃ * c := Nat.le_mul_of_pos_left c (by positivity)
    exact hc_le_q.trans ((Nat.le_floor hq_le).trans hQhi)
  exact hc_not (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hc1, hc_le_Q⟩, hq_rng⟩)

private def scsHighK6 (C_scalar : ℂ) (f_wq f_ry f_rz f_D : ℝ → ℂ)
    (A Z₀ P_x B_r C_r K_r L_r T₀ V_a c_lam sgn u_geom q'_r Q₀ a_r k_r l_r : ℝ)
    (p6 : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) : ℂ :=
  let v' := p6.1; let t := p6.2.1
  let μ := p6.2.2.1; let η_y := p6.2.2.2.1; let η_z := p6.2.2.2.2.1; let ξ_D := p6.2.2.2.2.2
  let vs := max (V_a / 2) v'
  let ts := max (1 / 200 : ℝ) t
  C_scalar * (𝓕 f_wq μ * 𝓕 f_ry η_y * 𝓕 f_rz η_z * 𝓕 f_D ξ_D) *
    ((scsBumpPos (B_r * C_r / 16) (16 * B_r * C_r) v' * scsCutP P_x (A * v' / Z₀) *
      scsBumpPos (T₀ / 8) (8 * T₀) t * ts⁻¹ : ℝ) : ℂ) *
    Complex.exp (Complex.I * ((sgn * 2 * (c_lam * Real.sqrt vs) * Real.exp u_geom : ℝ) : ℂ)) *
    Complex.exp (Complex.I * ((sgn * (c_lam * Real.sqrt vs * Real.exp u_geom) * (t - 1) ^ 2 / ts : ℝ) : ℂ)) *
    Complex.exp (2 * ↑Real.pi * Complex.I * (μ : ℂ) * ((Real.log (q'_r / Q₀) : ℝ) : ℂ)) *
    Complex.exp (2 * ↑Real.pi * Complex.I * (η_y : ℂ) *
      ((1 / 2 * Real.log (vs / (B_r * C_r)) - 1 / 2 * Real.log (a_r / A) + Real.log (ts / T₀) +
        1 / 2 * Real.log (l_r / L_r) - 1 / 2 * Real.log (k_r / K_r) : ℝ) : ℂ)) *
    Complex.exp (2 * ↑Real.pi * Complex.I * (η_z : ℂ) *
      ((1 / 2 * Real.log (vs / (B_r * C_r)) - 1 / 2 * Real.log (a_r / A) - Real.log (ts / T₀) +
        1 / 2 * Real.log (k_r / K_r) - 1 / 2 * Real.log (l_r / L_r) : ℝ) : ℂ)) *
    Complex.exp (2 * ↑Real.pi * Complex.I * (ξ_D : ℂ) *
      ((Real.log (vs / (B_r * C_r)) - Real.log (q'_r / Q₀) : ℝ) : ℂ))

set_option maxHeartbeats 800000 in
private lemma scsHigh_K6_cont (C_scalar : ℂ) {f_wq f_ry f_rz f_D : ℝ → ℂ}
    (hf_wq : Continuous (𝓕 f_wq)) (hf_ry : Continuous (𝓕 f_ry))
    (hf_rz : Continuous (𝓕 f_rz)) (hf_D : Continuous (𝓕 f_D))
    (A Z₀ P_x B_r C_r K_r L_r T₀ V_a c_lam sgn u_geom q'_r Q₀ a_r k_r l_r : ℝ)
    (hVa_pos : 0 < V_a) (hBCr_pos : 0 < B_r * C_r) (hT0_pos : 0 < T₀) :
    Continuous (scsHighK6 C_scalar f_wq f_ry f_rz f_D A Z₀ P_x B_r C_r K_r L_r T₀ V_a c_lam sgn u_geom q'_r Q₀ a_r k_r l_r) := by
  let P6 := ℝ × ℝ × ℝ × ℝ × ℝ × ℝ
  have cv : Continuous (fun p6 : P6 => p6.1) := continuous_fst
  have ct : Continuous (fun p6 : P6 => p6.2.1) := continuous_snd.fst
  have cmu : Continuous (fun p6 : P6 => p6.2.2.1) := continuous_snd.snd.fst
  have cey : Continuous (fun p6 : P6 => p6.2.2.2.1) := continuous_snd.snd.snd.fst
  have cez : Continuous (fun p6 : P6 => p6.2.2.2.2.1) := continuous_snd.snd.snd.snd.fst
  have cD : Continuous (fun p6 : P6 => p6.2.2.2.2.2) := continuous_snd.snd.snd.snd.snd
  have cvs : Continuous (fun p6 : P6 => max (V_a / 2) p6.1) := continuous_const.max cv
  have cts : Continuous (fun p6 : P6 => max (1 / 200 : ℝ) p6.2.1) := continuous_const.max ct
  have hts_inv : Continuous (fun p6 : P6 => (max (1 / 200 : ℝ) p6.2.1)⁻¹) :=
    cts.inv₀ fun _ => (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 200) (le_max_left _ _)).ne'
  have hlog_v : Continuous (fun p6 : P6 => Real.log (max (V_a / 2) p6.1 / (B_r * C_r))) :=
    (cvs.div_const _).log fun _ => (div_pos (lt_of_lt_of_le (by positivity) (le_max_left _ _)) hBCr_pos).ne'
  have hlog_t : Continuous (fun p6 : P6 => Real.log (max (1 / 200 : ℝ) p6.2.1 / T₀)) :=
    (cts.div_const _).log fun _ => (div_pos (lt_of_lt_of_le (by norm_num) (le_max_left _ _)) hT0_pos).ne'
  have hexp_c : ∀ {f : P6 → ℝ}, Continuous f →
      Continuous (fun p6 : P6 => Complex.exp (Complex.I * ((f p6 : ℝ) : ℂ))) := fun hf =>
    Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp hf).const_mul Complex.I)
  have hexp_2pi : ∀ {f : P6 → ℝ} {g : P6 → ℝ}, Continuous f → Continuous g →
      Continuous (fun p6 : P6 => Complex.exp (2 * ↑Real.pi * Complex.I * (f p6 : ℂ) * ((g p6 : ℝ) : ℂ))) :=
    fun hf hg => by
      have h1 := ((Complex.continuous_ofReal.comp hf).const_mul (2 * ↑Real.pi * Complex.I)).mul
        (Complex.continuous_ofReal.comp hg)
      simpa only [Function.comp_def, Pi.mul_apply, mul_assoc] using Complex.continuous_exp.comp h1
  have cF := ((((hf_wq.comp cmu).mul (hf_ry.comp cey)).mul
    (hf_rz.comp cez)).mul (hf_D.comp cD)).const_mul C_scalar
  have cW := Complex.continuous_ofReal.comp
    ((((((scsBumpPos_contDiff (B_r * C_r / 16) (16 * B_r * C_r)).continuous.comp cv).mul
      ((scsCutP_contDiff P_x).continuous.comp ((cv.const_mul A).div_const Z₀))).mul
      ((scsBumpPos_contDiff (T₀ / 8) (8 * T₀)).continuous.comp ct))).mul hts_inv)
  have ce0 := hexp_c (((cvs.sqrt.const_mul c_lam).const_mul (sgn * 2)).mul_const (Real.exp u_geom))
  have ce1 := hexp_c (((((cvs.sqrt.const_mul c_lam).mul_const (Real.exp u_geom)).const_mul sgn).mul
    ((ct.sub (continuous_const (y := (1 : ℝ)))).pow 2)).div cts fun _ =>
    (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 200) (le_max_left _ _)).ne')
  have ceμ := hexp_2pi cmu (continuous_const (y := Real.log (q'_r / Q₀)))
  have cey' := hexp_2pi cey ((((hlog_v.const_mul (1 / 2 : ℝ)).sub
    (continuous_const (y := 1 / 2 * Real.log (a_r / A)))).add hlog_t).add
    (continuous_const (y := 1 / 2 * Real.log (l_r / L_r))) |>.sub
    (continuous_const (y := 1 / 2 * Real.log (k_r / K_r))))
  have cez' := hexp_2pi cez ((((hlog_v.const_mul (1 / 2 : ℝ)).sub
    (continuous_const (y := 1 / 2 * Real.log (a_r / A)))).sub hlog_t).add
    (continuous_const (y := 1 / 2 * Real.log (k_r / K_r))) |>.sub
    (continuous_const (y := 1 / 2 * Real.log (l_r / L_r))))
  have ceD := hexp_2pi cD (hlog_v.sub (continuous_const (y := Real.log (q'_r / Q₀))))
  unfold scsHighK6
  exact (((((((cF.mul cW).mul ce0).mul ce1).mul ceμ).mul cey').mul cez').mul ceD)

set_option maxHeartbeats 800000 in
private lemma scsHigh_swap_v_t {V_a V_b Ξ : ℝ} (hV : V_a ≤ V_b) (hΞ : -Ξ ≤ Ξ)
    (K6 : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℂ) (hK6 : Continuous K6) :
    (∫ v' in V_a..V_b, ∫ t in (1 / 100 : ℝ)..(100 : ℝ),
      ∫ μ in (-Ξ)..Ξ, ∫ η_y in (-Ξ)..Ξ, ∫ η_z in (-Ξ)..Ξ, ∫ ξ_D in (-Ξ)..Ξ,
        K6 (v', t, μ, η_y, η_z, ξ_D)) =
    ∫ μ in (-Ξ)..Ξ, ∫ η_y in (-Ξ)..Ξ, ∫ η_z in (-Ξ)..Ξ, ∫ ξ_D in (-Ξ)..Ξ,
      ∫ v' in V_a..V_b, ∫ t in (1 / 100 : ℝ)..(100 : ℝ),
        K6 (v', t, μ, η_y, η_z, ξ_D) := by
  have h100 : (1 / 100 : ℝ) ≤ 100 := by norm_num
  have hswap1 : (∫ v' in V_a..V_b, ∫ t in (1 / 100 : ℝ)..(100 : ℝ),
        ∫ μ in (-Ξ)..Ξ, ∫ η_y in (-Ξ)..Ξ, ∫ η_z in (-Ξ)..Ξ, ∫ ξ_D in (-Ξ)..Ξ,
          K6 (v', t, μ, η_y, η_z, ξ_D)) =
      ∫ v' in V_a..V_b, ∫ μ in (-Ξ)..Ξ, ∫ η_y in (-Ξ)..Ξ, ∫ η_z in (-Ξ)..Ξ, ∫ ξ_D in (-Ξ)..Ξ,
        ∫ t in (1 / 100 : ℝ)..(100 : ℝ), K6 (v', t, μ, η_y, η_z, ξ_D) := by
    refine intervalIntegral.integral_congr fun v' _ => ?_
    have hKv : Continuous (fun q : ℝ × ℝ × ℝ × ℝ × ℝ => K6 (v', q.1, q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2)) :=
      hK6.comp ((continuous_const (y := v')).prodMk
        (continuous_fst.prodMk (continuous_snd.fst.prodMk (continuous_snd.snd.fst.prodMk
          (continuous_snd.snd.snd.fst.prodMk continuous_snd.snd.snd.snd)))))
    have hswap := intervalIntegral_swap_one_four h100 hΞ hKv
    dsimp only at hswap
    exact hswap
  have hK5 : Continuous (fun p5 : ℝ × ℝ × ℝ × ℝ × ℝ =>
      ∫ t in (1 / 100 : ℝ)..(100 : ℝ), K6 (p5.1, t, p5.2.1, p5.2.2.1, p5.2.2.2.1, p5.2.2.2.2)) :=
    continuous_intervalIntegral_of_continuous h100
      (hK6.comp (continuous_fst.fst.prodMk (continuous_snd.prodMk continuous_fst.snd)))
  have hswap2 := intervalIntegral_swap_one_four hV hΞ hK5
  dsimp only at hswap2
  exact hswap1.trans hswap2

private lemma scsHigh_continuousOn_finset_sum {ι : Type*} (s : Finset ι)
    {f : ι → ℝ → ℂ} {K : Set ℝ} (hf : ∀ i ∈ s, ContinuousOn (f i) K) :
    ContinuousOn (fun x => ∑ i ∈ s, f i x) K := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | @insert a s ha ih =>
    have hf_a := hf a (Finset.mem_insert_self a s)
    have hf_s : ∀ i ∈ s, ContinuousOn (f i) K := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hsum := ih hf_s
    exact (hf_a.add hsum).congr fun x _ => Finset.sum_insert (f := fun i => f i x) ha

private lemma scsHigh_pair_scale {S₁ S₂a S₂b a₁ a₂ b₁ b₂ c : ℝ}
    (hS₁ : 0 ≤ S₁) (hS₂a : 0 ≤ S₂a) (hS₂b : 0 ≤ S₂b) (_hc : 0 ≤ c)
    (ha : a₁ ≤ c * a₂) (hb : b₁ ≤ c * b₂) :
    S₁ * a₁ + b₁ * S₂a * S₂b ≤ c * (S₁ * a₂ + b₂ * S₂a * S₂b) := by
  have h1 : S₁ * a₁ ≤ S₁ * (c * a₂) := mul_le_mul_of_nonneg_left ha hS₁
  have h2 : b₁ * S₂a * S₂b ≤ (c * b₂) * S₂a * S₂b :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb hS₂a) hS₂b
  linarith

set_option maxHeartbeats 12800000 in
theorem scsShellSum_high_osc_le {δ δ₀ : ℝ} (hδ : 0 < δ) (hδ10 : δ ≤ 1 / 10)
    (hδ₀ : 0 < δ₀) (hδ₀_le : δ₀ ≤ 1 / 400) :
    ∃ (x₀ C_high : ℝ), 2 ^ 18 ≤ x₀ ∧ 0 < C_high ∧
      ∀ {x : ℝ} {h : ℕ} (p : ScsSmoothBoxParams x h) {K L : ℝ} {sk sl : ℤ} {ry rz rk rl : Fin 3},
        x₀ ≤ x → 1 ≤ h → (h : ℝ) ≤ x ^ ((2 : ℝ) / 3) →
        1 ≤ K → 1 ≤ L → |sk| = 1 → |sl| = 1 → sk * sl = 1 →
        let B_r := scsSubCenter ry * p.B
        let C_r := scsSubCenter rz * p.C
        let K_r := scsSubCenter rk * K
        let L_r := scsSubCenter rl * L
        let F₀ := max (K_r * B_r / p.Q₀) (L_r * C_r / p.Q₀)
        (1 / 6 : ℝ) ≤ K_r * B_r / (L_r * C_r) → K_r * B_r / (L_r * C_r) ≤ 6 →
        2 * x ^ (5 * δ₀) < F₀ → 2 * F₀ ≤ x ^ ((1 : ℝ) / 9 + 5 * δ₀) →
        p.Z₀ / 16 < p.A * p.B * p.C →
        ‖scsShellSum x p K L sk sl ry rz rk rl‖ ≤ C_high * x ^ ((8 : ℝ) / 9 + 100 * δ + 150 * δ₀) := by
  have hδ₀_100 : δ₀ ≤ 1 / 100 := by linarith
  obtain ⟨x₀_X, hx₀_ge, hx₀_X⟩ := scs_exists_x0_X_le_exp_neg8 (C_X := (64 : ℝ) ^ 4) (α := 1 / 100)
    (by positivity) (by norm_num)
  let x₀ : ℝ := max x₀_X ((60 : ℝ) ^ (1 / δ₀))
  have hx₀_ge18 : 2 ^ 18 ≤ x₀ := hx₀_ge.trans (le_max_left _ _)
  let m : ℕ := Nat.ceil (3 / δ) + 2
  let k_tail : ℕ := Nat.ceil (4 / δ₀) + 3
  have hk_tail_ge2 : 2 ≤ k_tail := by omega
  obtain ⟨C_hi, hChi_pos, hhi⟩ := scs_canon_bilin_high_osc_le hδ hδ10
  obtain ⟨C_ev, hCev_pos, hev⟩ := scs_high_osc_bilin_eval_le
  obtain ⟨C_v, hCv_pos, hv_L1⟩ := scs_v_ibp_L1_bounds
  obtain ⟨C_w, hCw_pos, hw⟩ := scsSubOscW_props
  obtain ⟨C_log, hClog_pos, _, _, hlog_wq⟩ := scs_log_fourier_uniform k_tail hk_tail_ge2
  obtain ⟨C_step14, hCstep14_pos, hstep14_props⟩ := scsStepSep14_fourier_uniform k_tail hk_tail_ge2
  obtain ⟨C_sub14, hCsub14_pos, hsub14_props⟩ := scsSubWLog14_fourier_uniform k_tail hk_tail_ge2
  obtain ⟨C_osc14, hCosc14_pos, hosc14_props⟩ := scsBumpLog14Osc_fourier_uniform k_tail hk_tail_ge2
  obtain ⟨M_g, hMg_pos, hMg_bd⟩ := scsHigh_psi_iteratedDeriv_bound m
  obtain ⟨C_d, hCd_pos, hCd⟩ := card_divisors_le_rpow (δ := δ) hδ
  set C_D14 : ℝ := max C_step14 C_osc14
  set C_four : ℝ := max 1 C_log * (max 1 C_sub14) ^ 2 * max 1 C_D14
  obtain ⟨C_tail_tot, hCtail_pos, htail_core⟩ := scsHigh_tail_le hδ₀ hδ₀_100
  set C_main_tot : ℝ := 10 ^ 55 * C_hi * M_g * C_v * C_w ^ 2 * C_ev * C_d ^ 3 * (1 + 1 / δ) ^ 2 * C_four
  refine ⟨x₀, C_tail_tot + C_main_tot + 1, hx₀_ge18, by positivity, ?_⟩
  intro x h p K L sk sl ry rz rk rl hx hh hh_hi hK hL hsk hsl hskl
    B_r C_r K_r L_r F₀ hT0_lo hT0_hi hF₀_lo hF₀_hi hABC_Z0
  have hx_ge_X : x₀_X ≤ x := (le_max_left _ _).trans hx
  have hx_ge_60 : (60 : ℝ) ^ (1 / δ₀) ≤ x := (le_max_right _ _).trans hx
  have hx_ge18 : (2 : ℝ) ^ 18 ≤ x := hx₀_ge18.trans hx
  have hx_pos : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hxd0_60 : (60 : ℝ) ≤ x ^ δ₀ := by
    calc (60 : ℝ) = ((60 : ℝ) ^ (1 / δ₀)) ^ δ₀ := by
          rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hδ₀.ne', Real.rpow_one]
      _ ≤ x ^ δ₀ := Real.rpow_le_rpow (by positivity) hx_ge_60 hδ₀.le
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
  have hgh₁ : (p.g : ℝ) * (p.h₁ : ℝ) = (h : ℝ) := by exact_mod_cast Nat.mul_div_cancel' p.hg_dvd
  have hh₁_le_h_top : (p.h₁ : ℝ) ≤ (h : ℝ) := by
    exact_mod_cast Nat.le_of_dvd hh ⟨p.g, by rw [mul_comm]; exact (Nat.mul_div_cancel' p.hg_dvd).symm⟩
  have hZ₀_pos : 0 < p.Z₀ := div_pos hx_pos (by linarith)
  have hQ₀_x : p.Q₀ ≤ 8 * Real.sqrt x :=
    (le_mul_of_one_le_left hQ₀_pos.le (by exact_mod_cast p.hg_pos)).trans p.hQ₀_le
  have hABC_lo64 : x / (64 * (p.g : ℝ) * (p.j : ℝ)) ≤ p.A * p.B * p.C := by
    have h1 : x / (64 * (p.g : ℝ) * (p.j : ℝ)) ≤ p.Z₀ / 16 := by
      unfold ScsSmoothBoxParams.Z₀; push_cast; rw [div_div]
      exact div_le_div_of_nonneg_left hx_pos.le (mul_pos (mul_pos (by exact_mod_cast p.hg_pos) hj_pos) (by norm_num)) (by nlinarith)
    exact h1.trans hABC_Z0.le
  have hABC_x : p.A * p.B * p.C ≤ 16 * x :=
    p.hABC_hi.trans (mul_le_mul_of_nonneg_left (div_le_self hx_pos.le hgj_ge1) (by norm_num))
  have hx5d_ge1 : (1 : ℝ) ≤ x ^ (5 * δ₀) := Real.one_le_rpow hx1 (by positivity)
  have hF₀_ge2 : 2 ≤ F₀ := by linarith
  set F₀_eff : ℝ := 2 * F₀
  have hF₀eff_ge1 : 1 ≤ F₀_eff := by dsimp only [F₀_eff]; linarith
  have hF₀eff_hi : F₀_eff ≤ x ^ ((1 : ℝ) / 9 + 5 * δ₀) := hF₀_hi
  have hF₀_hi_single : F₀ ≤ x ^ ((1 : ℝ) / 9 + 5 * δ₀) := by linarith
  have hF₀_pos : 0 < F₀ := by linarith
  have hx_pow_le1 : Real.sqrt x * x ^ ((1 : ℝ) / 9 + 5 * δ₀) ≤ x := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx_pos]
    exact (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [hδ₀_le])).trans_eq (Real.rpow_one x)
  have hK_52 : K ≤ 52 * x := scsHigh_sub_le_52x rk ry hK hB_ge1 hQ₀_pos hQ₀_x hx_pow_le1 ((le_max_left _ _).trans hF₀_hi_single)
  have hL_52 : L ≤ 52 * x := scsHigh_sub_le_52x rl rz hL hC_ge1 hQ₀_pos hQ₀_x hx_pow_le1 ((le_max_right _ _).trans hF₀_hi_single)
  set h₁ : ℕ := p.h₁
  set R : ℕ := ∏ pr ∈ h₁.primeFactors, pr
  set ε : ℤ := -(sk * sl)
  have hε_eq : ε = -1 := by dsimp only [ε]; rw [hskl]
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
  obtain ⟨hKB_rng, hLC_rng, hKB_eff_lo, hKB_eff_hi, hLC_eff_lo, hLC_eff_hi, hclam_lo, hclam_hi, hX_lo_base, hX_hi_base⟩ :=
    scsHigh_kb_lc_props p ry rz K_r L_r hQ₀_pos hB_pos hC_pos hKr_pos hLr_pos hT0_lo hT0_hi
  let c_lam : ℝ := 2 * Real.pi * Real.sqrt (K_r * L_r) / p.Q₀
  have hc_lam_pos : 0 < c_lam := by dsimp only [c_lam]; positivity
  have hX_eval_le : X_eval ≤ Real.exp (-8) := by
    have hev1 := (hev (x := x) (δ := δ) (δ₀ := δ₀) (A := p.A) (B := p.B) (C := p.C)
      (Q₀ := p.Q₀) (g := (p.g : ℝ)) (j := (p.j : ℝ)) (h₁ := (h₁ : ℝ)) (d := 1)
      (F := F_tot) (M := M_tot) (F₀ := F₀_eff) (A_c := 1) (Q_r := p.A * (p.j : ℝ))
      (X := X_eval) (lam := F₀_eff)
      hx_ge18 hδ hδ10 hδ₀.le hδ₀_100 hA_ge1 p.hAB p.hBC (by exact_mod_cast p.hg_pos)
      (by exact_mod_cast p.hj_pos) (by exact_mod_cast p.hj_le) (by exact_mod_cast p.hgj_lt.le)
      hABC_lo64 (by simpa only [Nat.cast_mul] using p.hABC_hi) p.hQ₀_ge p.hQ₀_le p.hABQ_lo.le (by exact_mod_cast hh₁_pos_nat) (by rw [hgh₁]; exact hh_hi)
      le_rfl hF_tot_ge hM_tot_ge hF₀eff_ge1 hF₀eff_hi hKB_eff_lo hKB_eff_hi hLC_eff_lo hLC_eff_hi
      (by rw [abs_of_pos (by linarith only [hF₀eff_ge1])]; linarith) (by rw [abs_of_pos (by linarith only [hF₀eff_ge1])]; linarith)
      zero_le_one (by linarith [hA_ge1])
      (by nlinarith [mul_pos hA_pos hj_pos]) (by nlinarith [mul_pos hA_pos hj_pos]) hX_lo_base hX_hi_base).1
    have hexp_le : -1 / 18 + 15 * δ₀ ≤ -(1 / 100 : ℝ) := by linarith [hδ₀_le]
    calc X_eval ≤ 64 ^ 4 * x ^ (-1 / 18 + 15 * δ₀) := hev1
      _ ≤ 64 ^ 4 * x ^ (-(1 / 100 : ℝ)) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1 hexp_le) (by positivity)
      _ ≤ Real.exp (-8) := hx₀_X x hx_ge_X
  have hlogX_bd : 1 + |Real.log X_eval| ≤ 2 * (1 + 1 / δ) * x ^ δ :=
    scsHigh_logX_bd p K_r L_r hx_ge18 hδ hA_pos hB_ge1 hC_ge1 hQ₀_pos hQ₀_x hj_pos hgj_ge1 hh₁_pos_nat hF_tot_ge hM_tot_ge hX_eval_le
  let Ξ : ℝ := x ^ (4 * δ₀)
  have hΞ_ge1 : 1 ≤ Ξ := Real.one_le_rpow hx1 (by positivity)
  have hΞ_pos : 0 < Ξ := by linarith
  let Q_hi : ℕ := ⌊Real.exp 9 * p.Q₀⌋₊ + ⌊2 * p.Q₀⌋₊ + 1
  let V_a : ℝ := B_r * C_r / 32
  let V_b : ℝ := 32 * B_r * C_r
  have hVa_pos : 0 < V_a := by dsimp only [V_a]; positivity
  have hV_le : V_a ≤ V_b := by dsimp only [V_a, V_b]; linarith
  let T₀ : ℝ := Real.sqrt (K_r * B_r / (L_r * C_r))
  have hT0_pos : 0 < T₀ := Real.sqrt_pos.mpr (by positivity)
  have hT0_lo6 : (1 / 6 : ℝ) ≤ T₀ := by
    have hsq : (1 / 6 : ℝ) ^ 2 ≤ K_r * B_r / (L_r * C_r) := by linarith
    calc (1 / 6 : ℝ) = Real.sqrt ((1 / 6 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt (K_r * B_r / (L_r * C_r)) := Real.sqrt_le_sqrt hsq
  have hT0_hi6 : T₀ ≤ 6 := by
    have hsq : K_r * B_r / (L_r * C_r) ≤ (6 : ℝ) ^ 2 := by linarith
    calc Real.sqrt (K_r * B_r / (L_r * C_r)) ≤ Real.sqrt ((6 : ℝ) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = 6 := Real.sqrt_sq (by norm_num)
  let sgn : ℝ := -(sk : ℝ)
  have hsgn_abs : |sgn| = 1 := by dsimp only [sgn]; rw [abs_neg]; exact_mod_cast hsk
  let t_D : ℝ := Real.log (2 * (p.j : ℝ) * p.A * B_r * C_r / (p.Q₀ * Real.sqrt x))
  let f_wq : ℝ → ℂ := scsWqLog p.α_q
  let f_ry : ℝ → ℂ := scsSubWLog14 ry
  let f_rz : ℝ → ℂ := scsSubWLog14 rz
  let f_D : ℝ → ℂ := if p.isSum2 then scsStepSep14 t_D else scsBumpLog14Osc 0
  obtain ⟨hwq_int, _, hwq_L1, _⟩ := hlog_wq p.α_q p.hα_nn p.hα_le
  obtain ⟨hry_int, _, hry_L1, _⟩ := hsub14_props ry
  obtain ⟨hrz_int, _, hrz_L1, _⟩ := hsub14_props rz
  have hfD_props : Integrable (𝓕 f_D) ∧ (∫ ξ : ℝ, ‖𝓕 f_D ξ‖) ≤ C_D14 := by
    by_cases hsum : p.isSum2
    · simp only [f_D, hsum, ↓reduceIte]
      obtain ⟨h1, _, h3, _⟩ := hstep14_props t_D
      exact ⟨h1, h3.trans (le_max_left _ _)⟩
    · simp only [f_D, hsum, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨h1, _, h3, _⟩ := hosc14_props 0
      simp only [abs_zero, add_zero, one_pow, mul_one] at h3
      exact ⟨h1, h3.trans (le_max_right _ _)⟩
  obtain ⟨hD_int, hD_L1⟩ := hfD_props
  obtain ⟨hf_wq_cont, hry_c, hrz_c, hD_c⟩ := scsHigh_fourier_cont p ry rz t_D
  obtain ⟨A_props, _⟩ := scsADyadSlice_props hA_ge1
  let R3_set := R.divisors.filter (fun r₃ => r₃.Coprime p.j)
  let Rk_set := fun r₃ : ℕ => (R / r₃).divisors.filter (fun r_k => r_k.Coprime p.j)
  let Rl_set := fun r₃ r_k : ℕ => (R / r₃).divisors.filter (fun r_l => r_l.Coprime p.j ∧ r_k * r_l ∣ h₁ / r₃)
  let D_set := fun r_k r_l r₃ : ℕ => (Finset.Icc 1 ⌊2 * K⌋₊).filter (fun d =>
    d.Coprime (p.j * r₃) ∧ ((d * r_k : ℕ) : ℝ) ≤ 4 / 3 * K_r ∧ ((d * r_l : ℕ) : ℝ) ≤ 4 / 3 * L_r)
  let C_win := fun q_pre : ℕ => (Finset.Icc 1 Q_hi).filter (fun c =>
    Real.exp (-9) ≤ ((q_pre * c : ℕ) : ℝ) / p.Q₀ ∧ ((q_pre * c : ℕ) : ℝ) / p.Q₀ ≤ Real.exp 9)
  let term_d_trunc : ℕ → ℕ → ℕ → ℕ → ℕ → ℂ := fun j_a r₃ r_k r_l d =>
    scsHighTermDTrunc p K L sk sl ry rz rk rl Ξ X_eval j_a r₃ r_k r_l d
  have hM_wq : (∫ ξ : ℝ, ‖𝓕 f_wq ξ‖) ≤ max 1 C_log := hwq_L1.trans (le_max_right _ _)
  have hM_ry : (∫ ξ : ℝ, ‖𝓕 f_ry ξ‖) ≤ max 1 C_sub14 := hry_L1.trans (le_max_right _ _)
  have hM_rz : (∫ ξ : ℝ, ‖𝓕 f_rz ξ‖) ≤ max 1 C_sub14 := hrz_L1.trans (le_max_right _ _)
  have hM_D : (∫ ξ : ℝ, ‖𝓕 f_D ξ‖) ≤ max 1 C_D14 := hD_L1.trans (le_max_right _ _)
  have hM_prod : (∫ ξ : ℝ, ‖𝓕 f_wq ξ‖) * (∫ ξ : ℝ, ‖𝓕 f_ry ξ‖) *
      (∫ ξ : ℝ, ‖𝓕 f_rz ξ‖) * (∫ ξ : ℝ, ‖𝓕 f_D ξ‖) ≤ C_four := by
    calc _ ≤ max 1 C_log * max 1 C_sub14 * max 1 C_sub14 * max 1 C_D14 :=
          mul_le_mul (mul_le_mul (mul_le_mul hM_wq hM_ry (by positivity) (by positivity))
            hM_rz (by positivity) (by positivity)) hM_D (by positivity) (by positivity)
      _ = C_four := by dsimp only [C_four]; ring
  have hmoeb_bd : ∀ n : ℕ, ‖(ArithmeticFunction.moebius n : ℂ)‖ ≤ 1 := fun n => by
    rw [Complex.norm_intCast, ← Int.cast_abs]
    exact_mod_cast (by
      by_cases hsq : Squarefree n
      · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq, abs_pow, abs_neg, abs_one, one_pow]
      · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq, abs_zero]; norm_num : |ArithmeticFunction.moebius n| ≤ 1)
  have hK_fl_le : (⌊2 * K⌋₊ : ℝ) ≤ 104 * x := (Nat.floor_le (by positivity)).trans (by linarith)
  have hmain_tot : ‖∑ j_a ∈ Finset.range 3, ∑ r₃ ∈ R3_set, ∑ r_k ∈ Rk_set r₃, ∑ r_l ∈ Rl_set r₃ r_k,
        ∑ d ∈ D_set r_k r_l r₃,
          ((ArithmeticFunction.moebius r_k * ArithmeticFunction.moebius r_l : ℤ) : ℂ) * term_d_trunc j_a r₃ r_k r_l d‖ ≤
      C_main_tot * x ^ ((8 : ℝ) / 9 + 100 * δ + 150 * δ₀) := by
    have hd_bound : ∀ j_a ∈ Finset.range 3, ∀ r₃ ∈ R3_set, ∀ r_k ∈ Rk_set r₃, ∀ r_l ∈ Rl_set r₃ r_k,
        ∀ d ∈ D_set r_k r_l r₃,
          ‖term_d_trunc j_a r₃ r_k r_l d‖ ≤ C_main_tot / (10 ^ 5 * C_d ^ 3 * (1 + 1 / δ) * x ^ (4 * δ)) *
            ((1 : ℝ) / (d : ℝ)) * x ^ ((8 : ℝ) / 9 + 100 * δ + 150 * δ₀) := fun j_a hj_a r₃ hr₃ r_k hrk r_l hrl d hd => by
      have hr₃_dvd_R : r₃ ∣ R := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hr₃).1
      have hr₃_pos : 1 ≤ r₃ := Nat.pos_of_dvd_of_pos hr₃_dvd_R hR_pos
      have hr₃_dvd_h₁ : r₃ ∣ h₁ := hr₃_dvd_R.trans hR_dvd_h₁
      have hrk_pos : 1 ≤ r_k := Nat.pos_of_mem_divisors (Finset.mem_filter.mp hrk).1
      have hrl_pos : 1 ≤ r_l := Nat.pos_of_mem_divisors (Finset.mem_filter.mp hrl).1
      have hrkl_dvd : r_k * r_l ∣ h₁ / r₃ := (Finset.mem_filter.mp hrl).2.2
      have hrkl3_dvd : r_k * r_l * r₃ ∣ h₁ := by
        rw [mul_comm (r_k * r_l) r₃, ← Nat.dvd_div_iff_mul_dvd hr₃_dvd_h₁]; exact hrkl_dvd
      let h₁' : ℕ := h₁ / (r_k * r_l * r₃)
      have hh₁'_pos_nat : 1 ≤ h₁' := Nat.div_pos (Nat.le_of_dvd hh₁_pos_nat hrkl3_dvd) (by positivity)
      have hd_mem := Finset.mem_filter.mp hd
      have hd_pos : 1 ≤ d := (Finset.mem_Icc.mp hd_mem.1).1
      have hdk_le : ((d * r_k : ℕ) : ℝ) ≤ 4 / 3 * K_r := hd_mem.2.2.1
      have hdl_le : ((d * r_l : ℕ) : ℝ) ≤ 4 / 3 * L_r := hd_mem.2.2.2
      let F_orig : ℝ := K_r / ((d * r_k : ℕ) : ℝ)
      let M_orig : ℝ := L_r / ((d * r_l : ℕ) : ℝ)
      let F' : ℝ := max 1 F_orig
      let M' : ℝ := max 1 M_orig
      have hF_orig_ge : 3 / 4 ≤ F_orig := by
        dsimp only [F_orig]
        have hdk_pos : (0 : ℝ) < ((d * r_k : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hd_pos hrk_pos
        exact (le_div_iff₀ hdk_pos).mpr (by linarith)
      have hM_orig_ge : 3 / 4 ≤ M_orig := by
        dsimp only [M_orig]
        have hdl_pos : (0 : ℝ) < ((d * r_l : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hd_pos hrl_pos
        exact (le_div_iff₀ hdl_pos).mpr (by linarith)
      have hF'_ge1 : 1 ≤ F' := le_max_left _ _
      have hM'_ge1 : 1 ≤ M' := le_max_left _ _
      let A_filt := (scsADyadSlice p.A j_a).filter (fun a : ℕ => scsDyadW0 ((a : ℝ) / p.A) ≠ 0 ∧ a.Coprime (r₃ * r_k * r_l * d))
      let K_filt := (Finset.Icc 1 ⌊2 * F'⌋₊).filter (fun k' => scsSubW rk (((d * r_k * k' : ℕ) : ℝ) / K_r) ≠ 0)
      let L_filt := (Finset.Icc 1 ⌊2 * M'⌋₊).filter (fun l' => scsSubW rl (((d * r_l * l' : ℕ) : ℝ) / L_r) ≠ 0)
      have hA_lo_props := A_props j_a hj_a
      let A_lo : ℕ := 2 ^ j_a * max 1 ⌊p.A / 2⌋₊
      have hA_lo_ge1 : 1 ≤ A_lo := hA_lo_props.1
      let S_aklc := A_filt ×ˢ K_filt ×ˢ L_filt ×ˢ C_win (d * r_k * r_l * r₃)
      have hB_ψ_val : (1 + 2 * Real.pi * (1 + 2 * Ξ) + 4 * Real.pi * Ξ) ≤ 33 * Ξ := by
        calc 1 + 2 * Real.pi * (1 + 2 * Ξ) + 4 * Real.pi * Ξ
            ≤ 1 * Ξ + 2 * Real.pi * (1 * Ξ + 2 * Ξ) + 4 * Real.pi * Ξ := by nlinarith [Real.pi_gt_three, hΞ_ge1]
          _ = (1 + 10 * Real.pi) * Ξ := by ring
          _ ≤ 33 * Ξ := by nlinarith [Real.pi_lt_d2, hΞ_pos]
      let g4_aklc := scsHighG4 p rk rl d r_k r_l r₃ h₁' ε K_r L_r F_orig M_orig B_r C_r T₀ V_a V_b X_eval c_lam sgn f_wq f_ry f_rz f_D
      have hv_lam_rng : ∀ v' ∈ Set.Icc V_a V_b,
          0 < c_lam * Real.sqrt v' ∧ F₀_eff / 64 ≤ 2 * (c_lam * Real.sqrt v') ∧ 2 * (c_lam * Real.sqrt v') ≤ 64 * F₀_eff ∧
          (2 / 3 : ℝ) * x ^ (5 * δ₀) ≤ 2 * (c_lam * Real.sqrt v') := fun v' hv' => by
        have hv_pos : 0 < v' := lt_of_lt_of_le hVa_pos hv'.1
        have hsqv_lo : Real.sqrt (B_r * C_r) / 6 ≤ Real.sqrt v' := by
          have h1 : (B_r * C_r) / 36 ≤ v' := by dsimp only [V_a] at hv'; linarith [hv'.1, hBCr_pos]
          calc Real.sqrt (B_r * C_r) / 6 = Real.sqrt ((B_r * C_r) / 36) := by
                rw [Real.sqrt_div (by positivity), show Real.sqrt 36 = 6 by rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
            _ ≤ Real.sqrt v' := Real.sqrt_le_sqrt h1
        have hsqv_hi : Real.sqrt v' ≤ 6 * Real.sqrt (B_r * C_r) := by
          have h1 : v' ≤ 36 * (B_r * C_r) := by dsimp only [V_b] at hv'; linarith [hv'.2, hBCr_pos]
          calc Real.sqrt v' ≤ Real.sqrt (36 * (B_r * C_r)) := Real.sqrt_le_sqrt h1
            _ = 6 * Real.sqrt (B_r * C_r) := by
                rw [Real.sqrt_mul (by norm_num), show Real.sqrt 36 = 6 by rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        refine ⟨by positivity, ?_, ?_, ?_⟩
        · calc F₀_eff / 64 = F₀ / 32 := by dsimp only [F₀_eff]; ring
            _ ≤ 2 * (F₀ / 6) := by linarith [hF₀_pos]
            _ ≤ 2 * ((c_lam * Real.sqrt (B_r * C_r)) / 6) :=
                mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hclam_lo (by norm_num)) (by norm_num)
            _ = 2 * (c_lam * (Real.sqrt (B_r * C_r) / 6)) := by ring
            _ ≤ 2 * (c_lam * Real.sqrt v') := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsqv_lo hc_lam_pos.le) (by norm_num)
        · calc 2 * (c_lam * Real.sqrt v') ≤ 2 * (c_lam * (6 * Real.sqrt (B_r * C_r))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsqv_hi hc_lam_pos.le) (by norm_num)
            _ = 12 * (c_lam * Real.sqrt (B_r * C_r)) := by ring
            _ ≤ 12 * (2 * Real.pi * F₀) := mul_le_mul_of_nonneg_left hclam_hi (by norm_num)
            _ = 12 * Real.pi * F₀_eff := by dsimp only [F₀_eff]; ring
            _ ≤ 64 * F₀_eff := mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) (by positivity)
        · calc (2 / 3 : ℝ) * x ^ (5 * δ₀) ≤ F₀ / 3 := by linarith [hF₀_lo]
            _ = 2 * (F₀ / 6) := by ring
            _ ≤ 2 * ((c_lam * Real.sqrt (B_r * C_r)) / 6) :=
                mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hclam_lo (by norm_num)) (by norm_num)
            _ = 2 * (c_lam * (Real.sqrt (B_r * C_r) / 6)) := by ring
            _ ≤ 2 * (c_lam * Real.sqrt v') := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsqv_lo hc_lam_pos.le) (by norm_num)
      have hF_orig_pos : 0 < F_orig := by dsimp only [F_orig]; positivity
      have hM_orig_pos : 0 < M_orig := by dsimp only [M_orig]; positivity
      have hkl_eq_rv : ∀ (a k' l' c : ℕ),
          (a ∈ A_filt → k' ∈ K_filt → l' ∈ L_filt → c ∈ C_win (d * r_k * r_l * r₃) →
            let q' := d * r_k * r_l * r₃ * c
            let q_geom : ℝ := (c : ℝ) * Real.sqrt ((a * p.j * r₃ : ℕ) : ℝ)
            let w_geom : ℝ := 4 * Real.pi * Real.sqrt ((h₁' : ℝ) * ((k' * l' : ℕ) : ℝ)) / q_geom
            let u_geom : ℝ := (1 / 2 : ℝ) * Real.log (((d * r_k * k' : ℕ) : ℝ) / K_r) +
              (1 / 2 : ℝ) * Real.log (((d * r_l * l' : ℕ) : ℝ) / L_r) +
              (1 / 2 : ℝ) * Real.log (p.A / (a : ℝ)) - Real.log ((q' : ℝ) / p.Q₀)
            ((r_k * r_l * d : ℕ) : ℂ) * ((q' : ℂ) ^ 2)⁻¹ * ((p.A / (a : ℝ) : ℝ) : ℂ) =
              ((Real.sqrt (p.A * (p.j : ℝ)) / (p.Q₀ * Real.sqrt (r₃ : ℝ)) : ℝ) : ℂ) *
                ((((k' : ℝ) / F_orig) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
                ((((l' : ℝ) / M_orig) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
                ((Real.exp u_geom : ℝ) : ℂ) * ((q_geom : ℝ) : ℂ)⁻¹ ∧
            Real.log (w_geom / X_eval) = u_geom ∧
            Real.log ((q' : ℝ) / p.Q₀) =
              -u_geom + (1 / 2 : ℝ) * Real.log ((k' : ℝ) / F_orig) +
                (1 / 2 : ℝ) * Real.log ((l' : ℝ) / M_orig) -
                (1 / 2 : ℝ) * Real.log ((a : ℝ) / p.A)) := fun a k' l' c ha hk' hl' hc =>
        scsHigh_kl_eq_rv p d r_k r_l r₃ K_r L_r hA_pos hj_pos hQ₀_pos hKr_pos hLr_pos hh₁_pos_nat hd_pos hrk_pos hrl_pos hr₃_pos hrkl3_dvd
          (hA_lo_props.2.2.2 a (Finset.mem_filter.mp ha).1).2.2.1
          (Finset.mem_Icc.mp (Finset.mem_filter.mp hk').1).1
          (Finset.mem_Icc.mp (Finset.mem_filter.mp hl').1).1
          (Finset.mem_Icc.mp (Finset.mem_filter.mp hc).1).1
      have hg4_cont : ∀ p_idx ∈ S_aklc, Continuous (g4_aklc p_idx) := fun p_idx _ =>
        scsHigh_g4_cont p rk rl d r_k r_l r₃ h₁' ε K_r L_r F_orig M_orig B_r C_r T₀ V_a V_b X_eval c_lam sgn f_wq f_ry f_rz f_D
          hf_wq_cont hry_c hrz_c hD_c hBCr_pos hT0_pos hVa_pos hV_le p_idx
      have hterm_4d : term_d_trunc j_a r₃ r_k r_l d =
          ∫ μ in (-Ξ)..Ξ, ∫ η_y in (-Ξ)..Ξ, ∫ η_z in (-Ξ)..Ξ, ∫ ξ_D in (-Ξ)..Ξ,
            ∑ p_idx ∈ S_aklc, g4_aklc p_idx (μ, η_y, η_z, ξ_D) := by
        rw [← finset_sum_four_intervalIntegrals S_aklc (by linarith) (by linarith) (by linarith) (by linarith) g4_aklc hg4_cont]
        dsimp only [term_d_trunc, scsHighTermDTrunc, S_aklc, A_filt, K_filt, L_filt, g4_aklc, scsHighG4, scsHighPrefK, scsHighKlVal]
        simp_rw [Finset.sum_product]; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a ha => ?_
        rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun k' hk' => ?_
        rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun l' hl' => ?_
        rw [Finset.sum_filter]; conv_lhs => simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c hc => ?_
        by_cases hcop : (a * p.j * r₃).Coprime c
        · have hc1 : 1 ≤ c := (Finset.mem_Icc.mp (Finset.mem_filter.mp hc).1).1
          have hc_ne : c ≠ 0 := by omega
          have : NeZero c := ⟨hc_ne⟩
          simp only [show (a * p.j * r₃).Coprime c ↔ True from iff_true_intro hcop,
            show c ≠ 0 ↔ True from iff_true_intro hc_ne, ↓reduceIte, and_self, ↓reduceDIte]
          obtain ⟨hcoeff, hu_log, hlogq⟩ := hkl_eq_rv a k' l' c ha hk' hl' hc
          let q' := d * r_k * r_l * r₃ * c
          let q_geom : ℝ := (c : ℝ) * Real.sqrt ((a * p.j * r₃ : ℕ) : ℝ)
          let w_geom : ℝ := 4 * Real.pi * Real.sqrt ((h₁' : ℝ) * ((k' * l' : ℕ) : ℝ)) / q_geom
          let u_geom : ℝ := (1 / 2 : ℝ) * Real.log (((d * r_k * k' : ℕ) : ℝ) / K_r) +
            (1 / 2 : ℝ) * Real.log (((d * r_l * l' : ℕ) : ℝ) / L_r) +
            (1 / 2 : ℝ) * Real.log (p.A / (a : ℝ)) - Real.log ((q' : ℝ) / p.Q₀)
          let kl_val : ℂ := kloostermanSum c (h₁' : ZMod c)
            ((↑(ZMod.unitOfCoprime (a * p.j * r₃) hcop)⁻¹ : ZMod c) * ((ε : ZMod c) * ((k' * l' : ℕ) : ZMod c)))
          let C_scalar : ℂ := ((Real.sqrt (p.A * (p.j : ℝ)) / (p.Q₀ * Real.sqrt (r₃ : ℝ)) : ℝ) : ℂ) *
            ((scsDyadW0 ((a : ℝ) / p.A) : ℝ) : ℂ) *
            ((scsSubW rk (((d * r_k * k' : ℕ) : ℝ) / K_r) * ((k' : ℝ) / F_orig) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
            ((scsSubW rl (((d * r_l * l' : ℕ) : ℝ) / L_r) * ((l' : ℝ) / M_orig) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
            ((scsBumpLog 7 (Real.log (w_geom / X_eval)) : ℝ) : ℂ) *
            (Real.exp u_geom : ℂ) * ((q_geom : ℂ)⁻¹) * kl_val
          let K6 : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℂ :=
            scsHighK6 C_scalar f_wq f_ry f_rz f_D p.A p.Z₀ p.P B_r C_r K_r L_r T₀ V_a c_lam sgn u_geom
              (q' : ℝ) p.Q₀ (a : ℝ) ((d * r_k * k' : ℕ) : ℝ) ((d * r_l * l' : ℕ) : ℝ)
          have hK6_cont : Continuous K6 :=
            scsHigh_K6_cont C_scalar hf_wq_cont hry_c hrz_c hD_c
              p.A p.Z₀ p.P B_r C_r K_r L_r T₀ V_a c_lam sgn u_geom
              (q' : ℝ) p.Q₀ (a : ℝ) ((d * r_k * k' : ℕ) : ℝ) ((d * r_l * l' : ℕ) : ℝ)
              hVa_pos hBCr_pos hT0_pos
          have hpull4 : ∀ (A_c : ℂ) (g1 g2 g3 g4 : ℝ → ℂ),
              A_c * (∫ x1 in (-Ξ)..Ξ, g1 x1) * (∫ x2 in (-Ξ)..Ξ, g2 x2) * (∫ x3 in (-Ξ)..Ξ, g3 x3) *
                (∫ x4 in (-Ξ)..Ξ, g4 x4) =
              ∫ x1 in (-Ξ)..Ξ, ∫ x2 in (-Ξ)..Ξ, ∫ x3 in (-Ξ)..Ξ, ∫ x4 in (-Ξ)..Ξ,
                A_c * (g1 x1 * g2 x2 * g3 x3 * g4 x4) := fun A_c g1 g2 g3 g4 => by
            have h34 : ∀ (c3 : ℂ), c3 * (∫ x3 in (-Ξ)..Ξ, g3 x3) * (∫ x4 in (-Ξ)..Ξ, g4 x4) =
                ∫ x3 in (-Ξ)..Ξ, ∫ x4 in (-Ξ)..Ξ, c3 * (g3 x3 * g4 x4) := fun c3 => by
              rw [← intervalIntegral.integral_const_mul c3, ← intervalIntegral.integral_mul_const]
              refine intervalIntegral.integral_congr fun x3 _ => ?_
              rw [← intervalIntegral.integral_const_mul]
              exact intervalIntegral.integral_congr fun x4 _ => by ring
            rw [← intervalIntegral.integral_const_mul A_c,
              mul_assoc ((∫ x1 in (-Ξ)..Ξ, A_c * g1 x1) * ∫ x2 in (-Ξ)..Ξ, g2 x2),
              mul_assoc (∫ x1 in (-Ξ)..Ξ, A_c * g1 x1),
              ← intervalIntegral.integral_mul_const]
            refine intervalIntegral.integral_congr fun x1 _ => ?_
            rw [← mul_assoc (A_c * g1 x1), ← intervalIntegral.integral_const_mul (A_c * g1 x1),
              ← intervalIntegral.integral_mul_const]
            refine intervalIntegral.integral_congr fun x2 _ => ?_
            rw [← mul_assoc, h34]
            exact intervalIntegral.integral_congr fun x3 _ =>
              intervalIntegral.integral_congr fun x4 _ => by ring
          have h100_le : (1 / 100 : ℝ) ≤ 100 := by norm_num
          have hlhs_6 : ((r_k * r_l * d : ℕ) : ℂ) *
              (((scsDyadW0 ((a : ℝ) / p.A) : ℝ) : ℂ) *
                (((scsSubW rk (((d * r_k * k' : ℕ) : ℝ) / K_r) * scsSubW rl (((d * r_l * l' : ℕ) : ℝ) / L_r) : ℝ) : ℂ) *
                ((∫ μ in (-Ξ)..Ξ, 𝓕 f_wq μ * Complex.exp (2 * ↑Real.pi * Complex.I * (μ : ℂ) * ((Real.log ((q' : ℝ) / p.Q₀) : ℝ) : ℂ))) *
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
                      ((Real.log (v' / (B_r * C_r)) - Real.log ((q' : ℝ) / p.Q₀) : ℝ) : ℂ)))) * kl_val))) =
              ∫ v' in V_a..V_b, ∫ t in (1 / 100 : ℝ)..(100 : ℝ),
                ∫ μ in (-Ξ)..Ξ, ∫ η_y in (-Ξ)..Ξ, ∫ η_z in (-Ξ)..Ξ, ∫ ξ_D in (-Ξ)..Ξ,
                  K6 (v', t, μ, η_y, η_z, ξ_D) := by
            have hscal : ∀ (M_val I_vt : ℂ), ((r_k * r_l * d : ℕ) : ℂ) *
                (((scsDyadW0 ((a : ℝ) / p.A) : ℝ) : ℂ) *
                  (((scsSubW rk (((d * r_k * k' : ℕ) : ℝ) / K_r) * scsSubW rl (((d * r_l * l' : ℕ) : ℝ) / L_r) : ℝ) : ℂ) *
                  (M_val * ((q' : ℂ) ^ 2)⁻¹ * ((scsBumpLog 7 (Real.log (w_geom / X_eval)) : ℝ) : ℂ) * ((p.A / (a : ℝ) : ℝ) : ℂ) *
                    I_vt * kl_val))) = C_scalar * M_val * I_vt := fun M_val I_vt => by
              have hc' : (((r_k * r_l * d : ℕ) : ℂ) * ((q' : ℂ) ^ 2)⁻¹ * ((p.A / (a : ℝ) : ℝ) : ℂ)) =
                  ((Real.sqrt (p.A * (p.j : ℝ)) / (p.Q₀ * Real.sqrt (r₃ : ℝ)) : ℝ) : ℂ) *
                    ((((k' : ℝ) / F_orig) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
                    ((((l' : ℝ) / M_orig) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
                    ((Real.exp u_geom : ℝ) : ℂ) * ((q_geom : ℝ) : ℂ)⁻¹ := hcoeff
              calc _ = (((r_k * r_l * d : ℕ) : ℂ) * ((q' : ℂ) ^ 2)⁻¹ * ((p.A / (a : ℝ) : ℝ) : ℂ)) *
                    ((scsDyadW0 ((a : ℝ) / p.A) : ℝ) : ℂ) *
                    ((scsSubW rk (((d * r_k * k' : ℕ) : ℝ) / K_r) * scsSubW rl (((d * r_l * l' : ℕ) : ℝ) / L_r) : ℝ) : ℂ) *
                    ((scsBumpLog 7 (Real.log (w_geom / X_eval)) : ℝ) : ℂ) * kl_val * M_val * I_vt := by ring
                _ = _ := by rw [hc']; dsimp only [C_scalar]; push_cast; ring
            rw [hscal _ _, ← intervalIntegral.integral_const_mul]
            refine intervalIntegral.integral_congr fun v' hv' => ?_
            rw [Set.uIcc_of_le hV_le] at hv'
            have hvm : max (V_a / 2) v' = v' := max_eq_right (by linarith [hv'.1, hVa_pos])
            rw [← intervalIntegral.integral_const_mul]
            refine intervalIntegral.integral_congr fun t ht => ?_
            rw [Set.uIcc_of_le h100_le] at ht
            have htm : max (1 / 200 : ℝ) t = t := max_eq_right (by linarith [ht.1])
            rw [show ∀ (c0 i1 s0 i2 i3 i4 : ℂ), (c0 * i1) * (s0 * i2 * i3 * i4) =
                (c0 * s0) * i1 * i2 * i3 * i4 from fun _ _ _ _ _ _ => by ring]
            rw [hpull4]
            refine intervalIntegral.integral_congr fun μ _ => intervalIntegral.integral_congr fun η_y _ =>
              intervalIntegral.integral_congr fun η_z _ => intervalIntegral.integral_congr fun ξ_D _ => ?_
            dsimp only [K6, scsHighK6]; rw [hvm, htm]; ring
          rw [hlhs_6, scsHigh_swap_v_t hV_le (by linarith : -Ξ ≤ Ξ) K6 hK6_cont]
          refine intervalIntegral.integral_congr fun μ _ => intervalIntegral.integral_congr fun η_y _ =>
            intervalIntegral.integral_congr fun η_z _ => intervalIntegral.integral_congr fun ξ_D _ => ?_
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun v' hv' => ?_
          rw [Set.uIcc_of_le hV_le] at hv'
          have hvm : max (V_a / 2) v' = v' := max_eq_right (by linarith [hv'.1, hVa_pos])
          unfold scsIBPFv scsG0
          rw [show ∀ (a_c b_c c_c d_c : ℂ), a_c * (b_c * c_c * d_c) = (a_c * b_c) * c_c * d_c from fun _ _ _ _ => by ring,
            ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_mul_const]
          refine intervalIntegral.integral_congr fun t ht => ?_
          rw [Set.uIcc_of_le h100_le] at ht
          have htm : max (1 / 200 : ℝ) t = t := max_eq_right (by linarith [ht.1])
          dsimp only [K6, scsHighK6]; rw [hvm, htm]
          have hk_r : (((d * r_k * k' : ℕ) : ℝ) / K_r) = (k' : ℝ) / F_orig := by
            dsimp only [F_orig]; push_cast; field_simp [hKr_pos.ne', (by positivity : (d : ℝ) ≠ 0), (by positivity : (r_k : ℝ) ≠ 0)]
          have hl_r : (((d * r_l * l' : ℕ) : ℝ) / L_r) = (l' : ℝ) / M_orig := by
            dsimp only [M_orig]; push_cast; field_simp [hLr_pos.ne', (by positivity : (d : ℝ) ≠ 0), (by positivity : (r_l : ℝ) ≠ 0)]
          have hexp_match :
              Complex.exp (2 * ↑Real.pi * Complex.I * (μ : ℂ) * ((Real.log ((q' : ℝ) / p.Q₀) : ℝ) : ℂ)) *
              Complex.exp (2 * ↑Real.pi * Complex.I * (η_y : ℂ) *
                ((1 / 2 * Real.log (v' / (B_r * C_r)) - 1 / 2 * Real.log ((a : ℝ) / p.A) + Real.log (t / T₀) +
                  1 / 2 * Real.log (((d * r_l * l' : ℕ) : ℝ) / L_r) - 1 / 2 * Real.log (((d * r_k * k' : ℕ) : ℝ) / K_r) : ℝ) : ℂ)) *
              Complex.exp (2 * ↑Real.pi * Complex.I * (η_z : ℂ) *
                ((1 / 2 * Real.log (v' / (B_r * C_r)) - 1 / 2 * Real.log ((a : ℝ) / p.A) - Real.log (t / T₀) +
                  1 / 2 * Real.log (((d * r_k * k' : ℕ) : ℝ) / K_r) - 1 / 2 * Real.log (((d * r_l * l' : ℕ) : ℝ) / L_r) : ℝ) : ℂ)) *
              Complex.exp (2 * ↑Real.pi * Complex.I * (ξ_D : ℂ) *
                ((Real.log (v' / (B_r * C_r)) - Real.log ((q' : ℝ) / p.Q₀) : ℝ) : ℂ)) =
              Complex.exp (Complex.I * ((Real.pi * (μ - ξ_D + η_y + η_z) * Real.log (p.A / (a : ℝ)) : ℝ) : ℂ)) *
              Complex.exp (Complex.I * ((Real.pi * (μ - ξ_D - η_y + η_z) * Real.log ((k' : ℝ) / F_orig) : ℝ) : ℂ)) *
              Complex.exp (Complex.I * ((Real.pi * (μ - ξ_D + η_y - η_z) * Real.log ((l' : ℝ) / M_orig) : ℝ) : ℂ)) *
              Complex.exp (Complex.I * ((2 * Real.pi * (ξ_D - μ) * u_geom : ℝ) : ℂ)) *
              Complex.exp (Complex.I * ((Real.pi * (η_y + η_z + 2 * ξ_D) * Real.log (v' / (B_r * C_r)) : ℝ) : ℂ)) *
              Complex.exp (Complex.I * ((2 * Real.pi * (η_y - η_z) * Real.log (t / T₀) : ℝ) : ℂ)) := by
            rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add,
              ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
            congr 1; dsimp only [u_geom]; rw [hk_r, hl_r]
            have hpa : Real.log ((a : ℝ) / p.A) = -Real.log (p.A / (a : ℝ)) := by
              rw [show (a : ℝ) / p.A = (p.A / (a : ℝ))⁻¹ by rw [inv_div], Real.log_inv]
            rw [hpa]; push_cast; ring
          have hreassoc : ∀ (P_0 A1 A2 A3 A4 : ℂ), P_0 * A1 * A2 * A3 * A4 = P_0 * (A1 * A2 * A3 * A4) :=
            fun _ _ _ _ _ => by ring
          conv_lhs => rw [hreassoc]
          rw [hexp_match]; dsimp only [C_scalar, kl_val, u_geom, q', w_geom, q_geom]; push_cast; ring
        · simp only [hcop, ↓reduceIte, mul_zero, false_and, ↓reduceDIte, zero_mul, intervalIntegral.integral_zero]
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
        (F := F_tot) (M := M_tot) (F₀ := F₀_eff) (A_c := 4 * p.A) (Q_r := Q_r) (X := X_eval) (lam := F₀_eff)
        hx_ge18 hδ hδ10 hδ₀.le hδ₀_100 hA_ge1 p.hAB p.hBC (by exact_mod_cast p.hg_pos)
        (by exact_mod_cast p.hj_pos) (by exact_mod_cast p.hj_le) (by exact_mod_cast p.hgj_lt.le)
        hABC_lo64 (by simpa only [Nat.cast_mul] using p.hABC_hi) p.hQ₀_ge p.hQ₀_le p.hABQ_lo.le (by exact_mod_cast hh₁_pos_nat) (by rw [hgh₁]; exact hh_hi)
        le_rfl hF_tot_ge hM_tot_ge hF₀eff_ge1 hF₀eff_hi hKB_eff_lo hKB_eff_hi hLC_eff_lo hLC_eff_hi
        (by rw [abs_of_pos (by linarith only [hF₀eff_ge1])]; linarith) (by rw [abs_of_pos (by linarith only [hF₀eff_ge1])]; linarith)
        (by positivity) le_rfl hQr_lo hQr_hi hX_lo_base hX_hi_base
      have hBpa_eval := hev_full.2
      have hTaux_le : (max 16 (((A_lo * (p.j * r₃) : ℕ) : ℝ) * F' * M')) ^ (24 * δ) ≤ 10 ^ 18 * x ^ (70 * δ) :=
        scsHigh_taux_le p ry rz rk rl r_k r_l r₃ d A_lo hx_pos hx1 hδ hδ10 hδ₀.le hδ₀_le hA_pos hB_ge1 hC_ge1 hQ₀_pos hQ₀_x
          hj_pos hgj_ge1 hh₁_pos_nat hh₁_le_h_top hh_hi hK hL hr₃_dvd_h₁ hd_pos hrk_pos hrl_pos hA_lo_props.2.2.1 hF₀_hi_single
      have hmin_mono : ∀ (lam_v : ℝ), F₀_eff / 64 ≤ |lam_v| → |lam_v| ≤ 64 * F₀_eff →
          (1 / Real.sqrt (r₃ : ℝ)) *
            (let F_min' := min F' M'
             let M_max' := max F' M'
             let Q_r' := ((A_lo * (p.j * r₃) : ℕ) : ℝ)
             let Y_tot := max 1 ((4 * Real.pi / X_eval) ^ 2)
             let P_need' := max 1 (max (4 * F_min' / Q_r') (max (F' * M' / Q_r') ((F_min' ^ 3 * M_max') ^ ((1 : ℝ) / (2 - δ)) / Q_r')))
             let Q_w' := Q_r' * P_need'
             let Y_L_w' := max 1 (Y_tot * F_min' / Q_w')
             let B_np' :=
               Real.sqrt (A_filt.card + (h₁' : ℝ) ^ (1 / 2 + δ)) * Real.sqrt (A_filt.card * (F' * M')) *
                 (|lam_v| + Real.sqrt (1 + F' * M' / Q_r')) +
               (1 / |lam_v| ^ 4) * Real.sqrt (A_filt.card + (Y_tot * (h₁' : ℝ)) ^ (1 / 2 + δ)) *
                 Real.sqrt (A_filt.card * (1 + F' * M' / Q_r') * (F' * M'))
             let B_pa' :=
               Real.sqrt P_need' * Real.sqrt (A_filt.card + (P_need' * (h₁' : ℝ)) ^ (1 / 2 + δ)) *
                 Real.sqrt (A_filt.card * (F' * M')) * |lam_v| +
               (1 / |lam_v| ^ 4) * Real.sqrt (A_filt.card + (Y_L_w' * P_need' * (h₁' : ℝ)) ^ (1 / 2 + δ)) *
                 Real.sqrt (Q_w' * F' * M')
             min B_np' B_pa') ≤
            64 ^ 4 * (1 / (d : ℝ)) *
              (let F_min := min F_tot M_tot
               let M_max := max F_tot M_tot
               let Y_tot := max 1 ((4 * Real.pi / X_eval) ^ 2)
               let P_need := max 1 (max (4 * F_min / Q_r) (max (F_tot * M_tot / Q_r) ((F_min ^ 3 * M_max) ^ ((1 : ℝ) / (2 - δ)) / Q_r)))
               let Q_w := Q_r * P_need
               let Y_L_w := max 1 (Y_tot * F_min / Q_w)
               let B_np :=
                 Real.sqrt (4 * p.A + (h₁ : ℝ) ^ (1 / 2 + δ)) * Real.sqrt (4 * p.A * (F_tot * M_tot)) *
                   (|F₀_eff| + Real.sqrt (1 + F_tot * M_tot / Q_r)) +
                 (1 / |F₀_eff| ^ 4) * Real.sqrt (4 * p.A + (Y_tot * (h₁ : ℝ)) ^ (1 / 2 + δ)) *
                   Real.sqrt (4 * p.A * (1 + F_tot * M_tot / Q_r) * (F_tot * M_tot))
               let B_pa :=
                 Real.sqrt P_need * Real.sqrt (4 * p.A + (P_need * (h₁ : ℝ)) ^ (1 / 2 + δ)) *
                   Real.sqrt (4 * p.A * (F_tot * M_tot)) * |F₀_eff| +
                 (1 / |F₀_eff| ^ 4) * Real.sqrt (4 * p.A + (Y_L_w * P_need * (h₁ : ℝ)) ^ (1 / 2 + δ)) *
                   Real.sqrt (Q_w * F_tot * M_tot)
               min B_np B_pa) := fun lam_v hlam_lo hlam_hi => by
        have hF_deff : F' ≤ F_tot / (d : ℝ) := by
          dsimp only [F_tot, F']
          have hrk1 : (1 : ℝ) ≤ (r_k : ℝ) := by exact_mod_cast hrk_pos
          have h1 : F_orig ≤ (2 * K_r) / (d : ℝ) := by
            dsimp only [F_orig]
            refine div_le_div₀ (by positivity) (by linarith only [hKr_pos]) (by positivity) ?_
            push_cast; exact le_mul_of_one_le_right (Nat.cast_nonneg _) hrk1
          have h2 : (1 : ℝ) ≤ (2 * K_r) / (d : ℝ) := by
            calc (1 : ℝ) ≤ (4 / 3 : ℝ) * F_orig := by linarith only [hF_orig_ge]
              _ = ((4 / 3 : ℝ) * K_r) / ((d * r_k : ℕ) : ℝ) := by dsimp only [F_orig]; ring
              _ ≤ (2 * K_r) / (d : ℝ) := by
                  refine div_le_div₀ (by positivity) (by linarith only [hKr_pos]) (by positivity) ?_
                  push_cast; exact le_mul_of_one_le_right (Nat.cast_nonneg _) hrk1
          exact max_le h2 h1
        have hM_deff : M' ≤ M_tot / (d : ℝ) := by
          dsimp only [M_tot, M']
          have hrl1 : (1 : ℝ) ≤ (r_l : ℝ) := by exact_mod_cast hrl_pos
          have h1 : M_orig ≤ (2 * L_r) / (d : ℝ) := by
            dsimp only [M_orig]
            refine div_le_div₀ (by positivity) (by linarith only [hLr_pos]) (by positivity) ?_
            push_cast; exact le_mul_of_one_le_right (Nat.cast_nonneg _) hrl1
          have h2 : (1 : ℝ) ≤ (2 * L_r) / (d : ℝ) := by
            calc (1 : ℝ) ≤ (4 / 3 : ℝ) * M_orig := by linarith only [hM_orig_ge]
              _ = ((4 / 3 : ℝ) * L_r) / ((d * r_l : ℕ) : ℝ) := by dsimp only [M_orig]; ring
              _ ≤ (2 * L_r) / (d : ℝ) := by
                  refine div_le_div₀ (by positivity) (by linarith only [hLr_pos]) (by positivity) ?_
                  push_cast; exact le_mul_of_one_le_right (Nat.cast_nonneg _) hrl1
          exact max_le h2 h1
        have hAc_le : (A_filt.card : ℝ) ≤ 4 * p.A := by
          have hsub : A_filt ⊆ Finset.Icc 1 ⌊2 * p.A⌋₊ := fun a ha => by
            have ha0 := hA_lo_props.2.2.2 a (Finset.mem_filter.mp ha).1
            exact Finset.mem_Icc.mpr ⟨ha0.2.2.1, ha0.2.2.2.1⟩
          have hc : (A_filt.card : ℝ) ≤ (⌊2 * p.A⌋₊ : ℝ) := by exact_mod_cast (Finset.card_le_card hsub).trans (by simp)
          exact hc.trans ((Nat.floor_le (by positivity)).trans (by linarith only [hA_pos]))
        have hmono := scs_high_osc_min_monotone hδ hδ10
          (Q_r := Q_r) (h₁ := (h₁ : ℝ)) (F := F_tot) (M := M_tot) (X := X_eval) (lam := lam_v) (A_c := 4 * p.A)
          (r₃ := (r₃ : ℝ)) (h₁' := (h₁' : ℝ)) (F' := F') (M' := M') (A_c' := (A_filt.card : ℝ)) (d_eff := (d : ℝ))
          (by dsimp only [Q_r]; have := hA_lo_props.1; have := p.hj_pos; positivity) hh₁_pos.le hF_tot_ge hM_tot_ge hX_eval_pos (by positivity)
          (by exact_mod_cast hr₃_pos) (by positivity) (by exact_mod_cast Nat.div_le_self h₁ (r_k * r_l * r₃))
          (by exact_mod_cast hd_pos) (by positivity) (by positivity) hF_deff hM_deff (Nat.cast_nonneg _) hAc_le
        have hQr_rew : Q_r * (r₃ : ℝ) = ((A_lo * (p.j * r₃) : ℕ) : ℝ) := by dsimp only [Q_r]; push_cast; ring
        rw [hQr_rew] at hmono
        have hF₀eff_pos : 0 < F₀_eff := by dsimp only [F₀_eff]; linarith only [hF₀_pos]
        have hF₀eff_abs : |F₀_eff| = F₀_eff := abs_of_pos hF₀eff_pos
        have hinv_4 : 1 / |lam_v| ^ 4 ≤ 64 ^ 4 * (1 / |F₀_eff| ^ 4) := by
          rw [hF₀eff_abs]
          have h1 : (F₀_eff / 64) ^ 4 ≤ |lam_v| ^ 4 := pow_le_pow_left₀ (by positivity) hlam_lo 4
          have h2 : (|lam_v| ^ 4)⁻¹ ≤ ((F₀_eff / 64) ^ 4)⁻¹ := inv_anti₀ (by positivity) h1
          rw [one_div, one_div]
          calc (|lam_v| ^ 4)⁻¹ ≤ ((F₀_eff / 64) ^ 4)⁻¹ := h2
            _ = 64 ^ 4 * (F₀_eff ^ 4)⁻¹ := by rw [div_pow, inv_div]; ring
        have hlam_abs : |lam_v| ≤ 64 ^ 4 * |F₀_eff| := by
          rw [hF₀eff_abs]
          exact hlam_hi.trans (mul_le_mul_of_nonneg_right (by norm_num) hF₀eff_pos.le)
        refine hmono.trans ?_
        rw [mul_comm (64 ^ 4 : ℝ) (1 / (d : ℝ)), mul_assoc (1 / (d : ℝ)) (64 ^ 4 : ℝ)]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        dsimp only
        conv_rhs => rw [mul_min_of_nonneg _ _ (by norm_num)]
        refine min_le_min ?_ ?_
        · exact scsHigh_pair_scale (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (by norm_num)
            (by linarith only [hlam_abs, Real.sqrt_nonneg (1 + F_tot * M_tot / Q_r)]) hinv_4
        · exact scsHigh_pair_scale
            (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (by norm_num) hlam_abs hinv_4
      choose C_top _ hCtop using scsTOp_iter_standard_bounds
      let C_4pt : ℝ := (C_main_tot / (10 ^ 5 * C_d ^ 3 * (1 + 1 / δ) * x ^ (4 * δ)) *
        ((1 : ℝ) / (d : ℝ)) * x ^ ((8 : ℝ) / 9 + 100 * δ + 150 * δ₀)) / C_four
      have hC4_nn : 0 ≤ C_4pt := by positivity
      have h4_bd : ∀ μ η_y η_z ξ_D : ℝ,
          μ ∈ Set.Icc (-Ξ) Ξ → η_y ∈ Set.Icc (-Ξ) Ξ → η_z ∈ Set.Icc (-Ξ) Ξ → ξ_D ∈ Set.Icc (-Ξ) Ξ →
          ‖∑ p_idx ∈ S_aklc, g4_aklc p_idx (μ, η_y, η_z, ξ_D)‖ ≤
            ‖𝓕 f_wq μ‖ * ‖𝓕 f_ry η_y‖ * ‖𝓕 f_rz η_z‖ * ‖𝓕 f_D ξ_D‖ * C_4pt := by
        intro μ η_y η_z ξ_D hμ hηy hηz hξD
        let γ_v : ℝ := η_y + η_z + 2 * ξ_D
        let γ_t : ℝ := 2 * Real.pi * (η_y - η_z)
        let θ_u : ℝ := ξ_D - μ
        let θ_a : ℝ := -Real.pi * (μ - ξ_D + η_y + η_z)
        let θ_k : ℝ := Real.pi * (μ - ξ_D - η_y + η_z)
        let θ_l : ℝ := Real.pi * (μ - ξ_D + η_y - η_z)
        let W_t : ℝ → ℂ := fun t => ((scsBumpPos (T₀ / 8) (8 * T₀) t : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((γ_t * Real.log (t / T₀) : ℝ) : ℂ)) * ((t⁻¹ : ℝ) : ℂ)
        have hWt_pr := hCtop 0 hT0_lo6 hT0_hi6 γ_t
        dsimp only at hWt_pr
        simp only [← Complex.ofReal_inv] at hWt_pr
        have hWt_sm : ContDiff ℝ ∞ W_t := hWt_pr.1
        have hWt_supp : ∀ t ∉ Set.Icc (1 / 96 : ℝ) 96, W_t t = 0 := by simpa only [one_div] using hWt_pr.2.1
        let Φ : ℝ → ℂ := scsSubOscW rk F_orig θ_k
        let W : ℝ → ℂ := scsSubOscW rl M_orig θ_l
        let W_a : ℕ → ℂ := fun a => ((scsDyadW0 ((a : ℝ) / p.A) : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((θ_a * Real.log ((a : ℝ) / p.A) : ℝ) : ℂ))
        let f_scalar : ℂ := 𝓕 f_wq μ * 𝓕 f_ry η_y * 𝓕 f_rz η_z * 𝓕 f_D ξ_D
        let r_pref : ℂ := ((Real.sqrt (p.A * (p.j : ℝ)) / (p.Q₀ * Real.sqrt (r₃ : ℝ)) : ℝ) : ℂ)
        let u_geom_fn : (ℕ × ℕ × ℕ × ℕ) → ℝ := fun p_idx =>
          let a := p_idx.1; let k' := p_idx.2.1; let l' := p_idx.2.2.1; let c := p_idx.2.2.2
          let q' := d * r_k * r_l * r₃ * c
          (1 / 2 : ℝ) * Real.log (((d * r_k * k' : ℕ) : ℝ) / K_r) +
            (1 / 2 : ℝ) * Real.log (((d * r_l * l' : ℕ) : ℝ) / L_r) +
            (1 / 2 : ℝ) * Real.log (p.A / (a : ℝ)) - Real.log ((q' : ℝ) / p.Q₀)
        let pref_noexp_fn : (ℕ × ℕ × ℕ × ℕ) → ℂ := fun p_idx =>
          let a := p_idx.1; let k' := p_idx.2.1; let l' := p_idx.2.2.1; let c := p_idx.2.2.2
          let q_geom : ℝ := (c : ℝ) * Real.sqrt ((a * p.j * r₃ : ℕ) : ℝ)
          let w_geom : ℝ := 4 * Real.pi * Real.sqrt ((h₁' : ℝ) * ((k' * l' : ℕ) : ℝ)) / q_geom
          let u_geom : ℝ := u_geom_fn p_idx
          ((scsDyadW0 ((a : ℝ) / p.A) : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((Real.pi * (μ - ξ_D + η_y + η_z) * Real.log (p.A / (a : ℝ)) : ℝ) : ℂ)) *
            ((scsSubW rk (((d * r_k * k' : ℕ) : ℝ) / K_r) * ((k' : ℝ) / F_orig) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((Real.pi * (μ - ξ_D - η_y + η_z) * Real.log ((k' : ℝ) / F_orig) : ℝ) : ℂ)) *
            ((scsSubW rl (((d * r_l * l' : ℕ) : ℝ) / L_r) * ((l' : ℝ) / M_orig) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((Real.pi * (μ - ξ_D + η_y - η_z) * Real.log ((l' : ℝ) / M_orig) : ℝ) : ℂ)) *
            ((scsBumpLog 7 (Real.log (w_geom / X_eval)) : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((2 * Real.pi * (ξ_D - μ) * u_geom : ℝ) : ℂ)) *
            ((q_geom : ℂ)⁻¹) *
            (if hc : (a * p.j * r₃).Coprime c ∧ c ≠ 0 then
              have : NeZero c := ⟨hc.2⟩
              kloostermanSum c (h₁' : ZMod c)
                ((↑(ZMod.unitOfCoprime (a * p.j * r₃) hc.1)⁻¹ : ZMod c) * ((ε : ZMod c) * ((k' * l' : ℕ) : ZMod c)))
            else 0)
        let termK_p : ℕ → (ℝ → ℂ) → (ℕ × ℕ × ℕ × ℕ) → ℝ → ℂ := fun k_base ibp_wt p_idx v' =>
          f_scalar * (r_pref * pref_noexp_fn p_idx) * ibp_wt v' *
            scsG0 (scsTOp^[k_base] W_t) sgn (c_lam * Real.sqrt v' * Real.exp (u_geom_fn p_idx)) *
            Complex.exp (Complex.I * ((sgn * 2 * (c_lam * Real.sqrt v') * Real.exp (u_geom_fn p_idx) : ℝ) : ℂ))
        let ibpD : ℝ → ℂ := scsIBPDv p.A B_r C_r p.Z₀ p.P γ_v sgn c_lam
        let ibpE : ℝ → ℂ := scsIBPEv p.A B_r C_r p.Z₀ p.P γ_v sgn c_lam
        have hv_L1_bd := hv_L1 (P := p.P) (γ := γ_v) hA_pos hBr_pos hCr_pos hZ₀_pos (show 0 < p.P by unfold ScsSmoothBoxParams.P; positivity) hsgn_abs hc_lam_pos
        have hWt_iter_sm : ∀ k_base ≤ 1,
            ContDiff ℝ ∞ (scsTOp^[k_base] W_t) ∧ ∀ t ∉ Set.Icc (1 / 96 : ℝ) 96, (scsTOp^[k_base] W_t) t = 0 :=
          fun k_base hk_b => by
            rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk_b with rfl | rfl
            · exact ⟨hWt_sm, hWt_supp⟩
            · exact scsTOp_smooth_and_supp hWt_sm hWt_supp
        have hK_cont_p : ∀ k_base ≤ 1, ∀ (ibp_wt : ℝ → ℂ), ContinuousOn ibp_wt (Set.Icc V_a V_b) →
            ∀ p_idx ∈ S_aklc, ContinuousOn (termK_p k_base ibp_wt p_idx) (Set.Icc V_a V_b) :=
          fun k_base hk_b ibp_wt h_ibp p_idx _ => by
            have hWk := hWt_iter_sm k_base hk_b
            have hg0_v : ContinuousOn (fun v' => scsG0 (scsTOp^[k_base] W_t) sgn
                (c_lam * Real.sqrt v' * Real.exp (u_geom_fn p_idx))) (Set.Icc V_a V_b) := by
              have heq : Set.EqOn (fun v' => scsG0 (scsTOp^[k_base] W_t) sgn (c_lam * Real.sqrt v' * Real.exp (u_geom_fn p_idx)))
                  (fun v' => scsG0 (scsTOp^[k_base] W_t) sgn (c_lam * Real.exp (u_geom_fn p_idx + (1 / 2) * Real.log v')))
                  (Set.Icc V_a V_b) := fun v' hv' => by
                have hv_pos : 0 < v' := lt_of_lt_of_le hVa_pos hv'.1
                refine congrArg (scsG0 (scsTOp^[k_base] W_t) sgn) ?_
                rw [Real.exp_add, show Real.exp ((1 / 2) * Real.log v') = Real.sqrt v' by
                  rw [mul_comm (1 / 2 : ℝ), ← Real.rpow_def_of_pos hv_pos, ← Real.sqrt_eq_rpow]]; ring
              refine ((scsG0_contDiff_u hWk.1 hWk.2 sgn c_lam).continuous.continuousOn.comp
                (continuousOn_const.add (continuousOn_const.mul
                  (Real.continuousOn_log.comp (continuousOn_id : ContinuousOn id (Set.Icc V_a V_b))
                    fun v' hv' => (lt_of_lt_of_le hVa_pos hv'.1).ne'))) fun _ _ => Set.mem_univ _).congr heq
            have hexp_v : ContinuousOn (fun v' => Complex.exp (Complex.I *
                ((sgn * 2 * (c_lam * Real.sqrt v') * Real.exp (u_geom_fn p_idx) : ℝ) : ℂ))) (Set.Icc V_a V_b) :=
              (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
                ((continuous_const.mul (continuous_const.mul Real.continuous_sqrt)).mul continuous_const)))).continuousOn
            exact ((continuousOn_const.mul h_ibp).mul hg0_v).mul hexp_v
        have hD_cont_p := hK_cont_p 0 (by omega) ibpD hv_L1_bd.1
        have hE_cont_p := hK_cont_p 1 le_rfl ibpE hv_L1_bd.2.1
        have hsum_ibp : (∑ p_idx ∈ S_aklc, g4_aklc p_idx (μ, η_y, η_z, ξ_D)) =
            (∫ v' in V_a..V_b, ∑ p_idx ∈ S_aklc, termK_p 0 ibpD p_idx v') +
            (∫ v' in V_a..V_b, ∑ p_idx ∈ S_aklc, termK_p 1 ibpE p_idx v') := by
          have hper : ∀ p_idx ∈ S_aklc, g4_aklc p_idx (μ, η_y, η_z, ξ_D) =
              (∫ v' in V_a..V_b, termK_p 0 ibpD p_idx v') + (∫ v' in V_a..V_b, termK_p 1 ibpE p_idx v') := fun p_idx hp => by
            dsimp only [g4_aklc, scsHighG4]
            have hexp_cancel : ((Real.exp (u_geom_fn p_idx) : ℝ) : ℂ) * ((Real.exp (-(u_geom_fn p_idx)) : ℝ) : ℂ) = 1 := by
              rw [← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one]
            have hpref_split : scsHighPrefK p rk rl d r_k r_l r₃ h₁' ε K_r L_r F_orig M_orig X_eval
                  f_wq f_ry f_rz f_D p_idx (μ, η_y, η_z, ξ_D) =
                (f_scalar * (r_pref * pref_noexp_fn p_idx)) * ((Real.exp (u_geom_fn p_idx) : ℝ) : ℂ) := by
              dsimp only [scsHighPrefK, scsHighKlVal, f_scalar, r_pref, pref_noexp_fn, u_geom_fn]; ring
            rw [scs_v_ibp_identity hA_pos hBr_pos hCr_pos hZ₀_pos (by unfold ScsSmoothBoxParams.P; positivity)
              hsgn_abs hc_lam_pos hWt_sm hWt_supp (u_geom_fn p_idx)]
            rw [← mul_assoc _ ((Real.exp (-(u_geom_fn p_idx)) : ℝ) : ℂ), hpref_split,
              mul_assoc (f_scalar * (r_pref * pref_noexp_fn p_idx)), hexp_cancel, mul_one,
              ← intervalIntegral.integral_const_mul]
            have hadd : (∫ v' in V_a..V_b, (f_scalar * (r_pref * pref_noexp_fn p_idx)) *
                ((scsIBPDv p.A B_r C_r p.Z₀ p.P γ_v sgn c_lam v' * scsG0 W_t sgn (c_lam * Real.sqrt v' * Real.exp (u_geom_fn p_idx)) +
                  scsIBPEv p.A B_r C_r p.Z₀ p.P γ_v sgn c_lam v' * scsG0 (scsTOp W_t) sgn (c_lam * Real.sqrt v' * Real.exp (u_geom_fn p_idx))) *
                  Complex.exp (Complex.I * ((sgn * 2 * (c_lam * Real.sqrt v') * Real.exp (u_geom_fn p_idx) : ℝ) : ℂ)))) =
                ∫ v' in V_a..V_b, termK_p 0 ibpD p_idx v' + termK_p 1 ibpE p_idx v' := by
              refine intervalIntegral.integral_congr fun v' _ => ?_
              dsimp only [termK_p, ibpD, ibpE]; simp only [Function.iterate_zero, id_eq, Function.iterate_one]; ring
            rw [hadd]
            exact intervalIntegral.integral_add ((hD_cont_p p_idx hp).intervalIntegrable_of_Icc hV_le)
              ((hE_cont_p p_idx hp).intervalIntegrable_of_Icc hV_le)
          rw [Finset.sum_congr rfl hper, Finset.sum_add_distrib,
            intervalIntegral_finset_sum_h S_aklc (fun p_idx hp => (hD_cont_p p_idx hp).intervalIntegrable_of_Icc hV_le),
            intervalIntegral_finset_sum_h S_aklc (fun p_idx hp => (hE_cont_p p_idx hp).intervalIntegrable_of_Icc hV_le)]
        have hμ_a : |μ| ≤ Ξ := abs_le.mpr hμ
        have hηy_a : |η_y| ≤ Ξ := abs_le.mpr hηy
        have hηz_a : |η_z| ≤ Ξ := abs_le.mpr hηz
        have hξD_a : |ξ_D| ≤ Ξ := abs_le.mpr hξD
        have hγv_bd : 1 + |γ_v| ≤ 5 * Ξ := by
          dsimp only [γ_v]
          have h1 := abs_add_le (η_y + η_z) (2 * ξ_D)
          have h2 := abs_add_le η_y η_z
          have h3 : |2 * ξ_D| = 2 * |ξ_D| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          linarith only [h1, h2, h3, hηy_a, hηz_a, hξD_a, hΞ_ge1]
        have hγt_bd : 1 + |γ_t| ≤ 14 * Ξ := by
          dsimp only [γ_t]
          have h1 : |2 * Real.pi * (η_y - η_z)| = 2 * Real.pi * |η_y - η_z| := by
            rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
          have h2 := abs_sub η_y η_z
          nlinarith only [h1, h2, hηy_a, hηz_a, Real.pi_lt_d2, hΞ_ge1, abs_nonneg (η_y - η_z)]
        have hθu_bd : |θ_u| ≤ 2 * Ξ := by
          dsimp only [θ_u]; have h1 := abs_sub ξ_D μ; linarith only [h1, hξD_a, hμ_a]
        have hθk_bd : 1 + |θ_k| ≤ 14 * Ξ := by
          dsimp only [θ_k]
          have h1 : |Real.pi * (μ - ξ_D - η_y + η_z)| = Real.pi * |μ - ξ_D - η_y + η_z| := by
            rw [abs_mul, abs_of_pos Real.pi_pos]
          have h2 : |μ - ξ_D - η_y + η_z| ≤ |μ| + |ξ_D| + |η_y| + |η_z| := by
            have ha := abs_add_le (μ - ξ_D - η_y) η_z
            have hb := abs_sub (μ - ξ_D) η_y
            have hc := abs_sub μ ξ_D
            linarith only [ha, hb, hc]
          nlinarith only [h1, h2, hμ_a, hξD_a, hηy_a, hηz_a, Real.pi_lt_d2, hΞ_ge1, abs_nonneg (μ - ξ_D - η_y + η_z)]
        have hθl_bd : 1 + |θ_l| ≤ 14 * Ξ := by
          dsimp only [θ_l]
          have h1 : |Real.pi * (μ - ξ_D + η_y - η_z)| = Real.pi * |μ - ξ_D + η_y - η_z| := by
            rw [abs_mul, abs_of_pos Real.pi_pos]
          have h2 : |μ - ξ_D + η_y - η_z| ≤ |μ| + |ξ_D| + |η_y| + |η_z| := by
            have ha := abs_sub (μ - ξ_D + η_y) η_z
            have hb := abs_add_le (μ - ξ_D) η_y
            have hc := abs_sub μ ξ_D
            linarith only [ha, hb, hc]
          nlinarith only [h1, h2, hμ_a, hξD_a, hηy_a, hηz_a, Real.pi_lt_d2, hΞ_ge1, abs_nonneg (μ - ξ_D + η_y - η_z)]
        have hBψ_ge1 : 1 ≤ 1 + 2 * Real.pi * (1 + |θ_u|) + |γ_t| := by
          nlinarith only [Real.pi_gt_three, abs_nonneg θ_u, abs_nonneg γ_t]
        have hBψ_33 : 1 + 2 * Real.pi * (1 + |θ_u|) + |γ_t| ≤ 33 * Ξ := by
          nlinarith only [hθu_bd, hγt_bd, Real.pi_lt_d2, hΞ_ge1, abs_nonneg θ_u]
        have hKΦ_bd : C_w * (1 + |θ_k|) ^ 4 ≤ C_w * 14 ^ 4 * x ^ (16 * δ₀) := by
          have h1 : (1 + |θ_k|) ^ 4 ≤ (14 * Ξ) ^ 4 := pow_le_pow_left₀ (by positivity) hθk_bd 4
          have h2 : (14 * Ξ) ^ 4 = 14 ^ 4 * x ^ (16 * δ₀) := by
            dsimp only [Ξ]; rw [mul_pow, ← Real.rpow_natCast (x ^ (4 * δ₀)) 4, ← Real.rpow_mul hx_pos.le]; ring_nf
          exact (mul_le_mul_of_nonneg_left (h1.trans_eq h2) hCw_pos.le).trans_eq (by ring)
        have hKW_bd : C_w * (1 + |θ_l|) ^ 4 ≤ C_w * 14 ^ 4 * x ^ (16 * δ₀) := by
          have h1 : (1 + |θ_l|) ^ 4 ≤ (14 * Ξ) ^ 4 := pow_le_pow_left₀ (by positivity) hθl_bd 4
          have h2 : (14 * Ξ) ^ 4 = 14 ^ 4 * x ^ (16 * δ₀) := by
            dsimp only [Ξ]; rw [mul_pow, ← Real.rpow_natCast (x ^ (4 * δ₀)) 4, ← Real.rpow_mul hx_pos.le]; ring_nf
          exact (mul_le_mul_of_nonneg_left (h1.trans_eq h2) hCw_pos.le).trans_eq (by ring)
        have hBψ_pow4 : (1 + 2 * Real.pi * (1 + |θ_u|) + |γ_t|) ^ 4 ≤ 33 ^ 4 * x ^ (16 * δ₀) := by
          have h1 : (1 + 2 * Real.pi * (1 + |θ_u|) + |γ_t|) ^ 4 ≤ (33 * Ξ) ^ 4 := pow_le_pow_left₀ (by positivity) hBψ_33 4
          exact h1.trans_eq (by dsimp only [Ξ]; rw [mul_pow, ← Real.rpow_natCast (x ^ (4 * δ₀)) 4, ← Real.rpow_mul hx_pos.le]; ring_nf)
        have hγt_sq : (1 + |γ_t|) ^ 2 ≤ 14 ^ 2 * x ^ (8 * δ₀) := by
          have h1 : (1 + |γ_t|) ^ 2 ≤ (14 * Ξ) ^ 2 := pow_le_pow_left₀ (by positivity) hγt_bd 2
          exact h1.trans_eq (by dsimp only [Ξ]; rw [mul_pow, ← Real.rpow_natCast (x ^ (4 * δ₀)) 2, ← Real.rpow_mul hx_pos.le]; ring_nf)
        let term_v : ℕ → ℝ → ℕ × ℕ × ℕ × ℕ → ℂ := fun k_base v' p_idx =>
          let a := p_idx.1; let k' := p_idx.2.1; let l' := p_idx.2.2.1; let c := p_idx.2.2.2
          let q' := d * r_k * r_l * r₃ * c
          let q_geom : ℝ := (c : ℝ) * Real.sqrt ((a * p.j * r₃ : ℕ) : ℝ)
          let w_geom : ℝ := 4 * Real.pi * Real.sqrt ((h₁' : ℝ) * ((k' * l' : ℕ) : ℝ)) / q_geom
          let u_geom : ℝ := (1 / 2 : ℝ) * Real.log (((d * r_k * k' : ℕ) : ℝ) / K_r) +
            (1 / 2 : ℝ) * Real.log (((d * r_l * l' : ℕ) : ℝ) / L_r) +
            (1 / 2 : ℝ) * Real.log (p.A / (a : ℝ)) - Real.log ((q' : ℝ) / p.Q₀)
          ((scsDyadW0 ((a : ℝ) / p.A) : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((Real.pi * (μ - ξ_D + η_y + η_z) * Real.log (p.A / (a : ℝ)) : ℝ) : ℂ)) *
            ((scsSubW rk (((d * r_k * k' : ℕ) : ℝ) / K_r) * ((k' : ℝ) / F_orig) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((Real.pi * (μ - ξ_D - η_y + η_z) * Real.log ((k' : ℝ) / F_orig) : ℝ) : ℂ)) *
            ((scsSubW rl (((d * r_l * l' : ℕ) : ℝ) / L_r) * ((l' : ℝ) / M_orig) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((Real.pi * (μ - ξ_D + η_y - η_z) * Real.log ((l' : ℝ) / M_orig) : ℝ) : ℂ)) *
            ((scsBumpLog 7 (Real.log (w_geom / X_eval)) : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((2 * Real.pi * (ξ_D - μ) * u_geom : ℝ) : ℂ)) *
            ((q_geom : ℂ)⁻¹) *
            (if hc : (a * p.j * r₃).Coprime c ∧ c ≠ 0 then
              have : NeZero c := ⟨hc.2⟩
              kloostermanSum c (h₁' : ZMod c)
                ((↑(ZMod.unitOfCoprime (a * p.j * r₃) hc.1)⁻¹ : ZMod c) * ((ε : ZMod c) * ((k' * l' : ℕ) : ZMod c)))
            else 0) *
            scsG0 (scsTOp^[k_base] W_t) sgn (c_lam * Real.sqrt v' * Real.exp u_geom) *
            Complex.exp (Complex.I * ((sgn * 2 * (c_lam * Real.sqrt v') * Real.exp u_geom : ℝ) : ℂ))
        have hcanon_v : ∀ (k_base : ℕ) (hk_b : k_base ≤ 1) (v' : ℝ) (hv' : v' ∈ Set.Icc V_a V_b),
            (Real.sqrt (p.A * (p.j : ℝ)) / (p.Q₀ * Real.sqrt (r₃ : ℝ))) *
              ‖∑ p_idx ∈ S_aklc, term_v k_base v' p_idx‖ ≤
              (F₀ ^ (3 / 2 : ℝ) / Real.sqrt (c_lam * Real.sqrt v')) * (1 / (p.B * p.C)) *
                ((10 ^ 46 * C_hi * M_g * C_w ^ 2 * C_ev * (1 + 1 / δ)) * ((1 : ℝ) / (d : ℝ)) *
                  x ^ ((8 : ℝ) / 9 + 96 * δ + 126 * δ₀)) := fun k_base hk_b v' hv' => by
          let lam_v : ℝ := -(sgn * 2 * c_lam * Real.sqrt v')
          have hv_rng := hv_lam_rng v' hv'
          have hlam_abs_eq : |lam_v| = 2 * (c_lam * Real.sqrt v') := by
            dsimp only [lam_v]
            rw [abs_neg, abs_mul, abs_mul, abs_mul, hsgn_abs, one_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
              abs_of_pos hc_lam_pos, abs_of_nonneg (Real.sqrt_nonneg _)]; ring
          have hBψ_le_lam : 1 + 2 * Real.pi * (1 + |θ_u|) + |γ_t| ≤ |lam_v| := by
            rw [hlam_abs_eq]
            have h60 : 33 * Ξ ≤ (2 / 3 : ℝ) * x ^ (5 * δ₀) := by
              have h1 : 33 * Ξ ≤ (2 / 3 : ℝ) * 60 * Ξ := by linarith only [hΞ_pos]
              have h2 : (2 / 3 : ℝ) * 60 * Ξ ≤ (2 / 3 : ℝ) * x ^ δ₀ * Ξ :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hxd0_60 (by norm_num)) hΞ_pos.le
              have h3 : (2 / 3 : ℝ) * x ^ δ₀ * Ξ = (2 / 3 : ℝ) * x ^ (5 * δ₀) := by
                dsimp only [Ξ]; rw [mul_assoc, ← Real.rpow_add hx_pos]; congr 2; ring
              exact h1.trans (h2.trans_eq h3)
            exact hBψ_33.trans (h60.trans hv_rng.2.2.2)
          let ψ_v : ℝ → ℂ := fun u => ((scsBumpLog 7 u : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((2 * Real.pi * θ_u * u : ℝ) : ℂ)) *
            scsG0 (scsTOp^[k_base] W_t) sgn ((c_lam * Real.sqrt v') * Real.exp u)
          let φ_v : ℝ → ℂ := fun u => ψ_v u * Complex.exp (Complex.I * ((-(lam_v * Real.exp u) : ℝ) : ℂ))
          have hψ_supp : Function.support ψ_v ⊆ Set.Icc (-8 : ℝ) 8 := fun u hu => by
            by_contra hnot; apply hu; dsimp only [ψ_v]
            rw [scsBumpLog_eq_zero_of_not_mem (by simpa only [show (-7 - 1 : ℝ) = -8 by norm_num, show (7 + 1 : ℝ) = 8 by norm_num] using hnot),
              Complex.ofReal_zero, zero_mul, zero_mul]
          have hψ_sm : ContDiff ℝ ∞ ψ_v := by
            have hWk := hWt_iter_sm k_base hk_b
            have hg_sm : ContDiff ℝ ∞ (fun u => scsG0 (scsTOp^[k_base] W_t) sgn ((c_lam * Real.sqrt v') * Real.exp u)) :=
              scsG0_contDiff_u hWk.1 hWk.2 sgn (c_lam * Real.sqrt v')
            exact ((Complex.ofRealCLM.contDiff.comp (scsBumpLog_contDiff 7)).mul
              ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id))).cexp)).mul hg_sm
          have hψ_bd : ∀ k₀ ≤ 2 * m, ∀ u ∈ Set.Icc (-8 : ℝ) 8,
              ‖iteratedDeriv k₀ ψ_v u‖ ≤ ((M_g / Real.sqrt (c_lam * Real.sqrt v')) * (1 + |γ_t|) ^ (k_base + 1)) *
                (1 + 2 * Real.pi * (1 + |θ_u|) + |γ_t|) ^ k₀ := fun k₀ hk₀ u hu =>
            hMg_bd k₀ k_base hk₀ hk_b hT0_lo6 hT0_hi6 hsgn_abs hv_rng.1 rfl u hu
          have hsum_eq_canon : (∑ p_idx ∈ S_aklc, term_v k_base v' p_idx) =
              scsCanonBilin A_filt (p.j * r₃) 1 h₁' (-1) X_eval Φ W F' M' W_a φ_v := by
            dsimp only [S_aklc, scsCanonBilin]
            simp_rw [Finset.sum_product]
            refine Finset.sum_congr rfl fun a ha => ?_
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
            have hper_kl : ∀ k' ∈ K_filt, ∀ l' ∈ L_filt,
                (∑ c ∈ C_win (d * r_k * r_l * r₃), term_v k_base v' (a, k', l', c)) =
                W_a a * (Φ (k' : ℝ) * W (l' : ℝ) *
                  BilateralLocal.geom (a * (p.j * r₃)) 1 (-1) (fun w => φ_v (Real.log (w / X_eval))) h₁' (k' * l')) := by
              intro k' hk' l' hl'
              dsimp only [term_v]
              have ha_mem := hA_lo_props.2.2.2 a (Finset.mem_filter.mp ha).1
              have ha_dy : (a : ℝ) / p.A ∈ Set.Icc (1 / 2 : ℝ) 2 :=
                ⟨(le_div_iff₀ hA_pos).mpr (by linarith only [ha_mem.2.2.2.2.1]),
                 (div_le_iff₀ hA_pos).mpr (by linarith only [ha_mem.2.2.2.2.2])⟩
              have hk'1 : 1 ≤ k' := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk').1).1
              have hl'1 : 1 ≤ l' := (Finset.mem_Icc.mp (Finset.mem_filter.mp hl').1).1
              have hk_dy : ((d * r_k * k' : ℕ) : ℝ) / K_r ∈ Set.Icc (3 / 4 : ℝ) (4 / 3) := by
                by_contra hnot; exact (Finset.mem_filter.mp hk').2 (scsSubW_zero_of_not_mem rk hnot)
              have hl_dy : ((d * r_l * l' : ℕ) : ℝ) / L_r ∈ Set.Icc (3 / 4 : ℝ) (4 / 3) := by
                by_contra hnot; exact (Finset.mem_filter.mp hl').2 (scsSubW_zero_of_not_mem rl hnot)
              have htsum_win : BilateralLocal.geom (a * (p.j * r₃)) 1 (-1) (fun w => φ_v (Real.log (w / X_eval))) h₁' (k' * l') =
                  ∑ c ∈ C_win (d * r_k * r_l * r₃),
                    BilateralLocal.geomTerm (a * (p.j * r₃)) 1 c (-1) (fun w => φ_v (Real.log (w / X_eval))) h₁' (k' * l') := by
                unfold BilateralLocal.geom
                refine tsum_eq_sum fun c hc_not => ?_
                unfold BilateralLocal.geomTerm
                by_cases hc_cop : (a * (p.j * r₃)).Coprime (1 * c) ∧ 1 * c ≠ 0
                · rw [dif_pos hc_cop]
                  have hc1 : 1 ≤ c := by omega
                  have hbump0 : scsBumpLog 7 (Real.log (4 * Real.pi * Real.sqrt ((h₁' : ℝ) * ((k' * l' : ℕ) : ℝ)) /
                      (((1 * c : ℕ) : ℝ) * Real.sqrt ((a * (p.j * r₃) : ℕ) : ℝ)) / X_eval)) = 0 :=
                    scsHigh_bump_vanish_Cwin p d r_k r_l r₃ Q_hi a k' l' c K_r L_r hA_pos hj_pos hQ₀_pos hKr_pos hLr_pos
                      hh₁_pos_nat hd_pos hrk_pos hrl_pos hr₃_pos ha_mem.2.2.1 hk'1 hl'1 hc1 hrkl3_dvd ha_dy hk_dy hl_dy
                      (by dsimp only [Q_hi]; omega) hc_not
                  dsimp only [φ_v, ψ_v]
                  simp only [hbump0, Complex.ofReal_zero, zero_mul, zero_div]
                · rw [dif_neg hc_cop]
              rw [htsum_win, Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun c hc => ?_
              dsimp only [BilateralLocal.geomTerm]
              have hcop_eq : ((a * p.j * r₃).Coprime c ∧ c ≠ 0) ↔ ((a * (p.j * r₃)).Coprime (1 * c) ∧ 1 * c ≠ 0) := by
                simp only [one_mul, Nat.mul_assoc]
              by_cases hcop : (a * p.j * r₃).Coprime c ∧ c ≠ 0
              · rw [dif_pos hcop, dif_pos (hcop_eq.mp hcop)]
                obtain ⟨_, hu_log, _⟩ := hkl_eq_rv a k' l' c ha hk' hl' hc
                have hk_r : (((d * r_k * k' : ℕ) : ℝ) / K_r) = (k' : ℝ) / F_orig := by
                  dsimp only [F_orig]; push_cast; field_simp [hKr_pos.ne', (by positivity : (d : ℝ) ≠ 0), (by positivity : (r_k : ℝ) ≠ 0)]
                have hl_r : (((d * r_l * l' : ℕ) : ℝ) / L_r) = (l' : ℝ) / M_orig := by
                  dsimp only [M_orig]; push_cast; field_simp [hLr_pos.ne', (by positivity : (d : ℝ) ≠ 0), (by positivity : (r_l : ℝ) ≠ 0)]
                have hΦ_val : Φ (k' : ℝ) = ((scsSubW rk (((d * r_k * k' : ℕ) : ℝ) / K_r) *
                      ((k' : ℝ) / F_orig) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
                    Complex.exp (Complex.I * ((Real.pi * (μ - ξ_D - η_y + η_z) * Real.log ((k' : ℝ) / F_orig) : ℝ) : ℂ)) := by
                  dsimp only [Φ, scsSubOscW, θ_k]
                  rw [hk_r, Complex.exp_add]
                  rw [show (-1 / 2 : ℂ) * (Real.log ((k' : ℝ) / F_orig) : ℂ) =
                      (((-(1 / 2 : ℝ)) * Real.log ((k' : ℝ) / F_orig) : ℝ) : ℂ) by push_cast; ring,
                    ← Complex.ofReal_exp, mul_comm (-(1 / 2 : ℝ)) (Real.log _),
                    ← Real.rpow_def_of_pos (div_pos (Nat.cast_pos.mpr hk'1) (by linarith only [hF_orig_ge]))]
                  push_cast; ring
                have hW_val : W (l' : ℝ) = ((scsSubW rl (((d * r_l * l' : ℕ) : ℝ) / L_r) *
                      ((l' : ℝ) / M_orig) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
                    Complex.exp (Complex.I * ((Real.pi * (μ - ξ_D + η_y - η_z) * Real.log ((l' : ℝ) / M_orig) : ℝ) : ℂ)) := by
                  dsimp only [W, scsSubOscW, θ_l]
                  rw [hl_r, Complex.exp_add]
                  rw [show (-1 / 2 : ℂ) * (Real.log ((l' : ℝ) / M_orig) : ℂ) =
                      (((-(1 / 2 : ℝ)) * Real.log ((l' : ℝ) / M_orig) : ℝ) : ℂ) by push_cast; ring,
                    ← Complex.ofReal_exp, mul_comm (-(1 / 2 : ℝ)) (Real.log _),
                    ← Real.rpow_def_of_pos (div_pos (Nat.cast_pos.mpr hl'1) (by linarith only [hM_orig_ge]))]
                  push_cast; ring
                have hWa_val : W_a a = ((scsDyadW0 ((a : ℝ) / p.A) : ℝ) : ℂ) *
                    Complex.exp (Complex.I * ((Real.pi * (μ - ξ_D + η_y + η_z) * Real.log (p.A / (a : ℝ)) : ℝ) : ℂ)) := by
                  dsimp only [W_a, θ_a]
                  have ha_p : 0 < (a : ℝ) / p.A := div_pos (by exact_mod_cast (hA_lo_props.2.2.2 a (Finset.mem_filter.mp ha).1).2.2.1) hA_pos
                  rw [show (a : ℝ) / p.A = (p.A / (a : ℝ))⁻¹ by rw [inv_div], Real.log_inv]
                  congr 2; push_cast; ring
                have hrew_arg : 4 * Real.pi * Real.sqrt ((h₁' : ℝ) * ((k' * l' : ℕ) : ℝ)) /
                      (((1 * c : ℕ) : ℝ) * Real.sqrt ((a * (p.j * r₃) : ℕ) : ℝ)) / X_eval =
                    4 * Real.pi * Real.sqrt ((h₁' : ℝ) * ((k' * l' : ℕ) : ℝ)) /
                      ((c : ℝ) * Real.sqrt ((a * p.j * r₃ : ℕ) : ℝ)) / X_eval := by simp only [one_mul, Nat.mul_assoc]
                let u_g : ℝ := (1 / 2 : ℝ) * Real.log (((d * r_k * k' : ℕ) : ℝ) / K_r) +
                  (1 / 2 : ℝ) * Real.log (((d * r_l * l' : ℕ) : ℝ) / L_r) +
                  (1 / 2 : ℝ) * Real.log (p.A / (a : ℝ)) - Real.log (((d * r_k * r_l * r₃ * c : ℕ) : ℝ) / p.Q₀)
                have hφ_val : φ_v (Real.log (4 * Real.pi * Real.sqrt ((h₁' : ℝ) * ((k' * l' : ℕ) : ℝ)) /
                      (((1 * c : ℕ) : ℝ) * Real.sqrt ((a * (p.j * r₃) : ℕ) : ℝ)) / X_eval)) =
                    ((scsBumpLog 7 (Real.log (4 * Real.pi * Real.sqrt ((h₁' : ℝ) * ((k' * l' : ℕ) : ℝ)) /
                      ((c : ℝ) * Real.sqrt ((a * p.j * r₃ : ℕ) : ℝ)) / X_eval)) : ℝ) : ℂ) *
                    Complex.exp (Complex.I * ((2 * Real.pi * (ξ_D - μ) * u_g : ℝ) : ℂ)) *
                    scsG0 (scsTOp^[k_base] W_t) sgn (c_lam * Real.sqrt v' * Real.exp u_g) *
                    Complex.exp (Complex.I * ((sgn * 2 * (c_lam * Real.sqrt v') * Real.exp u_g : ℝ) : ℂ)) := by
                  dsimp only [φ_v, ψ_v, θ_u, u_g]
                  rw [hrew_arg, hu_log]
                  have hlam_neg : ∀ u : ℝ, -(lam_v * Real.exp u) = sgn * 2 * (c_lam * Real.sqrt v') * Real.exp u := fun u => by
                    dsimp only [lam_v]; ring
                  rw [hlam_neg]
                have hkl_aux : ∀ (m a' : ℕ) (hm : m = c) (ha' : a' = a * p.j * r₃)
                    [NeZero m] (hmc : a'.Coprime m),
                    kloostermanSum m (h₁' : ZMod m)
                      ((↑(ZMod.unitOfCoprime a' hmc)⁻¹ : ZMod m) * (((-1 : ℤ) : ZMod m) * ((k' * l' : ℕ) : ZMod m))) =
                    have : NeZero c := ⟨hcop.2⟩
                    kloostermanSum c (h₁' : ZMod c)
                      ((↑(ZMod.unitOfCoprime (a * p.j * r₃) hcop.1)⁻¹ : ZMod c) * ((ε : ZMod c) * ((k' * l' : ℕ) : ZMod c))) := by
                  intro m a' hm ha' _ hmc; subst hm; subst ha'
                  rw [hε_eq]
                have : NeZero (1 * c) := ⟨by have := hcop.2; omega⟩
                have hkl_zmod := hkl_aux (1 * c) (a * (p.j * r₃)) (one_mul c) (Nat.mul_assoc _ _ _).symm (hcop_eq.mp hcop).1
                have hq_geom_eq : ∀ z : ℂ, z / ((((1 * c : ℕ) : ℝ) * Real.sqrt ((a * (p.j * r₃) : ℕ) : ℝ) : ℝ) : ℂ) =
                    z * (((c : ℝ) * Real.sqrt ((a * p.j * r₃ : ℕ) : ℝ)) : ℂ)⁻¹ := fun z => by
                  rw [one_mul, Nat.mul_assoc, div_eq_mul_inv, Complex.ofReal_mul]
                rw [hWa_val, hΦ_val, hW_val, hφ_val, hq_geom_eq, hkl_zmod]
                dsimp only [u_g]; push_cast; ring
              · rw [dif_neg hcop, dif_neg (fun h => hcop (hcop_eq.mpr h))]
                simp only [zero_mul, mul_zero]
            have hsum_kl : (∑ k' ∈ K_filt, ∑ l' ∈ L_filt, ∑ c ∈ C_win (d * r_k * r_l * r₃),
                  term_v k_base v' (a, k', l', c)) =
                W_a a * ∑ k' ∈ Finset.Icc 1 ⌊2 * F'⌋₊, ∑ l' ∈ Finset.Icc 1 ⌊2 * M'⌋₊,
                  Φ (k' : ℝ) * W (l' : ℝ) *
                    BilateralLocal.geom (a * (p.j * r₃)) 1 (-1) (fun w => φ_v (Real.log (w / X_eval))) h₁' (k' * l') := by
              rw [Finset.sum_congr rfl fun k' hk' => Finset.sum_congr rfl fun l' hl' => hper_kl k' hk' l' hl']
              simp_rw [← Finset.mul_sum]
              rw [hK_rew]
              congr 1; refine Finset.sum_congr rfl fun k' _ => Finset.sum_congr rfl fun l' _ => ?_
              by_cases hk0 : scsSubW rk (((d * r_k * k' : ℕ) : ℝ) / K_r) = 0
              · have hΦ0 : Φ (k' : ℝ) = 0 := by
                  dsimp only [Φ, scsSubOscW]
                  have hk_r : (k' : ℝ) / F_orig = ((d * r_k * k' : ℕ) : ℝ) / K_r := by
                    dsimp only [F_orig]; push_cast; field_simp [hKr_pos.ne', (by positivity : (d : ℝ) ≠ 0), (by positivity : (r_k : ℝ) ≠ 0)]
                  rw [hk_r, hk0, Complex.ofReal_zero, zero_mul]
                simp only [hk0, ne_eq, not_true_eq_false, false_and, ↓reduceIte, hΦ0, zero_mul]
              · by_cases hl0 : scsSubW rl (((d * r_l * l' : ℕ) : ℝ) / L_r) = 0
                · have hW0 : W (l' : ℝ) = 0 := by
                    dsimp only [W, scsSubOscW]
                    have hl_r : (l' : ℝ) / M_orig = ((d * r_l * l' : ℕ) : ℝ) / L_r := by
                      dsimp only [M_orig]; push_cast; field_simp [hLr_pos.ne', (by positivity : (d : ℝ) ≠ 0), (by positivity : (r_l : ℝ) ≠ 0)]
                    rw [hl_r, hl0, Complex.ofReal_zero, zero_mul]
                  simp only [hl0, ne_eq, not_true_eq_false, and_false, ↓reduceIte, hW0, mul_zero, zero_mul]
                · simp only [hk0, hl0, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
            have hΦ_s : ∀ t ∉ Set.Icc (F' / 2) (2 * F'), Φ t = 0 := (hw rk hF_orig_ge).2.1
            have hW_s : ∀ t ∉ Set.Icc (M' / 2) (2 * M'), W t = 0 := (hw rl hM_orig_ge).2.1
            rw [hsum_kl, scs_prodCoeff_sum_eq hF'_ge1 hM'_ge1 hΦ_s hW_s]
          have hΦ_pr := hw rk (θ := θ_k) hF_orig_ge
          have hW_pr := hw rl (θ := θ_l) hM_orig_ge
          have hcanon := hhi (A_set := A_filt) (m₀ := p.j * r₃) (h₁ := h₁') (A_lo := A_lo)
            (X := X_eval) (M_wa := 1) (M_ψ := (M_g / Real.sqrt (c_lam * Real.sqrt v')) * (1 + |γ_t|) ^ (k_base + 1))
            (B_ψ := 1 + 2 * Real.pi * (1 + |θ_u|) + |γ_t|) (lam := lam_v)
            (F := F') (M := M') (KΦ := C_w * (1 + |θ_k|) ^ 4) (KW := C_w * (1 + |θ_l|) ^ 4)
            (Φ := Φ) (W := W) (ψ := ψ_v) (W_a := W_a)
            (Nat.mul_pos p.hj_pos hr₃_pos) hh₁'_pos_nat hA_lo_ge1 hX_eval_pos hX_eval_le
            zero_le_one (by positivity) hBψ_ge1 hBψ_le_lam hF'_ge1 hM'_ge1 (by positivity) (by positivity)
            (fun a ha => let h := hA_lo_props.2.2.2 a (Finset.mem_filter.mp ha).1; ⟨h.1, h.2.1⟩)
            (fun a _ => by
              dsimp only [W_a]; rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one,
                Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (scsDyadW0_nonneg _)]
              exact scsDyadW0_le_one _)
            hΦ_pr.1 hΦ_pr.2.1 hΦ_pr.2.2 hW_pr.1 hW_pr.2.1 hW_pr.2.2 hψ_sm hψ_supp hψ_bd
          have hlam_pow : |lam_v| ^ (4 * δ) ≤ 64 * x ^ (4 * δ) := by
            have h1 : |lam_v| ≤ 64 * x := by
              rw [hlam_abs_eq]
              have hF_x : F₀_eff ≤ x := hF₀eff_hi.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hδ₀_le]) |>.trans_eq (Real.rpow_one x))
              exact hv_rng.2.2.1.trans (mul_le_mul_of_nonneg_left hF_x (by norm_num))
            have h64 : (64 : ℝ) ^ (4 * δ) ≤ 64 :=
              (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hδ10])).trans_eq (Real.rpow_one 64)
            calc |lam_v| ^ (4 * δ) ≤ (64 * x) ^ (4 * δ) := Real.rpow_le_rpow (abs_nonneg _) h1 (by positivity)
              _ = (64 : ℝ) ^ (4 * δ) * x ^ (4 * δ) := Real.mul_rpow (by norm_num) hx_pos.le
              _ ≤ 64 * x ^ (4 * δ) := mul_le_mul_of_nonneg_right h64 (by positivity)
          have hlam_r : F₀_eff / 64 ≤ |lam_v| ∧ |lam_v| ≤ 64 * F₀_eff := by
            rw [hlam_abs_eq]; exact ⟨hv_rng.2.1, hv_rng.2.2.1⟩
          have hmon := hmin_mono lam_v hlam_r.1 hlam_r.2
          have hγt_k : (1 + |γ_t|) ^ (k_base + 1) ≤ 14 ^ 2 * x ^ (8 * δ₀) := by
            have h1 : (1 + |γ_t|) ^ (k_base + 1) ≤ (1 + |γ_t|) ^ 2 :=
              pow_le_pow_right₀ (by linarith only [abs_nonneg γ_t]) (by omega)
            exact h1.trans hγt_sq
          let P_bd : ℝ := (10 ^ 46 * C_hi * M_g * C_w ^ 2 * (1 + 1 / δ)) / (64 ^ 4 * 4) /
            Real.sqrt (c_lam * Real.sqrt v') * x ^ (76 * δ + 66 * δ₀)
          let p_n : ℝ := Real.sqrt (p.A * (p.j : ℝ)) / (p.Q₀ * Real.sqrt (r₃ : ℝ))
          let E_bd : ℝ := C_ev * x ^ ((8 : ℝ) / 9 + 20 * δ + 60 * δ₀)
          have hpref_fact : C_hi * 1 * ((M_g / Real.sqrt (c_lam * Real.sqrt v')) * (1 + |γ_t|) ^ (k_base + 1)) *
              (C_w * (1 + |θ_k|) ^ 4) * (C_w * (1 + |θ_l|) ^ 4) * (1 + |Real.log X_eval|) *
              (1 + 2 * Real.pi * (1 + |θ_u|) + |γ_t|) ^ 4 * |lam_v| ^ (4 * δ) *
              (max 16 (((A_lo * (p.j * r₃) : ℕ) : ℝ) * F' * M')) ^ (24 * δ) ≤ P_bd := by
            have hxp : x ^ (8 * δ₀) * x ^ (16 * δ₀) * x ^ (16 * δ₀) * x ^ δ * x ^ (16 * δ₀) * x ^ (4 * δ) * x ^ (70 * δ) ≤
                x ^ (76 * δ + 66 * δ₀) := by
              rw [← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos,
                ← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]
              exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hδ.le, hδ₀.le])
            have hnum : (14 ^ 2 * 14 ^ 4 * 14 ^ 4 * 2 * 33 ^ 4 * 64 * 10 ^ 18 : ℝ) ≤ 10 ^ 46 / (64 ^ 4 * 4) := by norm_num
            have hbig : C_hi * 1 * ((M_g / Real.sqrt (c_lam * Real.sqrt v')) * (14 ^ 2 * x ^ (8 * δ₀))) *
                (C_w * 14 ^ 4 * x ^ (16 * δ₀)) * (C_w * 14 ^ 4 * x ^ (16 * δ₀)) * (2 * (1 + 1 / δ) * x ^ δ) *
                (33 ^ 4 * x ^ (16 * δ₀)) * (64 * x ^ (4 * δ)) * (10 ^ 18 * x ^ (70 * δ)) ≤ P_bd := by
              calc _ = ((14 ^ 2 * 14 ^ 4 * 14 ^ 4 * 2 * 33 ^ 4 * 64 * 10 ^ 18 : ℝ) *
                    (C_hi * M_g * C_w ^ 2 * (1 + 1 / δ) / Real.sqrt (c_lam * Real.sqrt v'))) *
                    (x ^ (8 * δ₀) * x ^ (16 * δ₀) * x ^ (16 * δ₀) * x ^ δ * x ^ (16 * δ₀) * x ^ (4 * δ) * x ^ (70 * δ)) := by ring
                _ ≤ ((10 ^ 46 / (64 ^ 4 * 4)) * (C_hi * M_g * C_w ^ 2 * (1 + 1 / δ) / Real.sqrt (c_lam * Real.sqrt v'))) *
                    x ^ (76 * δ + 66 * δ₀) :=
                    mul_le_mul (mul_le_mul_of_nonneg_right hnum (by positivity)) hxp (by positivity) (by positivity)
                _ = P_bd := by dsimp only [P_bd]; ring
            refine le_trans ?_ hbig
            refine mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul
              (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hγt_k (by positivity)) (by positivity))
              hKΦ_bd (by positivity) (by positivity)) hKW_bd (by positivity) (by positivity))
              hlogX_bd (by positivity) (by positivity)) hBψ_pow4 (by positivity) (by positivity))
              hlam_pow (by positivity) (by positivity)) hTaux_le (by positivity) (by positivity)
          rw [hsum_eq_canon]
          have hcomb : ∀ {c_n P_v M_v M_eff : ℝ}, 0 ≤ c_n → 0 < P_v → c_n ≤ P_v * M_v →
              (1 / Real.sqrt (r₃ : ℝ)) * M_v ≤ 64 ^ 4 * (1 / (d : ℝ)) * M_eff →
              (Real.sqrt (p.A * (p.j : ℝ)) / p.Q₀ * p.B * p.C / F₀_eff ^ ((3 : ℝ) / 2)) * M_eff ≤ E_bd →
              P_v ≤ P_bd →
              p_n * c_n ≤ (F₀ ^ (3 / 2 : ℝ) / Real.sqrt (c_lam * Real.sqrt v')) * (1 / (p.B * p.C)) *
                ((10 ^ 46 * C_hi * M_g * C_w ^ 2 * C_ev * (1 + 1 / δ)) * ((1 : ℝ) / (d : ℝ)) *
                  x ^ ((8 : ℝ) / 9 + 96 * δ + 126 * δ₀)) := fun {c_n P_v M_v M_eff} hc_nn hPv_pos hc_bd hm_bd he_bd hp_bd => by
            have hF0_eff_eq : F₀_eff ^ ((3 : ℝ) / 2) ≤ 4 * F₀ ^ ((3 : ℝ) / 2) := by
              have h1 : (2 : ℝ) ^ ((3 : ℝ) / 2) ≤ 4 := by
                have : (2 : ℝ) ^ ((3 : ℝ) / 2) ≤ (2 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
                linarith only [this, show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num]
              calc F₀_eff ^ ((3 : ℝ) / 2) = (2 * F₀) ^ ((3 : ℝ) / 2) := rfl
                _ = (2 : ℝ) ^ ((3 : ℝ) / 2) * F₀ ^ ((3 : ℝ) / 2) := Real.mul_rpow zero_le_two hF₀_pos.le
                _ ≤ 4 * F₀ ^ ((3 : ℝ) / 2) := mul_le_mul_of_nonneg_right h1 (by positivity)
            have hMv_nn : 0 ≤ M_v := (mul_nonneg_iff_of_pos_left hPv_pos).mp (hc_nn.trans hc_bd)
            have hMeff_nn : 0 ≤ M_eff := (mul_nonneg_iff_of_pos_left (by positivity : 0 < 64 ^ 4 * (1 / (d : ℝ)))).mp
              ((mul_nonneg (by positivity) hMv_nn).trans hm_bd)
            have h1 : p_n * M_v ≤ 64 ^ 4 * 4 * F₀ ^ (3 / 2 : ℝ) * (1 / (p.B * p.C)) * ((1 : ℝ) / (d : ℝ)) * E_bd := by
              calc p_n * M_v = (Real.sqrt (p.A * (p.j : ℝ)) / p.Q₀) * ((1 / Real.sqrt (r₃ : ℝ)) * M_v) := by dsimp only [p_n]; ring
                _ ≤ (Real.sqrt (p.A * (p.j : ℝ)) / p.Q₀) * (64 ^ 4 * (1 / (d : ℝ)) * M_eff) :=
                    mul_le_mul_of_nonneg_left hm_bd (by positivity)
                _ = 64 ^ 4 * F₀_eff ^ ((3 : ℝ) / 2) / (p.B * p.C) * ((1 : ℝ) / (d : ℝ)) *
                      ((Real.sqrt (p.A * (p.j : ℝ)) / p.Q₀ * p.B * p.C / F₀_eff ^ ((3 : ℝ) / 2)) * M_eff) := by
                    field_simp [hB_pos.ne', hC_pos.ne', (by dsimp only [F₀_eff]; positivity : F₀_eff ≠ 0)]
                _ ≤ 64 ^ 4 * (4 * F₀ ^ ((3 : ℝ) / 2)) / (p.B * p.C) * ((1 : ℝ) / (d : ℝ)) * E_bd :=
                    mul_le_mul (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
                      (mul_le_mul_of_nonneg_left hF0_eff_eq (by positivity)) (by positivity)) (by positivity))
                      he_bd (mul_nonneg (by positivity) hMeff_nn) (by positivity)
                _ = _ := by ring
            have hxp : x ^ (76 * δ + 66 * δ₀) * x ^ ((8 : ℝ) / 9 + 20 * δ + 60 * δ₀) =
                x ^ ((8 : ℝ) / 9 + 96 * δ + 126 * δ₀) := by rw [← Real.rpow_add hx_pos]; congr 1; ring
            calc p_n * c_n ≤ p_n * (P_v * M_v) := mul_le_mul_of_nonneg_left hc_bd (by positivity)
              _ = P_v * (p_n * M_v) := by ring
              _ ≤ P_bd * (64 ^ 4 * 4 * F₀ ^ (3 / 2 : ℝ) * (1 / (p.B * p.C)) * ((1 : ℝ) / (d : ℝ)) * E_bd) :=
                  mul_le_mul hp_bd h1 (mul_nonneg (by positivity) hMv_nn) (by positivity)
              _ = (F₀ ^ (3 / 2 : ℝ) / Real.sqrt (c_lam * Real.sqrt v')) * (1 / (p.B * p.C)) *
                    ((10 ^ 46 * C_hi * M_g * C_w ^ 2 * C_ev * (1 + 1 / δ)) * ((1 : ℝ) / (d : ℝ)) *
                      (x ^ (76 * δ + 66 * δ₀) * x ^ ((8 : ℝ) / 9 + 20 * δ + 60 * δ₀))) := by
                  dsimp only [P_bd, E_bd]; ring
              _ = _ := by rw [hxp]
          exact hcomb (norm_nonneg _) (by
            have hcw : 0 < C_w := hCw_pos
            have hcv : 0 < c_lam * Real.sqrt v' := hv_rng.1
            have hlam_pos : 0 < |lam_v| := lt_of_lt_of_le (by positivity) hBψ_le_lam
            positivity) hcanon hmon hBpa_eval hpref_fact
        have hsum_D_cont : ContinuousOn (fun v' => ∑ p_idx ∈ S_aklc, termK_p 0 ibpD p_idx v') (Set.Icc V_a V_b) :=
          scsHigh_continuousOn_finset_sum S_aklc hD_cont_p
        have hsum_E_cont : ContinuousOn (fun v' => ∑ p_idx ∈ S_aklc, termK_p 1 ibpE p_idx v') (Set.Icc V_a V_b) :=
          scsHigh_continuousOn_finset_sum S_aklc hE_cont_p
        have h_c_lam_v : ∀ v' ∈ Set.Icc V_a V_b,
            (F₀ ^ (3 / 2 : ℝ) / Real.sqrt (c_lam * Real.sqrt v')) * (1 / (c_lam * Real.sqrt (B_r * C_r))) ≤ 8 := fun v' hv' => by
          have hv_rng := hv_lam_rng v' hv'
          have hlo1 : F₀ / 64 ≤ c_lam * Real.sqrt v' := by
            have : F₀_eff / 64 ≤ 2 * (c_lam * Real.sqrt v') := hv_rng.2.1
            dsimp only [F₀_eff] at this; linarith only [this]
          have hsq1 : Real.sqrt F₀ / 8 ≤ Real.sqrt (c_lam * Real.sqrt v') := by
            calc Real.sqrt F₀ / 8 = Real.sqrt (F₀ / 64) := by
                  rw [Real.sqrt_div hF₀_pos.le, show Real.sqrt 64 = 8 by rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
              _ ≤ Real.sqrt (c_lam * Real.sqrt v') := Real.sqrt_le_sqrt hlo1
          have hinv1 : (Real.sqrt (c_lam * Real.sqrt v'))⁻¹ ≤ 8 / Real.sqrt F₀ := by
            calc (Real.sqrt (c_lam * Real.sqrt v'))⁻¹ ≤ (Real.sqrt F₀ / 8)⁻¹ := inv_anti₀ (by positivity) hsq1
              _ = 8 / Real.sqrt F₀ := by rw [inv_div]
          have hinv2 : (c_lam * Real.sqrt (B_r * C_r))⁻¹ ≤ 1 / F₀ := by
            rw [one_div]; exact inv_anti₀ hF₀_pos hclam_lo
          have hF32 : F₀ ^ (3 / 2 : ℝ) = F₀ * Real.sqrt F₀ := by
            rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hF₀_pos, Real.rpow_one, Real.sqrt_eq_rpow]
          calc (F₀ ^ (3 / 2 : ℝ) / Real.sqrt (c_lam * Real.sqrt v')) * (1 / (c_lam * Real.sqrt (B_r * C_r)))
              = (F₀ * Real.sqrt F₀) * (Real.sqrt (c_lam * Real.sqrt v'))⁻¹ * (c_lam * Real.sqrt (B_r * C_r))⁻¹ := by
                rw [hF32]; ring
            _ ≤ (F₀ * Real.sqrt F₀) * (8 / Real.sqrt F₀) * (1 / F₀) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hinv1 (by positivity)) hinv2 (by positivity) (by positivity)
            _ = 8 := by field_simp [hF₀_pos.ne', (Real.sqrt_pos.mpr hF₀_pos).ne']
        have hBCr_le : B_r * C_r ≤ 3 * (p.B * p.C) := by
          dsimp only [B_r, C_r]
          have h1 : scsSubCenter ry * scsSubCenter rz ≤ 3 := by
            have := mul_le_mul (scsSubCenter_le ry) (scsSubCenter_le rz) (scsSubCenter_pos rz).le (by norm_num)
            linarith only [this]
          calc (scsSubCenter ry * p.B) * (scsSubCenter rz * p.C) = (scsSubCenter ry * scsSubCenter rz) * (p.B * p.C) := by ring
            _ ≤ 3 * (p.B * p.C) := mul_le_mul_of_nonneg_right h1 (by positivity)
        have h_termK_int : ∀ (k_base : ℕ) (hk_b : k_base ≤ 1) (ibp_wt : ℝ → ℂ) (c_fac : ℝ),
            ContinuousOn (fun v' => ∑ p_idx ∈ S_aklc, termK_p k_base ibp_wt p_idx v') (Set.Icc V_a V_b) →
            ContinuousOn ibp_wt (Set.Icc V_a V_b) →
            0 ≤ c_fac →
            (∫ v' in V_a..V_b, ‖ibp_wt v'‖) ≤ C_v * c_fac * (B_r * C_r) / (c_lam * Real.sqrt (B_r * C_r)) →
            ‖∫ v' in V_a..V_b, ∑ p_idx ∈ S_aklc, termK_p k_base ibp_wt p_idx v'‖ ≤
              ‖f_scalar‖ * (c_fac * C_v * 24 * 10 ^ 46 * C_hi * M_g * C_w ^ 2 * C_ev * (1 + 1 / δ) *
                ((1 : ℝ) / (d : ℝ)) * x ^ ((8 : ℝ) / 9 + 96 * δ + 126 * δ₀)) :=
          fun k_base hk_b ibp_wt c_fac hsum_c hwt_c hc_nn hwt_int => by
            let M_K := ‖f_scalar‖ * ((1 / (p.B * p.C)) *
              ((10 ^ 46 * C_hi * M_g * C_w ^ 2 * C_ev * (1 + 1 / δ)) * ((1 : ℝ) / (d : ℝ)) *
                x ^ ((8 : ℝ) / 9 + 96 * δ + 126 * δ₀)))
            have hK_pw : ∀ v' ∈ Set.Icc V_a V_b,
                ‖∑ p_idx ∈ S_aklc, termK_p k_base ibp_wt p_idx v'‖ ≤
                  ‖ibp_wt v'‖ * ((F₀ ^ (3 / 2 : ℝ) / Real.sqrt (c_lam * Real.sqrt v')) * M_K) := fun v' hv' => by
              let sum_noexp : ℂ := ∑ p_idx ∈ S_aklc,
                pref_noexp_fn p_idx * scsG0 (scsTOp^[k_base] W_t) sgn (c_lam * Real.sqrt v' * Real.exp (u_geom_fn p_idx)) *
                  Complex.exp (Complex.I * ((sgn * 2 * (c_lam * Real.sqrt v') * Real.exp (u_geom_fn p_idx) : ℝ) : ℂ))
              have hpull : (∑ p_idx ∈ S_aklc, termK_p k_base ibp_wt p_idx v') =
                  (f_scalar * ibp_wt v' * r_pref) * sum_noexp := by
                dsimp only [sum_noexp]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p_idx _ => ?_; dsimp only [termK_p]; ring
              rw [hpull, norm_mul, norm_mul, norm_mul]
              have hr_norm : ‖r_pref‖ = Real.sqrt (p.A * (p.j : ℝ)) / (p.Q₀ * Real.sqrt (r₃ : ℝ)) := by
                dsimp only [r_pref]; rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
              rw [hr_norm]
              have h0 : (Real.sqrt (p.A * (p.j : ℝ)) / (p.Q₀ * Real.sqrt (r₃ : ℝ))) * ‖sum_noexp‖ ≤
                    (F₀ ^ (3 / 2 : ℝ) / Real.sqrt (c_lam * Real.sqrt v')) * (1 / (p.B * p.C)) *
                      ((10 ^ 46 * C_hi * M_g * C_w ^ 2 * C_ev * (1 + 1 / δ)) * ((1 : ℝ) / (d : ℝ)) *
                        x ^ ((8 : ℝ) / 9 + 96 * δ + 126 * δ₀)) := by
                simpa only [term_v, sum_noexp, pref_noexp_fn, u_geom_fn] using hcanon_v k_base hk_b v' hv'
              calc ‖f_scalar‖ * ‖ibp_wt v'‖ * (Real.sqrt (p.A * (p.j : ℝ)) / (p.Q₀ * Real.sqrt (r₃ : ℝ))) * ‖sum_noexp‖
                  = ‖ibp_wt v'‖ * ‖f_scalar‖ * ((Real.sqrt (p.A * (p.j : ℝ)) / (p.Q₀ * Real.sqrt (r₃ : ℝ))) * ‖sum_noexp‖) := by ring
                _ ≤ ‖ibp_wt v'‖ * ‖f_scalar‖ *
                      ((F₀ ^ (3 / 2 : ℝ) / Real.sqrt (c_lam * Real.sqrt v')) * (1 / (p.B * p.C)) *
                        ((10 ^ 46 * C_hi * M_g * C_w ^ 2 * C_ev * (1 + 1 / δ)) * ((1 : ℝ) / (d : ℝ)) *
                          x ^ ((8 : ℝ) / 9 + 96 * δ + 126 * δ₀))) :=
                    mul_le_mul_of_nonneg_left h0 (by positivity)
                _ = _ := by dsimp only [M_K]; ring
            have h_bd_int : ∀ v' ∈ Set.Icc V_a V_b,
                ‖∑ p_idx ∈ S_aklc, termK_p k_base ibp_wt p_idx v'‖ ≤
                  ‖ibp_wt v'‖ * (8 * (c_lam * Real.sqrt (B_r * C_r)) * M_K) := fun v' hv' => by
              refine (hK_pw v' hv').trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
              have h1 := h_c_lam_v v' hv'
              have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ c_lam * Real.sqrt (B_r * C_r))
              have h3 : c_lam * Real.sqrt (B_r * C_r) * ((F₀ ^ (3 / 2 : ℝ) / Real.sqrt (c_lam * Real.sqrt v')) *
                  (1 / (c_lam * Real.sqrt (B_r * C_r)))) = F₀ ^ (3 / 2 : ℝ) / Real.sqrt (c_lam * Real.sqrt v') := by
                field_simp [(mul_pos hc_lam_pos (Real.sqrt_pos.mpr hBCr_pos)).ne']
              rw [h3] at h2
              calc (F₀ ^ (3 / 2 : ℝ) / Real.sqrt (c_lam * Real.sqrt v')) * M_K
                  ≤ ((c_lam * Real.sqrt (B_r * C_r)) * 8) * M_K := mul_le_mul_of_nonneg_right h2 (by positivity)
                _ = 8 * (c_lam * Real.sqrt (B_r * C_r)) * M_K := by ring
            have hint_m := norm_integral_mono_const_h hV_le hsum_c hwt_c.norm (fun _ _ => norm_nonneg _) (by positivity) h_bd_int
            refine hint_m.trans ?_
            have h1 : (∫ v' in V_a..V_b, ‖ibp_wt v'‖) * (8 * (c_lam * Real.sqrt (B_r * C_r)) * M_K) ≤
                (C_v * c_fac * (B_r * C_r) / (c_lam * Real.sqrt (B_r * C_r))) *
                  (8 * (c_lam * Real.sqrt (B_r * C_r)) * M_K) :=
              mul_le_mul_of_nonneg_right hwt_int (by positivity)
            have h2 : (C_v * c_fac * (B_r * C_r) / (c_lam * Real.sqrt (B_r * C_r))) *
                  (8 * (c_lam * Real.sqrt (B_r * C_r)) * M_K) =
                8 * C_v * c_fac * (B_r * C_r) * M_K := by
              field_simp [(mul_pos hc_lam_pos (Real.sqrt_pos.mpr hBCr_pos)).ne']; try ring
            calc (∫ v' in V_a..V_b, ‖ibp_wt v'‖) * (8 * (c_lam * Real.sqrt (B_r * C_r)) * M_K)
                ≤ (C_v * c_fac * (B_r * C_r) / (c_lam * Real.sqrt (B_r * C_r))) *
                    (8 * (c_lam * Real.sqrt (B_r * C_r)) * M_K) := h1
              _ = 8 * C_v * c_fac * (B_r * C_r) * M_K := h2
              _ ≤ 8 * C_v * c_fac * (3 * (p.B * p.C)) * M_K := by gcongr
              _ = _ := by dsimp only [M_K]; field_simp [hB_pos.ne', hC_pos.ne']; try ring
        have h_termD_int : ‖∫ v' in V_a..V_b, ∑ p_idx ∈ S_aklc, termK_p 0 ibpD p_idx v'‖ ≤
            ‖f_scalar‖ * (5 * C_v * 24 * 10 ^ 46 * C_hi * M_g * C_w ^ 2 * C_ev * (1 + 1 / δ) *
              ((1 : ℝ) / (d : ℝ)) * x ^ ((8 : ℝ) / 9 + 96 * δ + 130 * δ₀)) := by
          have h0 := h_termK_int 0 (by omega) ibpD (1 + |γ_v|) hsum_D_cont hv_L1_bd.1 (by positivity)
            hv_L1_bd.2.2.1
          refine h0.trans ?_
          have hxp : Ξ * x ^ ((8 : ℝ) / 9 + 96 * δ + 126 * δ₀) = x ^ ((8 : ℝ) / 9 + 96 * δ + 130 * δ₀) := by
            dsimp only [Ξ]; rw [← Real.rpow_add hx_pos]; congr 1; ring
          calc ‖f_scalar‖ * ((1 + |γ_v|) * C_v * 24 * 10 ^ 46 * C_hi * M_g * C_w ^ 2 * C_ev * (1 + 1 / δ) *
                ((1 : ℝ) / (d : ℝ)) * x ^ ((8 : ℝ) / 9 + 96 * δ + 126 * δ₀))
              ≤ ‖f_scalar‖ * ((5 * Ξ) * C_v * 24 * 10 ^ 46 * C_hi * M_g * C_w ^ 2 * C_ev * (1 + 1 / δ) *
                ((1 : ℝ) / (d : ℝ)) * x ^ ((8 : ℝ) / 9 + 96 * δ + 126 * δ₀)) := by gcongr
            _ = _ := by rw [← hxp]; ring
        have h_termE_int : ‖∫ v' in V_a..V_b, ∑ p_idx ∈ S_aklc, termK_p 1 ibpE p_idx v'‖ ≤
            ‖f_scalar‖ * (1 * C_v * 24 * 10 ^ 46 * C_hi * M_g * C_w ^ 2 * C_ev * (1 + 1 / δ) *
              ((1 : ℝ) / (d : ℝ)) * x ^ ((8 : ℝ) / 9 + 96 * δ + 130 * δ₀)) := by
          have h0 := h_termK_int 1 le_rfl ibpE 1 hsum_E_cont hv_L1_bd.2.1 zero_le_one
            (by simpa only [mul_one] using hv_L1_bd.2.2.2)
          refine h0.trans ?_
          have hxp : x ^ ((8 : ℝ) / 9 + 96 * δ + 126 * δ₀) ≤ x ^ ((8 : ℝ) / 9 + 96 * δ + 130 * δ₀) :=
            Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hδ₀.le])
          gcongr
        have hf_norm : ‖f_scalar‖ = ‖𝓕 f_wq μ‖ * ‖𝓕 f_ry η_y‖ * ‖𝓕 f_rz η_z‖ * ‖𝓕 f_D ξ_D‖ := by
          dsimp only [f_scalar]; simp only [norm_mul]
        rw [hsum_ibp]
        refine (norm_add_le _ _).trans ((add_le_add h_termD_int h_termE_int).trans ?_)
        rw [hf_norm]
        have hsum_num : ‖𝓕 f_wq μ‖ * ‖𝓕 f_ry η_y‖ * ‖𝓕 f_rz η_z‖ * ‖𝓕 f_D ξ_D‖ *
              (5 * C_v * 24 * 10 ^ 46 * C_hi * M_g * C_w ^ 2 * C_ev * (1 + 1 / δ) *
                ((1 : ℝ) / (d : ℝ)) * x ^ ((8 : ℝ) / 9 + 96 * δ + 130 * δ₀)) +
            ‖𝓕 f_wq μ‖ * ‖𝓕 f_ry η_y‖ * ‖𝓕 f_rz η_z‖ * ‖𝓕 f_D ξ_D‖ *
              (1 * C_v * 24 * 10 ^ 46 * C_hi * M_g * C_w ^ 2 * C_ev * (1 + 1 / δ) *
                ((1 : ℝ) / (d : ℝ)) * x ^ ((8 : ℝ) / 9 + 96 * δ + 130 * δ₀)) =
            ‖𝓕 f_wq μ‖ * ‖𝓕 f_ry η_y‖ * ‖𝓕 f_rz η_z‖ * ‖𝓕 f_D ξ_D‖ *
              (144 * 10 ^ 46 * C_hi * M_g * C_v * C_w ^ 2 * C_ev * (1 + 1 / δ) *
                ((1 : ℝ) / (d : ℝ)) * x ^ ((8 : ℝ) / 9 + 96 * δ + 130 * δ₀)) := by ring
        rw [hsum_num]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hxp : x ^ ((8 : ℝ) / 9 + 96 * δ + 130 * δ₀) ≤ x ^ ((8 : ℝ) / 9 + 96 * δ + 150 * δ₀) :=
          Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hδ₀.le])
        have hC_eq : C_4pt = (10 ^ 50 * C_hi * M_g * C_v * C_w ^ 2 * C_ev * (1 + 1 / δ)) *
            ((1 : ℝ) / (d : ℝ)) * x ^ ((8 : ℝ) / 9 + 96 * δ + 150 * δ₀) := by
          dsimp only [C_4pt, C_main_tot]
          have hcd_ne : C_d ≠ 0 := hCd_pos.ne'
          have hcf_ne : C_four ≠ 0 := by positivity
          have hd1_ne : (1 + 1 / δ) ≠ 0 := by positivity
          have hxd_ne : x ^ (4 * δ) ≠ 0 := (Real.rpow_pos_of_pos hx_pos _).ne'
          have hpow : x ^ ((8 : ℝ) / 9 + 100 * δ + 150 * δ₀) / x ^ (4 * δ) =
              x ^ ((8 : ℝ) / 9 + 96 * δ + 150 * δ₀) := by
            rw [div_eq_mul_inv, ← Real.rpow_neg hx_pos.le, ← Real.rpow_add hx_pos]; congr 1; ring
          calc (10 ^ 55 * C_hi * M_g * C_v * C_w ^ 2 * C_ev * C_d ^ 3 * (1 + 1 / δ) ^ 2 * C_four) /
                  (10 ^ 5 * C_d ^ 3 * (1 + 1 / δ) * x ^ (4 * δ)) *
                ((1 : ℝ) / (d : ℝ)) * x ^ ((8 : ℝ) / 9 + 100 * δ + 150 * δ₀) / C_four
              = (10 ^ 50 * C_hi * M_g * C_v * C_w ^ 2 * C_ev * (1 + 1 / δ)) * ((1 : ℝ) / (d : ℝ)) *
                  (x ^ ((8 : ℝ) / 9 + 100 * δ + 150 * δ₀) / x ^ (4 * δ)) := by
                field_simp [hcd_ne, hcf_ne, hd1_ne, hxd_ne]
            _ = _ := by rw [hpow]
        rw [hC_eq]
        have hnum : (144 * 10 ^ 46 : ℝ) ≤ 10 ^ 50 := by norm_num
        exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hnum hChi_pos.le) hMg_pos.le) hCv_pos.le) (by positivity)) hCev_pos.le)
          (by positivity)) (by positivity)) hxp (by positivity) (by positivity)
      rw [hterm_4d]
      have hH_c : Continuous (fun q4 : ℝ × ℝ × ℝ × ℝ => ∑ p_idx ∈ S_aklc, g4_aklc p_idx q4) :=
        scs_continuous_finset_sum S_aklc hg4_cont
      have h4 := norm_four_intervalIntegrals_le (by linarith only [hΞ_pos] : -Ξ ≤ Ξ)
        hf_wq_cont.norm hry_c.norm hrz_c.norm hD_c.norm
        (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
        hC4_nn hH_c h4_bd
      have hL1_sub : ∀ (f : ℝ → ℂ) (hf_int : Integrable (𝓕 f)),
          (∫ ξ in (-Ξ)..Ξ, ‖𝓕 f ξ‖) ≤ ∫ ξ : ℝ, ‖𝓕 f ξ‖ := fun f hf_int => by
        rw [intervalIntegral.integral_of_le (by linarith only [hΞ_pos])]
        exact setIntegral_le_integral hf_int.norm (Eventually.of_forall fun _ => norm_nonneg _)
      have hprod_le : (∫ μ in (-Ξ)..Ξ, ‖𝓕 f_wq μ‖) * (∫ η_y in (-Ξ)..Ξ, ‖𝓕 f_ry η_y‖) *
            (∫ η_z in (-Ξ)..Ξ, ‖𝓕 f_rz η_z‖) * (∫ ξ_D in (-Ξ)..Ξ, ‖𝓕 f_D ξ_D‖) ≤ C_four := by
        have hnn : ∀ (w : ℝ → ℝ), (∀ t, 0 ≤ w t) → 0 ≤ ∫ t in (-Ξ)..Ξ, w t := fun w hw => by
          rw [intervalIntegral.integral_of_le (by linarith only [hΞ_pos])]; exact integral_nonneg hw
        refine le_trans ?_ hM_prod
        exact mul_le_mul (mul_le_mul (mul_le_mul (hL1_sub f_wq hwq_int) (hL1_sub f_ry hry_int)
          (hnn _ (fun _ => norm_nonneg _)) (by positivity)) (hL1_sub f_rz hrz_int)
          (hnn _ (fun _ => norm_nonneg _)) (by positivity)) (hL1_sub f_D hD_int)
          (hnn _ (fun _ => norm_nonneg _)) (by positivity)
      calc ‖∫ μ in (-Ξ)..Ξ, ∫ η_y in (-Ξ)..Ξ, ∫ η_z in (-Ξ)..Ξ, ∫ ξ_D in (-Ξ)..Ξ,
              ∑ p_idx ∈ S_aklc, g4_aklc p_idx (μ, η_y, η_z, ξ_D)‖
          ≤ (∫ μ in (-Ξ)..Ξ, ‖𝓕 f_wq μ‖) * (∫ η_y in (-Ξ)..Ξ, ‖𝓕 f_ry η_y‖) *
              (∫ η_z in (-Ξ)..Ξ, ‖𝓕 f_rz η_z‖) * (∫ ξ_D in (-Ξ)..Ξ, ‖𝓕 f_D ξ_D‖) * C_4pt := h4
        _ ≤ C_four * C_4pt := mul_le_mul_of_nonneg_right hprod_le hC4_nn
        _ = C_main_tot / (10 ^ 5 * C_d ^ 3 * (1 + 1 / δ) * x ^ (4 * δ)) *
              ((1 : ℝ) / (d : ℝ)) * x ^ ((8 : ℝ) / 9 + 100 * δ + 150 * δ₀) := by
            dsimp only [C_4pt]; field_simp [(by positivity : C_four ≠ 0)]
    have hnorm5 :
        ‖∑ j_a ∈ Finset.range 3, ∑ r₃ ∈ R3_set, ∑ r_k ∈ Rk_set r₃, ∑ r_l ∈ Rl_set r₃ r_k,
          ∑ d ∈ D_set r_k r_l r₃,
            ((ArithmeticFunction.moebius r_k * ArithmeticFunction.moebius r_l : ℤ) : ℂ) * term_d_trunc j_a r₃ r_k r_l d‖ ≤
        ∑ j_a ∈ Finset.range 3, ∑ r₃ ∈ R3_set, ∑ r_k ∈ Rk_set r₃, ∑ r_l ∈ Rl_set r₃ r_k,
          ∑ d ∈ D_set r_k r_l r₃,
            ‖((ArithmeticFunction.moebius r_k * ArithmeticFunction.moebius r_l : ℤ) : ℂ) * term_d_trunc j_a r₃ r_k r_l d‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => ?_)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => ?_)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => ?_)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => ?_)
      exact norm_sum_le _ _
    set C_dcoeff : ℝ := C_main_tot / (10 ^ 5 * C_d ^ 3 * (1 + 1 / δ) * x ^ (4 * δ))
    have hCdcoeff_nn : 0 ≤ C_dcoeff := by positivity
    have hd_sum_bd : ∀ r_k r_l r₃ : ℕ,
        (∑ d ∈ D_set r_k r_l r₃, (1 : ℝ) / (d : ℝ)) ≤ 104 * (1 + 1 / δ) * x ^ δ := fun r_k r_l r₃ => by
      have hsub : D_set r_k r_l r₃ ⊆ Finset.Icc 1 ⌊2 * K⌋₊ := Finset.filter_subset _ _
      have h1 : (∑ d ∈ D_set r_k r_l r₃, (1 : ℝ) / (d : ℝ)) ≤ ∑ d ∈ Finset.Icc 1 ⌊2 * K⌋₊, (1 : ℝ) / (d : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      have h2 := sum_inv_Icc_le_one_add_log ⌊2 * K⌋₊
      have hmax : max 1 (⌊2 * K⌋₊ : ℝ) ≤ 104 * x := max_le (by linarith only [hx1]) hK_fl_le
      have hlog_le : 1 + Real.log (max 1 (⌊2 * K⌋₊ : ℝ)) ≤ 1 + Real.log (104 * x) := by
        linarith only [Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hmax]
      have h3 := one_add_log_le_rpow (by linarith only [hx1] : (1 : ℝ) ≤ 104 * x) hδ
      have h104 : (104 : ℝ) ^ δ ≤ 104 :=
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hδ10])).trans_eq (Real.rpow_one 104)
      calc _ ≤ 1 + Real.log (104 * x) := h1.trans (h2.trans hlog_le)
        _ ≤ (1 + 1 / δ) * (104 * x) ^ δ := h3
        _ = (1 + 1 / δ) * ((104 : ℝ) ^ δ * x ^ δ) := by rw [Real.mul_rpow (by norm_num) hx_pos.le]
        _ ≤ (1 + 1 / δ) * (104 * x ^ δ) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h104 (by positivity)) (by positivity)
        _ = 104 * (1 + 1 / δ) * x ^ δ := by ring
    have hR_sub_d : ∀ {n : ℕ} {S : Finset ℕ}, 0 < n → n ≤ R → S ⊆ n.divisors → (S.card : ℝ) ≤ C_d * x ^ δ := by
      intro n S hn_pos hn_le hS
      have h1 : (S.card : ℝ) ≤ (n.divisors.card : ℝ) := by exact_mod_cast Finset.card_le_card hS
      have hR_x : (n : ℝ) ≤ x := (Nat.cast_le (α := ℝ).mpr (hn_le.trans (Nat.le_of_dvd hh₁_pos_nat hR_dvd_h₁))).trans
        (hh₁_le_h_top.trans (hh_hi.trans ((Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)).trans_eq (Real.rpow_one x))))
      exact h1.trans ((hCd n hn_pos).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hR_x hδ.le) hCd_pos.le))
    have hR3_d : (R3_set.card : ℝ) ≤ C_d * x ^ δ := hR_sub_d hR_pos le_rfl (Finset.filter_subset _ _)
    have hRk_d : ∀ r₃, ((Rk_set r₃).card : ℝ) ≤ C_d * x ^ δ := fun r₃ => by
      by_cases h0 : R / r₃ = 0
      · simp [Rk_set, h0]; positivity
      · exact hR_sub_d (Nat.pos_of_ne_zero h0) (Nat.div_le_self R r₃) (Finset.filter_subset _ _)
    have hRl_d : ∀ r₃ r_k, ((Rl_set r₃ r_k).card : ℝ) ≤ C_d * x ^ δ := fun r₃ r_k => by
      by_cases h0 : R / r₃ = 0
      · simp [Rl_set, h0]; positivity
      · exact hR_sub_d (Nat.pos_of_ne_zero h0) (Nat.div_le_self R r₃) (Finset.filter_subset _ _)
    have hsum5_le : ∑ j_a ∈ Finset.range 3, ∑ r₃ ∈ R3_set, ∑ r_k ∈ Rk_set r₃, ∑ r_l ∈ Rl_set r₃ r_k,
          ∑ d ∈ D_set r_k r_l r₃,
            ‖((ArithmeticFunction.moebius r_k * ArithmeticFunction.moebius r_l : ℤ) : ℂ) * term_d_trunc j_a r₃ r_k r_l d‖ ≤
        C_main_tot * x ^ ((8 : ℝ) / 9 + 100 * δ + 150 * δ₀) := by
      calc ∑ j_a ∈ Finset.range 3, ∑ r₃ ∈ R3_set, ∑ r_k ∈ Rk_set r₃, ∑ r_l ∈ Rl_set r₃ r_k,
            ∑ d ∈ D_set r_k r_l r₃,
              ‖((ArithmeticFunction.moebius r_k * ArithmeticFunction.moebius r_l : ℤ) : ℂ) * term_d_trunc j_a r₃ r_k r_l d‖
          ≤ ∑ j_a ∈ Finset.range 3, ∑ r₃ ∈ R3_set, ∑ r_k ∈ Rk_set r₃, ∑ r_l ∈ Rl_set r₃ r_k,
              ∑ d ∈ D_set r_k r_l r₃, ‖term_d_trunc j_a r₃ r_k r_l d‖ := by
            refine Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
              Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => ?_
            rw [norm_mul]
            refine (mul_le_mul ?_ le_rfl (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
            push_cast; rw [norm_mul]
            exact (mul_le_mul (hmoeb_bd _) (hmoeb_bd _) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
        _ ≤ ∑ j_a ∈ Finset.range 3, ∑ r₃ ∈ R3_set, ∑ r_k ∈ Rk_set r₃, ∑ r_l ∈ Rl_set r₃ r_k,
              ∑ d ∈ D_set r_k r_l r₃, C_dcoeff * ((1 : ℝ) / (d : ℝ)) * x ^ ((8 : ℝ) / 9 + 100 * δ + 150 * δ₀) :=
            Finset.sum_le_sum fun j_a hj_a => Finset.sum_le_sum fun r₃ hr₃ =>
              Finset.sum_le_sum fun r_k hrk => Finset.sum_le_sum fun r_l hrl =>
              Finset.sum_le_sum fun d hd => hd_bound j_a hj_a r₃ hr₃ r_k hrk r_l hrl d hd
        _ ≤ ∑ _j_a ∈ Finset.range 3, ∑ _r₃ ∈ R3_set, ∑ _r_k ∈ Rk_set _r₃, ∑ _r_l ∈ Rl_set _r₃ _r_k,
              C_dcoeff * (104 * (1 + 1 / δ) * x ^ δ) * x ^ ((8 : ℝ) / 9 + 100 * δ + 150 * δ₀) := by
            refine Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun r₃ _ =>
              Finset.sum_le_sum fun r_k _ => Finset.sum_le_sum fun r_l _ => ?_
            simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hd_sum_bd r_k r_l r₃) hCdcoeff_nn) (by positivity)
        _ ≤ 3 * (C_d * x ^ δ) * (C_d * x ^ δ) * (C_d * x ^ δ) *
              (C_dcoeff * (104 * (1 + 1 / δ) * x ^ δ) * x ^ ((8 : ℝ) / 9 + 100 * δ + 150 * δ₀)) := by
            set B_d : ℝ := C_dcoeff * (104 * (1 + 1 / δ) * x ^ δ) * x ^ ((8 : ℝ) / 9 + 100 * δ + 150 * δ₀)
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
        _ ≤ C_main_tot * x ^ ((8 : ℝ) / 9 + 100 * δ + 150 * δ₀) := by
            have h312 : (312 : ℝ) ≤ 10 ^ 5 := by norm_num
            have hcd_ne : C_d ≠ 0 := hCd_pos.ne'
            have hd1_ne : (1 + 1 / δ) ≠ 0 := by positivity
            have hxd_ne : x ^ (4 * δ) ≠ 0 := (Real.rpow_pos_of_pos hx_pos _).ne'
            have hx4 : x ^ δ * x ^ δ * x ^ δ * x ^ δ = x ^ (4 * δ) := by
              rw [← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]; congr 1; ring
            calc 3 * (C_d * x ^ δ) * (C_d * x ^ δ) * (C_d * x ^ δ) *
                  (C_dcoeff * (104 * (1 + 1 / δ) * x ^ δ) * x ^ ((8 : ℝ) / 9 + 100 * δ + 150 * δ₀))
                = (312 : ℝ) * (C_d ^ 3 * (1 + 1 / δ) * (x ^ δ * x ^ δ * x ^ δ * x ^ δ) * C_dcoeff *
                    x ^ ((8 : ℝ) / 9 + 100 * δ + 150 * δ₀)) := by ring
              _ ≤ (10 ^ 5 : ℝ) * (C_d ^ 3 * (1 + 1 / δ) * x ^ (4 * δ) * C_dcoeff *
                    x ^ ((8 : ℝ) / 9 + 100 * δ + 150 * δ₀)) := by rw [hx4]; gcongr
              _ = C_main_tot * x ^ ((8 : ℝ) / 9 + 100 * δ + 150 * δ₀) := by
                  dsimp only [C_dcoeff]; field_simp [hcd_ne, hd1_ne, hxd_ne]
    exact le_trans hnorm5 hsum5_le
  have htail_tot := htail_core p hx_ge18 hh hh_hi hK hL hsk hsl hskl hT0_lo hT0_hi hF₀_hi_single X_eval rfl
  have htri : ‖scsShellSum x p K L sk sl ry rz rk rl‖ ≤
      ‖scsShellSum x p K L sk sl ry rz rk rl -
          scsHighMainSum p K L sk sl ry rz rk rl (x ^ (4 * δ₀)) X_eval‖ +
      ‖scsHighMainSum p K L sk sl ry rz rk rl (x ^ (4 * δ₀)) X_eval‖ := by
    have h1 := norm_add_le
      (scsShellSum x p K L sk sl ry rz rk rl - scsHighMainSum p K L sk sl ry rz rk rl (x ^ (4 * δ₀)) X_eval)
      (scsHighMainSum p K L sk sl ry rz rk rl (x ^ (4 * δ₀)) X_eval)
    simpa only [sub_add_cancel] using h1
  have hmain_eq : scsHighMainSum p K L sk sl ry rz rk rl (x ^ (4 * δ₀)) X_eval =
      ∑ j_a ∈ Finset.range 3, ∑ r₃ ∈ R3_set, ∑ r_k ∈ Rk_set r₃, ∑ r_l ∈ Rl_set r₃ r_k,
        ∑ d ∈ D_set r_k r_l r₃,
          ((ArithmeticFunction.moebius r_k * ArithmeticFunction.moebius r_l : ℤ) : ℂ) * term_d_trunc j_a r₃ r_k r_l d := rfl
  have hmain_tot' : ‖scsHighMainSum p K L sk sl ry rz rk rl (x ^ (4 * δ₀)) X_eval‖ ≤
      C_main_tot * x ^ ((8 : ℝ) / 9 + 100 * δ + 150 * δ₀) := by rw [hmain_eq]; exact hmain_tot
  have hx_pow_le : x ^ ((8 : ℝ) / 9) ≤ x ^ ((8 : ℝ) / 9 + 100 * δ + 150 * δ₀) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [hδ.le, hδ₀.le])
  calc ‖scsShellSum x p K L sk sl ry rz rk rl‖
      ≤ C_tail_tot * x ^ ((8 : ℝ) / 9) + C_main_tot * x ^ ((8 : ℝ) / 9 + 100 * δ + 150 * δ₀) :=
        htri.trans (add_le_add htail_tot hmain_tot')
    _ ≤ C_tail_tot * x ^ ((8 : ℝ) / 9 + 100 * δ + 150 * δ₀) +
        C_main_tot * x ^ ((8 : ℝ) / 9 + 100 * δ + 150 * δ₀) :=
        (add_le_add (mul_le_mul_of_nonneg_left hx_pow_le (by positivity)) le_rfl)
    _ ≤ (C_tail_tot + C_main_tot + 1) * x ^ ((8 : ℝ) / 9 + 100 * δ + 150 * δ₀) := by
        linarith [Real.rpow_pos_of_pos hx_pos ((8 : ℝ) / 9 + 100 * δ + 150 * δ₀)]

end Bfi47Scs

