import Mathlib
import Conjectures.Goldbach.Nesterenko1996TranscendenceExpPiAndPiPlusExpPi.Eisenstein
import Conjectures.Goldbach.Nesterenko1996TranscendenceExpPiAndPiPlusExpPi.FuncIndep

/-!
# Analytic Ramanujan ODE solutions and `j`-unboundedness

Provides the three analytic inputs for `InvariantIdeals.lean`:
1. `exists_tau_j_avoids_poly`: for any nonzero `P ∈ ℂ[X]`, there exists `τ ∈ ℍ` with
   `E₄ τ ≠ 0`, `E₆ τ ≠ 0`, `E₄ τ ^ 3 - E₆ τ ^ 2 ≠ 0`, and `P.eval (E₄ τ ^ 3 / (E₄ τ ^ 3 - E₆ τ ^ 2)) ≠ 0`.
2. `exists_scaling_params`: given `(a₁, a₂, a₃)` and `τ ∈ ℍ` with matching `j`-ratio,
   explicit `(d, c)` with `d ≠ 0` such that `(d⁻² E₂(τ) - 12 c d⁻¹, d⁻⁴ E₄(τ), d⁻⁶ E₆(τ)) = (a₁, a₂, a₃)`.
3. `eval_DRam_iter_zero_imp_eq_zero`: if `F ∈ ℂ[x₁, x₂, x₃]` satisfies
   `(DRam^[n] F)(d⁻² E₂(τ) - 12 c d⁻¹, d⁻⁴ E₄(τ), d⁻⁶ E₆(τ)) = 0` for all `n`, then `F = 0`.
-/

namespace Nesterenko1996

noncomputable section

open Complex Real Filter Topology BigOperators
open scoped ArithmeticFunction.sigma
open UpperHalfPlane hiding I
open ModularForm EisensteinSeries

/-- Real-valued `Q(q)` and `R(q)` for `q ∈ (0, 1)`. -/
private def Qreal (q : ℝ) : ℝ :=
  ∑' n : ℕ, ((PowerSeries.coeff n Qser : ℤ) : ℝ) * q ^ n

private def Rreal (q : ℝ) : ℝ :=
  ∑' n : ℕ, ((PowerSeries.coeff n Rser : ℤ) : ℝ) * q ^ n

private lemma Qfun_ofReal_eq {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    Qfun (q : ℂ) = (Qreal q : ℂ) ∧ 1 < Qreal q := by
  have hsR : Summable fun n : ℕ => ((PowerSeries.coeff n Qser : ℤ) : ℝ) * q ^ n := by
    refine Summable.of_norm_bounded (g := fun n => 240 * (((n + 1 : ℝ) ^ 4) * q ^ n))
      ((summable_succ_pow_mul_geom 4 hq0.le hq1).mul_left 240) fun n => ?_
    have hc := coeff_Qser_norm_le n
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hq0, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hq0.le n)
    simpa [Complex.norm_intCast] using hc
  constructor
  · unfold Qfun Qreal
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun n => ?_
    push_cast; rfl
  · unfold Qreal
    rw [hsR.tsum_eq_zero_add]
    have h0 : ((PowerSeries.coeff 0 Qser : ℤ) : ℝ) * q ^ 0 = 1 := by simp [Qser, PowerSeries.coeff_mk]
    rw [h0]
    have hs1 : Summable fun n : ℕ => ((PowerSeries.coeff (n + 1) Qser : ℤ) : ℝ) * q ^ (n + 1) :=
      hsR.comp_injective Nat.succ_injective
    have hnn : ∀ m : ℕ, 0 ≤ ((PowerSeries.coeff (m + 1) Qser : ℤ) : ℝ) * q ^ (m + 1) := fun m => by
      have hc : ((PowerSeries.coeff (m + 1) Qser : ℤ) : ℝ) = 240 * ((σ 3 (m + 1) : ℕ) : ℝ) := by
        simp [Qser, PowerSeries.coeff_mk]
      rw [hc]; positivity
    have ht0 : 0 < ((PowerSeries.coeff 1 Qser : ℤ) : ℝ) * q ^ 1 := by
      have hc : ((PowerSeries.coeff 1 Qser : ℤ) : ℝ) = 240 := by
        simp [Qser, PowerSeries.coeff_mk, ArithmeticFunction.sigma_apply]
      rw [hc, pow_one]; positivity
    have hle := Summable.le_tsum hs1 0 (fun m _ => hnn m)
    simp only [zero_add] at hle
    linarith

private lemma Rfun_ofReal_eq {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    Rfun (q : ℂ) = (Rreal q : ℂ) ∧ Rreal q < 1 := by
  have hsR : Summable fun n : ℕ => ((PowerSeries.coeff n Rser : ℤ) : ℝ) * q ^ n := by
    refine Summable.of_norm_bounded (g := fun n => 504 * (((n + 1 : ℝ) ^ 6) * q ^ n))
      ((summable_succ_pow_mul_geom 6 hq0.le hq1).mul_left 504) fun n => ?_
    have hc := coeff_Rser_norm_le n
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hq0, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hq0.le n)
    simpa [Complex.norm_intCast] using hc
  constructor
  · unfold Rfun Rreal
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun n => ?_
    push_cast; rfl
  · unfold Rreal
    rw [hsR.tsum_eq_zero_add]
    have h0 : ((PowerSeries.coeff 0 Rser : ℤ) : ℝ) * q ^ 0 = 1 := by simp [Rser, PowerSeries.coeff_mk]
    rw [h0]
    have hs1 : Summable fun n : ℕ => -(((PowerSeries.coeff (n + 1) Rser : ℤ) : ℝ) * q ^ (n + 1)) :=
      (hsR.comp_injective Nat.succ_injective).neg
    have hnn : ∀ m : ℕ, 0 ≤ -(((PowerSeries.coeff (m + 1) Rser : ℤ) : ℝ) * q ^ (m + 1)) := fun m => by
      have hc : ((PowerSeries.coeff (m + 1) Rser : ℤ) : ℝ) = -504 * ((σ 5 (m + 1) : ℕ) : ℝ) := by
        simp [Rser, PowerSeries.coeff_mk]
      rw [hc]; ring_nf; positivity
    have ht0 : 0 < -(((PowerSeries.coeff 1 Rser : ℤ) : ℝ) * q ^ 1) := by
      have hc : ((PowerSeries.coeff 1 Rser : ℤ) : ℝ) = -504 := by
        simp [Rser, PowerSeries.coeff_mk, ArithmeticFunction.sigma_apply]
      rw [hc, pow_one]; ring_nf; positivity
    have hle := Summable.le_tsum hs1 0 (fun m _ => hnn m)
    rw [tsum_neg] at hle
    simp only [zero_add] at hle
    linarith

private lemma Qfun_zero_eq : Qfun 0 = 1 := by
  unfold Qfun
  rw [tsum_eq_single 0]
  · simp [Qser, PowerSeries.coeff_mk]
  · intro n hn; simp [zero_pow hn]

private lemma Rfun_zero_eq : Rfun 0 = 1 := by
  unfold Rfun
  rw [tsum_eq_single 0]
  · simp [Rser, PowerSeries.coeff_mk]
  · intro n hn; simp [zero_pow hn]

/-- For any nonzero `P ∈ ℂ[X]`, there is `τ ∈ ℍ` where `E₄(τ), E₆(τ), Δ(τ) ≠ 0` and `P(j_0(τ)) ≠ 0`. -/
theorem exists_tau_j_avoids_poly (P : Polynomial ℂ) (hP : P ≠ 0) :
    ∃ τ : ℍ, E₄ τ ≠ 0 ∧ E₆ τ ≠ 0 ∧ E₄ τ ^ 3 - E₆ τ ^ 2 ≠ 0 ∧
      P.eval (E₄ τ ^ 3 / (E₄ τ ^ 3 - E₆ τ ^ 2)) ≠ 0 := by
  classical
  let M : ℝ := ((P.roots.toFinset.sup (fun z => ‖z‖₊) : NNReal) : ℝ) + 1
  have hM_pos : 0 < M := by positivity
  have hM_gt : ∀ z : ℂ, P.eval z = 0 → ‖z‖ < M := fun z hz => by
    have hmem : z ∈ P.roots.toFinset := by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP]; exact hz
    have hle : ‖z‖₊ ≤ P.roots.toFinset.sup (fun w => ‖w‖₊) := Finset.le_sup hmem
    have hle' : ‖z‖ ≤ ((P.roots.toFinset.sup (fun w => ‖w‖₊) : NNReal) : ℝ) := by exact_mod_cast hle
    linarith
  have hQcont : Tendsto (fun q : ℝ => (Qfun (q : ℂ)).re) (𝓝[>] 0) (𝓝 1) := by
    have hQ0 : ContinuousAt Qfun ((0 : ℝ) : ℂ) := by
      simpa using (analyticOnNhd_Qfun (0 : ℂ) (by simp)).continuousAt
    have hc1 : ContinuousAt (fun q : ℝ => Qfun (q : ℂ)) 0 :=
      hQ0.comp (Complex.continuous_ofReal.continuousAt)
    have hc : ContinuousAt (fun q : ℝ => (Qfun (q : ℂ)).re) 0 :=
      Complex.continuous_re.continuousAt.comp hc1
    simpa [Qfun_zero_eq] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hRcont : Tendsto (fun q : ℝ => (Rfun (q : ℂ)).re) (𝓝[>] 0) (𝓝 1) := by
    have hR0 : ContinuousAt Rfun ((0 : ℝ) : ℂ) := by
      simpa using (analyticOnNhd_Rfun (0 : ℂ) (by simp)).continuousAt
    have hc1 : ContinuousAt (fun q : ℝ => Rfun (q : ℂ)) 0 :=
      hR0.comp (Complex.continuous_ofReal.continuousAt)
    have hc : ContinuousAt (fun q : ℝ => (Rfun (q : ℂ)).re) 0 :=
      Complex.continuous_re.continuousAt.comp hc1
    simpa [Rfun_zero_eq] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hDcont : Tendsto (fun q : ℝ => (Qfun (q : ℂ)).re ^ 3 - (Rfun (q : ℂ)).re ^ 2)
      (𝓝[>] 0) (𝓝 0) := by
    simpa using (hQcont.pow 3).sub (hRcont.pow 2)
  have hev : ∀ᶠ q : ℝ in 𝓝[>] 0,
      0 < q ∧ q < 1 ∧ (1 / 2 : ℝ) < (Rfun (q : ℂ)).re ∧
      (Qfun (q : ℂ)).re ^ 3 - (Rfun (q : ℂ)).re ^ 2 < 1 / M := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1)),
      hRcont.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
      hDcont.eventually (Iio_mem_nhds (one_div_pos.mpr hM_pos))] with q hq0 hq1 hR hD
    exact ⟨hq0, hq1, hR, hD⟩
  obtain ⟨q, hq0, hq1, hRhalf, hDlt⟩ := hev.exists
  obtain ⟨hQeq, hQgt1⟩ := Qfun_ofReal_eq hq0 hq1
  obtain ⟨hReq, hRlt1⟩ := Rfun_ofReal_eq hq0 hq1
  have hQre : (Qfun (q : ℂ)).re = Qreal q := by rw [hQeq, Complex.ofReal_re]
  have hRre : (Rfun (q : ℂ)).re = Rreal q := by rw [hReq, Complex.ofReal_re]
  rw [hRre] at hRhalf
  rw [hQre, hRre] at hDlt
  let y : ℝ := -Real.log q / (2 * Real.pi)
  have hy : 0 < y := div_pos (neg_pos.mpr (Real.log_neg hq0 hq1)) (by positivity [Real.pi_pos])
  let τ : ℍ := ⟨Complex.I * (y : ℂ), by simp [hy]⟩
  have hcexp : Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ)) = (q : ℂ) := by
    have harg : 2 * (Real.pi : ℂ) * Complex.I * (τ : ℂ) = ((Real.log q : ℝ) : ℂ) := by
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      change 2 * (Real.pi : ℂ) * Complex.I * (Complex.I * ((-Real.log q / (2 * Real.pi) : ℝ) : ℂ)) = _
      push_cast
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      calc 2 * (Real.pi : ℂ) * Complex.I * (Complex.I * (-(Real.log q : ℂ) / (2 * (Real.pi : ℂ))))
          = 2 * (Real.pi : ℂ) * (Complex.I * Complex.I) * (-(Real.log q : ℂ) / (2 * (Real.pi : ℂ))) := by ring
        _ = (Real.log q : ℂ) := by rw [hI2]; field_simp [hpi]
    rw [harg, ← Complex.ofReal_exp, Real.exp_log hq0]
  have hE4 : E₄ τ = (Qreal q : ℂ) := by rw [← Qfun_eq_E₄ τ, hcexp, hQeq]
  have hE6 : E₆ τ = (Rreal q : ℂ) := by rw [← Rfun_eq_E₆ τ, hcexp, hReq]
  have hDpos : 0 < Qreal q ^ 3 - Rreal q ^ 2 := by
    have h1 : (1 : ℝ) < Qreal q ^ 3 := one_lt_pow₀ hQgt1 (by decide)
    have h2 : Rreal q ^ 2 < 1 := by nlinarith
    linarith
  have hQne : Qreal q ≠ 0 := by linarith
  have hRne : Rreal q ≠ 0 := by linarith
  have hDne : Qreal q ^ 3 - Rreal q ^ 2 ≠ 0 := hDpos.ne'
  refine ⟨τ, ?_, ?_, ?_, ?_⟩
  · rw [hE4]; exact Complex.ofReal_ne_zero.mpr hQne
  · rw [hE6]; exact Complex.ofReal_ne_zero.mpr hRne
  · rw [hE4, hE6]
    exact_mod_cast hDne
  · intro heval
    have hratio : E₄ τ ^ 3 / (E₄ τ ^ 3 - E₆ τ ^ 2) =
        ((Qreal q ^ 3 / (Qreal q ^ 3 - Rreal q ^ 2) : ℝ) : ℂ) := by
      rw [hE4, hE6]; push_cast; rfl
    have hnorm := hM_gt _ heval
    rw [hratio, Complex.norm_real, Real.norm_of_nonneg (div_nonneg (by positivity) hDpos.le)] at hnorm
    have hbig : M < Qreal q ^ 3 / (Qreal q ^ 3 - Rreal q ^ 2) := by
      rw [lt_div_iff₀ hDpos]
      have h1 : M * (Qreal q ^ 3 - Rreal q ^ 2) < 1 := by
        have := mul_lt_mul_of_pos_left hDlt hM_pos
        rwa [mul_one_div_cancel hM_pos.ne'] at this
      have h2 : (1 : ℝ) < Qreal q ^ 3 := one_lt_pow₀ hQgt1 (by decide)
      linarith
    linarith

/-- Explicit scaling parameters `(d, c)` matching `(a₁, a₂, a₃)` to `(E₂(τ), E₄(τ), E₆(τ))`. -/
theorem exists_scaling_params {τ : ℍ} (h4 : E₄ τ ≠ 0) (h6 : E₆ τ ≠ 0)
    (hD0 : E₄ τ ^ 3 - E₆ τ ^ 2 ≠ 0) {a1 a2 a3 : ℂ} (hDa : a2 ^ 3 - a3 ^ 2 ≠ 0)
    (hj : a2 ^ 3 / (a2 ^ 3 - a3 ^ 2) = E₄ τ ^ 3 / (E₄ τ ^ 3 - E₆ τ ^ 2)) :
    ∃ d c : ℂ, d ≠ 0 ∧
      d⁻¹ ^ 2 * E2 τ - 12 * c * d⁻¹ = a1 ∧
      d⁻¹ ^ 4 * E₄ τ = a2 ∧
      d⁻¹ ^ 6 * E₆ τ = a3 := by
  have ha2_3 : a2 ^ 3 = (a2 ^ 3 - a3 ^ 2) / (E₄ τ ^ 3 - E₆ τ ^ 2) * E₄ τ ^ 3 := by
    field_simp [hDa, hD0] at hj ⊢
    linear_combination hj
  have ha3_2 : a3 ^ 2 = (a2 ^ 3 - a3 ^ 2) / (E₄ τ ^ 3 - E₆ τ ^ 2) * E₆ τ ^ 2 := by
    field_simp [hDa, hD0] at hj ⊢
    linear_combination hj
  have ha2 : a2 ≠ 0 := by
    intro h0
    have hprod0 : (a2 ^ 3 - a3 ^ 2) / (E₄ τ ^ 3 - E₆ τ ^ 2) * E₄ τ ^ 3 = 0 := by
      rw [← ha2_3, h0]; norm_num
    exact mul_ne_zero (div_ne_zero hDa hD0) (pow_ne_zero 3 h4) hprod0
  have ha3 : a3 ≠ 0 := by
    intro h0
    have hprod0 : (a2 ^ 3 - a3 ^ 2) / (E₄ τ ^ 3 - E₆ τ ^ 2) * E₆ τ ^ 2 = 0 := by
      rw [← ha3_2, h0]; norm_num
    exact mul_ne_zero (div_ne_zero hDa hD0) (pow_ne_zero 2 h6) hprod0
  let lam : ℂ := E₆ τ * a2 / (E₄ τ * a3)
  have hlam_ne : lam ≠ 0 := div_ne_zero (mul_ne_zero h6 ha2) (mul_ne_zero h4 ha3)
  have hlam2 : lam ^ 2 = E₄ τ / a2 := by
    have hrel : a3 ^ 2 * E₄ τ ^ 3 = a2 ^ 3 * E₆ τ ^ 2 := by
      have h1 : a2 ^ 3 * (E₄ τ ^ 3 - E₆ τ ^ 2) = E₄ τ ^ 3 * (a2 ^ 3 - a3 ^ 2) := by
        field_simp [hDa, hD0] at hj; linear_combination hj
      linear_combination h1
    dsimp [lam]
    field_simp [h4, h6, ha2, ha3]
    linear_combination -hrel
  have hlam3 : lam ^ 3 = E₆ τ / a3 := by
    rw [pow_succ, hlam2]
    dsimp [lam]
    field_simp [h4, h6, ha2, ha3]
  obtain ⟨d, hd2⟩ := IsAlgClosed.exists_pow_nat_eq lam (by norm_num : 0 < 2)
  have hd : d ≠ 0 := by intro h0; rw [h0, zero_pow (by norm_num)] at hd2; exact hlam_ne hd2.symm
  refine ⟨d, d * (d⁻¹ ^ 2 * E2 τ - a1) / 12, hd, ?_, ?_, ?_⟩
  · field_simp [hd]; ring
  · have hd4 : d ^ 4 = E₄ τ / a2 := by
      calc d ^ 4 = (d ^ 2) ^ 2 := by ring
        _ = lam ^ 2 := by rw [hd2]
        _ = E₄ τ / a2 := hlam2
    rw [inv_pow]
    field_simp [hd, ha2]
    rw [hd4]; field_simp [ha2]
  · have hd6 : d ^ 6 = E₆ τ / a3 := by
      calc d ^ 6 = (d ^ 2) ^ 3 := by ring
        _ = lam ^ 3 := by rw [hd2]
        _ = E₆ τ / a3 := hlam3
    rw [inv_pow]
    field_simp [hd, ha3]
    rw [hd6]; field_simp [ha3]

private def E2c (z : ℂ) : ℂ := Pfun (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z))
private def E4c (z : ℂ) : ℂ := Qfun (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z))
private def E6c (z : ℂ) : ℂ := Rfun (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z))
private def U_H : Set ℂ := {z : ℂ | 0 < z.im}

private lemma norm_exp_two_pi_I_lt_one {z : ℂ} (hz : z ∈ U_H) :
    ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z)‖ < 1 := by
  rw [Complex.norm_exp]
  have hre : (2 * (Real.pi : ℂ) * Complex.I * z).re = -(2 * Real.pi * z.im) := by
    simp [Complex.mul_re, Complex.mul_im]
  rw [hre]
  exact Real.exp_lt_one_iff.mpr (by have : 0 < z.im := hz; nlinarith [Real.pi_pos])

private lemma analyticOnNhd_E2c : AnalyticOnNhd ℂ E2c U_H := fun z hz =>
  (analyticOnNhd_Pfun _ (by simpa [Metric.mem_ball, dist_zero_right] using norm_exp_two_pi_I_lt_one hz)).comp
    (((analyticAt_const (v := 2 * (Real.pi : ℂ) * Complex.I)).mul analyticAt_id).cexp)

private lemma analyticOnNhd_E4c : AnalyticOnNhd ℂ E4c U_H := fun z hz =>
  (analyticOnNhd_Qfun _ (by simpa [Metric.mem_ball, dist_zero_right] using norm_exp_two_pi_I_lt_one hz)).comp
    (((analyticAt_const (v := 2 * (Real.pi : ℂ) * Complex.I)).mul analyticAt_id).cexp)

private lemma analyticOnNhd_E6c : AnalyticOnNhd ℂ E6c U_H := fun z hz =>
  (analyticOnNhd_Rfun _ (by simpa [Metric.mem_ball, dist_zero_right] using norm_exp_two_pi_I_lt_one hz)).comp
    (((analyticAt_const (v := 2 * (Real.pi : ℂ) * Complex.I)).mul analyticAt_id).cexp)

private lemma hasDerivAt_E2c {z : ℂ} (hz : z ∈ U_H) :
    HasDerivAt E2c (2 * (Real.pi : ℂ) * Complex.I * ((E2c z ^ 2 - E4c z) / 12)) z := by
  have hq := norm_exp_two_pi_I_lt_one hz
  have h1 : HasDerivAt Pfun (deriv Pfun (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z)))
      (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z)) :=
    (analyticOnNhd_Pfun _ (by simpa [Metric.mem_ball, dist_zero_right] using hq)).differentiableAt.hasDerivAt
  have h2 : HasDerivAt (fun w : ℂ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * w))
      (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z) * (2 * (Real.pi : ℂ) * Complex.I)) z := by
    simpa [mul_comm] using ((hasDerivAt_id z).const_mul (2 * (Real.pi : ℂ) * Complex.I)).cexp
  have hcomp : HasDerivAt E2c
      (deriv Pfun (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z)) *
        (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z) * (2 * (Real.pi : ℂ) * Complex.I))) z :=
    (h1.comp z h2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
  have hval : deriv Pfun (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z)) *
      (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z) * (2 * (Real.pi : ℂ) * Complex.I)) =
      2 * (Real.pi : ℂ) * Complex.I * ((E2c z ^ 2 - E4c z) / 12) := by
    have hode := ramanujan_ode_Pfun hq
    unfold E2c E4c
    linear_combination 2 * (Real.pi : ℂ) * Complex.I * hode
  rwa [hval] at hcomp

private lemma hasDerivAt_E4c {z : ℂ} (hz : z ∈ U_H) :
    HasDerivAt E4c (2 * (Real.pi : ℂ) * Complex.I * ((E2c z * E4c z - E6c z) / 3)) z := by
  have hq := norm_exp_two_pi_I_lt_one hz
  have h1 : HasDerivAt Qfun (deriv Qfun (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z)))
      (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z)) :=
    (analyticOnNhd_Qfun _ (by simpa [Metric.mem_ball, dist_zero_right] using hq)).differentiableAt.hasDerivAt
  have h2 : HasDerivAt (fun w : ℂ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * w))
      (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z) * (2 * (Real.pi : ℂ) * Complex.I)) z := by
    simpa [mul_comm] using ((hasDerivAt_id z).const_mul (2 * (Real.pi : ℂ) * Complex.I)).cexp
  have hcomp : HasDerivAt E4c
      (deriv Qfun (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z)) *
        (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z) * (2 * (Real.pi : ℂ) * Complex.I))) z :=
    (h1.comp z h2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
  have hval : deriv Qfun (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z)) *
      (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z) * (2 * (Real.pi : ℂ) * Complex.I)) =
      2 * (Real.pi : ℂ) * Complex.I * ((E2c z * E4c z - E6c z) / 3) := by
    have hode := ramanujan_ode_Qfun hq
    unfold E2c E4c E6c
    linear_combination 2 * (Real.pi : ℂ) * Complex.I * hode
  rwa [hval] at hcomp

private lemma hasDerivAt_E6c {z : ℂ} (hz : z ∈ U_H) :
    HasDerivAt E6c (2 * (Real.pi : ℂ) * Complex.I * ((E2c z * E6c z - E4c z ^ 2) / 2)) z := by
  have hq := norm_exp_two_pi_I_lt_one hz
  have h1 : HasDerivAt Rfun (deriv Rfun (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z)))
      (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z)) :=
    (analyticOnNhd_Rfun _ (by simpa [Metric.mem_ball, dist_zero_right] using hq)).differentiableAt.hasDerivAt
  have h2 : HasDerivAt (fun w : ℂ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * w))
      (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z) * (2 * (Real.pi : ℂ) * Complex.I)) z := by
    simpa [mul_comm] using ((hasDerivAt_id z).const_mul (2 * (Real.pi : ℂ) * Complex.I)).cexp
  have hcomp : HasDerivAt E6c
      (deriv Rfun (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z)) *
        (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z) * (2 * (Real.pi : ℂ) * Complex.I))) z :=
    (h1.comp z h2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
  have hval : deriv Rfun (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z)) *
      (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z) * (2 * (Real.pi : ℂ) * Complex.I)) =
      2 * (Real.pi : ℂ) * Complex.I * ((E2c z * E6c z - E4c z ^ 2) / 2) := by
    have hode := ramanujan_ode_Rfun hq
    unfold E2c E4c E6c
    linear_combination 2 * (Real.pi : ℂ) * Complex.I * hode
  rwa [hval] at hcomp

private def wParam (τ : ℍ) (d c : ℂ) (z : ℂ) : ℂ :=
  (1 - 2 * (Real.pi : ℂ) * Complex.I * c * d * (z - (τ : ℂ))) / d

private def sParam (τ : ℍ) (d c : ℂ) (t : ℂ) : ℂ :=
  (τ : ℂ) + t / (2 * (Real.pi : ℂ) * Complex.I * d * (c * t + d))

private def uParam (d c : ℂ) (t : ℂ) : ℂ := (c * t + d)⁻¹

private def pParam (τ : ℍ) (d c : ℂ) (t : ℂ) : ℂ :=
  uParam d c t ^ 2 * E2c (sParam τ d c t) - 12 * c * uParam d c t

private def qParam (τ : ℍ) (d c : ℂ) (t : ℂ) : ℂ :=
  uParam d c t ^ 4 * E4c (sParam τ d c t)

private def rParam (τ : ℍ) (d c : ℂ) (t : ℂ) : ℂ :=
  uParam d c t ^ 6 * E6c (sParam τ d c t)

private lemma analyticOnNhd_eval3 {f0 f1 f2 : ℂ → ℂ} {S : Set ℂ}
    (h0 : AnalyticOnNhd ℂ f0 S) (h1 : AnalyticOnNhd ℂ f1 S) (h2 : AnalyticOnNhd ℂ f2 S)
    (G : MvPolynomial (Fin 3) ℂ) :
    AnalyticOnNhd ℂ (fun x => MvPolynomial.eval ![f0 x, f1 x, f2 x] G) S := by
  induction G using MvPolynomial.induction_on with
  | C a =>
    intro x _
    convert analyticAt_const (𝕜 := ℂ) (x := x) (v := a) using 1
    ext y; simp
  | add f g hf hg =>
    intro x hx
    convert (hf x hx).add (hg x hx) using 1
    ext y; exact map_add _ f g
  | mul_X f i hf =>
    intro x hx
    have hXi : AnalyticAt ℂ (fun y => (![f0 y, f1 y, f2 y] : Fin 3 → ℂ) i) x := by
      match i with
      | 0 => exact h0 x hx
      | 1 => exact h1 x hx
      | 2 => exact h2 x hx
    convert (hf x hx).mul hXi using 1
    ext y; simp [map_mul]

private lemma eval3_iteratedDeriv_eq_DRam {p q r : ℂ → ℂ} {V : Set ℂ} (hV : IsOpen V)
    (hp : ∀ t ∈ V, HasDerivAt p ((p t ^ 2 - q t) / 12) t)
    (hq : ∀ t ∈ V, HasDerivAt q ((p t * q t - r t) / 3) t)
    (hr : ∀ t ∈ V, HasDerivAt r ((p t * r t - q t ^ 2) / 2) t) :
    ∀ (n : ℕ) (G : MvPolynomial (Fin 3) ℂ), ∀ t ∈ V,
      iteratedDeriv n (fun x => MvPolynomial.eval ![p x, q x, r x] G) t =
        MvPolynomial.eval ![p t, q t, r t] ((DRam^[n]) G) := by
  have hpoly_deriv : ∀ (G : MvPolynomial (Fin 3) ℂ), ∀ t ∈ V,
      HasDerivAt (fun x => MvPolynomial.eval ![p x, q x, r x] G)
        (MvPolynomial.eval ![p t, q t, r t] (DRam G)) t := by
    intro G t ht
    induction G using MvPolynomial.induction_on with
    | C a =>
      have h0 : HasDerivAt (fun _ : ℂ => a) 0 t := hasDerivAt_const t a
      exact h0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => by simp)
        |>.congr_deriv (by simp)
    | add f g hf hg =>
      exact (hf.add hg).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => by simp [map_add])
        |>.congr_deriv (by simp [map_add])
    | mul_X f i hf =>
      have hXi : HasDerivAt (fun x => (![p x, q x, r x] : Fin 3 → ℂ) i)
          (MvPolynomial.eval ![p t, q t, r t] (DRam (MvPolynomial.X i))) t := by
        match i with
        | 0 => exact (hp t ht).congr_deriv (by simp [DRam_X0, div_eq_mul_inv])
        | 1 => exact (hq t ht).congr_deriv (by simp [DRam_X1, div_eq_mul_inv])
        | 2 => exact (hr t ht).congr_deriv (by simp [DRam_X2, div_eq_mul_inv])
      exact (hf.mul hXi).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => by simp [map_mul])
        |>.congr_deriv (by
          simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, MvPolynomial.eval_X]
          ring)
  intro n
  induction n with
  | zero => intro G t _; simp
  | succ n ih =>
    intro G t ht
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv n (fun x => MvPolynomial.eval ![p x, q x, r x] G) =ᶠ[𝓝 t]
        (fun x => MvPolynomial.eval ![p x, q x, r x] ((DRam^[n]) G)) := by
      filter_upwards [hV.mem_nhds ht] with x hx
      exact ih G x hx
    rw [hev.deriv_eq, (hpoly_deriv ((DRam^[n]) G) t ht).deriv, Function.iterate_succ_apply']

private lemma eval_pqr_eventually_zero {τ : ℍ} {d c : ℂ} (hd : d ≠ 0)
    {F : MvPolynomial (Fin 3) ℂ}
    (hzero : ∀ n : ℕ, MvPolynomial.eval
      ![d⁻¹ ^ 2 * E2 τ - 12 * c * d⁻¹, d⁻¹ ^ 4 * E₄ τ, d⁻¹ ^ 6 * E₆ τ] ((DRam^[n]) F) = 0) :
    (fun x => MvPolynomial.eval ![pParam τ d c x, qParam τ d c x, rParam τ d c x] F) =ᶠ[𝓝 0] 0 := by
  have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  let s := sParam τ d c
  let u := uParam d c
  let p := pParam τ d c
  let q := qParam τ d c
  let r := rParam τ d c
  let V : Set ℂ := {t : ℂ | c * t + d ≠ 0 ∧ s t ∈ U_H}
  have hs_an0 : AnalyticOnNhd ℂ s {t : ℂ | c * t + d ≠ 0} := fun t ht => by
    have h1 : AnalyticAt ℂ (fun x : ℂ => 2 * (Real.pi : ℂ) * Complex.I * d * (c * x + d)) t :=
      ((analyticAt_const (v := 2 * (Real.pi : ℂ) * Complex.I * d)).mul
        (((analyticAt_const (v := c)).mul analyticAt_id).add (analyticAt_const (v := d)))).congr
        (Filter.Eventually.of_forall fun _ => rfl)
    exact ((analyticAt_const (v := (τ : ℂ))).add
      (analyticAt_id.div h1 (mul_ne_zero (mul_ne_zero h2piI hd) ht))).congr
      (Filter.Eventually.of_forall fun _ => rfl)
  have hV_open : IsOpen V := by
    have hV1 : IsOpen {t : ℂ | c * t + d ≠ 0} :=
      isOpen_ne.preimage ((continuous_const.mul continuous_id).add continuous_const)
    have hs_cont : ContinuousOn s {t : ℂ | c * t + d ≠ 0} := fun t ht =>
      (hs_an0 t ht).continuousAt.continuousWithinAt
    have hU_open : IsOpen U_H := isOpen_lt continuous_const Complex.continuous_im
    exact hs_cont.isOpen_inter_preimage hV1 hU_open
  have h0V : (0 : ℂ) ∈ V := ⟨by simp [hd], by simp [s, sParam, U_H, τ.im_pos]⟩
  have hds : ∀ t ∈ V, HasDerivAt s (u t ^ 2 / (2 * (Real.pi : ℂ) * Complex.I)) t := fun t ht => by
    have hlin : HasDerivAt (fun x : ℂ => c * x + d) c t := by
      simpa using ((hasDerivAt_id t).const_mul c).add_const d
    have hden : HasDerivAt (fun x : ℂ => 2 * (Real.pi : ℂ) * Complex.I * d * (c * x + d))
        (2 * (Real.pi : ℂ) * Complex.I * d * c) t := hlin.const_mul _
    have hden_ne : 2 * (Real.pi : ℂ) * Complex.I * d * (c * t + d) ≠ 0 :=
      mul_ne_zero (mul_ne_zero h2piI hd) ht.1
    have hadd : HasDerivAt s _ t :=
      (((hasDerivAt_id t).div hden hden_ne).const_add (τ : ℂ)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ => rfl)
    exact hadd.congr_deriv (by dsimp [u, uParam]; field_simp [h2piI, hd, ht.1]; ring)
  have hdu : ∀ t ∈ V, HasDerivAt u (-c * u t ^ 2) t := fun t ht => by
    have hlin : HasDerivAt (fun x : ℂ => c * x + d) c t := by
      simpa using ((hasDerivAt_id t).const_mul c).add_const d
    have hinv : HasDerivAt u _ t :=
      (hlin.inv ht.1).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
    exact hinv.congr_deriv (by dsimp [u, uParam]; field_simp [ht.1])
  have hdp : ∀ t ∈ V, HasDerivAt p ((p t ^ 2 - q t) / 12) t := fun t ht => by
    have h1 := ((hdu t ht).pow 2).mul ((hasDerivAt_E2c ht.2).comp t (hds t ht))
    have h2 := (hdu t ht).const_mul (12 * c)
    have h3 : HasDerivAt p _ t :=
      (h1.sub h2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
    exact h3.congr_deriv (by
      dsimp only [Function.comp_apply, Pi.pow_apply, Nat.cast_ofNat]
      dsimp [p, pParam, q, qParam]; field_simp [h2piI]; ring)
  have hdq : ∀ t ∈ V, HasDerivAt q ((p t * q t - r t) / 3) t := fun t ht => by
    have h1 : HasDerivAt q _ t :=
      (((hdu t ht).pow 4).mul ((hasDerivAt_E4c ht.2).comp t (hds t ht))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ => rfl)
    exact h1.congr_deriv (by
      dsimp only [Function.comp_apply, Pi.pow_apply, Nat.cast_ofNat]
      dsimp [p, pParam, q, qParam, r, rParam]; field_simp [h2piI]; ring)
  have hdr : ∀ t ∈ V, HasDerivAt r ((p t * r t - q t ^ 2) / 2) t := fun t ht => by
    have h1 : HasDerivAt r _ t :=
      (((hdu t ht).pow 6).mul ((hasDerivAt_E6c ht.2).comp t (hds t ht))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ => rfl)
    exact h1.congr_deriv (by
      dsimp only [Function.comp_apply, Pi.pow_apply, Nat.cast_ofNat]
      dsimp [p, pParam, q, qParam, r, rParam]; field_simp [h2piI]; ring)
  have hs_an : AnalyticOnNhd ℂ s V := fun t ht => hs_an0 t ht.1
  have hu_an : AnalyticOnNhd ℂ u V := fun t ht =>
    ((((analyticAt_const (v := c)).mul analyticAt_id).add (analyticAt_const (v := d))).inv ht.1).congr
      (Filter.Eventually.of_forall fun _ => rfl)
  have hp_an : AnalyticOnNhd ℂ p V := fun t ht =>
    (((hu_an t ht).pow 2 |>.mul ((analyticOnNhd_E2c (s t) ht.2).comp (hs_an t ht))).sub
      ((analyticAt_const (v := 12 * c)).mul (hu_an t ht))).congr
      (Filter.Eventually.of_forall fun _ => rfl)
  have hq_an : AnalyticOnNhd ℂ q V := fun t ht =>
    ((hu_an t ht).pow 4 |>.mul ((analyticOnNhd_E4c (s t) ht.2).comp (hs_an t ht))).congr
      (Filter.Eventually.of_forall fun _ => rfl)
  have hr_an : AnalyticOnNhd ℂ r V := fun t ht =>
    ((hu_an t ht).pow 6 |>.mul ((analyticOnNhd_E6c (s t) ht.2).comp (hs_an t ht))).congr
      (Filter.Eventually.of_forall fun _ => rfl)
  have hpoly_an : AnalyticAt ℂ (fun t => MvPolynomial.eval ![p t, q t, r t] F) 0 :=
    analyticOnNhd_eval3 hp_an hq_an hr_an F 0 h0V
  have hiter := eval3_iteratedDeriv_eq_DRam hV_open hdp hdq hdr
  have h0_vals : ![p 0, q 0, r 0] =
      ![d⁻¹ ^ 2 * E2 τ - 12 * c * d⁻¹, d⁻¹ ^ 4 * E₄ τ, d⁻¹ ^ 6 * E₆ τ] := by
    have hE20 : E2c (sParam τ d c 0) = E2 τ := by simp [sParam, E2c, Pfun_eq_E2]
    have hE40 : E4c (sParam τ d c 0) = E₄ τ := by simp [sParam, E4c, Qfun_eq_E₄]
    have hE60 : E6c (sParam τ d c 0) = E₆ τ := by simp [sParam, E6c, Rfun_eq_E₆]
    simp [p, pParam, q, qParam, r, rParam, uParam, hE20, hE40, hE60]
  have hord_top : analyticOrderAt (fun x => MvPolynomial.eval ![p x, q x, r x] F) 0 = ⊤ := by
    by_contra hne
    obtain ⟨m, hm⟩ : ∃ m : ℕ, analyticOrderAt (fun x => MvPolynomial.eval ![p x, q x, r x] F) 0 = m :=
      ⟨(analyticOrderAt (fun x => MvPolynomial.eval ![p x, q x, r x] F) 0).toNat,
        (ENat.natCast_toNat hne).symm⟩
    have hle : ((m + 1 : ℕ) : ℕ∞) ≤ analyticOrderAt (fun x => MvPolynomial.eval ![p x, q x, r x] F) 0 := by
      rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hpoly_an]
      intro i _
      rw [hiter i F 0 h0V, h0_vals, hzero i]
    rw [hm] at hle
    exact Nat.not_succ_le_self m (ENat.natCast_le_natCast.mp hle)
  exact analyticOrderAt_eq_top.mp hord_top

private lemma Gfun_zero_of_DRam_iter_zero {τ : ℍ} {d c : ℂ} (hd : d ≠ 0)
    {F : MvPolynomial (Fin 3) ℂ}
    (hzero : ∀ n : ℕ, MvPolynomial.eval
      ![d⁻¹ ^ 2 * E2 τ - 12 * c * d⁻¹, d⁻¹ ^ 4 * E₄ τ, d⁻¹ ^ 6 * E₆ τ] ((DRam^[n]) F) = 0) :
    ∀ z : ℍ, MvPolynomial.eval
      ![wParam τ d c (z : ℂ) ^ 2 * E2c (z : ℂ) - 12 * c * wParam τ d c (z : ℂ),
        wParam τ d c (z : ℂ) ^ 4 * E4c (z : ℂ),
        wParam τ d c (z : ℂ) ^ 6 * E6c (z : ℂ)] F = 0 := by
  have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hf_ev0 := eval_pqr_eventually_zero hd hzero
  -- Reparametrize onto `U_H` via `wParam τ d c z = (1 - 2πi c d (z - τ)) / d`.
  let w : ℂ → ℂ := wParam τ d c
  let Gfun : ℂ → ℂ := fun z =>
    MvPolynomial.eval ![w z ^ 2 * E2c z - 12 * c * w z, w z ^ 4 * E4c z, w z ^ 6 * E6c z] F
  have hw_an : AnalyticOnNhd ℂ w U_H := fun z _ =>
    ((analyticAt_const (v := (1 : ℂ))).sub
      ((analyticAt_const (v := 2 * (Real.pi : ℂ) * Complex.I * c * d)).mul
        (analyticAt_id.sub (analyticAt_const (v := (τ : ℂ)))))).div
      (analyticAt_const (v := d)) hd
  have hG_an : AnalyticOnNhd ℂ Gfun U_H :=
    analyticOnNhd_eval3
      (fun z hz => (((hw_an z hz).pow 2).mul (analyticOnNhd_E2c z hz)).sub
        ((analyticAt_const (v := 12 * c)).mul (hw_an z hz)))
      (fun z hz => ((hw_an z hz).pow 4).mul (analyticOnNhd_E4c z hz))
      (fun z hz => ((hw_an z hz).pow 6).mul (analyticOnNhd_E6c z hz))
      F
  have hG_ev0 : Gfun =ᶠ[𝓝 (τ : ℂ)] 0 := by
    let tinv : ℂ → ℂ := fun z => 2 * (Real.pi : ℂ) * Complex.I * d * (z - (τ : ℂ)) / w z
    have hw_tau : w (τ : ℂ) = d⁻¹ := by simp [w, wParam, div_eq_mul_inv]
    have hw_tau_ne : w (τ : ℂ) ≠ 0 := by rw [hw_tau]; exact inv_ne_zero hd
    have hw_cont : ContinuousAt w (τ : ℂ) := (hw_an (τ : ℂ) τ.im_pos).continuousAt
    have ht_an : AnalyticAt ℂ tinv (τ : ℂ) :=
      ((analyticAt_const (v := 2 * (Real.pi : ℂ) * Complex.I * d)).mul
        (analyticAt_id.sub (analyticAt_const (v := (τ : ℂ))))).div
        (hw_an (τ : ℂ) τ.im_pos) hw_tau_ne
    have ht_cont : ContinuousAt tinv (τ : ℂ) := ht_an.continuousAt
    have ht_tau : tinv (τ : ℂ) = 0 := by simp [tinv]
    have ht_tend : Tendsto tinv (𝓝 (τ : ℂ)) (𝓝 0) := by
      simpa [ht_tau] using ht_cont.tendsto
    filter_upwards [ht_tend.eventually hf_ev0, hw_cont.eventually (isOpen_ne.mem_nhds hw_tau_ne)] with z hfz hwz
    have hctd : c * tinv z + d = (w z)⁻¹ := by
      have hw_def : 2 * (Real.pi : ℂ) * Complex.I * c * d * (z - (τ : ℂ)) = 1 - d * w z := by
        dsimp [w, wParam]; field_simp [hd]; ring
      dsimp [tinv]
      field_simp [hwz]
      linear_combination hw_def
    have hu_eq : uParam d c (tinv z) = w z := by dsimp [uParam]; rw [hctd, inv_inv]
    have hs_eq : sParam τ d c (tinv z) = z := by
      dsimp [sParam, tinv]
      rw [hctd]
      field_simp [h2piI, hd, hwz]
      ring
    change Gfun z = 0
    dsimp [Gfun]
    have hpe : pParam τ d c (tinv z) = w z ^ 2 * E2c z - 12 * c * w z := by
      dsimp [pParam]; rw [hu_eq, hs_eq]
    have hqe : qParam τ d c (tinv z) = w z ^ 4 * E4c z := by
      dsimp [qParam]; rw [hu_eq, hs_eq]
    have hre : rParam τ d c (tinv z) = w z ^ 6 * E6c z := by
      dsimp [rParam]; rw [hu_eq, hs_eq]
    rw [← hpe, ← hqe, ← hre]
    exact hfz
  have hU_pre : IsPreconnected U_H := by
    have hconv : Convex ℝ U_H := fun x hx y hy a b ha hb hab => by
      change 0 < (a • x + b • y).im
      have h1 : (a • x + b • y).im = a * x.im + b * y.im := by simp [Complex.add_im]
      rw [h1]
      have hx' : 0 < x.im := hx
      have hy' : 0 < y.im := hy
      by_cases ha0 : a = 0
      · subst ha0; have hb1 : b = 1 := by linarith
        subst hb1; nlinarith
      · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        nlinarith
    exact hconv.isPreconnected
  exact fun z =>
    hG_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero hU_pre τ.im_pos hG_ev0 z.im_pos

private lemma eq_zero_of_Gfun_zero {τ : ℍ} {d c : ℂ} (hd : d ≠ 0)
    {F : MvPolynomial (Fin 3) ℂ}
    (hG_all : ∀ z : ℍ, MvPolynomial.eval
      ![wParam τ d c (z : ℂ) ^ 2 * E2c (z : ℂ) - 12 * c * wParam τ d c (z : ℂ),
        wParam τ d c (z : ℂ) ^ 4 * E4c (z : ℂ),
        wParam τ d c (z : ℂ) ^ 6 * E6c (z : ℂ)] F = 0) :
    F = 0 := by
  have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  let w : ℂ → ℂ := wParam τ d c
  let Gfun : ℂ → ℂ := fun z =>
    MvPolynomial.eval ![w z ^ 2 * E2c z - 12 * c * w z, w z ^ 4 * E4c z, w z ^ 6 * E6c z] F
  -- Conclude `F = 0`: separate `c = 0` and `c ≠ 0`.
  by_cases hc0 : c = 0
  · subst hc0
    let scale : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] MvPolynomial (Fin 3) ℂ :=
      MvPolynomial.aeval ![MvPolynomial.C (d⁻¹ ^ 2) * MvPolynomial.X 0,
        MvPolynomial.C (d⁻¹ ^ 4) * MvPolynomial.X 1,
        MvPolynomial.C (d⁻¹ ^ 6) * MvPolynomial.X 2]
    let scaleInv : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] MvPolynomial (Fin 3) ℂ :=
      MvPolynomial.aeval ![MvPolynomial.C (d ^ 2) * MvPolynomial.X 0,
        MvPolynomial.C (d ^ 4) * MvPolynomial.X 1,
        MvPolynomial.C (d ^ 6) * MvPolynomial.X 2]
    have hcomp : scaleInv.comp scale = AlgHom.id ℂ _ := by
      ext i
      match i with
      | 0 =>
        simp only [AlgHom.comp_apply, AlgHom.id_apply, scale, scaleInv, MvPolynomial.aeval_X,
          Matrix.cons_val_zero, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
        rw [← mul_assoc, ← map_mul, ← mul_pow, inv_mul_cancel₀ hd, one_pow, map_one, one_mul]
      | 1 =>
        simp only [AlgHom.comp_apply, AlgHom.id_apply, scale, scaleInv, MvPolynomial.aeval_X,
          Matrix.cons_val_one, Matrix.cons_val_zero, map_mul, MvPolynomial.aeval_C,
          MvPolynomial.algebraMap_eq]
        rw [← mul_assoc, ← map_mul, ← mul_pow, inv_mul_cancel₀ hd, one_pow, map_one, one_mul]
      | 2 =>
        simp only [AlgHom.comp_apply, AlgHom.id_apply, scale, scaleInv, MvPolynomial.aeval_X,
          Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, map_mul, MvPolynomial.aeval_C,
          MvPolynomial.algebraMap_eq]
        rw [← mul_assoc, ← map_mul, ← mul_pow, inv_mul_cancel₀ hd, one_pow, map_one, one_mul]
    have hscale0 : scale F = 0 := by
      apply eval_E2_E₄_E₆_injective
      intro z
      have hev : MvPolynomial.eval ![E2 z, E₄ z, E₆ z] (scale F) = Gfun (z : ℂ) := by
        change (MvPolynomial.aeval ![E2 z, E₄ z, E₆ z]).comp scale F =
          MvPolynomial.aeval _ F
        congr 1
        ext i
        match i with
        | 0 => simp [scale, w, wParam, E2c, Pfun_eq_E2, div_eq_mul_inv]
        | 1 => simp [scale, w, wParam, E4c, Qfun_eq_E₄, div_eq_mul_inv]
        | 2 => simp [scale, w, wParam, E6c, Rfun_eq_E₆, div_eq_mul_inv]
      exact hev.trans (hG_all z)
    have hF0 := congrArg scaleInv hscale0
    rw [map_zero] at hF0
    have hId : scaleInv (scale F) = F := congrFun (congrArg DFunLike.coe hcomp) F
    rwa [hId] at hF0
  · by_contra hF0
    let wt : Fin 3 → ℕ := ![2, 4, 6]
    have hsupp_ne : F.support.Nonempty := MvPolynomial.support_nonempty.mpr hF0
    let K : ℕ := F.support.sup (Finsupp.weight wt)
    let FK : MvPolynomial (Fin 3) ℂ := MvPolynomial.weightedHomogeneousComponent wt K F
    have hFK_ne : FK ≠ 0 := by
      obtain ⟨e0, he0, hmax⟩ := Finset.exists_mem_eq_sup F.support hsupp_ne (Finsupp.weight wt)
      intro h0
      have hc := congrArg (fun g : MvPolynomial (Fin 3) ℂ => g.coeff e0) h0
      rw [MvPolynomial.coeff_weightedHomogeneousComponent, ite_eq_left_iff.mpr (fun h => False.elim (h hmax.symm)),
        AddMonoidAlgebra.coeff_zero] at hc
      exact (MvPolynomial.mem_support_iff.mp he0) hc
    have hFK_zero : ∀ z : ℍ, MvPolynomial.eval ![E2 z, E₄ z, E₆ z] FK = 0 := by
      intro z
      let phi : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] Polynomial ℂ :=
        MvPolynomial.aeval ![
          Polynomial.C (E2 z) * Polynomial.X ^ 2 - Polynomial.C (12 * c) * Polynomial.X,
          Polynomial.C (E₄ z) * Polynomial.X ^ 4,
          Polynomial.C (E₆ z) * Polynomial.X ^ 6]
      let U : Polynomial ℂ := phi F
      have hU_eval : ∀ n : ℕ, U.eval (w ((z : ℂ) + (n : ℂ))) = 0 := by
        intro n
        let zn : ℍ := ⟨(z : ℂ) + (n : ℂ), by simp [z.im_pos]⟩
        have hexp_per : Complex.exp (2 * Real.pi * Complex.I * (zn : ℂ)) =
            Complex.exp (2 * Real.pi * Complex.I * (z : ℂ)) := by
          have harg : 2 * (Real.pi : ℂ) * Complex.I * ((z : ℂ) + (n : ℂ)) =
              2 * (Real.pi : ℂ) * Complex.I * (z : ℂ) + (n : ℂ) * (2 * Real.pi * Complex.I) := by ring
          change Complex.exp (2 * Real.pi * Complex.I * ((z : ℂ) + (n : ℂ))) = _
          rw [harg, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, mul_one]
        have hE2n : E2c (zn : ℂ) = E2 z := by rw [E2c, hexp_per, Pfun_eq_E2]
        have hE4n : E4c (zn : ℂ) = E₄ z := by rw [E4c, hexp_per, Qfun_eq_E₄]
        have hE6n : E6c (zn : ℂ) = E₆ z := by rw [E6c, hexp_per, Rfun_eq_E₆]
        have hev : Polynomial.aeval (w (zn : ℂ)) (phi F) = Gfun (zn : ℂ) := by
          change (Polynomial.aeval (w (zn : ℂ))).comp phi F = MvPolynomial.aeval _ F
          congr 1
          ext i
          match i with
          | 0 =>
            simp only [AlgHom.comp_apply, phi, MvPolynomial.aeval_X, Matrix.cons_val_zero,
              map_sub, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
              Algebra.algebraMap_eq_smul_one, smul_eq_mul, mul_one, hE2n]
            ring
          | 1 =>
            simp only [AlgHom.comp_apply, phi, MvPolynomial.aeval_X, Matrix.cons_val_one,
              Matrix.cons_val_zero, map_mul, map_pow, Polynomial.aeval_C,
              Polynomial.aeval_X, Algebra.algebraMap_eq_smul_one, smul_eq_mul, mul_one, hE4n]
            ring
          | 2 =>
            simp only [AlgHom.comp_apply, phi, MvPolynomial.aeval_X, Matrix.cons_val_two,
              Matrix.tail_cons, Matrix.head_cons, map_mul, map_pow, Polynomial.aeval_C,
              Polynomial.aeval_X, Algebra.algebraMap_eq_smul_one, smul_eq_mul, mul_one, hE6n]
            ring
        have h0 := hG_all zn
        simpa [U, zn, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using hev.trans h0
      have hinj : Function.Injective (fun n : ℕ => w ((z : ℂ) + (n : ℂ))) := by
        intro a b hab
        dsimp only at hab
        have hdiff : w ((z : ℂ) + (a : ℂ)) - w ((z : ℂ) + (b : ℂ)) =
            -(2 * (Real.pi : ℂ) * Complex.I * c) * ((a : ℂ) - (b : ℂ)) := by
          dsimp [w, wParam]; field_simp [hd]; ring
        rw [hab, sub_self] at hdiff
        have hcoef : -(2 * (Real.pi : ℂ) * Complex.I * c) ≠ 0 :=
          neg_ne_zero.mpr (mul_ne_zero h2piI hc0)
        have hsub0 : (a : ℂ) - (b : ℂ) = 0 :=
          (mul_eq_zero.mp hdiff.symm).resolve_left hcoef
        exact Nat.cast_injective (sub_eq_zero.mp hsub0)
      have hU0 : U = 0 := by
        by_contra hne
        have hfin : (U.roots.toFinset : Set ℂ).Finite := Finset.finite_toSet _
        have hsub : Set.range (fun n : ℕ => w ((z : ℂ) + (n : ℂ))) ⊆ (U.roots.toFinset : Set ℂ) := by
          rintro _ ⟨n, rfl⟩
          simp [Polynomial.mem_roots hne, hU_eval n]
        exact Set.infinite_range_of_injective hinj (hfin.subset hsub)
      have hUc : U.coeff K = 0 := by rw [hU0, Polynomial.coeff_zero]
      rw [← hUc]
      -- Compute `U.coeff K` = `MvPolynomial.eval ![E2 z, E₄ z, E₆ z] FK`.
      have hbase_deg : (Polynomial.C (E2 z) * Polynomial.X ^ 2 -
          Polynomial.C (12 * c) * Polynomial.X).natDegree ≤ 2 := by
        refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
        · exact Polynomial.natDegree_C_mul_X_pow_le _ 2
        · rw [← pow_one Polynomial.X]
          exact (Polynomial.natDegree_C_mul_X_pow_le _ 1).trans (by omega)
      have hpow_deg : ∀ n : ℕ, ((Polynomial.C (E2 z) * Polynomial.X ^ 2 -
          Polynomial.C (12 * c) * Polynomial.X) ^ n).natDegree ≤ 2 * n := fun n => by
        refine (Polynomial.natDegree_pow_le).trans ?_
        calc n * _ ≤ n * 2 := Nat.mul_le_mul_left _ hbase_deg
          _ = 2 * n := by ring
      have hpow_top : ∀ n : ℕ, ((Polynomial.C (E2 z) * Polynomial.X ^ 2 -
          Polynomial.C (12 * c) * Polynomial.X) ^ n).coeff (2 * n) = (E2 z) ^ n := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          rw [pow_succ, Polynomial.coeff_mul]
          have h2 : 2 * (n + 1) = 2 * n + 2 := by ring
          rw [h2, Finset.sum_eq_single (2 * n, 2)]
          · rw [ih, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
              ite_eq_left_iff.mpr (fun h => False.elim (h rfl)),
              Polynomial.coeff_C_mul, Polynomial.coeff_X]
            simp [pow_succ]
          · intro p hp hne
            rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
            by_cases hp1 : 2 * n < p.1
            · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hpow_deg n) hp1), zero_mul]
            · by_cases hp2 : 2 < p.2
              · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hbase_deg hp2), mul_zero]
              · exfalso; apply hne; ext <;> omega
          · intro hnot
            exact False.elim (hnot (Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl))
      have hU_sum : U = ∑ e ∈ F.support,
          Polynomial.C (F.coeff e) *
            ((Polynomial.C (E2 z) * Polynomial.X ^ 2 - Polynomial.C (12 * c) * Polynomial.X) ^ e 0 *
            (Polynomial.C (E₄ z) * Polynomial.X ^ 4) ^ e 1 *
            (Polynomial.C (E₆ z) * Polynomial.X ^ 6) ^ e 2) := by
        dsimp [U]
        conv_lhs => rw [F.as_sum, map_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        have hmon : MvPolynomial.monomial e (F.coeff e) =
            MvPolynomial.C (F.coeff e) * MvPolynomial.X 0 ^ e 0 *
              MvPolynomial.X 1 ^ e 1 * MvPolynomial.X 2 ^ e 2 := by
          rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
            Fin.prod_univ_three]
          ring
        rw [hmon, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow]
        simp only [phi, MvPolynomial.aeval_C, MvPolynomial.aeval_X, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
          Algebra.algebraMap_eq_smul_one, Polynomial.smul_eq_C_mul, mul_one, mul_assoc]
      have hFK_sum : MvPolynomial.eval ![E2 z, E₄ z, E₆ z] FK =
          ∑ e ∈ F.support, if Finsupp.weight wt e = K then
            F.coeff e * (E2 z) ^ e 0 * (E₄ z) ^ e 1 * (E₆ z) ^ e 2 else 0 := by
        rw [FK.as_sum, map_sum]
        have hsub : FK.support ⊆ F.support := by
          intro e he
          rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_weightedHomogeneousComponent] at he
          rw [MvPolynomial.mem_support_iff]
          split_ifs at he with hw
          · exact he
          · exact False.elim (he rfl)
        rw [Finset.sum_subset hsub (fun e _ he => by
          rw [MvPolynomial.mem_support_iff, not_not] at he; simp [he])]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
          Fin.prod_univ_three, MvPolynomial.coeff_weightedHomogeneousComponent]
        split_ifs with hw
        · simp [mul_assoc]
        · simp
      rw [hFK_sum, hU_sum]
      symm
      change Polynomial.lcoeff ℂ K _ = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun e he => ?_
      simp only [Polynomial.lcoeff_apply]
      have hterm : Polynomial.C (F.coeff e) *
          ((Polynomial.C (E2 z) * Polynomial.X ^ 2 - Polynomial.C (12 * c) * Polynomial.X) ^ e 0 *
            (Polynomial.C (E₄ z) * Polynomial.X ^ 4) ^ e 1 *
            (Polynomial.C (E₆ z) * Polynomial.X ^ 6) ^ e 2) =
          Polynomial.C (F.coeff e * (E₄ z) ^ e 1 * (E₆ z) ^ e 2) *
            ((Polynomial.C (E2 z) * Polynomial.X ^ 2 - Polynomial.C (12 * c) * Polynomial.X) ^ e 0 *
              Polynomial.X ^ (4 * e 1 + 6 * e 2)) := by
        simp only [mul_pow, ← Polynomial.C_pow, ← pow_mul, pow_add, map_mul]
        ring
      rw [hterm, Polynomial.coeff_C_mul]
      have hleK : Finsupp.weight wt e ≤ K := Finset.le_sup (f := Finsupp.weight wt) he
      have hw_eq : Finsupp.weight wt e = e 0 * 2 + e 1 * 4 + e 2 * 6 := by
        simp [wt, Finsupp.weight_eq_sum, Fin.sum_univ_three]
      split_ifs with hw
      · have hKeq : K = 2 * e 0 + (4 * e 1 + 6 * e 2) := by omega
        rw [hKeq, Polynomial.coeff_mul_X_pow, hpow_top (e 0)]
        ring
      · have hlt : 2 * e 0 + (4 * e 1 + 6 * e 2) < K := by omega
        by_cases hge : 4 * e 1 + 6 * e 2 ≤ K
        · have hKsub : K = (K - (4 * e 1 + 6 * e 2)) + (4 * e 1 + 6 * e 2) := by omega
          rw [hKsub, Polynomial.coeff_mul_X_pow]
          have hgt : ((Polynomial.C (E2 z) * Polynomial.X ^ 2 -
              Polynomial.C (12 * c) * Polynomial.X) ^ e 0).natDegree < K - (4 * e 1 + 6 * e 2) :=
            lt_of_le_of_lt (hpow_deg (e 0)) (by omega)
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, mul_zero]
        · rw [Polynomial.coeff_mul_X_pow']
          rw [ite_eq_right_iff.mpr (fun h => False.elim (hge h)), mul_zero]
    exact hFK_ne (eval_E2_E₄_E₆_injective FK hFK_zero)

/-- If all `DRam`-iterates of `F` vanish at `(d⁻² E₂(τ) - 12 c d⁻¹, d⁻⁴ E₄(τ), d⁻⁶ E₆(τ))`,
then `F = 0`. -/
theorem eval_DRam_iter_zero_imp_eq_zero {τ : ℍ} {d c : ℂ} (hd : d ≠ 0)
    {F : MvPolynomial (Fin 3) ℂ}
    (hzero : ∀ n : ℕ, MvPolynomial.eval
      ![d⁻¹ ^ 2 * E2 τ - 12 * c * d⁻¹, d⁻¹ ^ 4 * E₄ τ, d⁻¹ ^ 6 * E₆ τ] ((DRam^[n]) F) = 0) :
    F = 0 :=
  eq_zero_of_Gfun_zero hd (Gfun_zero_of_DRam_iter_zero hd hzero)

end
end Nesterenko1996
