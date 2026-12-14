import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Probability.Distributions.Beta
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open MeasureTheory Set

namespace TfcRadialMoment

private theorem betaMoment {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    IntegrableOn (fun x : ℝ => x ^ (u - 1) * (1 - x) ^ (v - 1)) (Ioo 0 1) ∧
      (∫ x in Ioo (0 : ℝ) 1, x ^ (u - 1) * (1 - x) ^ (v - 1)) =
        Real.Gamma u * Real.Gamma v / Real.Gamma (u + v) := by
  let f : ℝ → ℂ := fun x => (x : ℂ) ^ ((u : ℂ) - 1) * (1 - (x : ℂ)) ^ ((v : ℂ) - 1)
  have hInt : IntegrableOn f (Ioc (0 : ℝ) 1) :=
    (Complex.betaIntegral_convergent (u := u) (v := v) (by simpa) (by simpa)).1
  have hIoo : IntegrableOn f (Ioo (0 : ℝ) 1) := hInt.mono_set Ioo_subset_Ioc_self
  have hcast (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
      (f x).re = x ^ (u - 1) * (1 - x) ^ (v - 1) := by
    dsimp only [f]
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_sub,
      ← Complex.ofReal_sub, ← Complex.ofReal_cpow hx.1.le,
      ← Complex.ofReal_cpow (sub_nonneg.mpr hx.2.le), ← Complex.ofReal_mul, Complex.ofReal_re]
  refine ⟨(hIoo.re).congr_fun hcast measurableSet_Ioo, ?_⟩
  calc
    _ = ∫ x in Ioo (0 : ℝ) 1, (f x).re :=
      setIntegral_congr_fun measurableSet_Ioo fun x hx => (hcast x hx).symm
    _ = (∫ x in Ioo (0 : ℝ) 1, f x).re := integral_re hIoo
    _ = (Complex.betaIntegral u v).re := by
      rw [Complex.betaIntegral, intervalIntegral.integral_of_le (by norm_num),
        integral_Ioc_eq_integral_Ioo]
    _ = _ := (ProbabilityTheory.beta_eq_betaIntegralReal u v hu hv).symm

private noncomputable def chart (a x : ℝ) : ℝ := a * Real.sqrt (x / (1 - x))

private noncomputable def chartDeriv (a x : ℝ) : ℝ :=
  a / ((1 - x) ^ 2 * (2 * Real.sqrt (x / (1 - x))))

private theorem chart_derivative (a : ℝ) (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivWithinAt (chart a) (chartDeriv a x) (Ioo 0 1) x := by
  have hd : 0 < 1 - x := sub_pos.mpr hx.2
  have hr : 0 < x / (1 - x) := div_pos hx.1 hd
  have hs : 0 < Real.sqrt (x / (1 - x)) := Real.sqrt_pos.mpr hr
  have hi := hasDerivAt_id x
  have hsub : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
    change HasDerivAt ((fun _ : ℝ => 1) - id) (-1) x
    simpa only [zero_sub] using (hasDerivAt_const x (1 : ℝ)).sub hi
  have hdiv := (hi.div hsub hd.ne').sqrt hr.ne'
  have h := hdiv.const_mul a
  have he : a * ((1 * (1 - x) - x * (-1)) / (1 - x)^2 / (2 * Real.sqrt (x / (1 - x)))) =
      chartDeriv a x := by
    unfold chartDeriv
    field_simp [hd.ne', hs.ne']; ring
  change HasDerivWithinAt (fun y : ℝ => a * Real.sqrt (y / (1 - y))) (chartDeriv a x)
    (Ioo 0 1) x
  simpa only [Pi.div_apply, id_eq, he] using h.hasDerivWithinAt (s := Ioo (0 : ℝ) 1)

private theorem chart_monotone {a : ℝ} (ha : 0 < a) : MonotoneOn (chart a) (Ioo 0 1) := by
  intro x hx y hy hxy
  have dx : 0 < 1 - x := sub_pos.mpr hx.2
  have dy : 0 < 1 - y := sub_pos.mpr hy.2
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ((div_le_div_iff₀ dx dy).2 ?_)) ha.le
  linarith only [hxy, mul_comm x y]

private theorem chart_image {a : ℝ} (ha : 0 < a) :
    chart a '' Ioo (0 : ℝ) 1 = Ioi 0 := by
  ext r
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact mul_pos ha (Real.sqrt_pos.mpr (div_pos hx.1 (sub_pos.mpr hx.2)))
  · intro hr
    let t := r / a
    have ht : 0 < t := div_pos hr ha
    let x := t ^ 2 / (1 + t ^ 2)
    have hxt : x ∈ Ioo (0 : ℝ) 1 :=
      ⟨div_pos (by positivity) (by positivity), (div_lt_one (by positivity)).2 (by linarith)⟩
    have he : x / (1 - x) = t ^ 2 := by
      dsimp only [x]
      have hs : 1 + t ^ 2 ≠ 0 := by positivity
      have hs' : 1 - t ^ 2 / (1 + t ^ 2) = 1 / (1 + t ^ 2) := by field_simp; ring
      rw [hs']
      field_simp
    refine ⟨x, hxt, ?_⟩
    rw [chart, he, Real.sqrt_sq_eq_abs, abs_of_pos ht]
    exact mul_div_cancel₀ _ ha.ne'

end TfcRadialMoment

namespace TfcRadialMoment

private noncomputable def radial (N : ℕ) (a γ r : ℝ) : ℝ :=
  r ^ (N - 1) * (1 + r ^ 2 / a ^ 2) ^ (-γ)

private theorem chart_weight {N : ℕ} {a γ x : ℝ} (hN : 0 < N) (ha : 0 < a)
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    chartDeriv a x • radial N a γ (chart a x) =
      (a ^ N / 2) * (x ^ ((N : ℝ) / 2 - 1) * (1 - x) ^ (γ - (N : ℝ) / 2 - 1)) := by
  let d := 1 - x
  let y := x / d
  let s := Real.sqrt y
  have hd : 0 < d := sub_pos.mpr hx.2
  have hy : 0 < y := div_pos hx.1 hd
  have hs : 0 < s := Real.sqrt_pos.mpr hy
  have hsq : s ^ 2 = y := Real.sq_sqrt hy.le
  have hp (b : ℝ) : s ^ b = y ^ (b / 2) := by
    dsimp only [s]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hy.le]
    congr 1
    ring
  have hpow : s ^ (N - 1) / s = y ^ ((N : ℝ) / 2 - 1) := by
    calc
      _ = s ^ (((N : ℝ) - 1) - 1) := by
        have hncast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
          rw [Nat.cast_sub hN, Nat.cast_one]
        rw [Real.rpow_sub hs, Real.rpow_one, ← Real.rpow_natCast s (N - 1), hncast]
      _ = _ := by rw [hp]; congr 1; ring
  have hbase : 1 + (a * s) ^ 2 / a ^ 2 = d⁻¹ := by
    rw [mul_pow, hsq]
    calc
      _ = 1 + y := by field_simp [ha.ne']
      _ = 1 / d := by
        dsimp only [y]
        apply (eq_div_iff hd.ne').2
        rw [add_mul, one_mul, div_mul_cancel₀ _ hd.ne']
        dsimp only [d]
        ring
      _ = _ := one_div d
  have haPow : a * a ^ (N - 1) = a ^ N := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
    simp [pow_succ, mul_comm]
  change (a / (d ^ 2 * (2 * s))) * ((a * s) ^ (N - 1) * (1 + (a * s) ^ 2 / a ^ 2) ^ (-γ)) = _
  rw [hbase, Real.inv_rpow hd.le, Real.rpow_neg hd.le, inv_inv, mul_pow]
  calc
    _ = (a * a ^ (N - 1) / 2) * (s ^ (N - 1) / s) * (d ^ γ / d ^ (2 : ℕ)) := by
      ring
    _ = (a ^ N / 2) * y ^ ((N : ℝ) / 2 - 1) * d ^ (γ - 2) := by
      rw [haPow, hpow, ← Real.rpow_two, ← Real.rpow_sub hd]
    _ = (a ^ N / 2) * (x ^ ((N : ℝ) / 2 - 1) * (d ^ (γ - 2) / d ^ ((N : ℝ) / 2 - 1))) := by
      dsimp only [y]
      rw [Real.div_rpow hx.1.le hd.le]
      ring
    _ = _ := by
      rw [← Real.rpow_sub hd,
        show γ - 2 - ((N : ℝ) / 2 - 1) = γ - (N : ℝ) / 2 - 1 by ring]

private theorem radial_moment {N : ℕ} {a γ : ℝ} (hN : 0 < N) (ha : 0 < a)
    (hγ : (N : ℝ) / 2 < γ) :
    IntegrableOn (radial N a γ) (Ioi 0) ∧
      (∫ r in Ioi (0 : ℝ), radial N a γ r) =
        (a ^ N / 2) * (Real.Gamma ((N : ℝ) / 2) * Real.Gamma (γ - (N : ℝ) / 2) /
          Real.Gamma γ) := by
  have hNp : 0 < (N : ℝ) / 2 := div_pos (Nat.cast_pos.mpr hN) (by norm_num)
  obtain ⟨hBeta, hEval⟩ := betaMoment hNp (sub_pos.mpr hγ)
  have hBeta' : IntegrableOn (fun x : ℝ => (a ^ N / 2) *
      (x ^ ((N : ℝ) / 2 - 1) * (1 - x) ^ (γ - (N : ℝ) / 2 - 1))) (Ioo 0 1) :=
    hBeta.const_mul (a ^ N / 2)
  have hInt := (integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn
    measurableSet_Ioo (chart_derivative a) (chart_monotone ha) (radial N a γ)).2
      (hBeta'.congr_fun (fun x hx => (chart_weight hN ha hx).symm) measurableSet_Ioo)
  rw [chart_image ha] at hInt
  refine ⟨hInt, ?_⟩
  rw [← chart_image ha, integral_image_eq_integral_deriv_smul_of_monotoneOn
    measurableSet_Ioo (chart_derivative a) (chart_monotone ha)]
  calc
    _ = ∫ x in Ioo (0 : ℝ) 1,
        (a ^ N / 2) * (x ^ ((N : ℝ) / 2 - 1) * (1 - x) ^ (γ - (N : ℝ) / 2 - 1)) :=
      setIntegral_congr_fun measurableSet_Ioo fun x hx => chart_weight hN ha hx
    _ = _ := by
      rw [integral_const_mul, hEval,
        show (N : ℝ) / 2 + (γ - (N : ℝ) / 2) = γ by ring]

end TfcRadialMoment

open TfcRadialMoment in
set_option maxHeartbeats 1500000 in
theorem Conjectures.Tfc.V2H3 : (by
    classical
    exact ∀ (N : ℕ) (a γ : ℝ), 0 < N → 0 < a → (N : ℝ)/2 < γ →
      let X := EuclideanSpace ℝ (Fin N)
      let μ : MeasureTheory.Measure X := MeasureTheory.volume
      let f := fun x : X => (1 + ‖x‖^2 / a^2) ^ (-γ)
      MeasureTheory.Integrable f μ ∧
        MeasureTheory.integral μ f = a ^ N * Real.pi ^ ((N : ℝ)/2) *
          Real.Gamma (γ-(N : ℝ)/2) / Real.Gamma γ) := by
  classical
  intro N a γ hN ha hγ X μ f
  let _ : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have _ : Nontrivial X := by
    change Nontrivial (EuclideanSpace ℝ (Fin N))
    infer_instance
  let g : ℝ → ℝ := fun r => (1 + r ^ 2 / a ^ 2) ^ (-γ)
  have hdim : Module.finrank ℝ X = N := by
    dsimp only [X]
    rw [finrank_euclideanSpace, Fintype.card_fin]
  obtain ⟨hin, heq⟩ := radial_moment hN ha hγ
  have hi : Integrable (fun x : X => g ‖x‖) μ := by
    apply (integrable_fun_norm_addHaar (f := g) μ).2
    rw [hdim]
    change IntegrableOn (radial N a γ) (Ioi 0)
    exact hin
  refine ⟨hi, ?_⟩
  change (∫ x, g ‖x‖ ∂μ) = _
  rw [integral_fun_norm_addHaar μ g, hdim, nsmul_eq_mul, smul_eq_mul]
  have hr : (∫ r in Ioi (0 : ℝ), r ^ (N - 1) • g r) =
      (∫ r in Ioi (0 : ℝ), radial N a γ r) := by simp [radial, g, smul_eq_mul]
  rw [hr, heq]
  have hp : Real.sqrt Real.pi ^ N = Real.pi ^ ((N : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]
    congr 1
    ring
  have hnγ : 0 < (N : ℝ) / 2 := div_pos (Nat.cast_pos.mpr hN) (by norm_num)
  have hball : μ.real (Metric.ball 0 1) =
      Real.pi ^ ((N : ℝ) / 2) / Real.Gamma ((N : ℝ) / 2 + 1) := by
    dsimp only [μ, X, Measure.real]
    rw [EuclideanSpace.volume_ball]
    simp only [Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul, hp]
    exact ENNReal.toReal_ofReal (div_nonneg (Real.rpow_nonneg Real.pi_pos.le _)
      (Real.Gamma_pos_of_pos (by positivity)).le)
  rw [hball, Real.Gamma_add_one hnγ.ne']
  field_simp [hnγ.ne', (Real.Gamma_pos_of_pos hnγ).ne',
    (Real.Gamma_pos_of_pos (hnγ.trans hγ)).ne']
