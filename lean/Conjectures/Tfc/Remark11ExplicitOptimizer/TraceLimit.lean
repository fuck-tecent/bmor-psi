import Conjectures.Tfc.Remark11ExplicitOptimizer.JacobiTransport

open MeasureTheory Filter
open scoped Topology

namespace TfcTf000.GroundVariation

/-- Clipping the relative source before a bounded signed variation recovers
the original interaction. No choice of measurable representative for F
is needed, since the clipped densities agree almost everywhere. -/
theorem pair_clip_limit {P : Parameters} {u v k : Profile P.N}
    (hP : P.IsAdmissible) (hu : AdmissibleFunction P u) (hv : AdmissibleFunction P v)
    (hvpos : ∀ x, 0 < |v x|) (hk : Measurable k) (hb : ∀ x, |k x| ≤ 1)
    (F : ℕ → Profile P.N)
    (he : ∀ j, ∀ᵐ x ∂lebesgue P.N, F j x = min (|u x|^P.p/|v x|^P.p) (j:ℝ)) :
    Tendsto (fun j => pair P v (fun x => k x * F j x)) atTop (𝓝 (pair P u k)) := by
  let : SFinite (lebesgue P.N) := by unfold lebesgue; infer_instance
  let U := absPow P.p u
  let V := absPow P.p v
  let g (j : ℕ) := fun x => V x * (k x * min (U x / V x) (j:ℝ))
  have hp (x) : 0 < V x := Real.rpow_pos_of_pos (hvpos x) _
  have hn (x) : 0 ≤ U x := Real.rpow_nonneg (abs_nonneg _) _
  have hmU : AEMeasurable U (lebesgue P.N) :=
    hu.1.aestronglyMeasurable.aemeasurable.abs.pow_const _
  have hmV : AEMeasurable V (lebesgue P.N) :=
    hv.1.aestronglyMeasurable.aemeasurable.abs.pow_const _
  have hm (j) : AEStronglyMeasurable (g j) (lebesgue P.N) :=
    (hmV.mul (hk.aemeasurable.mul ((hmU.div hmV).min aemeasurable_const))).aestronglyMeasurable
  have hle (j) (x) : ‖g j x‖ ≤ ‖U x‖ := by
    have hnn : 0 ≤ min (U x / V x) (j : ℝ) :=
      le_min (div_nonneg (hn x) (hp x).le) (Nat.cast_nonneg _)
    dsimp only [g]
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos (hp x),
      abs_of_nonneg hnn,abs_of_nonneg (hn x)]
    calc
      _ ≤ V x * (1 * (U x / V x)) := mul_le_mul_of_nonneg_left
        (mul_le_mul (hb x) (min_le_left _ _) hnn zero_le_one) (hp x).le
      _ = U x := by rw [one_mul,mul_div_cancel₀ _ (hp x).ne']
  have hlim (x) : ∀ᶠ j in atTop, g j x = (U*k) x := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (U x / V x))]
      with j hj
    dsimp only [g]
    rw [min_eq_left hj,Pi.mul_apply,mul_left_comm,mul_div_cancel₀ _ (hp x).ne',mul_comm]
  have hpair (j) : pair P v (fun x => k x * F j x) = coulombPair P (g j) (g j) := by
    have heq : absPow P.p v * (fun x => k x * F j x) =ᵐ[lebesgue P.N] g j := by
      filter_upwards [he j] with x hx
      rw [Pi.mul_apply,hx]
      rfl
    exact OuterShell.coulombPair_congr_ae heq heq
  simp_rw [hpair]
  have hi := hu.coulomb_integrable hP
  unfold pair coulombPair
  apply tendsto_integral_of_dominated_convergence
    (fun z => ‖coulombPairIntegrand P U U z‖)
    (fun j => OuterShell.coulombPairIntegrand_aestronglyMeasurable (hm j) (hm j)) hi.norm
  · intro j
    filter_upwards with z
    simp only [coulombPairIntegrand,norm_mul]
    exact mul_le_mul (hle j z.1) (mul_le_mul_of_nonneg_left (hle j z.2) (norm_nonneg _))
      (by positivity) (norm_nonneg _)
  · filter_upwards with z
    apply tendsto_const_nhds.congr'
    filter_upwards [hlim z.1,hlim z.2] with j hj hj'
    simp only [coulombPairIntegrand,hj,hj',U]

end TfcTf000.GroundVariation
