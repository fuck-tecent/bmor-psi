import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.TransferBound

/-!
Comparison of the two Mellin transforms. Multiplying by `t²` on the original
side translates the Mellin argument by two. Uniformity in the imaginary part
comes from taking norms of the complex powers before integrating.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace CesOsc.Transfer

/-- Each tolerance has its own bounded remainder, which disappears after
rescaling the integral by the distance to the critical line. -/
def ErrorBound : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ t ∈ Ioc (0 : ℝ) 1, |t ^ 2 * U t - 2 * D t| ≤ ε * |D t| + C

theorem error_bound (hd : ContinuousOn D (Ioi 0)) (hu : ContinuousOn U (Ioi 0))
    (hasym : ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℝ in 𝓝[>] 0,
      |t ^ 2 * U t - 2 * D t| ≤ ε * |D t| + C) : ErrorBound := by
  obtain ⟨C, hC, he⟩ := hasym
  intro ε hε
  let f : ℝ → ℝ := fun t => |t ^ 2 * U t - 2 * D t| - ε * |D t|
  have hf : ContinuousOn f (Ioi 0) :=
    ((((continuousOn_id.pow 2).mul hu).sub (continuousOn_const.mul hd)).abs).sub
      (continuousOn_const.mul hd.abs)
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, f t ≤ C * 1 := by
    filter_upwards [he ε hε] with t ht
    dsimp [f]
    linarith
  obtain ⟨B, hB, hglob⟩ := global_bound (g := fun _ => 1) hf (fun _ _ => le_rfl) hC hsmall
  refine ⟨B, hB, fun t ht => ?_⟩
  have h := hglob t ht
  dsimp [f] at h
  linarith

private def residual (z : ℂ) (t : ℝ) : ℂ :=
  kernel U (z + 2) t - 2 * kernel D z t

private theorem residual_norm (z : ℂ) {t : ℝ} (ht : 0 < t) :
    ‖residual z t‖ = t ^ (z.re - 1) * |t ^ 2 * U t - 2 * D t| := by
  have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have heq : residual z t = kernel (fun x => x ^ 2 * U x - 2 * D x) z t := by
    unfold residual kernel
    rw [show z + 2 - 1 = z - 1 + 2 by ring, Complex.cpow_add _ _ ht',
      Complex.cpow_ofNat, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_mul, Complex.ofReal_ofNat]
    ring
  rw [heq, kernel_norm _ _ ht]

private theorem residual_le {ε C : ℝ} (z : ℂ)
    (he : ∀ t ∈ Ioc (0 : ℝ) 1, |t ^ 2 * U t - 2 * D t| ≤ ε * |D t| + C) :
    ∀ᵐ t : ℝ ∂volume.restrict (Ioc 0 1),
      ‖residual z t‖ ≤ ε * ‖kernel D z t‖ + C * t ^ (z.re - 1) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [residual_norm z ht.1, kernel_norm D z ht.1]
  refine (mul_le_mul_of_nonneg_left (he t ht) (Real.rpow_nonneg ht.1.le (z.re - 1))).trans_eq ?_
  ring

private theorem kernel_continuous {f : ℝ → ℝ} (hf : ContinuousOn f (Ioi 0)) (z : ℂ) :
    ContinuousOn (kernel f z) (Ioc 0 1) := by
  have hc : ContinuousOn (fun t : ℝ => (t : ℂ) ^ (z - 1)) (Ioc 0 1) :=
    fun t ht => (Complex.continuousAt_ofReal_cpow_const t _ (Or.inr ht.1.ne')).continuousWithinAt
  exact hc.mul (Complex.continuous_ofReal.comp_continuousOn (hf.mono Ioc_subset_Ioi_self))

theorem good_U {z : ℂ} (hz : 1 / 2 < z.re) (hi : good01 D z)
    (hu : ContinuousOn U (Ioi 0)) (hb : ErrorBound) : good01 U (z + 2) := by
  obtain ⟨C, _, he⟩ := hb 1 zero_lt_one
  have hD : IntegrableOn (kernel D z) (Ioc 0 1) := hi
  have hr : IntegrableOn (residual z) (Ioc 0 1) := by
    have hk := (kernel_continuous hu (z + 2)).aestronglyMeasurable measurableSet_Ioc
      (μ := volume)
    have hm : AEStronglyMeasurable (residual z) (volume.restrict (Ioc 0 1)) :=
      hk.sub (hD.const_mul 2).aestronglyMeasurable
    exact ((hD.norm.const_mul 1).add
      ((weight_integrable (show 0 < z.re by linarith)).const_mul C)).mono' hm (residual_le z he)
  exact (hr.add (hD.const_mul 2)).congr <| Filter.Eventually.of_forall fun t =>
    sub_add_cancel (kernel U (z + 2) t) (2 * kernel D z t)

theorem mellin_error {z : ℂ} (hz : 1 / 2 < z.re) (hi : good01 D z)
    (hj : good01 U (z + 2)) {ε C : ℝ}
    (he : ∀ t ∈ Ioc (0 : ℝ) 1, |t ^ 2 * U t - 2 * D t| ≤ ε * |D t| + C) :
    ‖mell01 U (z + 2) - 2 * mell01 D z‖ ≤
      ε * (∫ t in Ioc (0 : ℝ) 1, ‖kernel D z t‖) + C * (1 / z.re) := by
  have hD : IntegrableOn (kernel D z) (Ioc 0 1) := hi
  have hU : IntegrableOn (kernel U (z + 2)) (Ioc 0 1) := hj
  have hpos : 0 < z.re := by linarith
  have hpow := (weight_integrable hpos).const_mul C
  have hm := hD.norm.const_mul ε
  have hres : (∫ t in Ioc (0 : ℝ) 1, residual z t) = mell01 U (z + 2) - 2 * mell01 D z := by
    unfold residual
    rw [integral_sub hU (hD.const_mul 2), integral_const_mul]
    rfl
  rw [← hres]
  refine (norm_integral_le_of_norm_le (hm.add hpow) (residual_le z he)).trans_eq ?_
  change (∫ t in Ioc (0 : ℝ) 1, ε * ‖kernel D z t‖ + C * t ^ (z.re - 1)) = _
  rw [integral_add hm hpow, integral_const_mul, integral_const_mul, weight_integral hpos]

end CesOsc.Transfer
