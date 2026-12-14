import Conjectures.Tfc.Tf005.P2MassCapTailIntegrand
import Conjectures.Tfc.Tf005.P2MassBallPairTail

-- Ported from the official TFC Apache-2.0 4.32.1 reference archive
-- (commit 243c7a8980cd5688cb28803d8a461ec88d290945) to the 4.36.0 toolchain.

/-!
# Differentiation of the actual finite exterior cap tail

The fixed-unit-interval integral has a proved finite domination. Here an
affine change of variables restores its length. FTC for a times the
weighted cap model cancels the moving-endpoint terms, since the model
vanishes at tangency. The model equals the actual physical cap on the
open lens interval and on a genuine neighborhood of its radius. Its
radius gradient is therefore the literal derivative of the cap volume.
Every interval integrability requirement is proved from continuity;
neither a Leibniz identity nor a physical Hessian is assumed.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace TfcTf000.P2Mass

def capTailModelPrimitive (N : ℕ) (r R : ℝ) : ℝ :=
  ∫ s in R..(r + 1), s ^ N * capFormula N r s

private theorem affine_interval_eq_unit (f : ℝ → ℝ) (R b : ℝ) :
    (∫ s in R..b, f s) =
      (b - R) * ∫ a in Ioo (0 : ℝ) 1, f (R + (b - R) * a) := by
  have h := intervalIntegral.smul_integral_comp_add_mul (f := f)
    (a := (0 : ℝ)) (b := (1 : ℝ)) (b - R) R
  have he : R + (b - R) * 1 = b := by ring
  simpa only [smul_eq_mul, mul_zero, add_zero, he,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] using h.symm

private theorem capFormula_tangent_zero (N : ℕ) {r : ℝ} (hr : 0 < r) :
    capFormula N r (r + 1) = 0 := by
  have hp : capPlane r (r + 1) = r := by
    unfold capPlane
    field_simp [(add_pos hr zero_lt_one).ne'] <;> ring
  unfold capFormula
  rw [hp, show r + 1 - r = (1 : ℝ) by ring, div_self hr.ne']
  simp only [capPrimitive, intervalIntegral.integral_same, mul_zero, zero_add]

theorem capTailModelPrimitive_eq_unit (N : ℕ) (r R : ℝ) :
    capTailModelPrimitive N r R =
      (r + 1 - R) * ∫ a in Ioo (0 : ℝ) 1, capTailUnitIntegrand N R r a :=
  affine_interval_eq_unit (fun s => s ^ N * capFormula N r s) R (r + 1)

set_option maxHeartbeats 1200000 in
theorem capTailModelRadiusGradient_intervalIntegrable (N : ℕ) {R r : ℝ}
    (hR : 0 < R) (hr : 0 < r) (hupp : R < r + 1) :
    IntervalIntegrable (fun s => s ^ N * capModelRadiusGradient N r s)
      volume R (r + 1) := by
  have hgeneric (f : ℝ × ℝ → ℝ)
      (hf : ContinuousOn f {z : ℝ × ℝ | 0 < z.1 ∧ 0 < z.2}) :
      IntervalIntegrable (fun s : ℝ => s ^ N * f (r, s)) volume R (r + 1) := by
    have htheta : ContinuousOn (fun s : ℝ => (r, s)) (Icc R (r + 1)) :=
      continuousOn_const.prodMk continuousOn_id
    have hmap : MapsTo (fun s : ℝ => (r, s)) (Icc R (r + 1))
        {z : ℝ × ℝ | 0 < z.1 ∧ 0 < z.2} := fun s hs => ⟨hr, hR.trans_le hs.1⟩
    have hc : ContinuousOn (fun s : ℝ => f (r, s)) (Icc R (r + 1)) :=
      hf.comp htheta hmap
    have hpow : ContinuousOn (fun s : ℝ => s ^ N) (Icc R (r + 1)) :=
      continuousOn_id.pow N
    have hmul : ContinuousOn (fun s : ℝ => s ^ N * f (r, s)) (Icc R (r + 1)) :=
      hpow.mul hc
    apply (intervalIntegrable_iff_integrableOn_Ioo_of_le hupp.le).mpr
    exact hmul.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  exact hgeneric (fun z => capModelRadiusGradient N z.1 z.2)
    (capModelGradients_continuousOn N).1

theorem capTailModelPrimitive_hasDerivAt (N : ℕ) {R r : ℝ}
    (hR : 0 < R) (hr : 0 < r) (hupp : R < r + 1) :
    HasDerivAt (fun t => capTailModelPrimitive N t R)
      (∫ s in R..(r + 1), s ^ N * capModelRadiusGradient N r s) r := by
  let L := r + 1 - R
  let s : ℝ → ℝ := fun a => R + L * a
  let F : ℝ → ℝ := capTailUnitIntegrand N R r
  let G : ℝ → ℝ := capTailUnitGradient N R r
  let H : ℝ → ℝ := fun a => s a ^ N * capModelRadiusGradient N r (s a)
  have hL : 0 < L := sub_pos.mpr hupp
  have hs0 (a : ℝ) (ha : a ∈ Icc (0 : ℝ) 1) : 0 < s a :=
    hR.trans_le (le_add_of_nonneg_right (mul_nonneg hL.le ha.1))
  have hs (a : ℝ) := ((hasDerivAt_id a).const_mul L).const_add R
  have hCF (a : ℝ) (ha : a ∈ Icc (0 : ℝ) 1) :=
    capFormula_hasDerivAt N (hasDerivAt_const a r) (hs a) hr.ne' (hs0 a ha).ne'
  have hFderiv (a : ℝ) (ha : a ∈ Icc (0 : ℝ) 1) :=
    ((hs a).pow N).mul (hCF a ha)
  have hF : ContinuousOn F (Icc (0 : ℝ) 1) :=
    continuousOn_of_forall_continuousAt fun a ha => (hFderiv a ha).continuousAt
  have hsC : ContinuousOn s (Icc (0 : ℝ) 1) := by fun_prop
  have hmap : MapsTo (fun a => (r, s a)) (Icc (0 : ℝ) 1)
      {z : ℝ × ℝ | 0 < z.1 ∧ 0 < z.2} := fun a ha => ⟨hr, hs0 a ha⟩
  have htheta : ContinuousOn (fun a : ℝ => (r, s a)) (Icc (0 : ℝ) 1) :=
    continuousOn_const.prodMk hsC
  have hgr := (capModelGradients_continuousOn N).1.comp htheta hmap
  have hgd := (capModelGradients_continuousOn N).2.comp htheta hmap
  have hC : ContinuousOn (fun a => capFormula N r (s a)) (Icc (0 : ℝ) 1) :=
    continuousOn_of_forall_continuousAt fun a ha => (hCF a ha).continuousAt
  have hG : ContinuousOn G (Icc (0 : ℝ) 1) :=
    (((continuousOn_const.mul (hsC.pow (N - 1))).mul continuousOn_id).mul hC).add
      ((hsC.pow N).mul (hgr.add (hgd.mul continuousOn_id)))
  have hH : ContinuousOn H (Icc (0 : ℝ) 1) := (hsC.pow N).mul hgr
  have hBderiv (a : ℝ) (ha : a ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt (fun b => b * F b) (F a + L * (G a - H a)) a := by
    have h := (hasDerivAt_id a).mul (hFderiv a ⟨ha.1.le, ha.2.le⟩)
    apply h.congr_deriv
    simp only [id_eq, Pi.mul_apply, Pi.pow_apply, one_mul, mul_one]
    change s a ^ N * capFormula N r (s a) + a *
      ((N : ℝ) * s a ^ (N - 1) * L * capFormula N r (s a) + s a ^ N *
        (capModelRadiusGradient N r (s a) * 0 + capModelDistanceGradient N r (s a) * L)) =
      s a ^ N * capFormula N r (s a) + L *
        ((N : ℝ) * s a ^ (N - 1) * a * capFormula N r (s a) + s a ^ N *
          (capModelRadiusGradient N r (s a) + capModelDistanceGradient N r (s a) * a) -
            s a ^ N * capModelRadiusGradient N r (s a))
    ring
  have hBI : IntervalIntegrable (fun a => F a + L * (G a - H a)) volume 0 1 :=
    (hF.add (continuousOn_const.mul (hG.sub hH))).intervalIntegrable_of_Icc zero_le_one
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (continuousOn_id.mul hF) hBderiv hBI
  have hs1 : s 1 = r + 1 := by dsimp only [s, L]; ring
  have hF1 : F 1 = 0 := by
    change s 1 ^ N * capFormula N r (s 1) = 0
    rw [hs1, capFormula_tangent_zero N hr, mul_zero]
  have hzero : (∫ a in Ioo (0 : ℝ) 1, F a + L * (G a - H a)) = 0 := by
    simpa only [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      Pi.mul_apply, id_eq, hF1, mul_zero, zero_mul, sub_zero] using hFTC
  have hFI : Integrable F (volume.restrict (Ioo (0 : ℝ) 1)) :=
    hF.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hGI : Integrable G (volume.restrict (Ioo (0 : ℝ) 1)) :=
    hG.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hHI : Integrable H (volume.restrict (Ioo (0 : ℝ) 1)) :=
    hH.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hLsubI : Integrable (fun a => L * (G a - H a))
      (volume.restrict (Ioo (0 : ℝ) 1)) := (hGI.sub hHI).const_mul L
  rw [integral_add hFI hLsubI, integral_const_mul, integral_sub hGI hHI] at hzero
  have hD := ((((hasDerivAt_id r).add_const 1).sub_const R).mul
    (capTailUnitIntegral_hasDerivAt N hR hr hupp))
  have heq : (fun t => capTailModelPrimitive N t R) =ᶠ[𝓝 r]
      (fun t => (t + 1 - R) * ∫ a in Ioo (0 : ℝ) 1, capTailUnitIntegrand N R t a) :=
    Eventually.of_forall fun t => capTailModelPrimitive_eq_unit N t R
  have hphysical := hD.congr_of_eventuallyEq heq
  have hchange := affine_interval_eq_unit
    (fun y => y ^ N * capModelRadiusGradient N r y) R (r + 1)
  apply hphysical.congr_deriv
  rw [hchange]
  simp only [one_mul]
  change (∫ a in Ioo (0 : ℝ) 1, F a) + L * (∫ a in Ioo (0 : ℝ) 1, G a) =
    L * (∫ a in Ioo (0 : ℝ) 1, H a)
  nlinarith only [hzero]

theorem exteriorCapPrimitive_eq_model {N : ℕ} (hN : 1 ≤ N) {R r : ℝ}
    (hR : 0 < R) (hr : 0 < r) (hlow : |r - 1| < R) (hupp : R < r + 1) :
    exteriorCapPrimitive N r R = capTailModelPrimitive N r R := by
  unfold exteriorCapPrimitive capTailModelPrimitive
  simp only [intervalIntegral.integral_of_le hupp.le, integral_Ioc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro s hs
  change s ^ N * ballCapVolume N r 1 s = s ^ N * capFormula N r s
  rw [ballCapVolume_eq_capPrimitive hN hr (hR.trans hs.1) (hlow.trans hs.1) hs.2]
  rfl

theorem capModelRadiusGradient_eq_physical {N : ℕ} (hN : 1 ≤ N) {r d : ℝ}
    (hr : 0 < r) (hd : 0 < d) (hlow : |r - 1| < d) (hupp : d < r + 1) :
    capModelRadiusGradient N r d = deriv (fun t => ballCapVolume N t 1 d) r := by
  have hlcont : ContinuousAt (fun t : ℝ => |t - 1|) r := by fun_prop
  have hucont : ContinuousAt (fun t : ℝ => t + 1) r := by fun_prop
  have heq : (fun t => ballCapVolume N t 1 d) =ᶠ[𝓝 r] (fun t => capFormula N t d) := by
    filter_upwards [eventually_gt_nhds hr,
      hlcont.tendsto.eventually (eventually_lt_nhds hlow),
      hucont.tendsto.eventually (eventually_gt_nhds hupp)] with t ht htl htu
    exact ballCapVolume_eq_capPrimitive hN ht hd htl htu
  exact ((capFormula_hasDerivAt_radius N hr.ne' hd.ne').congr_of_eventuallyEq heq).deriv.symm

/-- The radius derivative of the literal finite physical tail, including
the actual integrability of the literal cap derivative in its coefficient. -/
theorem exteriorCapPrimitive_hasDerivAt_radius {N : ℕ} (hN : 1 ≤ N) {R r : ℝ}
    (hR : 0 < R) (hr : 0 < r) (hlow : |r - 1| < R) (hupp : R < r + 1) :
    IntervalIntegrable (fun s => s ^ N * deriv (fun t => ballCapVolume N t 1 s) r)
      volume R (r + 1) ∧
    HasDerivAt (fun t => exteriorCapPrimitive N t R)
      (∫ s in R..(r + 1), s ^ N * deriv (fun t => ballCapVolume N t 1 s) r) r := by
  have hI := capTailModelRadiusGradient_intervalIntegrable N hR hr hupp
  have hEq : ∀ s ∈ Ioo R (r + 1),
      s ^ N * deriv (fun t => ballCapVolume N t 1 s) r =
        s ^ N * capModelRadiusGradient N r s := by
    intro s hs
    rw [capModelRadiusGradient_eq_physical hN hr (hR.trans hs.1) (hlow.trans hs.1) hs.2]
  have hactualI : IntervalIntegrable
      (fun s => s ^ N * deriv (fun t => ballCapVolume N t 1 s) r) volume R (r + 1) := by
    apply (intervalIntegrable_iff_integrableOn_Ioo_of_le hupp.le).mpr
    exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le hupp.le).mp hI).congr_fun
      (fun s hs => (hEq s hs).symm) measurableSet_Ioo
  have hlcont : ContinuousAt (fun t : ℝ => |t - 1|) r := by fun_prop
  have hucont : ContinuousAt (fun t : ℝ => t + 1) r := by fun_prop
  have heq : (fun t => exteriorCapPrimitive N t R) =ᶠ[𝓝 r]
      (fun t => capTailModelPrimitive N t R) := by
    filter_upwards [eventually_gt_nhds hr,
      hlcont.tendsto.eventually (eventually_lt_nhds hlow),
      hucont.tendsto.eventually (eventually_gt_nhds hupp)] with t ht htl htu
    exact exteriorCapPrimitive_eq_model hN hR ht htl htu
  refine ⟨hactualI, ?_⟩
  apply ((capTailModelPrimitive_hasDerivAt N hR hr hupp).congr_of_eventuallyEq heq).congr_deriv
  simp only [intervalIntegral.integral_of_le hupp.le, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo (fun s hs => (hEq s hs).symm)

end TfcTf000.P2Mass
