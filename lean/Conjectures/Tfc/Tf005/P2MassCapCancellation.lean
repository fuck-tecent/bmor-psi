import Conjectures.Tfc.Tf005.P2MassBallCapDerivatives

-- Ported from the official TFC Apache-2.0 4.32.1 reference archive
-- (commit 243c7a8980cd5688cb28803d8a461ec88d290945) to the 4.36.0 toolchain.

/-!
# Physical cap cancellation in DYY Lemma 4.6 Step 4

The integration-by-parts identity below uses the actual Euclidean cap
and its literal radius derivative. A continuously differentiable scalar
primitive proves the cancellation, with genuine finite interval integrals.
The upper endpoint has zero primitive because the two balls are tangent.
This pays the cancellation term in the mixed-derivative computation. It
does not assume or yet prove the physical mixed derivative of I.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace TfcTf000.P2Mass

def capWeightedPrimitive (N : ℕ) (r s : ℝ) : ℝ :=
  unitBallMass N * s ^ (N + 1) * capPrimitive N (s - capPlane r s)

def capCancellationModel (N : ℕ) (r s : ℝ) : ℝ :=
  unitBallMass N * s ^ N * (((N + 1 : ℕ) : ℝ) * capPrimitive N (s - capPlane r s) -
    capPlane r s * capCrossSection N r s)

theorem capPrimitive_continuous (N : ℕ) : Continuous (capPrimitive N) :=
  continuous_iff_continuousAt.mpr fun a => (capPrimitive_hasDerivAt N a).continuousAt

theorem capWeightedPrimitive_hasDerivAt (N : ℕ) (r : ℝ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (capWeightedPrimitive N r) (capCancellationModel N r s) s := by
  have hp := capPlane_hasDerivAt_distance (r := r) hs.ne'
  have hJ := (capPrimitive_hasDerivAt N (s - capPlane r s)).comp s
    ((hasDerivAt_id s).sub hp)
  have h := (((hasDerivAt_id s).pow (N + 1)).mul hJ).const_mul (unitBallMass N)
  have heq : capWeightedPrimitive N r =ᶠ[𝓝 s]
      (fun y => unitBallMass N * (y ^ (N + 1) * capPrimitive N (y - capPlane r y))) := by
    exact Eventually.of_forall fun y => by unfold capWeightedPrimitive; ring
  apply (h.congr_of_eventuallyEq heq).congr_deriv
  unfold capCancellationModel
  rw [capCrossSection_eq_first (N := N) (r := r) hs.ne']
  simp only [Nat.add_sub_cancel, mul_one, id_eq, Pi.pow_apply, Pi.sub_apply,
    Function.comp_apply, pow_succ]
  field_simp [hs.ne']
  ring

theorem capCancellationModel_continuousOn (N : ℕ) (r : ℝ) {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (capCancellationModel N r) (Icc a b) := by
  have hp : ContinuousOn (capPlane r) (Icc a b) :=
    continuousOn_of_forall_continuousAt fun s hs =>
      (capPlane_hasDerivAt_distance (r := r) (ha.trans_le hs.1).ne').continuousAt
  have hJ : ContinuousOn (fun s => capPrimitive N (s - capPlane r s)) (Icc a b) :=
    (capPrimitive_continuous N).comp_continuousOn (continuousOn_id.sub hp)
  have hC : ContinuousOn (capCrossSection N r) (Icc a b) :=
    (Real.continuous_rpow_const (by positivity : 0 ≤ (N : ℝ) / 2)).comp_continuousOn
      (continuousOn_const.sub (hp.pow 2))
  exact (continuousOn_const.mul (continuousOn_id.pow N)).mul
    ((continuousOn_const.mul hJ).sub (hp.mul hC))

/-- Literal cap and literal `deriv`, identified by the proved physical
cap formula and actual radius derivative on the open lens region. -/
theorem capCancellationModel_eq_physical {N : ℕ} (hN : 1 ≤ N) {r s : ℝ}
    (hr : 0 < r) (hs : 0 < s) (hlow : |r - 1| < s) (hupp : s < r + 1) :
    s ^ N * (((N + 1 : ℕ) : ℝ) * ballCapVolume N r 1 s -
      r * deriv (fun t => ballCapVolume N t 1 s) r) = capCancellationModel N r s := by
  rw [(ballCapVolume_hasDerivAt_radius hN hr hs hlow hupp).deriv,
    ballCapVolume_eq_capPrimitive hN hr hs hlow hupp]
  unfold capCancellationModel
  rw [pow_succ]
  field_simp [hr.ne']
  ring

/-- The actual finite cancellation integral in source (4.46)-(4.47).
Endpoints need no extra asserted differentiability: their singleton
measures vanish and the scalar primitive is continuous there. -/
theorem physical_cap_cancellation {N : ℕ} (hN : 1 ≤ N) {R r : ℝ}
    (hR : 0 < R) (hr : 0 < r) (hlow : |r - 1| < R) (hupp : R < r + 1) :
    IntervalIntegrable (fun s : ℝ => s ^ N *
      (((N + 1 : ℕ) : ℝ) * ballCapVolume N r 1 s -
        r * deriv (fun t => ballCapVolume N t 1 s) r)) volume R (r + 1) ∧
    (∫ s in R..(r + 1), s ^ N * (((N + 1 : ℕ) : ℝ) * ballCapVolume N r 1 s -
      r * deriv (fun t => ballCapVolume N t 1 s) r)) =
        -unitBallMass N * R ^ (N + 1) * capPrimitive N (R - capPlane r R) := by
  let G := capCancellationModel N r
  have hGI : IntervalIntegrable G volume R (r + 1) :=
    (capCancellationModel_continuousOn N r hR).intervalIntegrable_of_Icc hupp.le
  have hE : ContinuousOn (capWeightedPrimitive N r) (Icc R (r + 1)) :=
    continuousOn_of_forall_continuousAt fun s hs =>
      (capWeightedPrimitive_hasDerivAt N r (hR.trans_le hs.1)).continuousAt
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hupp.le hE
    (fun s hs => capWeightedPrimitive_hasDerivAt N r (hR.trans hs.1)) hGI
  have hplane : capPlane r (r + 1) = r := by
    unfold capPlane
    field_simp [(add_pos hr zero_lt_one).ne']
    ring
  have hupper : capWeightedPrimitive N r (r + 1) = 0 := by
    unfold capWeightedPrimitive
    rw [hplane, show r + 1 - r = (1 : ℝ) by ring]
    simp only [capPrimitive, intervalIntegral.integral_same, mul_zero]
  have hEq : ∀ s ∈ Ioo R (r + 1),
      s ^ N * (((N + 1 : ℕ) : ℝ) * ballCapVolume N r 1 s -
        r * deriv (fun t => ballCapVolume N t 1 s) r) = G s := by
    intro s hs
    exact capCancellationModel_eq_physical hN hr (hR.trans hs.1) (hlow.trans hs.1) hs.2
  have hactualI : IntervalIntegrable (fun s : ℝ => s ^ N *
      (((N + 1 : ℕ) : ℝ) * ballCapVolume N r 1 s -
        r * deriv (fun t => ballCapVolume N t 1 s) r)) volume R (r + 1) := by
    apply (intervalIntegrable_iff_integrableOn_Ioo_of_le hupp.le).mpr
    exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le hupp.le).mp hGI).congr_fun
      (fun s hs => (hEq s hs).symm) measurableSet_Ioo
  refine ⟨hactualI, ?_⟩
  calc
    _ = ∫ s in R..(r + 1), G s := by
      simp only [intervalIntegral.integral_of_le hupp.le, integral_Ioc_eq_integral_Ioo]
      exact setIntegral_congr_fun measurableSet_Ioo hEq
    _ = capWeightedPrimitive N r (r + 1) - capWeightedPrimitive N r R := hFTC
    _ = _ := by rw [hupper]; unfold capWeightedPrimitive; ring

end TfcTf000.P2Mass
