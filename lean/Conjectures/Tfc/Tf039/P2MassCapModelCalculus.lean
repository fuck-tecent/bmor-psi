import Conjectures.Tfc.Tf039.P2MassBallCapDerivatives
import Mathlib.Analysis.Calculus.ParametricIntegral

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

section

-- Port of the Goldbach Proofs TFC reference archive (v4.32.1).
-- Source archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.
-- Adapted for mathlib v4.36.0.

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
end
end


section

-- Port of the Goldbach Proofs TFC reference archive (v4.32.1).
-- Source archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.
-- Adapted for mathlib v4.36.0.


/-!
# Complete calculus of the cap model on the positive parameter quadrant

The model is needed also just beyond a moving integration endpoint. Its
primitive is genuinely differentiable there, independently of whether
the model still equals the physical cap outside the lens. This proves
the radius and distance gradients and their joint continuity, which pay
the compact domination in the moving-tail differentiation. Equality to
the physical cap is used only on the already proved lens interval.
No physical mixed derivative or strictness is a premise or conclusion.
-/

noncomputable section
open MeasureTheory Set

namespace TfcTf000.P2Mass

def capModelRadiusGradient (N : ℕ) (r d : ℝ) : ℝ :=
  unitBallMass N *
    ((1 - (d - capPlane r d) ^ 2) ^ ((N : ℝ) / 2) * r / d +
      ((N + 1 : ℕ) : ℝ) * r ^ N * capPrimitive N (capPlane r d / r) -
      r ^ (N + 1) * (1 - (capPlane r d / r) ^ 2) ^ ((N : ℝ) / 2) *
        (d⁻¹ - capPlane r d / r ^ 2))

def capModelDistanceGradient (N : ℕ) (r d : ℝ) : ℝ :=
  unitBallMass N *
    (-((1 - (d - capPlane r d) ^ 2) ^ ((N : ℝ) / 2)) * (capPlane r d / d) -
      r ^ (N + 1) * (1 - (capPlane r d / r) ^ 2) ^ ((N : ℝ) / 2) *
        ((1 - capPlane r d / d) / r))

theorem capFormula_hasDerivAt (N : ℕ) {r d : ℝ → ℝ} {r' d' x : ℝ}
    (hr : HasDerivAt r r' x) (hd : HasDerivAt d d' x)
    (hr0 : r x ≠ 0) (hd0 : d x ≠ 0) :
    HasDerivAt (fun t => capFormula N (r t) (d t))
      (capModelRadiusGradient N (r x) (d x) * r' +
        capModelDistanceGradient N (r x) (d x) * d') x := by
  have hp : HasDerivAt (fun t => capPlane (r t) (d t))
      (r x / d x * r' + (1 - capPlane (r x) (d x) / d x) * d') x := by
    have h := (((hd.pow 2).add (hr.pow 2)).sub_const 1).div
      (hd.const_mul 2) (mul_ne_zero (by norm_num) hd0)
    apply h.congr_deriv
    unfold capPlane
    simp only [Pi.add_apply, Pi.pow_apply]
    field_simp [hd0] <;> ring
  have hJ0 := (capPrimitive_hasDerivAt N (d x - capPlane (r x) (d x))).comp x (hd.sub hp)
  have hJ1 := (capPrimitive_hasDerivAt N (capPlane (r x) (d x) / r x)).comp
    (h := fun t => capPlane (r t) (d t) / r t) x (hp.div hr hr0)
  have hmodel := (hJ0.add ((hr.pow (N + 1)).mul hJ1)).const_mul (unitBallMass N)
  apply hmodel.congr_deriv
  unfold capModelRadiusGradient capModelDistanceGradient
  simp only [Nat.add_sub_cancel, mul_one, Pi.pow_apply, Function.comp_apply]
  field_simp [hr0, hd0] <;> ring

theorem capFormula_hasDerivAt_radius (N : ℕ) {r d : ℝ} (hr : r ≠ 0) (hd : d ≠ 0) :
    HasDerivAt (fun t => capFormula N t d) (capModelRadiusGradient N r d) r := by
  simpa only [mul_one, mul_zero, add_zero, id_eq] using
    capFormula_hasDerivAt N (hasDerivAt_id r) (hasDerivAt_const r d) hr hd

theorem capFormula_hasDerivAt_distance (N : ℕ) {r d : ℝ} (hr : r ≠ 0) (hd : d ≠ 0) :
    HasDerivAt (capFormula N r) (capModelDistanceGradient N r d) d := by
  simpa only [mul_zero, zero_add, mul_one, id_eq] using
    capFormula_hasDerivAt N (hasDerivAt_const d r) (hasDerivAt_id d) hr hd

theorem capModelGradients_continuousOn (N : ℕ) :
    ContinuousOn (fun z : ℝ × ℝ => capModelRadiusGradient N z.1 z.2)
      {z : ℝ × ℝ | 0 < z.1 ∧ 0 < z.2} ∧
    ContinuousOn (fun z : ℝ × ℝ => capModelDistanceGradient N z.1 z.2)
      {z : ℝ × ℝ | 0 < z.1 ∧ 0 < z.2} := by
  let U : Set (ℝ × ℝ) := {z | 0 < z.1 ∧ 0 < z.2}
  have hr0 : ∀ z ∈ U, z.1 ≠ 0 := fun z hz => hz.1.ne'
  have hd0 : ∀ z ∈ U, z.2 ≠ 0 := fun z hz => hz.2.ne'
  have hp : ContinuousOn (fun z : ℝ × ℝ => capPlane z.1 z.2) U :=
    (((continuousOn_snd.pow 2).add (continuousOn_fst.pow 2)).sub continuousOn_const).div
      (continuousOn_const.mul continuousOn_snd)
      (fun z hz => mul_ne_zero (two_ne_zero : (2 : ℝ) ≠ 0) (hd0 z hz))
  have hb : ContinuousOn (fun z : ℝ × ℝ => capPlane z.1 z.2 / z.1) U :=
    hp.div continuousOn_fst hr0
  have hC0 : ContinuousOn (fun z : ℝ × ℝ =>
      (1 - (z.2 - capPlane z.1 z.2) ^ 2) ^ ((N : ℝ) / 2)) U :=
    (Real.continuous_rpow_const (by positivity : 0 ≤ (N : ℝ) / 2)).comp_continuousOn
      (continuousOn_const.sub ((continuousOn_snd.sub hp).pow 2))
  have hC1 : ContinuousOn (fun z : ℝ × ℝ =>
      (1 - (capPlane z.1 z.2 / z.1) ^ 2) ^ ((N : ℝ) / 2)) U :=
    (Real.continuous_rpow_const (by positivity : 0 ≤ (N : ℝ) / 2)).comp_continuousOn
      (continuousOn_const.sub (hb.pow 2))
  have hJ := (capPrimitive_continuous N).comp_continuousOn hb
  have hpr : ContinuousOn (fun z : ℝ × ℝ => capPlane z.1 z.2 / z.1 ^ 2) U :=
    hp.div (continuousOn_fst.pow 2) (fun z hz => pow_ne_zero _ (hr0 z hz))
  have hpd : ContinuousOn (fun z : ℝ × ℝ => capPlane z.1 z.2 / z.2) U :=
    hp.div continuousOn_snd hd0
  have hdInv : ContinuousOn (fun z : ℝ × ℝ => z.2⁻¹) U :=
    continuousOn_snd.inv₀ hd0
  constructor
  · exact continuousOn_const.mul
      ((((hC0.mul continuousOn_fst).div continuousOn_snd hd0).add
        ((continuousOn_const.mul (continuousOn_fst.pow N)).mul hJ)).sub
          (((continuousOn_fst.pow (N + 1)).mul hC1).mul (hdInv.sub hpr)))
  · exact continuousOn_const.mul
      (((hC0.neg.mul hpd).sub
        (((continuousOn_fst.pow (N + 1)).mul hC1).mul
          ((continuousOn_const.sub hpd).div continuousOn_fst hr0))))

end TfcTf000.P2Mass
end
end
