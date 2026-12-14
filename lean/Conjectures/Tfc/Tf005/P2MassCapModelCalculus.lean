import Conjectures.Tfc.Tf005.P2MassCapCancellation
import Mathlib.Analysis.Calculus.ParametricIntegral

-- Ported from the official TFC Apache-2.0 4.32.1 reference archive
-- (commit 243c7a8980cd5688cb28803d8a461ec88d290945) to the 4.36.0 toolchain.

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
      (hd.const_mul 2) (mul_ne_zero two_ne_zero hd0)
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
      (fun z hz => mul_ne_zero (two_ne_zero) (hd0 z hz))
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
