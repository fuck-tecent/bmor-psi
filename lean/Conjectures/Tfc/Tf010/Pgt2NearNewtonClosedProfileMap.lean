import Conjectures.Tfc.Tf010.Pgt2NearNewtonClosedBallOperator
import Conjectures.Tfc.Tf010.Pgt2NearNewtonTrialInverse
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Tactic

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal ContDiff
namespace TfcTf000.Pgt2NearNewton
open TfcTf000.RadialBoundary TfcTf000.BoundaryScalar TfcTf000.OriginalPositiveInverse

def closedProfilePowerMap {N : ℕ} (p : ℝ) :
    ClosedProfileSpace N → ClosedProfileSpace N :=
  fun v => if hp : 0 ≤ p then
      ⟨fun x => v x ^ p, (Real.continuous_rpow_const hp).comp v.continuous⟩
    else 0

def closedProfilePowerDerivative {N : ℕ} (p : ℝ) (v : ClosedProfileSpace N) :
    ClosedProfileSpace N →L[ℝ] ClosedProfileSpace N :=
  ContinuousLinearMap.mul ℝ (ClosedProfileSpace N) (p • closedProfilePowerMap (p - 1) v)

private theorem closedProfile_scalar_C1_lift {N : ℕ} {s : Set ℝ}
    (hs : IsOpen s) {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f s)
    (F : ClosedProfileSpace N → ClosedProfileSpace N)
    (D : ClosedProfileSpace N → ClosedProfileSpace N →L[ℝ] ClosedProfileSpace N)
    (hF : ∀ v : ClosedProfileSpace N, (∀ x : ClosedUnitBall N, v x ∈ s) →
      ∀ x : ClosedUnitBall N, F v x = f (v x))
    (hD : ∀ v : ClosedProfileSpace N, (∀ x : ClosedUnitBall N, v x ∈ s) →
      ∀ (eta : ClosedProfileSpace N) (x : ClosedUnitBall N),
        D v eta x = deriv f (v x) * eta x) :
    IsOpen {v : ClosedProfileSpace N | ∀ x : ClosedUnitBall N, v x ∈ s} ∧
    (∀ v : ClosedProfileSpace N, (∀ x : ClosedUnitBall N, v x ∈ s) →
      HasFDerivAt F (D v) v) ∧
    ContinuousOn F {v : ClosedProfileSpace N | ∀ x : ClosedUnitBall N, v x ∈ s} ∧
    ContinuousOn D {v : ClosedProfileSpace N | ∀ x : ClosedUnitBall N, v x ∈ s} := by
  let U : Set (ClosedProfileSpace N) := {v | ∀ x : ClosedUnitBall N, v x ∈ s}
  have hUopen : IsOpen U := by
    have heq : U = {v : ClosedProfileSpace N | Set.range v ⊆ s} := by
      ext v
      constructor
      · intro hv y hy
        rcases hy with ⟨x, rfl⟩
        exact hv x
      · intro hv x
        exact hv ⟨x, rfl⟩
    rw [heq]
    exact ContinuousMap.isOpen_setOf_range_subset hs
  have hdf : ∀ t ∈ s, HasDerivAt f (deriv f t) t := by
    intro t ht
    exact ((hf.differentiableOn one_ne_zero t ht).differentiableAt
      (hs.mem_nhds ht)).hasDerivAt
  have hdc : ContinuousOn (deriv f) s :=
    hf.continuousOn_deriv_of_isOpen hs le_rfl
  have hmod : ∀ v ∈ U, ∀ c : ℝ, 0 < c → ∃ delta : ℝ, 0 < delta ∧
      (∀ w : ClosedProfileSpace N, ‖w - v‖ < delta → w ∈ U ∧
        ∀ x : ClosedUnitBall N, ‖deriv f (w x) - deriv f (v x)‖ ≤ c) ∧
      ∀ w : ClosedProfileSpace N, ‖w - v‖ < delta →
        ‖F w - F v - D v (w - v)‖ ≤ c * ‖w - v‖ := by
    intro v hv c hc
    have hK : IsCompact (Set.range v) := isCompact_range v.continuous
    have hKs : Set.range v ⊆ s := by
      rintro t ⟨x, rfl⟩
      exact hv x
    obtain ⟨r, hr, hrs⟩ := hK.exists_cthickening_subset_open hs hKs
    have hKr : IsCompact (Metric.cthickening r (Set.range v)) := hK.cthickening
    have huc : UniformContinuousOn (deriv f) (Metric.cthickening r (Set.range v)) :=
      hKr.uniformContinuousOn_of_continuous (hdc.mono hrs)
    obtain ⟨d, hd, hdmod⟩ := Metric.uniformContinuousOn_iff.mp huc c hc
    let delta : ℝ := min r d / 2
    have hdelta : 0 < delta := by dsimp [delta]; positivity
    have hdelta_r : delta ≤ r := by
      dsimp [delta]
      linarith [min_le_left r d]
    have hdelta_d : delta < d := by
      dsimp [delta]
      linarith [min_le_right r d]
    have hbase (x : ClosedUnitBall N) : v x ∈ Metric.cthickening r (Set.range v) :=
      Metric.mem_cthickening_of_dist_le (v x) (v x) r (Set.range v) ⟨x, rfl⟩
        (by simpa only [dist_self] using hr.le)
    have hsegment (x : ClosedUnitBall N) :
        Metric.closedBall (v x) delta ⊆ Metric.cthickening r (Set.range v) := by
      intro t ht
      exact Metric.mem_cthickening_of_dist_le t (v x) r (Set.range v) ⟨x, rfl⟩
        ((Metric.mem_closedBall.mp ht).trans hdelta_r)
    have hpoint (w : ClosedProfileSpace N) (hw : ‖w - v‖ < delta)
        (x : ClosedUnitBall N) : dist (w x) (v x) < delta := by
      rw [dist_eq_norm]
      have hle : ‖w x - v x‖ ≤ ‖w - v‖ := by
        simpa only [ContinuousMap.sub_apply] using (w - v).norm_coe_le_norm x
      exact hle.trans_lt hw
    have hnear (w : ClosedProfileSpace N) (hw : ‖w - v‖ < delta) : w ∈ U ∧
        ∀ x : ClosedUnitBall N, ‖deriv f (w x) - deriv f (v x)‖ ≤ c := by
      have hwK (x : ClosedUnitBall N) : w x ∈ Metric.cthickening r (Set.range v) :=
        hsegment x ((Metric.mem_closedBall).mpr (hpoint w hw x).le)
      refine ⟨fun x => hrs (hwK x), ?_⟩
      intro x
      have hh := hdmod (w x) (hwK x) (v x) (hbase x)
        ((hpoint w hw x).trans hdelta_d)
      have hDerivativeClose : ‖deriv f (w x) - deriv f (v x)‖ < c := by
        simpa only [dist_eq_norm] using hh
      exact hDerivativeClose.le
    refine ⟨delta, hdelta, hnear, ?_⟩
    intro w hw
    have hwU := (hnear w hw).1
    apply (ContinuousMap.norm_le _ (mul_nonneg hc.le (norm_nonneg _))).mpr
    intro x
    let H : ℝ → ℝ := fun t => f t - deriv f (v x) * t
    let Hprime : ℝ → ℝ := fun t => deriv f t - deriv f (v x)
    have hH : ∀ t ∈ Metric.closedBall (v x) delta,
        HasDerivWithinAt H (Hprime t) (Metric.closedBall (v x) delta) t := by
      intro t ht
      have hft := hdf t (hrs (hsegment x ht))
      have hlin : HasDerivAt (fun t : ℝ => deriv f (v x) * t) (deriv f (v x)) t := by
        simpa only [mul_one] using
          HasDerivAt.const_mul (deriv f (v x)) (hasDerivAt_id' t)
      exact (hft.sub hlin).hasDerivWithinAt
    have hHbound : ∀ t ∈ Metric.closedBall (v x) delta, ‖Hprime t‖ ≤ c := by
      intro t ht
      have hdist : dist t (v x) < d :=
        (Metric.mem_closedBall.mp ht).trans_lt hdelta_d
      have hHDerivativeClose : ‖deriv f t - deriv f (v x)‖ < c := by
        simpa only [dist_eq_norm] using
          hdmod t (hsegment x ht) (v x) (hbase x) hdist
      exact hHDerivativeClose.le
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hH hHbound
      (convex_closedBall (v x) delta) (Metric.mem_closedBall_self hdelta.le)
      ((Metric.mem_closedBall).mpr (hpoint w hw x).le)
    have heq : H (w x) - H (v x) =
        f (w x) - f (v x) - deriv f (v x) * (w x - v x) := by dsimp [H]; ring
    calc
      ‖(F w - F v - D v (w - v)) x‖ = ‖H (w x) - H (v x)‖ := by
        simp only [ContinuousMap.sub_apply, hF w hwU x, hF v hv x,
          hD v hv (w - v) x, ContinuousMap.sub_apply, heq]
      _ ≤ c * ‖w x - v x‖ := hmv
      _ ≤ c * ‖w - v‖ := mul_le_mul_of_nonneg_left
        (by simpa only [ContinuousMap.sub_apply] using
          (w - v).norm_coe_le_norm x) hc.le
  have hderiv : ∀ v ∈ U, HasFDerivAt F (D v) v := by
    intro v hv
    apply HasFDerivAt.of_isLittleO
    apply Asymptotics.IsLittleO.of_bound
    intro c hc
    obtain ⟨delta, hdelta, _, hrest⟩ := hmod v hv c hc
    filter_upwards [Metric.ball_mem_nhds v hdelta] with w hw
    change ‖F w - F v - D v (w - v)‖ ≤ c * ‖w - v‖
    exact hrest w (by simpa only [Metric.mem_ball, dist_eq_norm] using hw)
  have hDcont : ContinuousOn D U := by
    intro v hv
    have hSourceTopology :
        (ContinuousMap.instPseudoMetricSpace (ClosedUnitBall N) ℝ).toUniformSpace.toTopologicalSpace =
          (ContinuousMap.compactOpen : TopologicalSpace (ClosedProfileSpace N)) := by
      rfl
    have hDerivativeTopology :
        (ContinuousLinearMap.toPseudoMetricSpace (σ₁₂ := RingHom.id ℝ)
          (E := ClosedProfileSpace N) (F := ClosedProfileSpace N)).toUniformSpace.toTopologicalSpace =
          ContinuousLinearMap.topologicalSpace (σ := RingHom.id ℝ)
            (E := ClosedProfileSpace N) (F := ClosedProfileSpace N) := by
      change (ContinuousLinearMap.uniformSpace (σ := RingHom.id ℝ)
        (E := ClosedProfileSpace N) (F := ClosedProfileSpace N)).toTopologicalSpace = _
      exact UniformConvergenceCLM.uniformity_toTopologicalSpace_eq (RingHom.id ℝ)
        (ClosedProfileSpace N) {s | Bornology.IsVonNBounded ℝ s}
    have hDDistNorm (A₀ B₀ : ClosedProfileSpace N →L[ℝ] ClosedProfileSpace N) :
        @dist (ClosedProfileSpace N →L[ℝ] ClosedProfileSpace N)
          (ContinuousLinearMap.toPseudoMetricSpace (σ₁₂ := RingHom.id ℝ)
            (E := ClosedProfileSpace N) (F := ClosedProfileSpace N)).toDist A₀ B₀ =
            ‖A₀ - B₀‖ := by
      exact @dist_eq_norm (ClosedProfileSpace N →L[ℝ] ClosedProfileSpace N)
        (ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ)
          (E := ClosedProfileSpace N) (F := ClosedProfileSpace N)) A₀ B₀
    have hDMetric :
        @ContinuousAt (ClosedProfileSpace N)
          (ClosedProfileSpace N →L[ℝ] ClosedProfileSpace N)
          (ContinuousMap.instPseudoMetricSpace (ClosedUnitBall N) ℝ).toUniformSpace.toTopologicalSpace
          (ContinuousLinearMap.toPseudoMetricSpace (σ₁₂ := RingHom.id ℝ)
            (E := ClosedProfileSpace N) (F := ClosedProfileSpace N)).toUniformSpace.toTopologicalSpace
          D v := by
      apply Metric.continuousAt_iff.mpr
      intro epsilon hepsilon
      obtain ⟨delta, hdelta, hnear, _⟩ := hmod v hv (epsilon / 2) (half_pos hepsilon)
      refine ⟨delta, hdelta, ?_⟩
      intro w hw
      have hwNorm : ‖w - v‖ < delta := by simpa only [dist_eq_norm] using hw
      have hwU := (hnear w hwNorm).1
      have hbound : ‖D w - D v‖ ≤ epsilon / 2 := by
        apply ContinuousLinearMap.opNorm_le_bound _ (half_pos hepsilon).le
        intro eta
        apply (ContinuousMap.norm_le _
          (mul_nonneg (half_pos hepsilon).le (norm_nonneg eta))).mpr
        intro x
        calc
          ‖((D w - D v) eta) x‖ =
              ‖(deriv f (w x) - deriv f (v x)) * eta x‖ := by
            simp only [ContinuousLinearMap.sub_apply, ContinuousMap.sub_apply,
              hD w hwU eta x, hD v hv eta x, sub_mul]
          _ = ‖deriv f (w x) - deriv f (v x)‖ * ‖eta x‖ := norm_mul _ _
          _ ≤ (epsilon / 2) * ‖eta‖ := mul_le_mul
            ((hnear w hwNorm).2 x) (eta.norm_coe_le_norm x)
            (norm_nonneg _) (half_pos hepsilon).le
      rw [hDDistNorm]
      exact hbound.trans_lt (by linarith)
    apply ContinuousAt.continuousWithinAt
    simpa only [hSourceTopology, hDerivativeTopology] using hDMetric
  refine ⟨hUopen, hderiv, ?_, hDcont⟩
  intro v hv
  exact (hderiv v hv).continuousAt.continuousWithinAt

theorem closedProfilePowerMap_C1 {N : ℕ} {p : ℝ} (hp : 2 < p) :
    (∀ v : ClosedProfileSpace N, (∀ x : ClosedUnitBall N, 0 < v x) →
      HasFDerivAt (closedProfilePowerMap p) (closedProfilePowerDerivative p v) v) ∧
    ContinuousOn (closedProfilePowerDerivative (N := N) p)
      {v : ClosedProfileSpace N | ∀ x : ClosedUnitBall N, 0 < v x} := by
  have hp0 : 0 ≤ p := by linarith
  have hp10 : 0 ≤ p - 1 := by linarith
  have hf : ContDiffOn ℝ 1 (fun t : ℝ => t ^ p) Set.univ :=
    (Real.contDiff_rpow_const_of_le (n := 1) (by exact_mod_cast (show (1 : ℝ) ≤ p by linarith))).contDiffOn
  have hF : ∀ v : ClosedProfileSpace N,
      (∀ x : ClosedUnitBall N, v x ∈ (Set.univ : Set ℝ)) →
        ∀ x : ClosedUnitBall N, closedProfilePowerMap p v x = (v x) ^ p := by
    intro v _ x
    simp only [closedProfilePowerMap, dif_pos hp0, ContinuousMap.coe_mk]
  have hD : ∀ v : ClosedProfileSpace N,
      (∀ x : ClosedUnitBall N, v x ∈ (Set.univ : Set ℝ)) →
        ∀ (eta : ClosedProfileSpace N) (x : ClosedUnitBall N),
          closedProfilePowerDerivative p v eta x =
            deriv (fun t : ℝ => t ^ p) (v x) * eta x := by
    intro v _ eta x
    have hscalar := Real.hasDerivAt_rpow_const (x := v x) (p := p)
      (Or.inr (show 1 ≤ p by linarith))
    rw [hscalar.deriv]
    simp only [closedProfilePowerDerivative, ContinuousLinearMap.mul_apply',
      ContinuousMap.mul_apply, ContinuousMap.smul_apply, smul_eq_mul,
      closedProfilePowerMap, dif_pos hp10, ContinuousMap.coe_mk]
  have h := closedProfile_scalar_C1_lift isOpen_univ hf
    (closedProfilePowerMap (N := N) p) (closedProfilePowerDerivative (N := N) p) hF hD
  refine ⟨fun v _ => h.2.1 v (fun _ => Set.mem_univ _), ?_⟩
  exact h.2.2.2.mono (fun _ _ => fun _ => Set.mem_univ _)

def closedProfileInput {N : ℕ} (p q alpha : ℝ) (e : ClosedUnitBall N)
    (v : ClosedProfileSpace N) : ClosedProfileSpace N :=
  (jumpLevel p q / closedProfileKernelCLM N alpha (closedProfilePowerMap p v) e) •
      closedProfileKernelCLM N alpha (closedProfilePowerMap p v)

def closedProfileMapDomain {N : ℕ} (p q alpha : ℝ)
    (e : ClosedUnitBall N) (v : ClosedProfileSpace N) : Prop :=
  2 < p ∧ p < q ∧ 0 < alpha ∧ alpha < (N : ℝ) ∧
      (∀ x : ClosedUnitBall N, 0 < v x) ∧
      0 < closedProfileKernelCLM N alpha (closedProfilePowerMap p v) e ∧
      ∀ x : ClosedUnitBall N,
        boundaryNonlinearity p q (trialLower p q) < closedProfileInput p q alpha e v x

def closedProfileMapValue {N : ℕ} (p q alpha : ℝ) (e : ClosedUnitBall N)
    (v : ClosedProfileSpace N) (x : ClosedUnitBall N) : ℝ :=
  trialInverse p q (closedProfileInput p q alpha e v x) / jumpValue p q

theorem closedProfileMapValue_continuous {N : ℕ} {p q alpha : ℝ}
    {e : ClosedUnitBall N} {v : ClosedProfileSpace N}
    (hv : closedProfileMapDomain p q alpha e v) :
    Continuous (closedProfileMapValue p q alpha e v) := by
  rcases hv with ⟨hp, hpq, _, _, _, _, hcut⟩
  have hc : Continuous (fun x : ClosedUnitBall N =>
      trialInverse p q (closedProfileInput p q alpha e v x)) :=
    continuous_iff_continuousAt.mpr fun x =>
      (trialInverse_contDiffAt hp hpq (hcut x)).continuousAt.comp
        (closedProfileInput p q alpha e v).continuous.continuousAt
  exact hc.div_const (jumpValue p q)

def closedProfileMap {N : ℕ} (p q alpha : ℝ) (e : ClosedUnitBall N)
    (v : ClosedProfileSpace N) : ClosedProfileSpace N := by
  classical
  exact if hv : closedProfileMapDomain p q alpha e v then
      ⟨closedProfileMapValue p q alpha e v, closedProfileMapValue_continuous hv⟩
    else 0

def closedProfileMapDerivativeValue {N : ℕ} (p q alpha : ℝ)
    (e : ClosedUnitBall N) (v eta : ClosedProfileSpace N) (x : ClosedUnitBall N) : ℝ :=
  let K := closedProfileKernelCLM N alpha (closedProfilePowerMap p v)
    let A := closedProfileKernelCLM N alpha
      (closedProfilePowerMap (p - 1) v * eta)
    jumpLevel p q * p /
        (jumpValue p q * deriv (boundaryNonlinearity p q)
          (trialInverse p q (closedProfileInput p q alpha e v x))) *
      (A x / K e - K x * A e / (K e) ^ 2)

theorem closedProfileMap_derivative_CLM_exists {N : ℕ} (hN : 1 ≤ N)
    {p q alpha : ℝ} {e : ClosedUnitBall N} {v : ClosedProfileSpace N}
    (hv : closedProfileMapDomain p q alpha e v) :
    ∃ D : ClosedProfileSpace N →L[ℝ] ClosedProfileSpace N,
      ∀ (eta : ClosedProfileSpace N) (x : ClosedUnitBall N),
        D eta x = closedProfileMapDerivativeValue p q alpha e v eta x := by
  rcases hv with ⟨hp, hpq, ha, haN, hvPos, hePos, hcut⟩
  let X : Type := ClosedProfileSpace N
  let K : X →L[ℝ] X := closedProfileKernelCLM N alpha
  let P : X := closedProfilePowerMap p v
  let U : X := closedProfilePowerMap (p - 1) v
  let Q : X := K P
  let r : ℝ := Q e
  have hr : 0 < r := hePos
  let A : X →L[ℝ] X := K.comp (ContinuousLinearMap.mul ℝ X U)
  let E : X →L[ℝ] ℝ := (ContinuousMap.evalCLM ℝ e).comp A
  let J : X →L[ℝ] X := (1 / r) • A - (1 / r ^ 2) • E.smulRight Q
  have hc (x : ClosedUnitBall N) :
      ContinuousAt (fun x : ClosedUnitBall N =>
        deriv (trialInverse p q) (closedProfileInput p q alpha e v x)) x := by
    have ht := trialInverse_contDiffAt hp hpq (hcut x)
    have hcscalar : ContinuousAt (deriv (trialInverse p q))
        (closedProfileInput p q alpha e v x) :=
      (ht.derivWithin (m := 0) (by simp)).continuousAt
    exact hcscalar.comp (closedProfileInput p q alpha e v).continuous.continuousAt
  let B : X := ⟨fun x => jumpLevel p q * p / jumpValue p q *
      deriv (trialInverse p q) (closedProfileInput p q alpha e v x),
    (continuous_const.mul (continuous_iff_continuousAt.mpr hc))⟩
  let D : X →L[ℝ] X := (ContinuousLinearMap.mul ℝ X B).comp J
  have hJapply (eta : X) (x : ClosedUnitBall N) :
      J eta x = (1 / r) * (A eta x) - (1 / r ^ 2) * (E eta) * (Q x) := by
    change (1 / r) * (A eta x) - (1 / r ^ 2) * ((E eta) * (Q x)) = _
    ring
  have hProductApply (u w : X) (x : ClosedUnitBall N) : (u * w) x = u x * w x := by
    rfl
  have hDapply (eta : X) (x : ClosedUnitBall N) : D eta x = B x * (J eta x) := by
    change (B * J eta) x = _
    exact hProductApply B (J eta) x
  have hBapply (x : ClosedUnitBall N) : B x = jumpLevel p q * p / jumpValue p q * deriv (trialInverse p q) (closedProfileInput p q alpha e v x) := by
    rfl
  have hAapply (eta : X) : A eta = K (U * eta) := by
    simp only [A, ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply']
  have hEapply (eta : X) : E eta = A eta e := by
    simp only [E, ContinuousLinearMap.comp_apply, ContinuousMap.evalCLM_apply]
  refine ⟨D, ?_⟩
  intro eta x
  have hInv := (trialInverse_hasDerivAt hp hpq (hcut x)).deriv
  have hL : jumpValue p q ≠ 0 := (TfcTf000.Endpoint.jumpValue_pos hp hpq).ne'
  have hfp : 0 < deriv (boundaryNonlinearity p q)
      (trialInverse p q (closedProfileInput p q alpha e v x)) := by
    have hs := (trialInverse_mem_and_right hp hpq (hcut x)).1
    exact boundary_derivative_pos_above_turning hp hpq
      ((trialLower_bounds hp hpq).2.1.trans hs)
  rw [hDapply, hBapply, hJapply, hInv]
  simp only [hEapply, hAapply, Q, U, P, r, K, closedProfileMapDerivativeValue]
  field_simp [hr.ne', hL, hfp.ne']
  <;> ring

def closedProfileMapDerivative {N : ℕ} (p q alpha : ℝ)
    (e : ClosedUnitBall N) (v : ClosedProfileSpace N) :
    ClosedProfileSpace N →L[ℝ] ClosedProfileSpace N := by
  classical
  exact if h : 1 ≤ N ∧ closedProfileMapDomain p q alpha e v then
      Classical.choose (closedProfileMap_derivative_CLM_exists h.1 h.2)
    else 0

theorem closedProfileMap_domain_open {N : ℕ} (hN : 1 ≤ N) (p q : ℝ)
    (e : ClosedUnitBall N) :
    IsOpen {z : ℝ × ClosedProfileSpace N | closedProfileMapDomain p q z.1 e z.2} := by
  let X : Type := ClosedProfileSpace N
  have hKcont (a : ℝ) (ha : 0 < a) (haN : a < (N : ℝ)) :
      ContinuousAt (fun b : ℝ => closedProfileKernelCLM N b) a := by
    let d : ℝ := min a ((N : ℝ) - a) / 4
    have hd : 0 < d := div_pos (lt_min ha (sub_pos.mpr haN)) (by norm_num)
    have hda : 4 * d ≤ a := by dsimp [d]; linarith [min_le_left a ((N : ℝ) - a)]
    have hdN : 4 * d ≤ (N : ℝ) - a := by
      dsimp [d]; linarith [min_le_right a ((N : ℝ) - a)]
    obtain ⟨C, hC, hLip⟩ := closedProfileKernelCLM_parameter_lipschitz hN
      (a := a - 2 * d) (c := a - d) (e := a + d) (b := a + 2 * d)
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    have hCLMTopology : (ContinuousLinearMap.toPseudoMetricSpace (σ₁₂ := RingHom.id ℝ) (E := X) (F := X)).toUniformSpace.toTopologicalSpace = ContinuousLinearMap.topologicalSpace (σ := RingHom.id ℝ) (E := X) (F := X) := by
      change (ContinuousLinearMap.uniformSpace (σ := RingHom.id ℝ) (E := X) (F := X)).toTopologicalSpace = ContinuousLinearMap.topologicalSpace (σ := RingHom.id ℝ) (E := X) (F := X)
      exact UniformConvergenceCLM.uniformity_toTopologicalSpace_eq (RingHom.id ℝ)
        X {s | Bornology.IsVonNBounded ℝ s}
    have hKDistNorm (A₀ B₀ : X →L[ℝ] X) :
        @dist (X →L[ℝ] X)
          (ContinuousLinearMap.toPseudoMetricSpace (σ₁₂ := RingHom.id ℝ)
            (E := X) (F := X)).toDist A₀ B₀ = ‖A₀ - B₀‖ := by
      exact @dist_eq_norm (X →L[ℝ] X)
        (ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ)
          (E := X) (F := X)) A₀ B₀
    have hKMetric : @ContinuousAt ℝ (X →L[ℝ] X) (inferInstance : TopologicalSpace ℝ) (ContinuousLinearMap.toPseudoMetricSpace (σ₁₂ := RingHom.id ℝ) (E := X) (F := X)).toUniformSpace.toTopologicalSpace (fun b : ℝ => closedProfileKernelCLM N b) a := by
      apply Metric.continuousAt_iff.mpr
      intro epsilon hepsilon
      let delta : ℝ := min d (epsilon / (C + 1))
      have hdelta : 0 < delta := lt_min hd (div_pos hepsilon (by linarith))
      refine ⟨delta, hdelta, ?_⟩
      intro b hb
      have hab : |b - a| < delta := by simpa only [Real.dist_eq] using hb
      have hbd : |b - a| < d := hab.trans_le (min_le_left _ _)
      have hbI : b ∈ Icc (a - d) (a + d) := by
        rcases abs_lt.mp hbd with ⟨hlo, hhi⟩
        constructor <;> linarith
      have haI : a ∈ Icc (a - d) (a + d) := ⟨by linarith, by linarith⟩
      have hbE : |b - a| < epsilon / (C + 1) := hab.trans_le (min_le_right _ _)
      have hsmall : C * |b - a| < epsilon := by
        have h := (lt_div_iff₀ (show 0 < C + 1 by linarith)).mp hbE
        nlinarith [abs_nonneg (b - a)]
      rw [hKDistNorm]
      exact (hLip b hbI a haI).trans_lt hsmall
    simpa only [hCLMTopology] using hKMetric
  have hPosOpen : IsOpen {v : X | ∀ x : ClosedUnitBall N, 0 < v x} := by
    simpa only [Set.range_subset_iff, Set.mem_Ioi] using
      (ContinuousMap.isOpen_setOf_range_subset (X := ClosedUnitBall N) isOpen_Ioi)
  have hCutOpen : IsOpen {v : X | ∀ x : ClosedUnitBall N,
      boundaryNonlinearity p q (trialLower p q) < v x} := by
    simpa only [Set.range_subset_iff, Set.mem_Ioi] using
      (ContinuousMap.isOpen_setOf_range_subset (X := ClosedUnitBall N) isOpen_Ioi)
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  rcases hz with ⟨hp, hpq, ha, haN, hpos, hrow, hcut⟩
  let Q : ℝ × X → X := fun t => closedProfileKernelCLM N t.1
    (closedProfilePowerMap p t.2)
  have hPow : ContinuousAt (closedProfilePowerMap p) z.2 :=
    ((closedProfilePowerMap_C1 hp).1 z.2 hpos).continuousAt
  have hQ : ContinuousAt Q z :=
    ((hKcont z.1 ha haN).comp continuous_fst.continuousAt).clm_apply
      (hPow.comp continuous_snd.continuousAt)
  have hQe : ContinuousAt (fun t : ℝ × X => Q t e) z :=
    (ContinuousMap.evalCLM ℝ e).continuous.continuousAt.comp hQ
  have hI : ContinuousAt (fun t : ℝ × X =>
      (jumpLevel p q / Q t e) • Q t) z :=
    (continuousAt_const.div hQe hrow.ne').smul hQ
  have hnearAlpha : ∀ᶠ t : ℝ × X in 𝓝 z, t.1 ∈ Ioo 0 (N : ℝ) :=
    continuous_fst.continuousAt.preimage_mem_nhds (Ioo_mem_nhds ha haN)
  have hnearPos : ∀ᶠ t : ℝ × X in 𝓝 z, ∀ x : ClosedUnitBall N, 0 < t.2 x :=
    continuous_snd.continuousAt.preimage_mem_nhds (hPosOpen.mem_nhds hpos)
  have hnearRow : ∀ᶠ t : ℝ × X in 𝓝 z, 0 < Q t e :=
    hQe.preimage_mem_nhds (Ioi_mem_nhds hrow)
  have hnearCut : ∀ᶠ t : ℝ × X in 𝓝 z,
      ∀ x : ClosedUnitBall N, boundaryNonlinearity p q (trialLower p q) <
        ((jumpLevel p q / Q t e) • Q t) x :=
    hI.preimage_mem_nhds (hCutOpen.mem_nhds hcut)
  filter_upwards [hnearAlpha, hnearPos, hnearRow, hnearCut] with t ht htP htR htC
  exact ⟨hp, hpq, ht.1, ht.2, htP, htR, htC⟩

theorem closedProfileMap_hasFDerivAt {N : ℕ} (hN : 1 ≤ N)
    {p q alpha : ℝ} {e : ClosedUnitBall N} {v : ClosedProfileSpace N}
    (hv : closedProfileMapDomain p q alpha e v) :
    HasFDerivAt (closedProfileMap p q alpha e)
      (closedProfileMapDerivative p q alpha e v) v ∧
    (∀ (eta : ClosedProfileSpace N) (x : ClosedUnitBall N),
      closedProfileMapDerivative p q alpha e v eta x =
        closedProfileMapDerivativeValue p q alpha e v eta x) := by
  let X : Type := ClosedProfileSpace N
  have hp := hv.1
  have hpq := hv.2.1
  have hpos := hv.2.2.2.2.1
  let K : X →L[ℝ] X := closedProfileKernelCLM N alpha
  let cut : ℝ := boundaryNonlinearity p q (trialLower p q)
  let U : Set X := {z : X | ∀ x : ClosedUnitBall N, z x ∈ Ioi cut}
  have hfInv : ContDiffOn ℝ 1 (trialInverse p q) (Ioi cut) := by
    intro t ht
    exact ((trialInverse_contDiffAt hp hpq ht).of_le (by simp)).contDiffWithinAt
  have hdInv : ContinuousOn (deriv (trialInverse p q)) (Ioi cut) :=
    hfInv.continuousOn_deriv_of_isOpen isOpen_Ioi (by simp)
  let InvF : X → X := by
    classical
    exact fun z => if hz : z ∈ U then
        ⟨fun x => trialInverse p q (z x), continuous_iff_continuousAt.mpr fun x =>
          (trialInverse_contDiffAt hp hpq (hz x)).continuousAt.comp
            z.continuous.continuousAt⟩ else 0
  let InvD : X → X →L[ℝ] X := by
    classical
    exact fun z => if hz : z ∈ U then
        ContinuousLinearMap.mul ℝ X
          ⟨fun x => deriv (trialInverse p q) (z x),
            continuous_iff_continuousAt.mpr fun x =>
              (hdInv.continuousAt (Ioi_mem_nhds (hz x))).comp
                z.continuous.continuousAt⟩ else 0
  have hInverseMember (w : X) (hw : ∀ x : ClosedUnitBall N, w x ∈ Ioi cut) :
      w ∈ U := by
    exact hw
  have hInvF : ∀ z : X, (∀ x : ClosedUnitBall N, z x ∈ Ioi cut) →
      ∀ x : ClosedUnitBall N, InvF z x = trialInverse p q (z x) := by
    intro z hz x
    dsimp only [InvF]
    rw [dif_pos (hInverseMember z hz)] <;> rfl
  have hInvD : ∀ z : X, (∀ x : ClosedUnitBall N, z x ∈ Ioi cut) →
      ∀ (eta : X) (x : ClosedUnitBall N),
        InvD z eta x = deriv (trialInverse p q) (z x) * eta x := by
    classical
    intro z hz eta x
    change ((if hzU : z ∈ U then
      ContinuousLinearMap.mul ℝ X
        ⟨fun y => deriv (trialInverse p q) (z y),
          continuous_iff_continuousAt.mpr fun y =>
            (hdInv.continuousAt (Ioi_mem_nhds (hzU y))).comp
              z.continuous.continuousAt⟩ else 0) eta) x = _
    rw [dif_pos (hInverseMember z hz)] <;> rfl
  have hInv := closedProfile_scalar_C1_lift isOpen_Ioi hfInv InvF InvD hInvF hInvD
  have hDvalue (z : X) (hz : closedProfileMapDomain p q alpha e z)
      (eta : X) (x : ClosedUnitBall N) :
      (((1 / jumpValue p q) • (InvD (closedProfileInput p q alpha e z)).comp
        ((jumpLevel p q / (K (closedProfilePowerMap p z) e)) •
          K.comp (closedProfilePowerDerivative p z) -
        (jumpLevel p q / (K (closedProfilePowerMap p z) e) ^ 2) •
          ((ContinuousMap.evalCLM ℝ e).comp
            (K.comp (closedProfilePowerDerivative p z))).smulRight
              (K (closedProfilePowerMap p z)))) eta) x =
        closedProfileMapDerivativeValue p q alpha e z eta x := by
    have hr : 0 < K (closedProfilePowerMap p z) e := hz.2.2.2.2.2.1
    have hcut : closedProfileInput p q alpha e z ∈ U := hz.2.2.2.2.2.2
    have hL : jumpValue p q ≠ 0 := (TfcTf000.Endpoint.jumpValue_pos hp hpq).ne'
    have hfprime : 0 < deriv (boundaryNonlinearity p q)
        (trialInverse p q (closedProfileInput p q alpha e z x)) :=
      boundary_derivative_pos_above_turning hp hpq
        ((trialLower_bounds hp hpq).2.1.trans
          (trialInverse_mem_and_right hp hpq (hcut x)).1)
    have hscalar := (trialInverse_hasDerivAt hp hpq (hcut x)).deriv
    have hPower (zeta : X) : closedProfilePowerDerivative p z zeta =
        p • (closedProfilePowerMap (p - 1) z * zeta) := by
      ext y
      change (p * (closedProfilePowerMap (p - 1) z y)) * zeta y =
        p * ((closedProfilePowerMap (p - 1) z y) * zeta y)
      ring
    change (1 / jumpValue p q) *
      ((InvD (closedProfileInput p q alpha e z)
        ((jumpLevel p q / K (closedProfilePowerMap p z) e) •
            K (closedProfilePowerDerivative p z eta) -
          (jumpLevel p q / (K (closedProfilePowerMap p z) e) ^ 2) •
            ((K (closedProfilePowerDerivative p z eta) e) • K (closedProfilePowerMap p z)))) x) = _
    rw [hInvD _ hcut]
    change (1 / jumpValue p q) *
      (deriv (trialInverse p q) (closedProfileInput p q alpha e z x) *
        ((jumpLevel p q / K (closedProfilePowerMap p z) e) *
            (K (closedProfilePowerDerivative p z eta) x) -
          (jumpLevel p q / (K (closedProfilePowerMap p z) e) ^ 2) *
            ((K (closedProfilePowerDerivative p z eta) e) * (K (closedProfilePowerMap p z) x)))) = _
    simp only [hPower, map_smul]
    change (1 / jumpValue p q) *
      (deriv (trialInverse p q) (closedProfileInput p q alpha e z x) *
        ((jumpLevel p q / K (closedProfilePowerMap p z) e) *
            (p * (K (closedProfilePowerMap (p - 1) z * eta) x)) -
          (jumpLevel p q / (K (closedProfilePowerMap p z) e) ^ 2) *
            ((p * (K (closedProfilePowerMap (p - 1) z * eta) e)) *
              (K (closedProfilePowerMap p z) x)))) = _
    change deriv (trialInverse p q) (closedProfileInput p q alpha e z x) =
      (deriv (boundaryNonlinearity p q) (trialInverse p q (closedProfileInput p q alpha e z x)))⁻¹ at hscalar
    rw [hscalar]
    dsimp only [closedProfileMapDerivativeValue, K]
    field_simp [hr.ne', hL, hfprime.ne']
    <;> ring
  let Q : X → X := fun z => K (closedProfilePowerMap p z)
  let A : X →L[ℝ] X := K.comp (closedProfilePowerDerivative p v)
  let E : X →L[ℝ] ℝ := (ContinuousMap.evalCLM ℝ e).comp A
  let J : X →L[ℝ] X := (jumpLevel p q / Q v e) • A -
    (jumpLevel p q / (Q v e) ^ 2) • E.smulRight (Q v)
  have hQ : HasFDerivAt Q A v :=
    K.hasFDerivAt.comp v ((closedProfilePowerMap_C1 hp).1 v hpos)
  have hEvalNative : HasFDerivAt (ContinuousMap.evalCLM ℝ e : X → ℝ)
      (ContinuousMap.evalCLM ℝ e) (Q v) := by
    exact (ContinuousMap.evalCLM ℝ e).hasFDerivAt (x := Q v)
  have hEvalFunction : (fun w : X => w e) = (ContinuousMap.evalCLM ℝ e : X → ℝ) := by
    rfl
  have hEvalDerivative : HasFDerivAt (fun w : X => w e) (ContinuousMap.evalCLM ℝ e) (Q v) := by
    rw [hEvalFunction]
    exact hEvalNative
  have hE : HasFDerivAt (fun z : X => Q z e) E v :=
    hEvalDerivative.comp v hQ
  have hr : Q v e ≠ 0 := hv.2.2.2.2.2.1.ne'
  have hScalar := ((hasDerivAt_inv hr).hasFDerivAt.comp v hE).const_smul
    (jumpLevel p q)
  have hInput : HasFDerivAt (closedProfileInput p q alpha e) J v := by
    have ht := hScalar.smul hQ
    have hfun : (fun z : X => (jumpLevel p q • (Q z e)⁻¹) • Q z) =
        closedProfileInput p q alpha e := by
      funext z
      simp only [closedProfileInput, Q, K, div_eq_mul_inv, smul_eq_mul]
    let C : X → ℝ :=
      (jumpLevel p q) • ((fun y : ℝ => y⁻¹) ∘ (fun z : X => Q z e))
    let B : X →L[ℝ] ℝ :=
      (jumpLevel p q) •
        ((ContinuousLinearMap.toSpanSingleton ℝ (-((Q v e) ^ 2)⁻¹)).comp E)
    let T : X →L[ℝ] X := (C v) • A + B.smulRight (Q v)
    have hInputNativeTopology :
        (ContinuousMap.instNormedAddCommGroup (α := ClosedUnitBall N) (E := ℝ)).toMetricSpace.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
          (ContinuousMap.compactOpen : TopologicalSpace X) := by
      rfl
    have hInputNativeSub (u w : X) :
        @Sub.sub X
          (ContinuousMap.instNormedAddCommGroup
            (α := ClosedUnitBall N) (E := ℝ)).toAddCommGroup.toSub u w = u - w := by
      rfl
    have hInputNativeSmul (a : ℝ) (u : X) :
        @SMul.smul ℝ X
          (ContinuousMap.normedSpace (𝕜 := ℝ)
            (α := ClosedUnitBall N) (E := ℝ)).toModule.toSMul a u = a • u := by
      rfl
    have hProductScalarApply (eta : X) :
        B eta = jumpLevel p q * (-((Q v e) ^ 2)⁻¹) * E eta := by
      simp only [B, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
      <;> ring
    have hProductActionReal (eta : X) (x : ClosedUnitBall N) :
        (jumpLevel p q * (Q v e)⁻¹) * (A eta x) + (B eta) * (Q v x) =
          (jumpLevel p q / Q v e) * (A eta x) -
            (jumpLevel p q / (Q v e)^2) * (E eta) * (Q v x) := by
      rw [hProductScalarApply]
      field_simp [hr]
      <;> ring
    have hProductAction (eta : X) (x : ClosedUnitBall N) :
        T eta x = J eta x := by
      change (jumpLevel p q * (Q v e)⁻¹) * (A eta x) + (B eta) * (Q v x) =
        (jumpLevel p q / Q v e) * (A eta x) -
          (jumpLevel p q / (Q v e)^2) * ((E eta) * (Q v x))
      simpa only [mul_assoc] using hProductActionReal eta x
    have hProductRemainder (z : X) :
        C z • Q z - C v • Q v - T (z - v) =
          closedProfileInput p q alpha e z -
            closedProfileInput p q alpha e v - J (z - v) := by
      rw [← hfun]
      ext x
      change C z * Q z x - C v * Q v x - T (z - v) x =
        C z * Q z x - C v * Q v x - J (z - v) x
      exact congrArg (fun a : ℝ => C z * Q z x - C v * Q v x - a)
        (hProductAction (z - v) x)
    have hNativeProductLittle :
        (fun z : X => C z • Q z - C v • Q v - T (z - v))
          =o[ℝ; 𝓝 v] (fun z : X => z - v) := by
      refine ⟨?_⟩
      simpa only [C, B, T, Pi.smul_apply', hInputNativeTopology,
        hInputNativeSub, hInputNativeSmul]
        using ht.isLittleOTVS.exists_eventuallyLE_mul
    exact HasFDerivAt.of_isLittleOTVS
      (hNativeProductLittle.congr_left hProductRemainder)
  have hcut : closedProfileInput p q alpha e v ∈ U := hv.2.2.2.2.2.2
  have hout := ((hInv.2.1 _ hcut).comp v hInput).const_smul
    (1 / jumpValue p q)
  have hnear : ∀ᶠ z : X in 𝓝 v, closedProfileMapDomain p q alpha e z :=
    (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
      ((closedProfileMap_domain_open hN p q e).mem_nhds hv)
  have hMapAt (z : X) (hz : closedProfileMapDomain p q alpha e z)
      (x : ClosedUnitBall N) :
      closedProfileMap p q alpha e z x = closedProfileMapValue p q alpha e z x := by
    dsimp only [closedProfileMap]
    rw [dif_pos hz]
    change closedProfileMapValue p q alpha e z x = closedProfileMapValue p q alpha e z x
    rfl
  have heq : closedProfileMap p q alpha e =ᶠ[𝓝 v]
      (fun z : X => (1 / jumpValue p q) • InvF (closedProfileInput p q alpha e z)) := by
    filter_upwards [hnear] with z hz
    ext x
    rw [hMapAt z hz]
    change trialInverse p q (closedProfileInput p q alpha e z x) / jumpValue p q =
      (1 / jumpValue p q : ℝ) * (InvF (closedProfileInput p q alpha e z) x)
    rw [hInvF _ hz.2.2.2.2.2.2]
    ring
  have hvalue : ∀ (eta : X) (x : ClosedUnitBall N),
      closedProfileMapDerivative p q alpha e v eta x =
        closedProfileMapDerivativeValue p q alpha e v eta x := by
    intro eta x
    rw [closedProfileMapDerivative, dif_pos ⟨hN, hv⟩]
    exact Classical.choose_spec (closedProfileMap_derivative_CLM_exists hN hv) eta x
  refine ⟨?_, hvalue⟩
  apply (hout.congr_of_eventuallyEq heq).congr_fderiv
  ext eta x
  exact (hDvalue v hv eta x).trans (hvalue eta x).symm

theorem closedProfileMap_joint_continuity {N : ℕ} (hN : 1 ≤ N) (p q : ℝ)
    (e : ClosedUnitBall N) :
    ContinuousOn (fun z : ℝ × ClosedProfileSpace N => closedProfileMap p q z.1 e z.2)
      {z | closedProfileMapDomain p q z.1 e z.2} ∧
    ContinuousOn (fun z : ℝ × ClosedProfileSpace N =>
      closedProfileMapDerivative p q z.1 e z.2)
      {z | closedProfileMapDomain p q z.1 e z.2} := by
  let X : Type := ClosedProfileSpace N
  have hKcont (a : ℝ) (ha : 0 < a) (haN : a < (N : ℝ)) :
      ContinuousAt (fun b : ℝ => closedProfileKernelCLM N b) a := by
    let d : ℝ := min a ((N : ℝ) - a) / 4
    have hd : 0 < d := div_pos (lt_min ha (sub_pos.mpr haN)) (by norm_num)
    have hda : 4 * d ≤ a := by dsimp [d]; linarith [min_le_left a ((N : ℝ) - a)]
    have hdN : 4 * d ≤ (N : ℝ) - a := by
      dsimp [d]; linarith [min_le_right a ((N : ℝ) - a)]
    obtain ⟨C, hC, hLip⟩ := closedProfileKernelCLM_parameter_lipschitz hN
      (a := a - 2 * d) (c := a - d) (e := a + d) (b := a + 2 * d)
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    have hCLMTopology : (ContinuousLinearMap.toPseudoMetricSpace (σ₁₂ := RingHom.id ℝ) (E := X) (F := X)).toUniformSpace.toTopologicalSpace = ContinuousLinearMap.topologicalSpace (σ := RingHom.id ℝ) (E := X) (F := X) := by
      change (ContinuousLinearMap.uniformSpace (σ := RingHom.id ℝ) (E := X) (F := X)).toTopologicalSpace = ContinuousLinearMap.topologicalSpace (σ := RingHom.id ℝ) (E := X) (F := X)
      exact UniformConvergenceCLM.uniformity_toTopologicalSpace_eq (RingHom.id ℝ)
        X {s | Bornology.IsVonNBounded ℝ s}
    have hKDistNorm (A₀ B₀ : X →L[ℝ] X) :
        @dist (X →L[ℝ] X)
          (ContinuousLinearMap.toPseudoMetricSpace (σ₁₂ := RingHom.id ℝ)
            (E := X) (F := X)).toDist A₀ B₀ = ‖A₀ - B₀‖ := by
      exact @dist_eq_norm (X →L[ℝ] X)
        (ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ)
          (E := X) (F := X)) A₀ B₀
    have hKMetric : @ContinuousAt ℝ (X →L[ℝ] X) (inferInstance : TopologicalSpace ℝ) (ContinuousLinearMap.toPseudoMetricSpace (σ₁₂ := RingHom.id ℝ) (E := X) (F := X)).toUniformSpace.toTopologicalSpace (fun b : ℝ => closedProfileKernelCLM N b) a := by
      apply Metric.continuousAt_iff.mpr
      intro epsilon hepsilon
      let delta : ℝ := min d (epsilon / (C + 1))
      have hdelta : 0 < delta := lt_min hd (div_pos hepsilon (by linarith))
      refine ⟨delta, hdelta, ?_⟩
      intro b hb
      have hab : |b - a| < delta := by simpa only [Real.dist_eq] using hb
      have hbd : |b - a| < d := hab.trans_le (min_le_left _ _)
      have hbI : b ∈ Icc (a - d) (a + d) := by
        rcases abs_lt.mp hbd with ⟨hlo, hhi⟩
        constructor <;> linarith
      have haI : a ∈ Icc (a - d) (a + d) := ⟨by linarith, by linarith⟩
      have hbE : |b - a| < epsilon / (C + 1) := hab.trans_le (min_le_right _ _)
      have hsmall : C * |b - a| < epsilon := by
        have h := (lt_div_iff₀ (show 0 < C + 1 by linarith)).mp hbE
        nlinarith [abs_nonneg (b - a)]
      rw [hKDistNorm]
      exact (hLip b hbI a haI).trans_lt hsmall
    simpa only [hCLMTopology] using hKMetric
  let S : Set (ℝ × X) := {z | closedProfileMapDomain p q z.1 e z.2}
  have hS : IsOpen S := closedProfileMap_domain_open hN p q e
  have hCont (z : ℝ × X) (hz : z ∈ S) :
      ContinuousAt (fun t : ℝ × X => closedProfileMap p q t.1 e t.2) z ∧
      ContinuousAt (fun t : ℝ × X => closedProfileMapDerivative p q t.1 e t.2) z := by
    have hp := hz.1
    have hpq := hz.2.1
    let cut : ℝ := boundaryNonlinearity p q (trialLower p q)
    let U : Set X := {z : X | ∀ x : ClosedUnitBall N, z x ∈ Ioi cut}
    have hfInv : ContDiffOn ℝ 1 (trialInverse p q) (Ioi cut) := by
      intro t ht
      exact ((trialInverse_contDiffAt hp hpq ht).of_le (by simp)).contDiffWithinAt
    have hdInv : ContinuousOn (deriv (trialInverse p q)) (Ioi cut) :=
      hfInv.continuousOn_deriv_of_isOpen isOpen_Ioi (by simp)
    let InvF : X → X := by
      classical
      exact fun z => if hz : z ∈ U then
          ⟨fun x => trialInverse p q (z x), continuous_iff_continuousAt.mpr fun x =>
            (trialInverse_contDiffAt hp hpq (hz x)).continuousAt.comp
              z.continuous.continuousAt⟩ else 0
    let InvD : X → X →L[ℝ] X := by
      classical
      exact fun z => if hz : z ∈ U then
          ContinuousLinearMap.mul ℝ X
            ⟨fun x => deriv (trialInverse p q) (z x),
              continuous_iff_continuousAt.mpr fun x =>
                (hdInv.continuousAt (Ioi_mem_nhds (hz x))).comp
                  z.continuous.continuousAt⟩ else 0
    have hInverseMember (w : X) (hw : ∀ x : ClosedUnitBall N, w x ∈ Ioi cut) :
        w ∈ U := by
      exact hw
    have hInvF : ∀ z : X, (∀ x : ClosedUnitBall N, z x ∈ Ioi cut) →
        ∀ x : ClosedUnitBall N, InvF z x = trialInverse p q (z x) := by
      intro z hz x
      dsimp only [InvF]
      rw [dif_pos (hInverseMember z hz)] <;> rfl
    have hInvD : ∀ z : X, (∀ x : ClosedUnitBall N, z x ∈ Ioi cut) →
        ∀ (eta : X) (x : ClosedUnitBall N),
          InvD z eta x = deriv (trialInverse p q) (z x) * eta x := by
      classical
      intro z hz eta x
      change ((if hzU : z ∈ U then
        ContinuousLinearMap.mul ℝ X
          ⟨fun y => deriv (trialInverse p q) (z y),
            continuous_iff_continuousAt.mpr fun y =>
              (hdInv.continuousAt (Ioi_mem_nhds (hzU y))).comp
                z.continuous.continuousAt⟩ else 0) eta) x = _
      rw [dif_pos (hInverseMember z hz)] <;> rfl
    have hInv := closedProfile_scalar_C1_lift isOpen_Ioi hfInv InvF InvD hInvF hInvD
    let Q : ℝ × X → X := fun t => closedProfileKernelCLM N t.1
      (closedProfilePowerMap p t.2)
    let I : ℝ × X → X := fun t => closedProfileInput p q t.1 e t.2
    let A : ℝ × X → X →L[ℝ] X := fun t =>
      (closedProfileKernelCLM N t.1).comp (closedProfilePowerDerivative p t.2)
    let E : ℝ × X → X →L[ℝ] ℝ := fun t => (ContinuousMap.evalCLM ℝ e).comp (A t)
    let J : ℝ × X → X →L[ℝ] X := fun t =>
      (jumpLevel p q / Q t e) • A t -
        (jumpLevel p q / (Q t e) ^ 2) • (E t).smulRight (Q t)
    let M : ℝ × X → X := fun t => (1 / jumpValue p q) • InvF (I t)
    let D : ℝ × X → X →L[ℝ] X := fun t =>
      (1 / jumpValue p q) • (InvD (I t)).comp (J t)
    have hPosOpen : IsOpen {v : X | ∀ x : ClosedUnitBall N, 0 < v x} := by
      simpa only [Set.range_subset_iff, Set.mem_Ioi] using
        (ContinuousMap.isOpen_setOf_range_subset (X := ClosedUnitBall N) isOpen_Ioi)
    have hK := (hKcont z.1 hz.2.2.1 hz.2.2.2.1).comp continuous_fst.continuousAt
    have hPower := ((closedProfilePowerMap_C1 hp).1 z.2 hz.2.2.2.2.1).continuousAt
    have hPowerD := ((closedProfilePowerMap_C1 hp).2.continuousAt
      (hPosOpen.mem_nhds hz.2.2.2.2.1)).comp continuous_snd.continuousAt
    have hQ : ContinuousAt Q z := hK.clm_apply (hPower.comp continuous_snd.continuousAt)
    have hQe : ContinuousAt (fun t : ℝ × X => Q t e) z :=
      (ContinuousMap.evalCLM ℝ e).continuous.continuousAt.comp hQ
    have hr : Q z e ≠ 0 := hz.2.2.2.2.2.1.ne'
    have hI : ContinuousAt I z := (continuousAt_const.div hQe hr).smul hQ
    have hA : ContinuousAt A z := hK.clm_comp hPowerD
    have hE : ContinuousAt E z := continuousAt_const.clm_comp hA
    have hTensorBilinear : IsBoundedBilinearMap ℝ (fun u : (X →L[ℝ] ℝ) × X => u.1.smulRight u.2) :=
      isBoundedBilinearMap_smulRight
    have hTensorPair : ContinuousAt (fun t : ℝ × X => (E t, Q t)) z :=
      hE.prodMk hQ
    have hTensorContinuous : Continuous (fun u : (X →L[ℝ] ℝ) × X => u.1.smulRight u.2) := by
      exact hTensorBilinear.continuous
    have hTensorAt : ContinuousAt (fun u : (X →L[ℝ] ℝ) × X => u.1.smulRight u.2)
        (E z, Q z) := by
      exact hTensorContinuous.continuousAt (x := (E z, Q z))
    have hTensorComp : ContinuousAt
        ((fun u : (X →L[ℝ] ℝ) × X => u.1.smulRight u.2) ∘
          (fun t : ℝ × X => (E t, Q t))) z := by
      exact ContinuousAt.comp (f := fun t : ℝ × X => (E t, Q t))
        (g := fun u : (X →L[ℝ] ℝ) × X => u.1.smulRight u.2) (x := z)
        hTensorAt hTensorPair
    have hTensorFunction :
        ((fun u : (X →L[ℝ] ℝ) × X => u.1.smulRight u.2) ∘
          (fun t : ℝ × X => (E t, Q t))) =
            (fun t : ℝ × X => (E t).smulRight (Q t)) := by
      funext t
      rfl
    have hTensor : ContinuousAt (fun t : ℝ × X => (E t).smulRight (Q t)) z := by
      rw [← hTensorFunction]
      exact hTensorComp
    have hJ : ContinuousAt J z :=
      ((continuousAt_const.div hQe hr).smul hA).sub
        ((continuousAt_const.div (hQe.pow 2) (pow_ne_zero 2 hr)).smul hTensor)
    have hIz : I z ∈ U := hz.2.2.2.2.2.2
    have hMFunction : ((1 / jumpValue p q : ℝ) • (InvF ∘ I)) = M := by
      rfl
    have hM : ContinuousAt M z := by
      rw [← hMFunction]
      exact ((hInv.2.2.1.continuousAt (hInv.1.mem_nhds hIz)).comp hI).const_smul
        (1 / jumpValue p q : ℝ)
    have hDFunction :
        ((1 / jumpValue p q : ℝ) •
          (fun t : ℝ × X => ((InvD ∘ I) t).comp (J t))) = D := by
      rfl
    have hD : ContinuousAt D z := by
      rw [← hDFunction]
      exact (((hInv.2.2.2.continuousAt (hInv.1.mem_nhds hIz)).comp hI).clm_comp hJ).const_smul
        (1 / jumpValue p q : ℝ)
    have hnear : ∀ᶠ t : ℝ × X in 𝓝 z, t ∈ S := hS.mem_nhds hz
    have hMeq : (fun t : ℝ × X => closedProfileMap p q t.1 e t.2) =ᶠ[𝓝 z] M := by
      filter_upwards [hnear] with t ht
      change closedProfileMapDomain p q t.1 e t.2 at ht
      ext x
      dsimp only [closedProfileMap, M, I]
      rw [dif_pos ht]
      change closedProfileMapValue p q t.1 e t.2 x =
        (1 / jumpValue p q : ℝ) *
          InvF (closedProfileInput p q t.1 e t.2) x
      rw [hInvF _ ht.2.2.2.2.2.2]
      simp only [closedProfileMapValue, div_eq_mul_inv]
      ring
    have hDeq : (fun t : ℝ × X => closedProfileMapDerivative p q t.1 e t.2) =ᶠ[𝓝 z] D := by
      filter_upwards [hnear] with t ht
      have hvalue := (closedProfileMap_hasFDerivAt hN ht).2
      ext eta x
      rw [hvalue eta x]
      have hcut : I t ∈ U := ht.2.2.2.2.2.2
      have hInvScalar := (trialInverse_hasDerivAt hp hpq (hcut x)).deriv
      have hfp := boundary_derivative_pos_above_turning hp hpq
        ((trialLower_bounds hp hpq).2.1.trans
          (trialInverse_mem_and_right hp hpq (hcut x)).1)
      have hL := (TfcTf000.Endpoint.jumpValue_pos hp hpq).ne'
      have hrT : Q t e ≠ 0 := ht.2.2.2.2.2.1.ne'
      have hPower (zeta : X) : closedProfilePowerDerivative p t.2 zeta =
          p • (closedProfilePowerMap (p - 1) t.2 * zeta) := by
        ext y
        change (p * (closedProfilePowerMap (p - 1) t.2 y)) * zeta y =
          p * ((closedProfilePowerMap (p - 1) t.2 y) * zeta y)
        ring
      change closedProfileMapDerivativeValue p q t.1 e t.2 eta x =
        (1 / jumpValue p q) *
          ((InvD (I t)
            ((jumpLevel p q / Q t e) •
                closedProfileKernelCLM N t.1 (closedProfilePowerDerivative p t.2 eta) -
              (jumpLevel p q / (Q t e) ^ 2) •
                ((closedProfileKernelCLM N t.1 (closedProfilePowerDerivative p t.2 eta) e) • Q t))) x)
      rw [hInvD _ hcut]
      change closedProfileMapDerivativeValue p q t.1 e t.2 eta x =
        (1 / jumpValue p q) *
          (deriv (trialInverse p q) (I t x) *
            ((jumpLevel p q / Q t e) *
                (closedProfileKernelCLM N t.1 (closedProfilePowerDerivative p t.2 eta) x) -
              (jumpLevel p q / (Q t e) ^ 2) *
                ((closedProfileKernelCLM N t.1 (closedProfilePowerDerivative p t.2 eta) e) * (Q t x))))
      simp only [hPower, map_smul]
      change closedProfileMapDerivativeValue p q t.1 e t.2 eta x =
        (1 / jumpValue p q) *
          (deriv (trialInverse p q) (I t x) *
            ((jumpLevel p q / Q t e) *
                (p * (closedProfileKernelCLM N t.1 (closedProfilePowerMap (p - 1) t.2 * eta) x)) -
              (jumpLevel p q / (Q t e) ^ 2) *
                ((p * (closedProfileKernelCLM N t.1 (closedProfilePowerMap (p - 1) t.2 * eta) e)) *
                  (Q t x))))
      change deriv (trialInverse p q) (I t x) =
        (deriv (boundaryNonlinearity p q) (trialInverse p q (I t x)))⁻¹ at hInvScalar
      rw [hInvScalar]
      change 0 < deriv (boundaryNonlinearity p q) (trialInverse p q (I t x)) at hfp
      dsimp only [I] at hfp
      dsimp only [Q] at hrT
      dsimp only [closedProfileMapDerivativeValue, Q, I]
      field_simp [hrT, hL, hfp.ne']
      <;> ring
    exact ⟨hM.congr_of_eventuallyEq hMeq, hD.congr_of_eventuallyEq hDeq⟩
  exact ⟨fun z hz => (hCont z hz).1.continuousWithinAt,
    fun z hz => (hCont z hz).2.continuousWithinAt⟩

theorem closedProfileMap_radial_boundary {N : ℕ} (hN : 1 ≤ N)
    {p q alpha : ℝ} {e : ClosedUnitBall N} (he : ‖(e : Space N)‖ = 1)
    {v : ClosedProfileSpace N} (hv : v ∈ closedRadialSubspace N)
    (hDomain : closedProfileMapDomain p q alpha e v) :
    closedProfileMap p q alpha e v ∈ closedRadialSubspace N ∧
    ∀ x : ClosedUnitBall N, ‖(x : Space N)‖ = 1 →
      closedProfileMap p q alpha e v x = 1 := by
  have hp := hDomain.1
  have hpq := hDomain.2.1
  have hvR : ∀ x y : ClosedUnitBall N, ‖(x : Space N)‖ = ‖(y : Space N)‖ → v x = v y := by
    simpa [closedRadialSubspace, sub_eq_zero] using hv
  have hPowerR : closedProfilePowerMap p v ∈ closedRadialSubspace N := by
    simp only [closedRadialSubspace, ClosedSubmodule.mem_iInf,
      ClosedSubmodule.mem_comap, ClosedSubmodule.mem_bot, ContinuousLinearMap.sub_apply,
      ContinuousMap.evalCLM_apply, sub_eq_zero]
    intro x y hxy
    change closedProfilePowerMap p v x = closedProfilePowerMap p v y
    simp only [closedProfilePowerMap, dif_pos (show 0 ≤ p by linarith),
      ContinuousMap.coe_mk, hvR x y hxy]
  have hQR := closedProfileKernelCLM_radial hN hDomain.2.2.1 hDomain.2.2.2.1 hPowerR
  have hQxy : ∀ x y : ClosedUnitBall N, ‖(x : Space N)‖ = ‖(y : Space N)‖ →
      closedProfileKernelCLM N alpha (closedProfilePowerMap p v) x =
        closedProfileKernelCLM N alpha (closedProfilePowerMap p v) y := by
    simpa [closedRadialSubspace, sub_eq_zero] using hQR
  refine ⟨?_, ?_⟩
  · simp only [closedRadialSubspace, ClosedSubmodule.mem_iInf,
      ClosedSubmodule.mem_comap, ClosedSubmodule.mem_bot, ContinuousLinearMap.sub_apply,
      ContinuousMap.evalCLM_apply, sub_eq_zero]
    intro x y hxy
    change closedProfileMap p q alpha e v x = closedProfileMap p q alpha e v y
    simp only [closedProfileMap, dif_pos hDomain, ContinuousMap.coe_mk,
      closedProfileMapValue, closedProfileInput, ContinuousMap.smul_apply, hQxy x y hxy]
  · intro x hx
    have hQxe := hQxy x e (hx.trans he.symm)
    have hrow : closedProfileKernelCLM N alpha (closedProfilePowerMap p v) e ≠ 0 :=
      hDomain.2.2.2.2.2.1.ne'
    have hInput : closedProfileInput p q alpha e v x = jumpLevel p q := by
      simp only [closedProfileInput, ContinuousMap.smul_apply, smul_eq_mul, hQxe]
      exact div_mul_cancel₀ _ hrow
    simp only [closedProfileMap, dif_pos hDomain, ContinuousMap.coe_mk,
      closedProfileMapValue, hInput, trialInverse_at_beta hp hpq]
    exact div_self (TfcTf000.Endpoint.jumpValue_pos hp hpq).ne'

theorem closedProfileMap_derivative_tangent_compact {N : ℕ} (hN : 1 ≤ N)
    {p q alpha : ℝ} {e : ClosedUnitBall N} (he : ‖(e : Space N)‖ = 1)
    {v : ClosedProfileSpace N} (hv : v ∈ closedRadialSubspace N)
    (hDomain : closedProfileMapDomain p q alpha e v) :
    IsCompactOperator (closedProfileMapDerivative p q alpha e v) ∧
    ∀ eta : ClosedProfileTangent N,
      closedProfileMapDerivative p q alpha e v (closedTangentInclusion N eta) ∈
        closedTangentSubspace N := by
  let X : Type := ClosedProfileSpace N
  have hp := hDomain.1
  have hpq := hDomain.2.1
  let K : X →L[ℝ] X := closedProfileKernelCLM N alpha
  let P : X := closedProfilePowerMap (p - 1) v
  let Q : X := K (closedProfilePowerMap p v)
  let A : X →L[ℝ] X := K.comp (ContinuousLinearMap.mul ℝ X P)
  let E : X →L[ℝ] ℝ := (ContinuousMap.evalCLM ℝ e).comp A
  let J : X →L[ℝ] X := (1 / Q e) • A - (1 / (Q e) ^ 2) • E.smulRight Q
  have hQe : 0 < Q e := hDomain.2.2.2.2.2.1
  have hc : Continuous (fun x : ClosedUnitBall N =>
      deriv (trialInverse p q) (closedProfileInput p q alpha e v x)) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    exact ((trialInverse_contDiffAt hp hpq (hDomain.2.2.2.2.2.2 x)).derivWithin
      (m := 0) (by simp)).continuousAt.comp
        (closedProfileInput p q alpha e v).continuous.continuousAt
  let B : X := ⟨fun x => jumpLevel p q * p / jumpValue p q *
      deriv (trialInverse p q) (closedProfileInput p q alpha e v x),
    continuous_const.mul hc⟩
  let D : X →L[ℝ] X := (ContinuousLinearMap.mul ℝ X B).comp J
  have hJapply (zeta : X) (x : ClosedUnitBall N) :
      J zeta x = (1 / Q e) * (A zeta x) - (1 / (Q e) ^ 2) * (E zeta) * (Q x) := by
    change (1 / Q e) * (A zeta x) - (1 / (Q e) ^ 2) * ((E zeta) * (Q x)) = _
    ring
  have hProductApply (u w : X) (x : ClosedUnitBall N) : (u * w) x = u x * w x := by
    rfl
  have hDapply (eta : X) (x : ClosedUnitBall N) : D eta x = B x * (J eta x) := by
    change (B * J eta) x = _
    exact hProductApply B (J eta) x
  have hBapply (x : ClosedUnitBall N) : B x = jumpLevel p q * p / jumpValue p q * deriv (trialInverse p q) (closedProfileInput p q alpha e v x) := by
    rfl
  have hDeq : closedProfileMapDerivative p q alpha e v = D := by
    ext eta x
    rw [(closedProfileMap_hasFDerivAt hN hDomain).2 eta x]
    have hInv := (trialInverse_hasDerivAt hp hpq (hDomain.2.2.2.2.2.2 x)).deriv
    have hfp := boundary_derivative_pos_above_turning hp hpq
      ((trialLower_bounds hp hpq).2.1.trans
        (trialInverse_mem_and_right hp hpq (hDomain.2.2.2.2.2.2 x)).1)
    have hL := (TfcTf000.Endpoint.jumpValue_pos hp hpq).ne'
    rw [hDapply, hBapply, hJapply]
    change closedProfileMapDerivativeValue p q alpha e v eta x =
      (jumpLevel p q * p / jumpValue p q *
        deriv (trialInverse p q) (closedProfileInput p q alpha e v x)) *
          ((1 / Q e) * (K (P * eta) x) -
            (1 / (Q e) ^ 2) * (K (P * eta) e) * (Q x))
    rw [hInv]
    dsimp only [closedProfileMapDerivativeValue, P, Q, K]
    field_simp [hQe.ne', hL, hfp.ne']
    <;> ring
  have hKcompact : IsCompactOperator K :=
    closedProfileKernelCLM_compact hN hDomain.2.2.1 hDomain.2.2.2.1
  have hAcompact : IsCompactOperator A := hKcompact.comp_clm _
  have hEcompact : IsCompactOperator E := isCompactOperator_of_locallyCompactSpace_dom E
  have hTensor : IsCompactOperator (E.smulRight Q) := by
    have hEq : E.smulRight Q = (ContinuousLinearMap.toSpanSingleton ℝ Q).comp E := by
      ext eta
      simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.toSpanSingleton_apply]
    rw [hEq]
    simpa only [ContinuousLinearMap.coe_comp] using
      hEcompact.clm_comp (ContinuousLinearMap.toSpanSingleton ℝ Q)
  have hJcompact : IsCompactOperator J :=
    (hAcompact.smul (1 / Q e)).sub (hTensor.smul (1 / (Q e) ^ 2))
  refine ⟨?_, ?_⟩
  · rw [hDeq]
    simpa only [D, ContinuousLinearMap.coe_comp] using
      hJcompact.clm_comp (ContinuousLinearMap.mul ℝ X B)
  · intro eta
    have hEta := closedProfile_tangent_properties eta
    have hvR : ∀ x y : ClosedUnitBall N, ‖(x : Space N)‖ = ‖(y : Space N)‖ → v x = v y := by
      simpa [closedRadialSubspace, sub_eq_zero] using hv
    have hPowerApply (x : ClosedUnitBall N) : P x = (v x) ^ (p - 1) := by
      dsimp only [P, closedProfilePowerMap]
      rw [dif_pos (show 0 ≤ p - 1 by linarith)] <;> rfl
    have hPrad : P ∈ closedRadialSubspace N := by
      simp only [closedRadialSubspace, ClosedSubmodule.mem_iInf,
        ClosedSubmodule.mem_comap, ClosedSubmodule.mem_bot, ContinuousLinearMap.sub_apply,
        ContinuousMap.evalCLM_apply, sub_eq_zero]
      intro x y hxy
      change P x = P y
      rw [hPowerApply x, hPowerApply y, hvR x y hxy]
    have hProdRad : P * closedTangentInclusion N eta ∈ closedRadialSubspace N := by
      have hPRadEvaluated : ∀ x y : ClosedUnitBall N,
          ‖(x : Space N)‖ = ‖(y : Space N)‖ →
          (ContinuousMap.evalCLM ℝ x) P = (ContinuousMap.evalCLM ℝ y) P := by
        simpa only [closedRadialSubspace, ClosedSubmodule.mem_iInf,
          ClosedSubmodule.mem_comap, ClosedSubmodule.mem_bot, ContinuousLinearMap.sub_apply,
          sub_eq_zero] using hPrad
      have hPR : ∀ x y : ClosedUnitBall N, ‖(x : Space N)‖ = ‖(y : Space N)‖ → P x = P y := by
        intro x y hxy
        change (ContinuousMap.evalCLM ℝ x) P = (ContinuousMap.evalCLM ℝ y) P
        exact hPRadEvaluated x y hxy
      simp only [closedRadialSubspace, ClosedSubmodule.mem_iInf,
        ClosedSubmodule.mem_comap, ClosedSubmodule.mem_bot, ContinuousLinearMap.sub_apply,
        ContinuousMap.evalCLM_apply, sub_eq_zero]
      intro x y hxy
      change (P * closedTangentInclusion N eta) x = (P * closedTangentInclusion N eta) y
      rw [hProductApply, hProductApply, hPR x y hxy, hEta.1 x y hxy]
    have hPowerRad : closedProfilePowerMap p v ∈ closedRadialSubspace N := by
      simp only [closedRadialSubspace, ClosedSubmodule.mem_iInf,
        ClosedSubmodule.mem_comap, ClosedSubmodule.mem_bot, ContinuousLinearMap.sub_apply,
        ContinuousMap.evalCLM_apply, sub_eq_zero]
      intro x y hxy
      change closedProfilePowerMap p v x = closedProfilePowerMap p v y
      simp only [closedProfilePowerMap, dif_pos (show 0 ≤ p by linarith),
        ContinuousMap.coe_mk, hvR x y hxy]
    have hQR := closedProfileKernelCLM_radial hN hDomain.2.2.1 hDomain.2.2.2.1 hPowerRad
    have hAR := closedProfileKernelCLM_radial hN hDomain.2.2.1 hDomain.2.2.2.1 hProdRad
    have hQxy : ∀ x y : ClosedUnitBall N, ‖(x : Space N)‖ = ‖(y : Space N)‖ → Q x = Q y := by
      simpa [Q, K, closedRadialSubspace, sub_eq_zero] using hQR
    have hAxy : ∀ x y : ClosedUnitBall N, ‖(x : Space N)‖ = ‖(y : Space N)‖ →
        A (closedTangentInclusion N eta) x = A (closedTangentInclusion N eta) y := by
      simpa [A, K, ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply',
        closedRadialSubspace, sub_eq_zero] using hAR
    apply ClosedSubmodule.mem_inf.mpr
    refine ⟨?_, ?_⟩
    · simp only [closedRadialSubspace, ClosedSubmodule.mem_iInf,
        ClosedSubmodule.mem_comap, ClosedSubmodule.mem_bot, ContinuousLinearMap.sub_apply,
        ContinuousMap.evalCLM_apply, sub_eq_zero]
      intro x y hxy
      rw [hDeq]
      have hInput : closedProfileInput p q alpha e v x = closedProfileInput p q alpha e v y := by
        change (jumpLevel p q / Q e) * Q x = (jumpLevel p q / Q e) * Q y
        rw [hQxy x y hxy]
      change D (closedTangentInclusion N eta) x = D (closedTangentInclusion N eta) y
      simp only [hDapply, hBapply, hJapply, hInput, hQxy x y hxy, hAxy x y hxy]
    · simp only [closedBoundaryZeroSubspace, ClosedSubmodule.mem_iInf,
        ClosedSubmodule.mem_comap, ClosedSubmodule.mem_bot, ContinuousMap.evalCLM_apply]
      intro x hx
      have hxe : ‖(x : Space N)‖ = ‖(e : Space N)‖ := hx.trans he.symm
      rw [hDeq]
      change D (closedTangentInclusion N eta) x = 0
      rw [hDapply, hJapply]
      change B x *
        ((1 / Q e) * (A (closedTangentInclusion N eta) x) -
          (1 / (Q e) ^ 2) * (A (closedTangentInclusion N eta) e) * (Q x)) = 0
      rw [hQxy x e hxe, hAxy x e hxe]
      field_simp [hQe.ne']
      <;> ring

end TfcTf000.Pgt2NearNewton
