import Conjectures.Tfc.Tf004.LargeQProfile
import Conjectures.Tfc.Tf004.OriginalInverse
import Conjectures.Tfc.Tf010.Pgt2NearNewtonClosedProfileMap
import Conjectures.Tfc.Tf010.Pgt2NearNewtonGroundProfile
import Conjectures.Tfc.Tf010.Pgt2NearNewtonLimitClassifier
import Conjectures.Tfc.Tf010.Pgt2NearNewtonMatchedKernel
import Mathlib
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.UniformSpace.HeineCantor

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

section

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal ContDiff
namespace TfcTf000.Pgt2NearNewton
open TfcTf000.RadialBoundary TfcTf000.BoundaryScalar TfcTf000.NewtonRepresentation

open scoped Classical

local instance (N : ℕ) : NormedAddCommGroup (ClosedProfileTangent N) :=
  Submodule.normedAddCommGroup (closedTangentSubspace N).toSubmodule

local instance (N : ℕ) : NormedSpace ℝ (ClosedProfileTangent N) :=
  Submodule.normedSpace (𝕜 := ℝ) (closedTangentSubspace N).toSubmodule

def closedProfileAffineBase {N : ℕ} (W : ClosedProfileSpace N) : Prop :=
  W ∈ closedRadialSubspace N ∧ ∀ x : ClosedUnitBall N, ‖(x : Space N)‖ = 1 → W x = 1

theorem closedProfileMap_sub_base_tangent {N : ℕ} (hN : 1 ≤ N)
    {p q alpha : ℝ} {e : ClosedUnitBall N} (he : ‖(e : Space N)‖ = 1)
    {W : ClosedProfileSpace N} (hW : closedProfileAffineBase W)
    {eta : ClosedProfileTangent N}
    (hDomain : closedProfileMapDomain p q alpha e (W + closedTangentInclusion N eta)) :
    closedProfileMap p q alpha e (W + closedTangentInclusion N eta) - W ∈
      closedTangentSubspace N := by
  have hEta := closedProfile_tangent_properties eta
  have hEtaR : closedTangentInclusion N eta ∈ closedRadialSubspace N :=
    (ClosedSubmodule.mem_inf.mp eta.2).1
  have hVR : W + closedTangentInclusion N eta ∈ closedRadialSubspace N :=
    (closedRadialSubspace N).add_mem hW.1 hEtaR
  have hMap := closedProfileMap_radial_boundary hN he hVR hDomain
  apply ClosedSubmodule.mem_inf.mpr
  refine ⟨(closedRadialSubspace N).sub_mem hMap.1 hW.1, ?_⟩
  simp only [closedBoundaryZeroSubspace, ClosedSubmodule.mem_iInf,
    ClosedSubmodule.mem_comap, ClosedSubmodule.mem_bot, ContinuousMap.evalCLM_apply]
  intro x hx
  simp only [ContinuousMap.sub_apply, hMap.2 x hx, hW.2 x hx, sub_self]

def closedProfileOffsetMap {N : ℕ} (p q : ℝ) (e : ClosedUnitBall N)
    (W : ClosedProfileSpace N) (alpha : ℝ) (eta : ClosedProfileTangent N) :
    ClosedProfileTangent N :=
  if h : 1 ≤ N ∧ ‖(e : Space N)‖ = 1 ∧ closedProfileAffineBase W ∧
        closedProfileMapDomain p q alpha e (W + closedTangentInclusion N eta) then
      ⟨closedProfileMap p q alpha e (W + closedTangentInclusion N eta) - W,
        closedProfileMap_sub_base_tangent h.1 h.2.1 h.2.2.1 h.2.2.2⟩
    else 0

theorem closedProfileOffset_derivative_CLM_exists {N : ℕ} (hN : 1 ≤ N)
    {p q alpha : ℝ} {e : ClosedUnitBall N} (he : ‖(e : Space N)‖ = 1)
    {W : ClosedProfileSpace N} (hW : closedProfileAffineBase W)
    {eta : ClosedProfileTangent N}
    (hDomain : closedProfileMapDomain p q alpha e (W + closedTangentInclusion N eta)) :
    ∃ D : ClosedProfileTangent N →L[ℝ] ClosedProfileTangent N,
      ∀ zeta : ClosedProfileTangent N,
        closedTangentInclusion N (D zeta) =
          closedProfileMapDerivative p q alpha e (W + closedTangentInclusion N eta)
            (closedTangentInclusion N zeta) := by
  let v : ClosedProfileSpace N := W + closedTangentInclusion N eta
  let A : ClosedProfileTangent N →L[ℝ] ClosedProfileSpace N :=
    (closedProfileMapDerivative p q alpha e v).comp (closedTangentInclusion N)
  have hEtaR : closedTangentInclusion N eta ∈ closedRadialSubspace N :=
    (ClosedSubmodule.mem_inf.mp eta.2).1
  have hvR : v ∈ closedRadialSubspace N := (closedRadialSubspace N).add_mem hW.1 hEtaR
  have hRange : ∀ zeta : ClosedProfileTangent N, A zeta ∈ (closedTangentSubspace N).toSubmodule :=
    (closedProfileMap_derivative_tangent_compact hN he hvR hDomain).2
  refine ⟨A.codRestrict (closedTangentSubspace N).toSubmodule hRange, ?_⟩
  intro zeta
  rfl

def closedProfileOffsetDerivative {N : ℕ} (p q : ℝ) (e : ClosedUnitBall N)
    (W : ClosedProfileSpace N) (alpha : ℝ) (eta : ClosedProfileTangent N) :
    ClosedProfileTangent N →L[ℝ] ClosedProfileTangent N :=
  if h : 1 ≤ N ∧ ‖(e : Space N)‖ = 1 ∧ closedProfileAffineBase W ∧
        closedProfileMapDomain p q alpha e (W + closedTangentInclusion N eta) then
      Classical.choose
        (closedProfileOffset_derivative_CLM_exists h.1 h.2.1 h.2.2.1 h.2.2.2)
    else 0

theorem closedProfileOffset_hasFDerivAt {N : ℕ} (hN : 1 ≤ N)
    {p q alpha : ℝ} {e : ClosedUnitBall N} (he : ‖(e : Space N)‖ = 1)
    {W : ClosedProfileSpace N} (hW : closedProfileAffineBase W)
    {eta : ClosedProfileTangent N}
    (hDomain : closedProfileMapDomain p q alpha e (W + closedTangentInclusion N eta)) :
    HasFDerivAt (closedProfileOffsetMap p q e W alpha)
      (closedProfileOffsetDerivative p q e W alpha eta) eta ∧
    (∀ zeta : ClosedProfileTangent N,
      closedTangentInclusion N (closedProfileOffsetDerivative p q e W alpha eta zeta) =
        closedProfileMapDerivative p q alpha e (W + closedTangentInclusion N eta)
          (closedTangentInclusion N zeta)) := by
  have hValue (a : ℝ) (z : ClosedProfileTangent N)
      (hz : closedProfileMapDomain p q a e (W + closedTangentInclusion N z)) :
      closedTangentInclusion N (closedProfileOffsetMap p q e W a z) =
        closedProfileMap p q a e (W + closedTangentInclusion N z) - W := by
    rw [closedProfileOffsetMap, dif_pos ⟨hN, he, hW, hz⟩]
    rfl
  have hDValue (a : ℝ) (z : ClosedProfileTangent N)
      (hz : closedProfileMapDomain p q a e (W + closedTangentInclusion N z))
      (zeta : ClosedProfileTangent N) :
      closedTangentInclusion N (closedProfileOffsetDerivative p q e W a z zeta) =
        closedProfileMapDerivative p q a e (W + closedTangentInclusion N z)
          (closedTangentInclusion N zeta) := by
    rw [closedProfileOffsetDerivative, dif_pos ⟨hN, he, hW, hz⟩]
    exact Classical.choose_spec
      (closedProfileOffset_derivative_CLM_exists hN he hW hz) zeta
  let i : ClosedProfileTangent N →L[ℝ] ClosedProfileSpace N := closedTangentInclusion N
  let v : ClosedProfileSpace N := W + i eta
  let f : ClosedProfileTangent N → ClosedProfileSpace N :=
    fun z => closedProfileMap p q alpha e (W + i z) - W
  let A : ClosedProfileTangent N →L[ℝ] ClosedProfileSpace N :=
    (closedProfileMapDerivative p q alpha e v).comp i
  have haffine : HasFDerivAt (fun z : ClosedProfileTangent N => W + i z) i eta :=
    i.hasFDerivAt.const_add W
  have hMapDerivative : HasFDerivAt (closedProfileMap p q alpha e)
      (closedProfileMapDerivative p q alpha e v) v :=
    (closedProfileMap_hasFDerivAt (N := N) (p := p) (q := q) (alpha := alpha)
      (e := e) (v := v) hN hDomain).1
  have hf : HasFDerivAt f A eta := by
    simpa only [f, A, Function.comp_apply] using
      (hMapDerivative.comp eta haffine).sub_const W
  have hnear : ∀ᶠ z : ClosedProfileTangent N in 𝓝 eta,
      closedProfileMapDomain p q alpha e (W + i z) :=
    (continuous_const.prodMk (continuous_const.add i.continuous)).continuousAt.preimage_mem_nhds
      ((closedProfileMap_domain_open hN p q e).mem_nhds hDomain)
  refine ⟨?_, hDValue alpha eta hDomain⟩
  apply HasFDerivAt.of_isLittleO
  apply Asymptotics.IsLittleO.of_bound
  intro c hc
  have hrest : ∀ᶠ z : ClosedProfileTangent N in 𝓝 eta,
      ‖f z - f eta - A (z - eta)‖ ≤ c * ‖z - eta‖ :=
    (Asymptotics.isLittleO_iff.mp hf.isLittleO) (c := c) hc
  filter_upwards [hnear, hrest] with z hz hbound
  have heq : i (closedProfileOffsetMap p q e W alpha z -
      closedProfileOffsetMap p q e W alpha eta -
      closedProfileOffsetDerivative p q e W alpha eta (z - eta)) =
      f z - f eta - A (z - eta) := by
    simp only [map_sub, i, hValue alpha z hz, hValue alpha eta hDomain,
      hDValue alpha eta hDomain, f, A, v, ContinuousLinearMap.comp_apply]
  change ‖closedProfileOffsetMap p q e W alpha z -
      closedProfileOffsetMap p q e W alpha eta -
      closedProfileOffsetDerivative p q e W alpha eta (z - eta)‖ ≤ c * ‖z - eta‖
  have hnorm : ‖closedProfileOffsetMap p q e W alpha z -
      closedProfileOffsetMap p q e W alpha eta -
      closedProfileOffsetDerivative p q e W alpha eta (z - eta)‖ =
      ‖f z - f eta - A (z - eta)‖ := by
    rw [← heq]
    rfl
  rw [hnorm]
  exact hbound

theorem closedProfileOffset_joint_continuity {N : ℕ} (hN : 1 ≤ N) (p q : ℝ)
    (e : ClosedUnitBall N) (he : ‖(e : Space N)‖ = 1)
    (W : ClosedProfileSpace N) (hW : closedProfileAffineBase W) :
    ContinuousOn (fun z : ℝ × ClosedProfileTangent N => closedProfileOffsetMap p q e W z.1 z.2)
      {z | closedProfileMapDomain p q z.1 e (W + closedTangentInclusion N z.2)} ∧
    ContinuousOn (fun z : ℝ × ClosedProfileTangent N =>
      closedProfileOffsetDerivative p q e W z.1 z.2)
      {z | closedProfileMapDomain p q z.1 e (W + closedTangentInclusion N z.2)} := by
  have hValue (a : ℝ) (z : ClosedProfileTangent N)
      (hz : closedProfileMapDomain p q a e (W + closedTangentInclusion N z)) :
      closedTangentInclusion N (closedProfileOffsetMap p q e W a z) =
        closedProfileMap p q a e (W + closedTangentInclusion N z) - W := by
    rw [closedProfileOffsetMap, dif_pos ⟨hN, he, hW, hz⟩]
    rfl
  have hDValue (a : ℝ) (z : ClosedProfileTangent N)
      (hz : closedProfileMapDomain p q a e (W + closedTangentInclusion N z))
      (zeta : ClosedProfileTangent N) :
      closedTangentInclusion N (closedProfileOffsetDerivative p q e W a z zeta) =
        closedProfileMapDerivative p q a e (W + closedTangentInclusion N z)
          (closedTangentInclusion N zeta) := by
    rw [closedProfileOffsetDerivative, dif_pos ⟨hN, he, hW, hz⟩]
    exact Classical.choose_spec
      (closedProfileOffset_derivative_CLM_exists hN he hW hz) zeta
  let X : Type := ClosedProfileSpace N
  let Y : Type := ClosedProfileTangent N
  let i : Y →L[ℝ] X := closedTangentInclusion N
  let P : ℝ × Y → ℝ × X := fun z => (z.1, W + i z.2)
  let S : Set (ℝ × Y) := {z | closedProfileMapDomain p q z.1 e (W + i z.2)}
  have hP : Continuous P := continuous_fst.prodMk
    (continuous_const.add (i.continuous.comp continuous_snd))
  have hS : IsOpen S := (closedProfileMap_domain_open hN p q e).preimage hP
  have hAmbient := closedProfileMap_joint_continuity hN p q e
  have hFA : ContinuousOn (fun z : ℝ × Y =>
      closedProfileMap p q z.1 e (W + i z.2) - W) S :=
    (hAmbient.1.comp hP.continuousOn (fun _ hz => hz)).sub continuousOn_const
  have hDA : ContinuousOn (fun z : ℝ × Y =>
      closedProfileMapDerivative p q z.1 e (W + i z.2)) S :=
    hAmbient.2.comp hP.continuousOn (fun _ hz => hz)
  refine ⟨?_, ?_⟩
  · intro z hz
    have hc := hFA.continuousAt (hS.mem_nhds hz)
    apply ContinuousAt.continuousWithinAt
    apply Metric.continuousAt_iff.mpr
    intro epsilon hepsilon
    obtain ⟨delta, hdelta, hbound⟩ := Metric.continuousAt_iff.mp hc epsilon hepsilon
    have hnear := hS.mem_nhds hz
    obtain ⟨d, hd, hball⟩ := Metric.mem_nhds_iff.mp hnear
    refine ⟨min delta d, lt_min hdelta hd, ?_⟩
    intro t ht
    have htS : t ∈ S := hball (by rw [Metric.mem_ball]; exact ht.trans_le (min_le_right _ _))
    have hn : dist (closedProfileOffsetMap p q e W t.1 t.2)
        (closedProfileOffsetMap p q e W z.1 z.2) =
        dist (closedProfileMap p q t.1 e (W + i t.2) - W)
          (closedProfileMap p q z.1 e (W + i z.2) - W) := by
      simp only [dist_eq_norm]
      have heq : i (closedProfileOffsetMap p q e W t.1 t.2 -
          closedProfileOffsetMap p q e W z.1 z.2) =
          (closedProfileMap p q t.1 e (W + i t.2) - W) -
            (closedProfileMap p q z.1 e (W + i z.2) - W) := by
        simp only [map_sub, i, hValue t.1 t.2 htS, hValue z.1 z.2 hz]
      rw [← heq]
      rfl
    rw [hn]
    exact hbound (ht.trans_le (min_le_left _ _))
  · intro z hz
    have hc := hDA.continuousAt (hS.mem_nhds hz)
    have hNormDistance : ContinuousAt
        (fun t : ℝ × Y =>
          dist (closedProfileMapDerivative p q t.1 e (W + i t.2))
            (closedProfileMapDerivative p q z.1 e (W + i z.2))) z :=
      Filter.Tendsto.dist hc
        (continuousAt_const : ContinuousAt
          (fun _ : ℝ × Y => closedProfileMapDerivative p q z.1 e (W + i z.2)) z)
    have hMetricNorm : ∀ (T U : X →L[ℝ] X), dist T U = ‖T - U‖ :=
      fun (T U : X →L[ℝ] X) =>
        @dist_eq_norm (X →L[ℝ] X)
          (inferInstance : SeminormedAddCommGroup (X →L[ℝ] X)) T U
    have hNormAt : ContinuousAt
        (fun t : ℝ × Y =>
          ‖closedProfileMapDerivative p q t.1 e (W + i t.2) -
            closedProfileMapDerivative p q z.1 e (W + i z.2)‖) z := by
      simpa only [hMetricNorm] using hNormDistance
    apply ContinuousAt.continuousWithinAt
    apply Metric.continuousAt_iff.mpr
    intro epsilon hepsilon
    obtain ⟨delta, hdelta, hbound⟩ := Metric.continuousAt_iff.mp hNormAt epsilon hepsilon
    obtain ⟨d, hd, hball⟩ := Metric.mem_nhds_iff.mp (hS.mem_nhds hz)
    refine ⟨min delta d, lt_min hdelta hd, ?_⟩
    intro t ht
    have htS : t ∈ S := hball (by rw [Metric.mem_ball]; exact ht.trans_le (min_le_right _ _))
    have hnorm : ‖closedProfileOffsetDerivative p q e W t.1 t.2 -
        closedProfileOffsetDerivative p q e W z.1 z.2‖ ≤
        ‖closedProfileMapDerivative p q t.1 e (W + i t.2) -
          closedProfileMapDerivative p q z.1 e (W + i z.2)‖ := by
      apply ContinuousLinearMap.opNorm_le_bound
        (f := closedProfileOffsetDerivative p q e W t.1 t.2 - closedProfileOffsetDerivative p q e W z.1 z.2)
        (M := ‖closedProfileMapDerivative p q t.1 e (W + i t.2) - closedProfileMapDerivative p q z.1 e (W + i z.2)‖)
        (ContinuousLinearMap.opNorm_nonneg (closedProfileMapDerivative p q t.1 e (W + i t.2) - closedProfileMapDerivative p q z.1 e (W + i z.2)))
      intro zeta
      have heq : i ((closedProfileOffsetDerivative p q e W t.1 t.2 -
          closedProfileOffsetDerivative p q e W z.1 z.2) zeta) =
          (closedProfileMapDerivative p q t.1 e (W + i t.2) -
            closedProfileMapDerivative p q z.1 e (W + i z.2)) (i zeta) := by
        simp only [ContinuousLinearMap.sub_apply, map_sub, i,
          hDValue t.1 t.2 htS, hDValue z.1 z.2 hz]
      have hn : ‖(closedProfileOffsetDerivative p q e W t.1 t.2 -
          closedProfileOffsetDerivative p q e W z.1 z.2) zeta‖ =
          ‖(closedProfileMapDerivative p q t.1 e (W + i t.2) -
            closedProfileMapDerivative p q z.1 e (W + i z.2)) (i zeta)‖ := by
        rw [← heq]
        rfl
      rw [hn]
      exact ContinuousLinearMap.le_opNorm _ _
    rw [dist_eq_norm]
    exact hnorm.trans_lt (by
      simpa only [sub_self, ContinuousLinearMap.opNorm_zero, Real.dist_eq, sub_zero,
        abs_of_nonneg (ContinuousLinearMap.opNorm_nonneg (closedProfileMapDerivative p q t.1 e (W + i t.2) - closedProfileMapDerivative p q z.1 e (W + i z.2)))] using
        hbound (ht.trans_le (min_le_left _ _)))

theorem closedProfileOffsetDerivative_compact {N : ℕ} (hN : 1 ≤ N)
    {p q alpha : ℝ} {e : ClosedUnitBall N} (he : ‖(e : Space N)‖ = 1)
    {W : ClosedProfileSpace N} (hW : closedProfileAffineBase W)
    {eta : ClosedProfileTangent N}
    (hDomain : closedProfileMapDomain p q alpha e (W + closedTangentInclusion N eta)) :
    IsCompactOperator (closedProfileOffsetDerivative p q e W alpha eta) := by
  let v : ClosedProfileSpace N := W + closedTangentInclusion N eta
  let A : ClosedProfileTangent N →L[ℝ] ClosedProfileSpace N :=
    (closedProfileMapDerivative p q alpha e v).comp (closedTangentInclusion N)
  have hEtaR : closedTangentInclusion N eta ∈ closedRadialSubspace N :=
    (ClosedSubmodule.mem_inf.mp eta.2).1
  have hvR : v ∈ closedRadialSubspace N := (closedRadialSubspace N).add_mem hW.1 hEtaR
  have hAmbient := closedProfileMap_derivative_tangent_compact hN he hvR hDomain
  have hRange : ∀ zeta : ClosedProfileTangent N, A zeta ∈ (closedTangentSubspace N).toSubmodule :=
    hAmbient.2
  have hEq : closedProfileOffsetDerivative p q e W alpha eta =
      A.codRestrict (closedTangentSubspace N).toSubmodule hRange := by
    apply ContinuousLinearMap.ext
    intro zeta
    apply Subtype.ext
    exact (closedProfileOffset_hasFDerivAt hN he hW hDomain).2 zeta
  rw [hEq]
  exact (hAmbient.1.comp_clm (closedTangentInclusion N)).codRestrict
    hRange (closedTangentSubspace N).isClosed

def closedSpherePoint {N : ℕ} (theta : UnitSphere N) : ClosedUnitBall N :=
  ⟨theta.1, Metric.sphere_subset_closedBall theta.2⟩

def originalClosedProfile {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp : 2 < params.p) :
    ClosedProfileSpace params.N :=
  ⟨fun x => interiorProfile (params := params) w x.1,
      (interiorProfile_continuousOn w hu hp).restrict⟩

theorem original_closedProfile_inputs {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp : 2 < params.p)
    (theta : UnitSphere params.N) :
    closedProfileAffineBase (originalClosedProfile w hu hp) ∧
    (∀ x : ClosedUnitBall params.N, 1 ≤ originalClosedProfile w hu hp x) ∧
    closedProfileMapDomain params.p params.q params.alpha (closedSpherePoint theta)
      (originalClosedProfile w hu hp) ∧
    closedProfileMap params.p params.q params.alpha (closedSpherePoint theta)
      (originalClosedProfile w hu hp) = originalClosedProfile w hu hp := by
  let W : ClosedProfileSpace params.N := originalClosedProfile w hu hp
  have hAdm := hu.isAdmissible
  have hpq := hAdm.q_gt_p
  have hL : 0 < jumpValue params.p params.q := TfcTf000.Endpoint.jumpValue_pos hp hpq
  have he : ‖(closedSpherePoint theta : Space params.N)‖ = 1 := by
    simpa only [closedSpherePoint] using (mem_sphere_zero_iff_norm.mp theta.2)
  have hWfloor : ∀ x : ClosedUnitBall params.N, 1 ≤ W x := by
    intro x
    exact interiorProfile_ge_one w hu hp (by simpa only [Metric.mem_closedBall,
      dist_zero_right] using x.2)
  have hWpos : ∀ x : ClosedUnitBall params.N, 0 < W x :=
    fun x => zero_lt_one.trans_le (hWfloor x)
  have hWR : W ∈ closedRadialSubspace params.N := by
    simp only [closedRadialSubspace, ClosedSubmodule.mem_iInf,
      ClosedSubmodule.mem_comap, ClosedSubmodule.mem_bot, ContinuousLinearMap.sub_apply,
      ContinuousMap.evalCLM_apply, sub_eq_zero]
    intro x y hxy
    exact interiorProfile_radial w hu hxy
  have hWB : ∀ x : ClosedUnitBall params.N, ‖(x : Space params.N)‖ = 1 → W x = 1 :=
    fun x hx => interiorProfile_boundary w hu hp hx
  have hK (x : ClosedUnitBall params.N) :
      closedProfileKernelCLM params.N params.alpha (closedProfilePowerMap params.p W) x =
        bareProfileKernel params.N params.alpha params.p (interiorProfile (params := params) w) x.1 := by
    rw [closedProfileKernelCLM_apply hAdm.1 hAdm.2.1 hAdm.2.2.1]
    unfold closedProfileKernelValue bareProfileKernel TfcTf000.Endpoint.bareKernelPotential
    have hDensity : closedProfileDensity (closedProfilePowerMap params.p W) =
        TfcTf000.LargeQ.profileDensity params.p (interiorProfile (params := params) w) := by
      funext y
      by_cases hy : y ∈ Metric.ball (0 : Space params.N) 1
      · have hyc := Metric.ball_subset_closedBall hy
        have hpos : 0 < interiorProfile (params := params) w y := hWpos ⟨y, hyc⟩
        simp only [closedProfileDensity, TfcTf000.LargeQ.profileDensity,
          TfcTf000.Endpoint.unitBall, Set.indicator_of_mem hy, closedProfileExtension,
          dif_pos hyc, closedProfilePowerMap, dif_pos (show 0 ≤ params.p by linarith),
          absPow, abs_of_pos hpos, W, originalClosedProfile]
        rfl
      · simp only [closedProfileDensity, TfcTf000.LargeQ.profileDensity,
          TfcTf000.Endpoint.unitBall, Set.indicator_of_notMem hy]
    rw [hDensity]
    congr 1
    funext y
    congr 2
    ring
  have hInput (x : ClosedUnitBall params.N) :
      closedProfileInput params.p params.q params.alpha (closedSpherePoint theta) W x =
        potential params u (w.supportRadius • x.1) := by
    simp only [closedProfileInput, ContinuousMap.smul_apply, smul_eq_mul, hK]
    simpa only [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using
      (original_profile_normalized_potential w hu hp he x.1).symm
  have hDomain : closedProfileMapDomain params.p params.q params.alpha (closedSpherePoint theta) W := by
    refine ⟨hp, hpq, hAdm.2.1, hAdm.2.2.1, hWpos, ?_, ?_⟩
    · rw [hK]
      exact original_profile_boundary_kernel_pos w hu hp he
    · intro x
      rw [hInput, ← interiorProfile_equation w hu hp (by
        simpa only [Metric.mem_closedBall, dist_zero_right] using x.2)]
      have hs : trialLower params.p params.q < jumpValue params.p params.q * W x := by
        have hLW : jumpValue params.p params.q ≤ jumpValue params.p params.q * W x := by
          nlinarith [hWfloor x]
        exact (trialLower_bounds hp hpq).2.2.trans_le hLW
      exact trialBoundary_strictMonoOn hp hpq (Set.mem_Ici.mpr le_rfl)
        (Set.mem_Ici.mpr hs.le) hs
  refine ⟨⟨hWR, hWB⟩, hWfloor, hDomain, ?_⟩
  change closedProfileMap params.p params.q params.alpha (closedSpherePoint theta) W = W
  rw [closedProfileMap, dif_pos hDomain]
  ext x
  change trialInverse params.p params.q
    (closedProfileInput params.p params.q params.alpha (closedSpherePoint theta) W x) /
      jumpValue params.p params.q = W x
  rw [hInput x, original_trialInverse_inner_eq w hu hp (by
    simpa only [Metric.mem_closedBall, dist_zero_right] using x.2)]
  exact mul_div_cancel_left₀ _ hL.ne'

theorem original_closedProfileOffsetDerivative_pointwise {params : Parameters}
    {u : Profile params.N} (w : WeakRadialWitness u) (hu : IsGroundState params u)
    (hp : 2 < params.p) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (theta : UnitSphere params.N) (eta : ClosedProfileTangent params.N)
    (x : ClosedUnitBall params.N) :
    closedTangentInclusion params.N
      (closedProfileOffsetDerivative params.p params.q (closedSpherePoint theta)
        (originalClosedProfile w hu hp) 2 0 eta) x =
      matchedProfileDerivative (params := params) w
        (closedProfileExtension (closedTangentInclusion params.N eta)) theta.1 x.1 := by
  let W : ClosedProfileSpace params.N := originalClosedProfile w hu hp
  let e : ClosedUnitBall params.N := closedSpherePoint theta
  have hN1 : 1 ≤ params.N := le_trans (by norm_num) hN
  have he : ‖(e : Space params.N)‖ = 1 := by
    simpa only [e, closedSpherePoint] using (mem_sphere_zero_iff_norm.mp theta.2)
  have hInputs := original_closedProfile_inputs w hu hp theta
  have hDomain : closedProfileMapDomain params.p params.q 2 e (W + closedTangentInclusion params.N 0) := by
    simpa only [map_zero, add_zero, ha] using hInputs.2.2.1
  rw [(closedProfileOffset_hasFDerivAt hN1 he hInputs.1 hDomain).2 eta]
  rw [(closedProfileMap_hasFDerivAt hN1 hDomain).2 _ x]
  have hK (t : ClosedUnitBall params.N) :
      closedProfileKernelCLM params.N 2 (closedProfilePowerMap params.p W) t =
        bareProfileKernel params.N params.alpha params.p (interiorProfile (params := params) w) t.1 := by
    rw [closedProfileKernelCLM_apply hN1 (by norm_num) (by exact_mod_cast hN)]
    unfold closedProfileKernelValue bareProfileKernel TfcTf000.Endpoint.bareKernelPotential
    apply integral_congr_ae
    filter_upwards [] with y
    by_cases hy : y ∈ Metric.ball (0 : Space params.N) 1
    · have hyc := Metric.ball_subset_closedBall hy
      have hpos := zero_lt_one.trans_le (interiorProfile_ge_one w hu hp (by
        simpa only [Metric.mem_closedBall, dist_zero_right] using hyc))
      simp only [closedProfileDensity, TfcTf000.LargeQ.profileDensity,
        TfcTf000.Endpoint.unitBall, Set.indicator_of_mem hy, closedProfileExtension,
        dif_pos hyc, closedProfilePowerMap, dif_pos (show 0 ≤ params.p by linarith),
        absPow, abs_of_pos hpos, W, originalClosedProfile, ha]
      congr 2
      ring
    · simp only [closedProfileDensity, TfcTf000.LargeQ.profileDensity,
        TfcTf000.Endpoint.unitBall, Set.indicator_of_notMem hy, mul_zero]
  have hA (t : ClosedUnitBall params.N) :
      closedProfileKernelCLM params.N 2
        (closedProfilePowerMap (params.p - 1) W * closedTangentInclusion params.N eta) t =
      bareDirectionKernel params.N params.alpha params.p (interiorProfile (params := params) w)
        (closedProfileExtension (closedTangentInclusion params.N eta)) t.1 := by
    rw [closedProfileKernelCLM_apply hN1 (by norm_num) (by exact_mod_cast hN)]
    unfold closedProfileKernelValue bareDirectionKernel
    simp only [TfcTf000.Endpoint.unitBall, ha]
    rw [← integral_indicator (f := fun y : Space params.N =>
      ‖t.1 - y‖ ^ (2 - (params.N : ℝ)) *
        interiorProfile (params := params) w y ^ (params.p - 1) *
          closedProfileExtension (closedTangentInclusion params.N eta) y)
      (μ := lebesgue params.N) measurableSet_ball]
    apply integral_congr_ae
    filter_upwards [] with y
    by_cases hy : y ∈ Metric.ball (0 : Space params.N) 1
    · have hyc := Metric.ball_subset_closedBall hy
      simp only [closedProfileDensity, TfcTf000.Endpoint.unitBall, Set.indicator_of_mem hy,
        closedProfileExtension, dif_pos hyc, ContinuousMap.mul_apply,
        closedProfilePowerMap, dif_pos (show 0 ≤ params.p - 1 by linarith),
        W, originalClosedProfile, ha, ContinuousMap.coe_mk]
      change ‖t.1 - y‖ ^ (2 - (params.N : ℝ)) *
          (interiorProfile (params := params) w y ^ (params.p - 1) *
            (closedTangentInclusion params.N eta) ⟨y, hyc⟩) =
        (‖t.1 - y‖ ^ (2 - (params.N : ℝ)) *
          interiorProfile (params := params) w y ^ (params.p - 1)) *
            (closedTangentInclusion params.N eta) ⟨y, hyc⟩
      exact (mul_assoc _ _ _).symm
    · simp only [closedProfileDensity, TfcTf000.Endpoint.unitBall,
        Set.indicator_of_notMem hy, mul_zero]
  have hInput : closedProfileInput params.p params.q 2 e W x =
      potential params u (w.supportRadius • x.1) := by
    simp only [closedProfileInput, ContinuousMap.smul_apply, smul_eq_mul, hK]
    simpa only [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using
      (original_profile_normalized_potential w hu hp he x.1).symm
  have hInverseInput : trialInverse params.p params.q
      (closedProfileInput params.p params.q 2 e W x) =
      jumpValue params.p params.q * interiorProfile (params := params) w x.1 :=
    (congrArg (trialInverse params.p params.q) hInput).trans
      (original_trialInverse_inner_eq (x := x.1) w hu hp
        (mem_closedBall_zero_iff.mp x.2))
  simp only [map_zero, add_zero, closedProfileMapDerivativeValue, hK, hA]
  rw [hInverseInput]
  rfl

theorem original_closedProfileOffsetDerivative_kernel_trivial {params : Parameters}
    {u : Profile params.N} (w : WeakRadialWitness u) (hu : IsGroundState params u)
    (hp : 2 < params.p) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (theta : UnitSphere params.N) (eta : ClosedProfileTangent params.N)
    (hKernel : closedProfileOffsetDerivative params.p params.q (closedSpherePoint theta)
      (originalClosedProfile w hu hp) 2 0 eta = eta) : eta = 0 := by
  have hEta := closedProfile_tangent_properties eta
  have hRad : ∀ x y : Space params.N, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
      ‖x‖ = ‖y‖ → closedProfileExtension (closedTangentInclusion params.N eta) x =
        closedProfileExtension (closedTangentInclusion params.N eta) y := by
    intro x y hx hy hxy
    have hxB : x ∈ Metric.closedBall (0 : Space params.N) 1 := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hx
    have hyB : y ∈ Metric.closedBall (0 : Space params.N) 1 := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hy
    simp only [closedProfileExtension, dif_pos hxB, dif_pos hyB]
    exact hEta.1 ⟨x, hxB⟩ ⟨y, hyB⟩ hxy
  have he : ‖theta.1‖ = 1 := mem_sphere_zero_iff_norm.mp theta.2
  have hZero : closedProfileExtension (closedTangentInclusion params.N eta) theta.1 = 0 := by
    have heB := Metric.sphere_subset_closedBall theta.2
    simp only [closedProfileExtension, dif_pos heB]
    exact hEta.2.1 ⟨theta.1, heB⟩ he
  have hKEq : EqOn (closedProfileExtension (closedTangentInclusion params.N eta))
      (matchedProfileDerivative (params := params) w
        (closedProfileExtension (closedTangentInclusion params.N eta)) theta.1)
      (Metric.closedBall (0 : Space params.N) 1) := by
    intro x hx
    rw [closedProfileExtension, dif_pos hx]
    have heq := original_closedProfileOffsetDerivative_pointwise w hu hp hN ha theta eta ⟨x, hx⟩
    rw [hKernel] at heq
    exact heq
  have hZeroAll := original_matchedProfileDerivative_kernel_trivial w hu hp hN ha
    hEta.2.2 hRad theta hZero hKEq
  apply Subtype.ext
  ext x
  have h := hZeroAll x.2
  change (closedTangentInclusion params.N eta) x = 0
  simpa only [closedProfileExtension, dif_pos x.2] using h

theorem original_closedProfile_fredholm_inverse {params : Parameters}
    {u : Profile params.N} (w : WeakRadialWitness u) (hu : IsGroundState params u)
    (hp : 2 < params.p) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (theta : UnitSphere params.N) :
    ∃ A : ClosedProfileTangent params.N ≃L[ℝ] ClosedProfileTangent params.N,
      (A : ClosedProfileTangent params.N →L[ℝ] ClosedProfileTangent params.N) =
        ContinuousLinearMap.id ℝ (ClosedProfileTangent params.N) -
          closedProfileOffsetDerivative params.p params.q (closedSpherePoint theta)
            (originalClosedProfile w hu hp) 2 0 := by
  let Y : Type := ClosedProfileTangent params.N
  let W : ClosedProfileSpace params.N := originalClosedProfile w hu hp
  let e : ClosedUnitBall params.N := closedSpherePoint theta
  let D : Y →L[ℝ] Y := closedProfileOffsetDerivative params.p params.q e W 2 0
  have hN1 : 1 ≤ params.N := le_trans (by norm_num) hN
  have he : ‖(e : Space params.N)‖ = 1 := by
    simpa only [e, closedSpherePoint] using (mem_sphere_zero_iff_norm.mp theta.2)
  have hInputs := original_closedProfile_inputs w hu hp theta
  have hDomain : closedProfileMapDomain params.p params.q 2 e (W + closedTangentInclusion params.N 0) := by
    simpa only [map_zero, add_zero, ha] using hInputs.2.2.1
  have hDcompact : IsCompactOperator D :=
    closedProfileOffsetDerivative_compact hN1 he hInputs.1 hDomain
  have hNoEigen : ¬ Module.End.HasEigenvalue (D : Module.End ℝ Y) (1 : ℝ) := by
    intro hEigen
    obtain ⟨eta, hEta⟩ := hEigen.exists_hasEigenvector
    have hFix : D eta = eta := by
      simpa only [one_smul, ContinuousLinearMap.coe_coe] using hEta.apply_eq_smul
    have hzero := original_closedProfileOffsetDerivative_kernel_trivial w hu hp hN ha theta eta hFix
    exact hEta.2 hzero
  obtain hEigen | hRes := hDcompact.hasEigenvalue_or_mem_resolventSet (μ := (1 : ℝ)) one_ne_zero
  · exact (hNoEigen hEigen).elim
  · have hUnit : IsUnit (ContinuousLinearMap.id ℝ Y - D) := by
      simpa only [Algebra.algebraMap_eq_smul_one, one_smul,
        ContinuousLinearMap.one_def] using spectrum.mem_resolventSet_iff.mp hRes
    obtain ⟨U, hU⟩ := hUnit
    refine ⟨ContinuousLinearEquiv.ofUnit U, ?_⟩
    change (U : Y →L[ℝ] Y) = ContinuousLinearMap.id ℝ Y - D
    exact hU

private theorem closedProfile_mapsTo_closedBall_of_half_lipschitz
    {X : Type*} [NormedAddCommGroup X] {f : X → X} {epsilon : ℝ}
    (hSmall : ‖f 0‖ ≤ epsilon / 2)
    (hLip : ∀ x ∈ Metric.closedBall (0 : X) epsilon,
      ∀ y ∈ Metric.closedBall (0 : X) epsilon,
        ‖f y - f x‖ ≤ (1 / 2 : ℝ) * ‖y - x‖)
    (h0 : (0 : X) ∈ Metric.closedBall (0 : X) epsilon) :
    MapsTo f (Metric.closedBall (0 : X) epsilon)
      (Metric.closedBall (0 : X) epsilon) := by
  intro eta hEta
  apply mem_closedBall_zero_iff.mpr
  have hEtaNorm : ‖eta‖ ≤ epsilon := mem_closedBall_zero_iff.mp hEta
  calc
    ‖f eta‖ ≤ ‖f 0‖ + ‖f eta - f 0‖ :=
      norm_le_norm_add_norm_sub' (f eta) (f 0)
    _ ≤ epsilon / 2 + (1 / 2 : ℝ) * ‖eta - 0‖ := by
      exact add_le_add hSmall (hLip 0 h0 eta hEta)
    _ ≤ epsilon := by rw [sub_zero]; linarith

private theorem closedProfile_exists_fixedPoint_of_complete_subset
    {X : Type*} [EMetricSpace X] {K : NNReal} {f : X → X} {s : Set X}
    (hComplete : IsComplete s) (hMaps : MapsTo f s s)
    (hContract : ContractingWith K (hMaps.restrict f s s))
    {x : X} (hx : x ∈ s) (hFinite : edist x (f x) ≠ (⊤ : ENNReal)) :
    ∃ eta ∈ s, f eta = eta := by
  obtain ⟨eta, hEta, hFix, _, _⟩ :=
    ContractingWith.exists_fixedPoint'
      (α := X) (K := K) (f := f) (s := s) (x := x)
      hComplete hMaps hContract hx hFinite
  exact ⟨eta, hEta, hFix.eq⟩

private theorem closedProfile_existsUnique_fixedPoint_of_invertible_update
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (e : X ≃L[ℝ] X) (f g : X → X)
    (hUpdate : ∀ z : X, g z = z - (e : X →L[ℝ] X) (z - f z))
    {epsilon : ℝ} {K : NNReal}
    (hComplete : IsComplete (Metric.closedBall (0 : X) epsilon))
    (hMaps : MapsTo g
      (Metric.closedBall (0 : X) epsilon) (Metric.closedBall (0 : X) epsilon))
    (hContract : ContractingWith K
      (hMaps.restrict g (Metric.closedBall (0 : X) epsilon)
        (Metric.closedBall (0 : X) epsilon)))
    (h0 : (0 : X) ∈ Metric.closedBall (0 : X) epsilon) :
    ∃! eta : X, ‖eta‖ ≤ epsilon ∧ f eta = eta := by
  let C : Set X := Metric.closedBall (0 : X) epsilon
  have hFixedPointWitness : ∃ eta : X, eta ∈ C ∧ g eta = eta :=
    closedProfile_exists_fixedPoint_of_complete_subset
      (X := X) (K := K) (f := g) (s := C) (x := (0 : X))
      hComplete hMaps hContract h0 (edist_ne_top (0 : X) (g 0))
  obtain ⟨eta, hEta, hFixG⟩ := hFixedPointWitness
  have hGiff (zeta : X) : g zeta = zeta ↔ f zeta = zeta := by
    constructor
    · intro hFix
      rw [hUpdate zeta] at hFix
      have hb : (e : X →L[ℝ] X) (zeta - f zeta) = 0 :=
        sub_eq_self.mp hFix
      have hInverseZero : e (zeta - f zeta) = 0 :=
        (ContinuousLinearEquiv.coe_apply e (zeta - f zeta)).symm.trans hb
      have hsub : zeta - f zeta = 0 :=
        (ContinuousLinearEquiv.map_eq_zero_iff e).mp hInverseZero
      exact (sub_eq_zero.mp hsub).symm
    · intro hFix
      rw [hUpdate zeta, hFix, sub_self, map_zero, sub_zero]
  have hEtaN : ‖eta‖ ≤ epsilon := mem_closedBall_zero_iff.mp hEta
  refine ⟨eta, ⟨hEtaN, (hGiff eta).mp hFixG⟩, ?_⟩
  intro zeta hzeta
  have hzetaC : zeta ∈ C := mem_closedBall_zero_iff.mpr hzeta.1
  have hzetaFixG : g zeta = zeta := (hGiff zeta).mpr hzeta.2
  have hEtaFixRestricted : Function.IsFixedPt (hMaps.restrict g C C) ⟨eta, hEta⟩ :=
    Subtype.ext hFixG
  have hZetaFixRestricted : Function.IsFixedPt (hMaps.restrict g C C) ⟨zeta, hzetaC⟩ :=
    Subtype.ext hzetaFixG
  exact congrArg Subtype.val (hContract.fixedPoint_unique' hZetaFixRestricted hEtaFixRestricted)

private theorem closedProfile_existsUnique_fixedPoint_of_canonical_inverse_update
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (A : X ≃L[ℝ] X) (f : X → X)
    {epsilon : ℝ} {K : NNReal}
    (hComplete : IsComplete (Metric.closedBall (0 : X) epsilon))
    (hMaps : MapsTo (fun z : X => z - A.symm.toContinuousLinearMap (z - f z))
      (Metric.closedBall (0 : X) epsilon) (Metric.closedBall (0 : X) epsilon))
    (hContract : ContractingWith K
      (hMaps.restrict (fun z : X => z - A.symm.toContinuousLinearMap (z - f z))
        (Metric.closedBall (0 : X) epsilon) (Metric.closedBall (0 : X) epsilon)))
    (h0 : (0 : X) ∈ Metric.closedBall (0 : X) epsilon) :
    ∃! eta : X, ‖eta‖ ≤ epsilon ∧ f eta = eta := by
  let B : X →L[ℝ] X := A.symm.toContinuousLinearMap
  let g : X → X := fun z => z - B (z - f z)
  have hCanonicalUpdate : ∀ z : X, g z = z - (A.symm : X →L[ℝ] X) (z - f z) := fun z => rfl
  exact closedProfile_existsUnique_fixedPoint_of_invertible_update
    (X := X) (e := A.symm) (f := f) (g := g)
    (hUpdate := hCanonicalUpdate) (epsilon := epsilon) (K := K)
    hComplete hMaps hContract h0

theorem original_closedProfile_local_branch {params : Parameters}
    {u : Profile params.N} (w : WeakRadialWitness u) (hu : IsGroundState params u)
    (hp : 2 < params.p) (hN : 3 ≤ params.N) (ha : params.alpha = 2)
    (theta : UnitSphere params.N) :
    ∃ epsilon : ℝ, 0 < epsilon ∧ ∃ delta : ℝ, 0 < delta ∧
      (∀ alpha : ℝ, |alpha - 2| < delta →
        (TfcTf000.NearNewtonParameters.nearParameters params.N params.p params.q alpha).IsAdmissible) ∧
      (∀ (alpha : ℝ) (eta : ClosedProfileTangent params.N), |alpha - 2| < delta →
        ‖eta‖ ≤ epsilon → closedProfileMapDomain params.p params.q alpha (closedSpherePoint theta)
          (originalClosedProfile w hu hp + closedTangentInclusion params.N eta)) ∧
      ∀ alpha : ℝ, |alpha - 2| < delta →
        ∃! eta : ClosedProfileTangent params.N,
          ‖eta‖ ≤ epsilon ∧
          closedProfileOffsetMap params.p params.q (closedSpherePoint theta)
            (originalClosedProfile w hu hp) alpha eta = eta := by
  let X : Type := ClosedProfileSpace params.N
  let Y : Type := ClosedProfileTangent params.N
  let W : X := originalClosedProfile w hu hp
  let e : ClosedUnitBall params.N := closedSpherePoint theta
  let i : Y →L[ℝ] X := closedTangentInclusion params.N
  let F : ℝ → Y → Y := closedProfileOffsetMap params.p params.q e W
  let D : ℝ → Y → Y →L[ℝ] Y := closedProfileOffsetDerivative params.p params.q e W
  let S : Set (ℝ × Y) := {z | closedProfileMapDomain params.p params.q z.1 e (W + i z.2)}
  have hN1 : 1 ≤ params.N := le_trans (by norm_num) hN
  have he : ‖(e : Space params.N)‖ = 1 := by
    simpa only [e, closedSpherePoint] using (mem_sphere_zero_iff_norm.mp theta.2)
  have hInputs := original_closedProfile_inputs w hu hp theta
  have hBase : (2, (0 : Y)) ∈ S := by
    change closedProfileMapDomain params.p params.q 2 e (W + i (0 : Y))
    simpa only [W, e, i, map_zero, add_zero, ha] using hInputs.2.2.1
  have hS : IsOpen S := (closedProfileMap_domain_open hN1 params.p params.q e).preimage
    (continuous_fst.prodMk (continuous_const.add (i.continuous.comp continuous_snd)))
  have hF0 : F 2 0 = 0 := by
    dsimp only [F]
    rw [closedProfileOffsetMap, dif_pos ⟨hN1, he, hInputs.1, hBase⟩]
    apply Subtype.ext
    change closedProfileMap params.p params.q 2 e (W + i 0) - W = 0
    simp only [map_zero, add_zero]
    have hfixed : closedProfileMap params.p params.q 2 e W = W := by
      simpa only [ha] using hInputs.2.2.2
    rw [hfixed, sub_self]
  obtain ⟨A, hA⟩ := original_closedProfile_fredholm_inverse w hu hp hN ha theta
  let B : Y →L[ℝ] Y := A.symm.toContinuousLinearMap
  let G : ℝ → Y → Y := fun a eta => eta - B (eta - F a eta)
  let DG : ℝ × Y → Y →L[ℝ] Y := fun z => ContinuousLinearMap.id ℝ Y -
    B.comp (ContinuousLinearMap.id ℝ Y - D z.1 z.2)
  have hDG0 : DG (2, 0) = 0 := by
    apply ContinuousLinearMap.ext
    intro eta
    simp only [DG, ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.zero_apply]
    have hEq : eta - D 2 0 eta = A eta := by
      calc
        eta - D 2 0 eta = (ContinuousLinearMap.id ℝ Y - D 2 0) eta := rfl
        _ = A.toContinuousLinearMap eta :=
          (congrArg (fun T : Y →L[ℝ] Y => T eta) hA).symm
        _ = A eta := rfl
    rw [hEq]
    change eta - A.symm (A eta) = 0
    exact sub_eq_zero.mpr (A.symm_apply_apply eta).symm
  have hG0 : G 2 0 = 0 := by simp only [G, hF0, sub_self, map_zero]
  have hJoint := closedProfileOffset_joint_continuity hN1 params.p params.q e he W hInputs.1
  have hDGon : ContinuousOn DG S :=
    continuousOn_const.sub (continuousOn_const.clm_comp (continuousOn_const.sub hJoint.2))
  have hGon : ContinuousOn (fun z : ℝ × Y => G z.1 z.2) S :=
    continuous_snd.continuousOn.sub
      (B.continuous.comp_continuousOn (continuous_snd.continuousOn.sub hJoint.1))
  have hDGat : ContinuousAt DG (2, 0) := hDGon.continuousAt (hS.mem_nhds hBase)
  have hderiv (a : ℝ) (eta : Y) (hDomain : (a, eta) ∈ S) :
      HasFDerivAt (G a) (DG (a, eta)) eta := by
    have hF := (closedProfileOffset_hasFDerivAt hN1 he hInputs.1 hDomain).1
    have hdiff : HasFDerivAt (fun eta : Y => eta - F a eta)
        (ContinuousLinearMap.id ℝ Y - D a eta) eta :=
      (hasFDerivAt_id eta).sub hF
    have hB := B.hasFDerivAt.comp eta hdiff
    exact (hasFDerivAt_id eta).sub hB
  have hDGsmall : ∀ᶠ z : ℝ × Y in 𝓝 (2, 0), ‖DG z‖ < (1 / 2 : ℝ) := by
    have ht := hDGat.norm.preimage_mem_nhds
      (Iio_mem_nhds (show ‖DG (2, 0)‖ < (1 / 2 : ℝ) by rw [hDG0, norm_zero]; norm_num))
    exact ht
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (hS.mem_nhds hBase) hDGsmall)
  let epsilon : ℝ := r / 2
  have hepsilon : 0 < epsilon := half_pos hr
  have hCommon (a : ℝ) (eta : Y) (haNear : |a - 2| < epsilon) (hEta : ‖eta‖ ≤ epsilon) :
      (a, eta) ∈ S ∧ ‖DG (a, eta)‖ ≤ (1 / 2 : ℝ) := by
    have hdist : dist (a, eta) (2, (0 : Y)) < r := by
      rw [Prod.dist_eq, Real.dist_eq, dist_zero_right]
      apply max_lt
      · exact haNear.trans (by dsimp [epsilon]; linarith)
      · exact hEta.trans_lt (by dsimp [epsilon]; linarith)
    have h := hball (Metric.mem_ball.mpr hdist)
    exact ⟨h.1, h.2.le⟩
  have hZeroRay : ContinuousAt (fun a : ℝ => (a, (0 : Y))) (2 : ℝ) :=
    ((Continuous.prodMk_left (X := ℝ) (Y := Y) (0 : Y)).continuousAt :
      ContinuousAt (fun a : ℝ => (a, (0 : Y))) (2 : ℝ))
  have hGat : ContinuousAt (fun a : ℝ => G a 0) 2 := by
    simpa only [Function.comp_def] using
      (ContinuousAt.comp
        (f := fun a : ℝ => (a, (0 : Y)))
        (g := fun z : ℝ × Y => G z.1 z.2)
        (x := (2 : ℝ))
        (hGon.continuousAt (hS.mem_nhds hBase)) hZeroRay)
  obtain ⟨d, hd, hSmall⟩ := Metric.continuousAt_iff.mp hGat
    (epsilon / 2) (half_pos hepsilon)
  have hq : 2 * (params.N : ℝ) * params.p / ((params.N : ℝ) + 2) < params.q := by
    simpa only [ha] using hu.isAdmissible.2.2.2.2
  obtain ⟨dAdm, hdAdm, hAdm⟩ := exists_admissible_window hN hp hq
  let delta : ℝ := min epsilon (min d dAdm)
  have hdelta : 0 < delta := lt_min hepsilon (lt_min hd hdAdm)
  have hDeltaE : delta ≤ epsilon := min_le_left _ _
  have hDeltaD : delta ≤ d := (min_le_right _ _).trans (min_le_left _ _)
  have hDeltaAdm : delta ≤ dAdm := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨epsilon, hepsilon, delta, hdelta, ?_, ?_, ?_⟩
  · intro a haNear
    exact hAdm a (haNear.trans_le hDeltaAdm)
  · intro a eta haNear hEta
    exact (hCommon a eta (haNear.trans_le hDeltaE) hEta).1
  · intro a haNear
    let C : Set Y := Metric.closedBall 0 epsilon
    have hNearE : |a - 2| < epsilon := haNear.trans_le hDeltaE
    have h0 : (0 : Y) ∈ C := Metric.mem_closedBall_self hepsilon.le
    have hComplete : IsComplete C :=
      IsClosed.isComplete
        (α := ClosedProfileTangent params.N)
        (s := Metric.closedBall (0 : ClosedProfileTangent params.N) epsilon)
        (Metric.isClosed_closedBall
          (x := (0 : ClosedProfileTangent params.N)) (ε := epsilon))
    have hLip (x : Y) (hx : x ∈ C) (y : Y) (hy : y ∈ C) :
        ‖G a y - G a x‖ ≤ (1 / 2 : ℝ) * ‖y - x‖ := by
      apply (convex_closedBall (0 : Y) epsilon).norm_image_sub_le_of_norm_hasFDerivWithin_le
        (fun eta hEta => (hderiv a eta (hCommon a eta hNearE (by
          simpa only [C, Metric.mem_closedBall, dist_zero_right] using hEta)).1).hasFDerivWithinAt)
        (fun eta hEta => (hCommon a eta hNearE (by
          simpa only [C, Metric.mem_closedBall, dist_zero_right] using hEta)).2) hx hy
    have hGsmall : ‖G a 0‖ ≤ epsilon / 2 := by
      have ht := hSmall (by simpa only [Real.dist_eq] using haNear.trans_le hDeltaD)
      simpa only [hG0, dist_zero_right] using ht.le
    have hMaps : MapsTo (G a) C C :=
      closedProfile_mapsTo_closedBall_of_half_lipschitz
        (X := Y) (f := G a) (epsilon := epsilon) hGsmall hLip h0
    have hContract : ContractingWith (⟨(1 / 2 : ℝ), by norm_num⟩ : NNReal)
        (hMaps.restrict (G a) C C) := by
      refine ⟨?_, ?_⟩
      · apply NNReal.coe_lt_one.mp
        change (1 / 2 : ℝ) < 1
        norm_num
      · apply LipschitzWith.of_dist_le_mul
        intro x y
        change dist (G a x.1) (G a y.1) ≤ (1 / 2 : ℝ) * dist x.1 y.1
        rw [dist_eq_norm, dist_eq_norm]
        exact hLip y.1 y.2 x.1 x.2
    have hLocalFixedBranch : ∃! eta : Y, ‖eta‖ ≤ epsilon ∧ F a eta = eta :=
      closedProfile_existsUnique_fixedPoint_of_canonical_inverse_update
        (X := Y) (A := A) (f := F a)
        (epsilon := epsilon) (K := (⟨(1 / 2 : ℝ), by norm_num⟩ : NNReal))
        hComplete hMaps hContract h0
    simpa only [F] using hLocalFixedBranch

end TfcTf000.Pgt2NearNewton
end
end


section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace TfcTf000.Pgt2NearNewtonClosedProfileEntry

open TfcTf000.NearNewtonParameters TfcTf000.RadialBoundary TfcTf000.Pgt2NearNewton

private theorem strict_q_gt_p {N : ℕ} {p q : ℝ}
    (hN : 3 ≤ N) (hp : 2 < p)
    (hq : 2 * (N : ℝ) * p / ((N : ℝ) + 2) < q) : p < q := by
  have hNr : 2 < (N : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by decide : 2 < 3) hN)
  have hden : 0 < (N : ℝ) + 2 := by linarith
  have hprod : 0 < p * ((N : ℝ) - 2) :=
    mul_pos (by linarith) (by linarith)
  have hbase : p < 2 * (N : ℝ) * p / ((N : ℝ) + 2) := by
    apply (lt_div_iff₀ hden).2
    nlinarith
  exact hbase.trans hq

private theorem positive_jump {p q : ℝ} (hp : 2 < p) (hpq : p < q) :
    0 < BoundaryScalar.jumpValue p q := by
  have hqpos : 0 < q := by linarith
  unfold BoundaryScalar.jumpValue
  apply Real.rpow_pos_of_pos
  exact div_pos (mul_pos hqpos (sub_pos.mpr hp))
    (mul_pos (by norm_num) (sub_pos.mpr hpq))

private theorem uniform_closed_composition {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {F : ℕ → E → ℝ} {V : E → ℝ} {r : ℕ → ℝ} {r2 R beta L : ℝ}
    {g : ℝ → ℝ} (hL : 0 < L) (hr2 : 0 ≤ r2) (hr2R : r2 ≤ R)
    (hrcap : ∀ᶠ n in atTop, 0 ≤ r n ∧ r n ≤ R)
    (hV : Continuous V) (hg : ContinuousOn g (Ici beta))
    (hdom : ∀ n, ∀ x : E, ‖x‖ ≤ 1 → beta ≤ F n (r n • x))
    (hdom2 : ∀ x : E, ‖x‖ ≤ 1 → beta ≤ V (r2 • x))
    (hr : Tendsto r atTop (𝓝 r2))
    (hF : ∀ epsilon > 0, ∀ᶠ n in atTop, ∀ y : E, |F n y - V y| < epsilon) :
    ∀ eta > 0, ∀ᶠ n in atTop, ∀ x : E, ‖x‖ ≤ 1 →
      |g (F n (r n • x)) / L - g (V (r2 • x)) / L| < eta := by
  have hc : IsCompact (Metric.closedBall (0 : E) R) :=
    isCompact_closedBall 0 R
  rcases hc.bddAbove_image hV.continuousOn with ⟨B, hB⟩
  have hgI : UniformContinuousOn g (Icc beta (B + 1)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous
      (hg.mono (fun _ hx => hx.1))
  have hVU : UniformContinuousOn V (Metric.closedBall (0 : E) R) :=
    hc.uniformContinuousOn_of_continuous hV.continuousOn
  intro eta heta
  obtain ⟨d, hd, hgd⟩ := Metric.uniformContinuousOn_iff.1 hgI
    (eta * L) (mul_pos heta hL)
  obtain ⟨dv, hdv, hVd⟩ := Metric.uniformContinuousOn_iff.1 hVU
    (d / 2) (half_pos hd)
  have hrclose : ∀ᶠ n in atTop, |r n - r2| < dv := by
    simpa only [Real.dist_eq] using (Metric.tendsto_nhds.1 hr) dv hdv
  filter_upwards [hrcap, hrclose, hF 1 (by norm_num),
    hF (d / 2) (half_pos hd)] with n hn hnr hn1 hnhalf
  intro x hx
  have hxn : r n • x ∈ Metric.closedBall (0 : E) R := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg hn.1]
    exact (mul_le_of_le_one_right hn.1 hx).trans hn.2
  have hx2 : r2 • x ∈ Metric.closedBall (0 : E) R := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg hr2]
    exact (mul_le_of_le_one_right hr2 hx).trans hr2R
  have huppern : F n (r n • x) ≤ B + 1 := by
    have hb := hB ⟨r n • x, hxn, rfl⟩
    have he := hn1 (r n • x)
    have hab := le_abs_self (F n (r n • x) - V (r n • x))
    linarith
  have hargn : F n (r n • x) ∈ Icc beta (B + 1) :=
    ⟨hdom n x hx, huppern⟩
  have harg2 : V (r2 • x) ∈ Icc beta (B + 1) := by
    refine ⟨hdom2 x hx, ?_⟩
    have hb := hB ⟨r2 • x, hx2, rfl⟩
    linarith
  have hdist : dist (r n • x) (r2 • x) ≤ |r n - r2| := by
    rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) hx
  have hmove : |V (r n • x) - V (r2 • x)| < d / 2 := by
    simpa only [Real.dist_eq] using
      hVd (r n • x) hxn (r2 • x) hx2 (lt_of_le_of_lt hdist hnr)
  have hraw : |F n (r n • x) - V (r2 • x)| < d := by
    have ht := abs_sub_le (F n (r n • x)) (V (r n • x)) (V (r2 • x))
    have he := hnhalf (r n • x)
    linarith
  have hinv : |g (F n (r n • x)) - g (V (r2 • x))| < eta * L := by
    simpa only [Real.dist_eq] using hgd (F n (r n • x)) hargn
      (V (r2 • x)) harg2 (by simpa only [Real.dist_eq] using hraw)
  rw [← sub_div, abs_div, abs_of_pos hL]
  exact (div_lt_iff₀ hL).2 hinv

theorem original_ground_closed_profile_subsequence {N : ℕ} {p q : ℝ}
    (hN : 3 ≤ N) (hp : 2 < p)
    (hq : 2 * (N : ℝ) * p / ((N : ℝ) + 2) < q)
    {alpha : ℕ → ℝ} (halpha : Tendsto alpha atTop (𝓝 (2 : ℝ)))
    {u : ℕ → Profile N}
    (hu : ∀ n, IsGroundState (nearParameters N p q (alpha n)) (u n))
    (w : ∀ n, WeakRadialWitness (u n))
    {u2 : Profile N}
    (hu2 : IsGroundState (nearParameters N p q 2) u2)
    (w2 : WeakRadialWitness u2) :
    ∃ theta : ℕ → ℕ, StrictMono theta ∧
      Tendsto (fun n => (w (theta n)).supportRadius)
        atTop (𝓝 w2.supportRadius) ∧
      (∀ eta : ℝ, 0 < eta → ∀ᶠ n in atTop, ∀ x : Space N,
        ‖x‖ ≤ 1 →
          |interiorProfile (params := nearParameters N p q (alpha (theta n)))
              (w (theta n)) x -
            interiorProfile (params := nearParameters N p q 2) w2 x| < eta) := by
  letI : ProperSpace (Space N) := inferInstance
  have hpq : p < q := strict_q_gt_p hN hp hq
  have hL : 0 < BoundaryScalar.jumpValue p q := positive_jump hp hpq
  rcases TfcTf000.Pgt2NearNewtonLimitClassifier.original_ground_newton_compactness_with_limit_classifier
      (N := N) (p := p) (q := q) (alpha := alpha) (u := u) (u2 := u2)
      hN hp hq halpha hu w hu2 w2 with
    ⟨R, M, hR, hM, sigma, hsigma, v, wv, hNonneg, hMeas, hNonzero,
      hAdmissible, hSolution, hGround, hPointwise, hLp2, hLpq, hConv2, hConvq,
      hRows, hCap, hCutoff, hIntegrable, hDensity, hUniform,
      tau, htau, Rstar, hRstar, hRstarR, hRadius, hContinuous, hBoundary,
      hInside, hOutside, hEquation, hClass, hRadiusEq, hPotential⟩
  let theta : ℕ → ℕ := fun n => sigma (tau n)
  have hTheta : StrictMono theta := hsigma.comp htau
  have hRadius2 : Tendsto (fun n => (w (theta n)).supportRadius)
      atTop (𝓝 w2.supportRadius) := by
    simpa only [theta, hRadiusEq] using hRadius
  have hRefPos : 0 < w2.supportRadius := by
    simpa only [hRadiusEq] using hRstar
  have hRefBound : w2.supportRadius ≤ R := by
    simpa only [hRadiusEq] using hRstarR
  have hFunctionEq : potential (nearParameters N p q 2) v =
      potential (nearParameters N p q 2) u2 := funext hPotential
  have hV2 : Continuous (potential (nearParameters N p q 2) u2) := by
    rw [← hFunctionEq]
    exact hContinuous
  have hUniformTheta : ∀ epsilon > 0, ∀ᶠ n in atTop, ∀ y : Space N,
      |potential (nearParameters N p q (alpha (theta n))) (u (theta n)) y -
        potential (nearParameters N p q 2) u2 y| < epsilon := by
    intro epsilon hepsilon
    have hh := htau.tendsto_atTop.eventually (hUniform epsilon hepsilon)
    filter_upwards [hh] with n hn
    intro y
    simpa only [theta, hPotential y] using hn y
  have hcap : ∀ᶠ n in atTop, (w (theta n)).supportRadius ≤ R := by
    exact htau.tendsto_atTop.eventually (hRows.mono (fun _ hn => hn.1))
  have hrBounds : ∀ᶠ n in atTop,
      0 ≤ (w (theta n)).supportRadius ∧ (w (theta n)).supportRadius ≤ R := by
    filter_upwards [hcap] with n hn
    have hnpos : 0 < (w (theta n)).supportRadius :=
      (w (theta n)).supportRadius_pos
        (params := nearParameters N p q (alpha (theta n)))
        (hu (theta n)).1 (hu (theta n)).2.1 hp
    exact ⟨le_of_lt hnpos, hn⟩
  have hDomain : ∀ n, ∀ x : Space N, ‖x‖ ≤ 1 →
      jumpLevel p q ≤
        potential (nearParameters N p q (alpha (theta n))) (u (theta n))
          ((w (theta n)).supportRadius • x) := by
    intro n x hx
    have hnpos : 0 < (w (theta n)).supportRadius :=
      (w (theta n)).supportRadius_pos
        (params := nearParameters N p q (alpha (theta n)))
        (hu (theta n)).1 (hu (theta n)).2.1 hp
    apply ground_potential_ge_level_closed (params := nearParameters N p q (alpha (theta n)))
      (w (theta n)) (hu (theta n)) hp
    change ‖(w (theta n)).supportRadius • (x : Space N)‖ ≤
      (w (theta n)).supportRadius
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hnpos]
    exact mul_le_of_le_one_right (le_of_lt hnpos) hx
  have hDomain2 : ∀ x : Space N, ‖x‖ ≤ 1 →
      jumpLevel p q ≤ potential (nearParameters N p q 2) u2
        (w2.supportRadius • x) := by
    intro x hx
    apply ground_potential_ge_level_closed (params := nearParameters N p q 2) w2 hu2 hp
    change ‖w2.supportRadius • (x : Space N)‖ ≤ w2.supportRadius
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hRefPos]
    exact mul_le_of_le_one_right (le_of_lt hRefPos) hx
  have hg : ContinuousOn
      (TfcTf000.OriginalPositiveInverse.branchInverse p q (BoundaryScalar.jumpValue p q))
      (Ici (jumpLevel p q)) := by
    simpa only [jumpLevel] using
      TfcTf000.OriginalPositiveInverse.jump_branch_continuousOn hp hpq
  have hProfiles := uniform_closed_composition (E := Space N)
    (F := fun n => potential (nearParameters N p q (alpha (theta n))) (u (theta n)))
    (V := potential (nearParameters N p q 2) u2)
    (r := fun n => (w (theta n)).supportRadius) (r2 := w2.supportRadius)
    (R := R) (beta := jumpLevel p q) (L := BoundaryScalar.jumpValue p q)
    (g := TfcTf000.OriginalPositiveInverse.branchInverse p q (BoundaryScalar.jumpValue p q))
    hL (le_of_lt hRefPos) hRefBound hrBounds hV2 hg hDomain hDomain2 hRadius2 hUniformTheta
  refine ⟨theta, hTheta, hRadius2, ?_⟩
  intro eta heta
  filter_upwards [hProfiles eta heta] with n hn
  intro x hx
  change
    |TfcTf000.OriginalPositiveInverse.branchInverse p q (BoundaryScalar.jumpValue p q)
        (potential (nearParameters N p q (alpha (theta n))) (u (theta n))
          ((w (theta n)).supportRadius • (x : Space N))) /
        BoundaryScalar.jumpValue p q -
      TfcTf000.OriginalPositiveInverse.branchInverse p q (BoundaryScalar.jumpValue p q)
        (potential (nearParameters N p q 2) u2
          (w2.supportRadius • (x : Space N))) /
        BoundaryScalar.jumpValue p q| < eta
  exact hn x hx

theorem original_ground_closed_profile_entry {N : ℕ} {p q : ℝ}
    (hN : 3 ≤ N) (hp : 2 < p)
    (hq : 2 * (N : ℝ) * p / ((N : ℝ) + 2) < q)
    {u2 : Profile N}
    (hu2 : IsGroundState (nearParameters N p q 2) u2)
    (w2 : WeakRadialWitness u2) :
    ∀ eta : ℝ, 0 < eta → ∃ delta : ℝ, 0 < delta ∧
      ∀ alpha : ℝ, |alpha - 2| < delta →
        ∀ u : Profile N, IsGroundState (nearParameters N p q alpha) u →
          ∀ w : WeakRadialWitness u, ∀ x : Space N, ‖x‖ ≤ 1 →
            |w.supportRadius - w2.supportRadius| +
              |interiorProfile (params := nearParameters N p q alpha) w x -
                interiorProfile (params := nearParameters N p q 2) w2 x| < eta := by
  classical
  intro eta heta
  by_contra hentry
  push_neg at hentry
  have hbad : ∀ n : ℕ, ∃ a : ℝ, ∃ f : Profile N,
      ∃ wf : WeakRadialWitness f, ∃ z : Space N,
        |a - 2| < 1 / ((n : ℝ) + 1) ∧
        IsGroundState (nearParameters N p q a) f ∧ ‖z‖ ≤ 1 ∧
        eta ≤ |wf.supportRadius - w2.supportRadius| +
          |interiorProfile (params := nearParameters N p q a) wf z -
            interiorProfile (params := nearParameters N p q 2) w2 z| := by
    intro n
    have hd : 0 < 1 / ((n : ℝ) + 1) := by positivity
    rcases hentry (1 / ((n : ℝ) + 1)) hd with
      ⟨a, ha, f, hf, wf, z, hz, hfail⟩
    exact ⟨a, f, wf, z, ha, hf, hz, hfail⟩
  choose alpha u w x hclose hu hx hfail using hbad
  have halpha : Tendsto alpha atTop (𝓝 (2 : ℝ)) := by
    apply Metric.tendsto_atTop.2
    intro epsilon hepsilon
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / epsilon)
    refine ⟨k, ?_⟩
    intro n hkn
    have hknr : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
    have hdenpos : 0 < (n : ℝ) + 1 := by positivity
    have hden : 1 / epsilon < (n : ℝ) + 1 := by linarith
    have hbound : 1 / ((n : ℝ) + 1) < epsilon := by
      apply (div_lt_iff₀ hdenpos).2
      have hh := (div_lt_iff₀ hepsilon).1 hden
      nlinarith
    rw [Real.dist_eq]
    exact (hclose n).trans hbound
  rcases original_ground_closed_profile_subsequence
      (N := N) (p := p) (q := q) (alpha := alpha) (u := u) (u2 := u2)
      hN hp hq halpha hu w hu2 w2 with
    ⟨theta, hTheta, hRadius, hProfiles⟩
  have hRadiusSmall : ∀ᶠ n in atTop,
      |(w (theta n)).supportRadius - w2.supportRadius| < eta / 2 := by
    simpa only [Real.dist_eq] using
      (Metric.tendsto_nhds.1 hRadius) (eta / 2) (half_pos heta)
  have hsum : ∀ᶠ n in atTop,
      |(w (theta n)).supportRadius - w2.supportRadius| +
        |interiorProfile (params := nearParameters N p q (alpha (theta n)))
            (w (theta n)) (x (theta n)) -
          interiorProfile (params := nearParameters N p q 2) w2 (x (theta n))| < eta := by
    filter_upwards [hRadiusSmall, hProfiles (eta / 2) (half_pos heta)] with n hn hpbound
    have hprofile := hpbound (x (theta n)) (hx (theta n))
    linarith
  obtain ⟨n, hn⟩ := hsum.exists
  exact (not_lt_of_ge (hfail (theta n))) hn

end TfcTf000.Pgt2NearNewtonClosedProfileEntry
end
end


section

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace TfcTf000.Pgt2NearNewton
open TfcTf000.NearNewtonParameters TfcTf000.RadialBoundary TfcTf000.BoundaryScalar
open TfcTf000.NewtonRepresentation TfcTf000.LargeQ

local instance (N : ℕ) : NormedAddCommGroup (ClosedProfileTangent N) :=
  Submodule.normedAddCommGroup (closedTangentSubspace N).toSubmodule

local instance (N : ℕ) : NormedSpace ℝ (ClosedProfileTangent N) :=
  Submodule.normedSpace (𝕜 := ℝ) (closedTangentSubspace N).toSubmodule

private theorem capture_unit_sphere_nonempty {N : ℕ} (hN : 3 ≤ N) :
    Nonempty (UnitSphere N) := by
  letI : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  obtain ⟨e, he⟩ := exists_norm_eq (Space N) (show (0 : ℝ) ≤ 1 by norm_num)
  exact ⟨⟨e, by simpa only [Metric.mem_sphere, dist_zero_right] using he⟩⟩

private theorem capture_tangent_fixed_point {N : ℕ} {p q alpha epsilon : ℝ}
    (hN : 1 ≤ N) (theta : UnitSphere N) (W V : ClosedProfileSpace N)
    (hW : closedProfileAffineBase W) (hV : closedProfileAffineBase V)
    (hDomain : closedProfileMapDomain p q alpha (closedSpherePoint theta) V)
    (hFixed : closedProfileMap p q alpha (closedSpherePoint theta) V = V)
    (hNorm : ‖V - W‖ ≤ epsilon) :
    ∃ eta : ClosedProfileTangent N, ‖eta‖ ≤ epsilon ∧
      closedProfileOffsetMap p q (closedSpherePoint theta) W alpha eta = eta ∧
      closedTangentInclusion N eta = V - W := by
  classical
  have hRadial : V - W ∈ closedRadialSubspace N :=
    (closedRadialSubspace N).toSubmodule.sub_mem hV.1 hW.1
  have hBoundary : V - W ∈ closedBoundaryZeroSubspace N := by
    simp only [closedBoundaryZeroSubspace, ClosedSubmodule.mem_iInf,
      ClosedSubmodule.mem_comap, ClosedSubmodule.mem_bot]
    intro x hx
    change V x - W x = 0
    rw [hV.2 x hx, hW.2 x hx]
    ring
  have hTangent : V - W ∈ closedTangentSubspace N := by
    change V - W ∈ closedRadialSubspace N ⊓ closedBoundaryZeroSubspace N
    exact ClosedSubmodule.mem_inf.mpr ⟨hRadial, hBoundary⟩
  let eta : ClosedProfileTangent N := ⟨V - W, hTangent⟩
  have hInclusion : closedTangentInclusion N eta = V - W := rfl
  have hSum : W + closedTangentInclusion N eta = V := by
    rw [hInclusion]
    abel
  have hEtaNorm : ‖eta‖ = ‖V - W‖ := by
    change ‖(⟨V - W, hTangent⟩ : (closedTangentSubspace N).toSubmodule)‖ = ‖V - W‖
    exact Submodule.coe_norm _
  refine ⟨eta, ?_, ?_, hInclusion⟩
  · rw [hEtaNorm]
    exact hNorm
  · have he : ‖((closedSpherePoint theta : ClosedUnitBall N) : Space N)‖ = 1 := by
      simpa only [closedSpherePoint, Metric.mem_sphere, dist_zero_right] using theta.2
    have hGuard : 1 ≤ N ∧
        ‖((closedSpherePoint theta : ClosedUnitBall N) : Space N)‖ = 1 ∧
        closedProfileAffineBase W ∧
        closedProfileMapDomain p q alpha (closedSpherePoint theta)
          (W + closedTangentInclusion N eta) :=
      ⟨hN, he, hW, by simpa only [hSum] using hDomain⟩
    apply Subtype.ext
    change (closedProfileOffsetMap p q (closedSpherePoint theta) W alpha eta :
      ClosedProfileSpace N) = (eta : ClosedProfileSpace N)
    rw [closedProfileOffsetMap, dif_pos hGuard]
    change closedProfileMap p q alpha (closedSpherePoint theta)
      (W + closedTangentInclusion N eta) - W = V - W
    rw [hSum, hFixed]

private theorem capture_original_profile_norm_bound {N : ℕ} {p q alpha epsilon : ℝ}
    {u2 u : Profile N} (hu2 : IsGroundState (nearParameters N p q 2) u2)
    (w2 : WeakRadialWitness u2) (hu : IsGroundState (nearParameters N p q alpha) u)
    (w : WeakRadialWitness u) (hp : 2 < p) (hEpsilon : 0 < epsilon)
    (hEntry : ∀ x : Space N, ‖x‖ ≤ 1 →
      |w.supportRadius - w2.supportRadius| +
        |interiorProfile (params := nearParameters N p q alpha) w x -
          interiorProfile (params := nearParameters N p q 2) w2 x| < epsilon / 2) :
    ‖id (α := ClosedProfileSpace N)
        (originalClosedProfile (params := nearParameters N p q alpha) w hu hp) -
      id (α := ClosedProfileSpace N)
        (originalClosedProfile (params := nearParameters N p q 2) w2 hu2 hp)‖ ≤ epsilon := by
  apply (ContinuousMap.norm_le
    (id (α := ClosedProfileSpace N)
        (originalClosedProfile (params := nearParameters N p q alpha) w hu hp) -
      id (α := ClosedProfileSpace N)
        (originalClosedProfile (params := nearParameters N p q 2) w2 hu2 hp))
    (le_of_lt hEpsilon)).2
  intro x
  change ‖interiorProfile (params := nearParameters N p q alpha) w x.1 -
    interiorProfile (params := nearParameters N p q 2) w2 x.1‖ ≤ epsilon
  rw [Real.norm_eq_abs]
  have hx : ‖(x : Space N)‖ ≤ 1 := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using x.2
  have hEntryAt := hEntry x.1 hx
  have hRadiusNonneg := abs_nonneg (w.supportRadius - w2.supportRadius)
  linarith

theorem original_ground_closed_profiles_equal_near_two {N : ℕ} {p q : ℝ}
    (hN : 3 ≤ N) (hp : 2 < p)
    (hq : 2 * (N : ℝ) * p / ((N : ℝ) + 2) < q)
    {u2 : Profile N}
    (hu2 : IsGroundState (nearParameters N p q 2) u2)
    (w2 : WeakRadialWitness u2) :
    ∃ delta : ℝ, 0 < delta ∧
      (∀ alpha : ℝ, |alpha - 2| < delta →
        (nearParameters N p q alpha).IsAdmissible) ∧
      ∀ alpha : ℝ, |alpha - 2| < delta →
        ∀ (u v : Profile N)
          (hu : IsGroundState (nearParameters N p q alpha) u)
          (hv : IsGroundState (nearParameters N p q alpha) v),
          ∀ (w : WeakRadialWitness u) (z : WeakRadialWitness v),
            originalClosedProfile (params := nearParameters N p q alpha) w hu hp =
              originalClosedProfile (params := nearParameters N p q alpha) z hv hp := by
  classical
  obtain ⟨theta⟩ := capture_unit_sphere_nonempty hN
  obtain ⟨epsilon, hEpsilon, delta0, hDelta0, hAdmissible, _hDomain, hUnique⟩ :=
    original_closedProfile_local_branch (params := nearParameters N p q 2)
      w2 hu2 hp hN rfl theta
  obtain ⟨delta1, hDelta1, hEntry⟩ :=
    TfcTf000.Pgt2NearNewtonClosedProfileEntry.original_ground_closed_profile_entry
      hN hp hq hu2 w2 (epsilon / 2) (by linarith)
  refine ⟨min delta0 delta1, lt_min hDelta0 hDelta1, ?_, ?_⟩
  · intro alpha hAlpha
    exact hAdmissible alpha (lt_of_lt_of_le hAlpha (min_le_left _ _))
  · intro alpha hAlpha u v hu hv w z
    have hAlpha0 : |alpha - 2| < delta0 :=
      lt_of_lt_of_le hAlpha (min_le_left _ _)
    have hAlpha1 : |alpha - 2| < delta1 :=
      lt_of_lt_of_le hAlpha (min_le_right _ _)
    let W : ClosedProfileSpace N :=
      originalClosedProfile (params := nearParameters N p q 2) w2 hu2 hp
    let U : ClosedProfileSpace N :=
      originalClosedProfile (params := nearParameters N p q alpha) w hu hp
    let V : ClosedProfileSpace N :=
      originalClosedProfile (params := nearParameters N p q alpha) z hv hp
    have hW := original_closedProfile_inputs w2 hu2 hp theta
    have hU := original_closedProfile_inputs w hu hp theta
    have hV := original_closedProfile_inputs z hv hp theta
    have hUNorm : ‖U - W‖ ≤ epsilon :=
      capture_original_profile_norm_bound hu2 w2 hu w hp hEpsilon
        (hEntry alpha hAlpha1 u hu w)
    have hVNorm : ‖V - W‖ ≤ epsilon :=
      capture_original_profile_norm_bound hu2 w2 hv z hp hEpsilon
        (hEntry alpha hAlpha1 v hv z)
    obtain ⟨etaU, hEtaUNorm, hEtaUFixed, hEtaUInclusion⟩ :=
      capture_tangent_fixed_point (show 1 ≤ N by omega) theta W U
        hW.1 hU.1 hU.2.2.1 hU.2.2.2 hUNorm
    obtain ⟨etaV, hEtaVNorm, hEtaVFixed, hEtaVInclusion⟩ :=
      capture_tangent_fixed_point (show 1 ≤ N by omega) theta W V
        hW.1 hV.1 hV.2.2.1 hV.2.2.2 hVNorm
    obtain ⟨eta, _hEta, hEtaUnique⟩ := hUnique alpha hAlpha0
    have hEtaU : etaU = eta := hEtaUnique etaU ⟨hEtaUNorm, hEtaUFixed⟩
    have hEtaV : etaV = eta := hEtaUnique etaV ⟨hEtaVNorm, hEtaVFixed⟩
    have hDifference : U - W = V - W :=
      hEtaUInclusion.symm.trans
        ((congrArg (fun t : ClosedProfileTangent N => closedTangentInclusion N t)
          (hEtaU.trans hEtaV.symm)).trans hEtaVInclusion)
    change U = V
    simpa only [sub_add_cancel] using
      congrArg (fun f : ClosedProfileSpace N => f + W) hDifference

private theorem capture_original_closed_profile_pointwise {params : Parameters}
    {u v : Profile params.N} (hu : IsGroundState params u) (hv : IsGroundState params v)
    (w : WeakRadialWitness u) (z : WeakRadialWitness v) (hp : 2 < params.p)
    (hProfiles : originalClosedProfile w hu hp = originalClosedProfile z hv hp) :
    ∀ x : Space params.N, ‖x‖ ≤ 1 →
      interiorProfile (params := params) w x = interiorProfile (params := params) z x := by
  intro x hx
  have hxBall : x ∈ Metric.closedBall (0 : Space params.N) 1 := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hx
  have hValue := congrArg
    (fun f : ClosedProfileSpace params.N => f ⟨x, hxBall⟩) hProfiles
  change interiorProfile (params := params) w x =
    interiorProfile (params := params) z x at hValue
  exact hValue

private theorem capture_inner_profile_kernel_eq {params : Parameters}
    {u v : Profile params.N} (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hProfiles : ∀ x : Space params.N, ‖x‖ ≤ 1 →
      interiorProfile (params := params) w x = interiorProfile (params := params) z x)
    (x : Space params.N) :
    profileKernel params.N params.alpha params.p (innerProfile (params := params) w) x =
      profileKernel params.N params.alpha params.p (innerProfile (params := params) z) x := by
  classical
  have hDensity : profileDensity params.p (innerProfile (params := params) w) =
      profileDensity params.p (innerProfile (params := params) z) := by
    funext y
    by_cases hy : y ∈ TfcTf000.Endpoint.unitBall params.N
    · have hyNorm : ‖y‖ ≤ 1 := by
        have hyLt : ‖y‖ < 1 := by
          simpa only [TfcTf000.Endpoint.unitBall, Metric.mem_ball, dist_zero_right] using hy
        exact le_of_lt hyLt
      simp only [profileDensity, Set.indicator_of_mem hy, absPow]
      change |interiorProfile (params := params) w y| ^ params.p =
        |interiorProfile (params := params) z y| ^ params.p
      rw [hProfiles y hyNorm]
    · simp only [profileDensity, Set.indicator_of_notMem hy]
  simp only [profileKernel, hDensity]

private theorem capture_original_radius_eq {params : Parameters}
    {u v : Profile params.N} (hu : IsGroundState params u) (hv : IsGroundState params v)
    (w : WeakRadialWitness u) (z : WeakRadialWitness v) (hp : 2 < params.p)
    (theta : UnitSphere params.N)
    (hProfiles : ∀ x : Space params.N, ‖x‖ ≤ 1 →
      interiorProfile (params := params) w x = interiorProfile (params := params) z x) :
    w.supportRadius = z.supportRadius := by
  have he : ‖(theta : Space params.N)‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using theta.2
  have hKernel := capture_inner_profile_kernel_eq w z hProfiles theta.1
  have hwContinuous : ContinuousOn (innerProfile (params := params) w)
      (closedUnitBall params.N) := by
    change ContinuousOn (interiorProfile (params := params) w)
      (Metric.closedBall (0 : Space params.N) 1)
    exact interiorProfile_continuousOn w hu hp
  have hwLower : ∀ y ∈ closedUnitBall params.N,
      1 ≤ innerProfile (params := params) w y := by
    intro y hy
    change 1 ≤ interiorProfile (params := params) w y
    exact interiorProfile_ge_one w hu hp (by
      simpa only [closedUnitBall, Metric.mem_closedBall, dist_zero_right] using hy)
  have heBall : theta.1 ∈ closedUnitBall params.N := by
    simpa only [closedUnitBall, Metric.mem_closedBall, dist_zero_right, he] using
      (le_refl (1 : ℝ))
  have hKernelPos : 0 <
      profileKernel params.N params.alpha params.p (innerProfile (params := params) w)
        theta.1 :=
    profileKernel_pos hu.1.1 hu.1.2.1 hu.1.2.2.1 (by linarith)
      hwContinuous hwLower heBall
  have hInputs := original_closedProfile_inputs w hu hp theta
  have hJump : 0 < jumpValue params.p params.q :=
    TfcTf000.Endpoint.jumpValue_pos hp hInputs.2.2.1.2.1
  have hJumpPower : 0 < (jumpValue params.p params.q) ^ params.p :=
    Real.rpow_pos_of_pos hJump params.p
  have hScaleU := innerProfile_boundary_scale w hu hp he
  have hScaleV := innerProfile_boundary_scale z hv hp he
  have hScales := hScaleU.symm.trans hScaleV
  rw [← hKernel] at hScales
  have hRadiusPower : w.supportRadius ^ params.alpha =
      z.supportRadius ^ params.alpha :=
    mul_left_cancel₀ (ne_of_gt hJumpPower)
      (mul_right_cancel₀ (ne_of_gt hKernelPos) hScales)
  exact (Real.rpow_left_inj
    (le_of_lt (w.supportRadius_pos hu.1 hu.2.1 hp))
    (le_of_lt (z.supportRadius_pos hv.1 hv.2.1 hp))
    (ne_of_gt hu.1.2.1)).mp hRadiusPower

private theorem capture_physicalFromProfile_eq {N : ℕ} {L R : ℝ}
    {f g : Profile N} (hR : 0 < R)
    (hProfiles : ∀ x : Space N, ‖x‖ ≤ 1 → f x = g x) :
    physicalFromProfile N L R f = physicalFromProfile N L R g := by
  classical
  funext x
  by_cases hx : x ∈ Metric.ball (0 : Space N) R
  · have hxNorm : ‖x‖ < R := by
      simpa only [Metric.mem_ball, dist_zero_right] using hx
    have hxScaled : ‖R⁻¹ • x‖ ≤ 1 := by
      change ‖R⁻¹ • (x : Space N)‖ ≤ 1
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
      have hScaledLt := mul_lt_mul_of_pos_left hxNorm (inv_pos.mpr hR)
      rw [inv_mul_cancel₀ (ne_of_gt hR)] at hScaledLt
      exact le_of_lt hScaledLt
    simp only [physicalFromProfile, Set.indicator_of_mem hx]
    rw [hProfiles _ hxScaled]
  · simp only [physicalFromProfile, Set.indicator_of_notMem hx]

theorem original_ground_radial_uniqueness_near_two {N : ℕ} {p q : ℝ}
    (hN : 3 ≤ N) (hp : 2 < p)
    (hq : 2 * (N : ℝ) * p / ((N : ℝ) + 2) < q)
    {u2 : Profile N}
    (hu2 : IsGroundState (nearParameters N p q 2) u2)
    (w2 : WeakRadialWitness u2) :
    ∃ delta : ℝ, 0 < delta ∧
      (∀ alpha : ℝ, |alpha - 2| < delta →
        (nearParameters N p q alpha).IsAdmissible) ∧
      ∀ alpha : ℝ, |alpha - 2| < delta →
        ∀ (u v : Profile N)
          (hu : IsGroundState (nearParameters N p q alpha) u)
          (hv : IsGroundState (nearParameters N p q alpha) v),
          ∀ (w : WeakRadialWitness u) (z : WeakRadialWitness v),
            w.supportRadius = z.supportRadius ∧ u =ᵐ[lebesgue N] v := by
  classical
  obtain ⟨delta, hDelta, hAdmissible, hProfiles⟩ :=
    original_ground_closed_profiles_equal_near_two hN hp hq hu2 w2
  refine ⟨delta, hDelta, hAdmissible, ?_⟩
  intro alpha hAlpha u v hu hv w z
  have hPointwise := capture_original_closed_profile_pointwise hu hv w z hp
    (hProfiles alpha hAlpha u v hu hv w z)
  obtain ⟨theta⟩ := capture_unit_sphere_nonempty hN
  have hRadius : w.supportRadius = z.supportRadius :=
    capture_original_radius_eq hu hv w z hp theta hPointwise
  have hPhysical :
      physicalFromProfile N (jumpValue p q) w.supportRadius
        (interiorProfile (params := nearParameters N p q alpha) w) =
      physicalFromProfile N (jumpValue p q) z.supportRadius
        (interiorProfile (params := nearParameters N p q alpha) z) := by
    rw [hRadius]
    exact capture_physicalFromProfile_eq
      (z.supportRadius_pos hv.1 hv.2.1 hp) hPointwise
  have huPhysical := ground_profile_reconstruct w hu hp
  have hvPhysical := ground_profile_reconstruct z hv hp
  change u =ᵐ[lebesgue N]
    physicalFromProfile N (jumpValue p q) w.supportRadius
      (interiorProfile (params := nearParameters N p q alpha) w) at huPhysical
  change v =ᵐ[lebesgue N]
    physicalFromProfile N (jumpValue p q) z.supportRadius
      (interiorProfile (params := nearParameters N p q alpha) z) at hvPhysical
  rw [hPhysical] at huPhysical
  exact ⟨hRadius, huPhysical.trans hvPhysical.symm⟩

end TfcTf000.Pgt2NearNewton
end
end
