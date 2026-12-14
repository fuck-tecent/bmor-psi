import Conjectures.Tfc.Tf052.Prior45BaseCore
import Conjectures.Tfc.Tf052.Prior45LocalEL
import Conjectures.Tfc.Tf039.P2MassPotentialOrder

/- Adapted from Goldbach Proofs Tf039.P2MassPotentialOrder and Tf015.OrderedProfiles
   (Apache 2.0), replacing global ground minimality with strict positivity a.e. -/
noncomputable section
open MeasureTheory Filter Set TfcTf000 TfcTf000.CriticalProfile
open scoped Topology ENNReal
namespace TF45

open TfcTf000.BoundaryScalar TfcTf000.OriginalPositiveInverse TfcTf000.RadialBoundary
open HalfspacePolarization PolarizationOrbit PolarizationAlgebra P2Mass Slide015
open scoped InnerProductSpace
theorem localStrict {params : Parameters}
    {u : Profile params.N} (ha0 : params.IsAdmissible) (hu : IsSolution params u) (w : WeakRadialWitness u)
    {theta : Space params.N} (htheta : ‖theta‖ = 1) :
    StrictAntiOn (fun r : ℝ => potential params u (r • theta)) (Ici 0) := by
  intro a ha b hb hab
  let t : ℝ := (a + b) / 2
  have hna : 0 ≤ a := ha
  have ht : 0 < t := by dsimp [t]; linarith
  have hbs : b • theta ∈ side theta t := by
    change t < ⟪theta, b • theta⟫_ℝ
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, htheta]
    dsimp [t]
    linarith
  have hreflection : reflection theta t (b • theta) = a • theta := by
    rw [reflection_apply htheta, real_inner_smul_right, real_inner_self_eq_norm_sq, htheta]
    dsimp [t]
    module
  obtain ⟨hcenter, horder⟩ := original_density_reflection_inputs
    hu ha0 w htheta ht
  have h := riesz_potential_reflection_strict ha0
    (hu.density_integrable ha0)
    (hu.density_integral_pos ha0) htheta ht hbs hcenter horder
    (hu.potential_row_integrable ha0 (b • theta))
    (hu.potential_row_integrable ha0 (reflection theta t (b • theta)))
  rw [hreflection] at h
  exact h

theorem localRep {a : Parameters} {u : Profile a.N} (ha : a.IsAdmissible) (hs : IsSolution a u)
    (hp : a.p < 2) (w : WeakRadialWitness u) (hpos0 : ∀ᵐ x ∂volume, 0 < u x) :
    TF45Base.Regular a.N a.alpha a.p a.q (potential a u) := by
  let : NeZero a.N := ⟨Nat.ne_of_gt ha.1⟩
  obtain ⟨e,he⟩ := exists_norm_eq (Space a.N) zero_le_one
  let V : ℝ → ℝ := fun r => potential a u (r • e)
  let U : ℝ → ℝ := fun r => branchInverse a.p a.q 0 (V (max r 0))
  have hm := boundary_strictMonoOn_le_two hp.le ha.q_gt_p
  have hc := (boundary_continuous_le_two hp.le ha.q_gt_p).continuousOn (s:=Ici 0)
  have hV : StrictAntiOn V (Ici 0) := localStrict ha hs w he
  have ht (r : ℝ) : boundaryNonlinearity a.p a.q 0 < V r := by
    rw [boundary_zero_p_lt_two hp ha.q_gt_p]
    exact hs.potential_pos ha _
  have hpos (r : ℝ) : 0 < U r :=
    branchInverse_gt hm hc ha.q_gt_p (ht _)
  have hlaw (r : ℝ) (hr : r ∈ Ici 0) :
      boundaryNonlinearity a.p a.q (U r) = V r := by
    rw [show U r = branchInverse a.p a.q 0 (V r) by
      unfold U; rw [max_eq_left (mem_Ici.mp hr)]]
    exact (branchInverse_mem_and_right hm hc ha.q_gt_p (ht r).le).2
  have hanti : StrictAntiOn U (Ici 0) := by
    intro r hr s ht hrs
    by_contra! hle
    have hb := hm.monotoneOn (mem_Ici.mpr (hpos r).le) (mem_Ici.mpr (hpos s).le) hle
    rw [hlaw r hr,hlaw s ht] at hb
    exact (hV hr ht hrs).not_ge hb
  have hmono : Antitone U := by
    intro r s hrs
    have h := hanti.antitoneOn (show max r 0 ∈ Ici 0 from le_max_right r 0)
      (show max s 0 ∈ Ici 0 from le_max_right s 0) (max_le_max hrs le_rfl)
    simpa only [U,max_eq_left (le_max_right r 0),max_eq_left (le_max_right s 0)] using h
  have hre : ∀ᵐ x ∂volume, u x = U ‖x‖ := by
    filter_upwards [hpos0,hs.2.2.2] with x hx heq
    apply hm.injOn (mem_Ici.mpr hx.le) (mem_Ici.mpr (hpos _).le)
    rw [← boundaryNonlinearity_of_equation hx heq, hlaw _ (norm_nonneg x)]
    exact (potential_round ha w (unit_ray he (norm_nonneg x))).symm
  have hpow : ∀ᵐ x ∂volume, absPow a.p u x = U ‖x‖ ^ a.p := by
    filter_upwards [hre,hs.2.1] with x hx hn
    rw [absPow,abs_of_nonneg hn,hx]
  refine ⟨U,V,⟨fun r _ => hpos r,hanti,hmono.measurable,
    ((hs.potential_continuous ha).comp (continuous_id.smul continuous_const)).continuousOn,
    fun _ _ => hs.potential_pos ha _,hV,fun r hr => (hlaw r hr).symm,?_,
    MemLp.ae_eq hre hs.1.1,(hs.density_integrable ha).congr hpow,?_⟩,fun x => (potential_round ha w (unit_ray he (norm_nonneg x))).symm⟩
  · intro x
    unfold V
    rw [potential_round ha w (unit_ray he (norm_nonneg x))]
    exact integral_congr_ae (hpow.mono fun _ hx => congrArg (_ * ·) hx)
  · intro x
    exact (hs.potential_row_integrable ha x).congr
      (hpow.mono fun _ hx => congrArg (_ * ·) hx)
end TF45
