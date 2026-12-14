import Conjectures.Tfc.Tf044.Prior45BaseCore
import Conjectures.Tfc.Tf044.Prior45LocalEL
import Conjectures.Tfc.Tf039.P2MassPotentialOrder

-- Adapted from Goldbach Proofs Tf045.LocalRep (Apache-2.0).
section Prior45LocalRep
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
end
end Prior45LocalRep

-- Adapted from Goldbach Proofs Tf045.LocalPhys (Apache-2.0).
section Prior45LocalPhys
noncomputable section
open MeasureTheory Filter Set TfcTf000 TfcTf000.CriticalProfile
open scoped Topology ENNReal
namespace TF45

open TfcTf000.RadialBoundary TfcTf000.BoundaryScalar
variable {N:ℕ} {p α:ℝ} {g h:Profile N}

def phys (p α : ℝ) (g : Profile N) := criticalPhysicalProfile N p α (densityRoot (N:=N) p g)
def physPot (p α : ℝ) (g : Profile N) := potential (AlphaZero.zeroParameters N p (2*p) α) (phys p α g)
def physScale (p α : ℝ) (g : Profile N) := originalRestoringScale (AlphaZero.zeroParameters N p (2*p) α)
  (P2Mass.amplitude (criticalPhysicalAmplitude N p α) (densityRoot (N:=N) p g))

lemma physHac (d : TF45Base.Domain N α p (2*p)) : α < N*(p-1) := by
  have hn : (0:ℝ)<N := d.adm.N_pos_real
  have ha : ((N:ℝ)+α)/N<p := d.adm.2.2.2.1
  linarith [(div_lt_iff₀ hn).mp ha]

lemma physData (d : TF45Base.Domain N α p (2*p)) (dg : DensityClass N (2/p) g) :
    0<criticalPhysicalAmplitude N p α ∧ 0<physScale p α g ∧
    massL2 (phys p α g) = (physScale p α g)^N*(criticalPhysicalAmplitude N p α)^2 := by
  have hp : 1 < p := d.adm.p_gt_one
  have hp0 := zero_lt_one.trans hp
  have hc := (criticalPhysicalAmplitude_data (N:=N) d.adm.1 hp d.adm.2.1 d.adm.2.2.1 (physHac d)).1
  have ht : 0<physScale p α g :=
    (P2Mass.amplitude_admissible (dg.root_admissible hp0 α) _).restoringScale_pos
      d.adm (P2Mass.amplitude_nonzero (dg.root_nonzero hp0) hc.ne')
  refine ⟨hc,ht,?_⟩
  change massL2 (dilate (physScale p α g) (P2Mass.amplitude (criticalPhysicalAmplitude N p α)
    (densityRoot (N:=N) p g))) = _
  rw [massL2_dilate _ ht,P2Mass.massL2_amplitude,dg.root_massL2 hp0,mul_one]

lemma physRadial (d : TF45Base.Domain N α p (2*p)) (dg : DensityClass N (2/p) g)
    (rg : CenteredRadial g) (hg : ∀ᵐ x ∂volume,0<g x) :
    (∀ᵐ x ∂volume,0<phys p α g x) ∧ Nonempty (WeakRadialWitness (phys p α g)) := by
  let : NeZero N := ⟨Nat.ne_of_gt d.adm.1⟩
  have hp : 0<p := zero_lt_one.trans d.adm.p_gt_one
  let t := (physScale p α g)⁻¹
  let c := criticalPhysicalAmplitude N p α
  obtain ⟨hc,ht',_⟩ := physData d dg
  have ht : 0<t := inv_pos.mpr ht'
  have hsm := Measure.quasiMeasurePreserving_smul (volume:Measure (Space N)) ht.ne'
  constructor
  · filter_upwards [hsm.ae hg] with x hx
    exact mul_pos hc (Real.rpow_pos_of_pos (abs_pos.mpr (ne_of_gt hx)) (1/p))
  obtain ⟨U,hU,hn,he⟩ := rg
  refine ⟨⟨fun r=>c*(U (t*r))^(1/p),?_,?_,?_⟩⟩
  · intro i hi j hj hij
    have hin := mul_pos ht (show 0 < i from hi)
    have hjn := mul_pos ht (show 0 < j from hj)
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hn _ hjn)
      (hU hin hjn (mul_le_mul_of_nonneg_left hij ht.le)) (by positivity)) hc.le
  · exact fun r hr => mul_nonneg hc.le (Real.rpow_nonneg (hn _ (mul_pos ht hr)) _)
  change ∀ᵐ x ∂volume,c*|g (t • x)|^(1/p) = c*(U (t*‖x‖))^(1/p)
  have h' : ∀ᵐ y ∂volume, g y = OriginalRearrangement.radialRepresentative (N:=N) U y := he
  filter_upwards [hsm.ae h',(volume:Measure (Space N)).ae_ne 0] with x hx hx'
  change g (t • x) = _ at hx
  rw [hx,OriginalRearrangement.radialRepresentative,ite_eq_right (smul_ne_zero ht.ne' hx'),
    norm_smul,Real.norm_of_nonneg ht.le,abs_of_nonneg (hn _ (mul_pos ht (norm_pos_iff.mpr hx')))]
end TF45
end
end Prior45LocalPhys

-- Adapted from Goldbach Proofs Tf045.LocalRegular (Apache-2.0).
section Prior45LocalRegular
noncomputable section
open MeasureTheory Filter Set TfcTf000 TfcTf000.CriticalProfile
open scoped Topology ENNReal
namespace TF45

open TfcTf000.OriginalPositiveInverse TfcTf000.RadialBoundary TfcTf000.BoundaryScalar
variable {N:ℕ} {p α:ℝ} {g h:Profile N}


theorem localRegular (d : TF45Base.Domain N α p (2*p))
    (mg : Measurable g) (_ng : ∀ x,0≤g x) (dg : DensityClass N (2/p) g)
    (rg : CenteredRadial g) (hg : LocalQ p α g) :
    (∀ᵐ x ∂volume,0<phys p α g x) ∧ TF45Base.Regular N α p (2*p) (physPot p α g) := by
  obtain ⟨hp,hs,_⟩ := localEL (N:=N) d.adm.1 d.adm.p_gt_one d.hp d.adm.2.1 d.adm.2.2.1 (physHac d) dg mg hg
  obtain ⟨hpos,⟨w⟩⟩ := physRadial d dg rg hp
  exact ⟨hpos,localRep d.adm hs d.hp w hpos⟩

private lemma toFull {a:Parameters} {f : Profile a.N} (ha : a.IsAdmissible) (hl : a.p < 2)
    (hp : ∀ᵐ x ∂volume, 0 < f x)
    (hr : TF45Base.Regular a.N a.alpha a.p a.q (potential a f))
    (hs : IsSolution a f) (hc : IsPohozaevCompetitor a f) :
    ∃ u v : ℝ → ℝ, Slide015.Full a u v ∧ (∀ x,potential a f x = v ‖x‖) ∧
      IsSolution a (fun x => u ‖x‖) ∧ IsPohozaevCompetitor a (fun x => u ‖x‖) ∧
      (fun x => u ‖x‖) =ᵐ[volume] f := by
  obtain ⟨u,v,hf,hv⟩ := hr
  have he : (fun x => u ‖x‖) =ᵐ[lebesgue a.N] f := by
    filter_upwards [hp,hs.2.2.2] with x hx he
    apply (boundary_strictMonoOn_le_two hl.le ha.q_gt_p).injOn
      (mem_Ici.mpr (hf.pos _ (norm_nonneg x)).le) (mem_Ici.mpr hx.le)
    exact (hf.law _ (norm_nonneg x)).symm.trans ((hv x).symm.trans (boundaryNonlinearity_of_equation hx he))
  exact ⟨u,v,hf,hv,(isSolution_congr_ae (params:=a) he).mpr hs,
    (isPohozaevCompetitor_congr_ae (params:=a) he).mpr hc,he⟩

theorem localFull (d : TF45Base.Domain N α p (2*p))
    (mg : Measurable g) (ng : ∀ x,0≤g x) (dg : DensityClass N (2/p) g)
    (rg : CenteredRadial g) (hg : LocalQ p α g) :
    ∃ u v : ℝ → ℝ, Slide015.Full ⟨N,α,p,2*p⟩ u v ∧ (∀ x,physPot p α g x = v ‖x‖) ∧
      IsSolution ⟨N,α,p,2*p⟩ (fun x => u ‖x‖) ∧ IsPohozaevCompetitor ⟨N,α,p,2*p⟩ (fun x => u ‖x‖) ∧
      (fun x => u ‖x‖) =ᵐ[volume] phys p α g := by
  obtain ⟨hp,hr⟩ := localRegular d mg ng dg rg hg
  have H := localEL (N:=N) d.adm.1 d.adm.p_gt_one d.hp d.adm.2.1 d.adm.2.2.1 (physHac d) dg mg hg
  unfold physPot at hr ⊢
  have hs : IsSolution (AlphaZero.zeroParameters N p (2*p) α) (phys p α g) := H.2.1
  have hc : IsPohozaevCompetitor (AlphaZero.zeroParameters N p (2*p) α) (phys p α g) := H.2.2.1
  unfold AlphaZero.zeroParameters at hr hs hc ⊢
  exact toFull (a:=⟨N,α,p,2*p⟩) (f:=phys p α g) d.adm d.hp hp hr hs hc

set_option maxHeartbeats 1200000 in
theorem localRecover (d : TF45Base.Domain N α p (2*p))
    (mg : Measurable g) (ng : ∀ x,0≤g x) (dg : DensityClass N (2/p) g)
    (rg : CenteredRadial g) (hg : LocalQ p α g)
    (mh : Measurable h) (nh : ∀ x,0≤h x) (dh : DensityClass N (2/p) h)
    (rh : CenteredRadial h) (hh : LocalQ p α h) (eq : physPot p α g = physPot p α h) :
    g =ᵐ[lebesgue N] h := by
  obtain ⟨u,v,hu,hv,_,_,eg⟩ := localFull d mg ng dg rg hg
  obtain ⟨w,z,hw,hz,_,_,eh⟩ := localFull d mh nh dh rh hh
  have e : phys p α g =ᵐ[volume] phys p α h := by
    filter_upwards [eg,eh] with x hx hy
    rw [←hx,←hy,←TF45Base.amp_eq d hu hv x,←TF45Base.amp_eq d hw hz x,eq]
  obtain ⟨hc,ht,hmg⟩ := physData d dg
  obtain ⟨_,ht',hmh⟩ := physData d dh
  have he : massL2 (phys p α g) = massL2 (phys p α h) := massL2_congr_ae e
  rw [hmg,hmh] at he
  have et := (pow_left_inj₀ ht.le ht'.le (Nat.ne_of_gt d.adm.1)).mp
    (mul_right_cancel₀ (pow_ne_zero 2 hc.ne') he)
  have hp : 0<p := zero_lt_one.trans d.adm.p_gt_one
  let t := physScale p α h
  filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure (Space N)) ht'.ne').ae e] with x hx
  change criticalPhysicalAmplitude N p α * |g ((physScale p α g)⁻¹ • t • x)|^(1/p) =
    criticalPhysicalAmplitude N p α * |h (t⁻¹ • t • x)|^(1/p) at hx
  rw [et,inv_smul_smul₀ ht'.ne',abs_of_nonneg (ng x),abs_of_nonneg (nh x)] at hx
  exact (Real.rpow_left_inj (ng x) (nh x) (one_div_ne_zero hp.ne')).mp (mul_left_cancel₀ hc.ne' hx)

end TF45
end
end Prior45LocalRegular
