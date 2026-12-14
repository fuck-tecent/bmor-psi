import Conjectures.Tfc.Tf052.Prior45LocalPhys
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
