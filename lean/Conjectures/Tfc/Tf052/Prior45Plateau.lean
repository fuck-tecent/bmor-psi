import Conjectures.Tfc.Tf052.Prior45PlateauBall
import Conjectures.Tfc.Tf052.Prior45PlateauGeom
import Conjectures.Tfc.Tf052.Prior45PlateauAsym
import Conjectures.Tfc.Tf052.Prior45PlateauMoment
import Conjectures.Tfc.Tf042.Variation
noncomputable section
namespace TF45
open MeasureTheory Real TfcTf000 TfcTf000.AlphaZero Filter Set Topology
open TfcTf000.HalfspacePolarization
variable {N : ℕ} {m t : ℝ} {e : TfcTf000.Space N} {f w : Profile N}

open Dot042 hiding Space
open Tf042Selection.Selection033 TfcTf000.CriticalProfile

private lemma pairTest (e:TfcTf000.Space N) (t:ℝ) {F:Profile N}
    (ha : ∀ᵐ y ∂volume, w y≠0 → F y=F (reflection e t y)) :
    (∫x,F x*(w ∘ reflection e t) x) = ∫ x,F x*w x := by
  have hr : MeasurePreserving (reflection e t) volume volume := reflection_measurePreserving e t
  rw [←hr.integral_comp (reflection_measurableEmbedding e t)
    (fun x=>F x * (w ∘ reflection e t) x)]
  apply integral_congr_ae
  filter_upwards [ha] with y hy
  simp only [Function.comp_apply,reflection_involutive e t y]
  by_cases h:w y=0
  · rw [h,mul_zero,mul_zero]
  rw [hy h]

private lemma patchFlat (hn:1≤N) (hm:1 < m) (hu:m<2) (hf:maxer (offset N) m f)
    (he:‖e‖=1) (ht:0<t) (c:TfcTf000.Space N) {r:ℝ} (hr:0<r) (hs : Metric.ball c r ⊆ side e t)
    (ha:∀ᵐ x ∂volume, x ∈ Metric.ball c r → f x=f (reflection e t x)) : False := by
  have hm' := zero_lt_one.trans hm
  let R := reflection e t
  let u := patch c r
  have h₁ : Domain m u := patch_dom hn c hr
  have h₂ : Domain m (u ∘ R) := by
    rw [show u ∘ R=patch (R c) r from patchReflect e c t r]
    exact patch_dom hn _ hr
  have hD := (domain_max hn hm' hu hf).2
  have hh : ∀ᵐ y ∂volume, u y≠0 → f y=f (reflection e t y) := by
    filter_upwards [ha] with y hy h
    apply hy
    by_contra hh
    exact h (indicator_of_notMem hh _)
  have heq : dot f (u ∘ R) = dot f u := pairTest e t hh
  have heq' : testPair m f (u ∘ R) = testPair m f u := by
    apply pairTest (F:=fun y=>f y^(m-1)) (w:=u) e t
    filter_upwards [hh] with y hy h
    rw [hy h]
  have hmix : mixed f (u ∘ R) = mixed f u := by
    have A := euler hn hm hu hf h₂
    rw [heq,heq'] at A
    exact sub_left_inj.mp (mul_left_cancel₀ (by positivity : (N:ℝ) ≠ 0)
      (A.trans (euler hn hm hu hf h₁).symm))
  have H : ∀ᶠ a in 𝓝[>] 0, Integrable (patchGap e t f u a) (volume.prod volume) ∧
      (∫ z,patchGap e t f u a z ∂volume.prod volume) =
        2*(mixedSlope a f (u ∘ R)-mixedSlope a f u) := by
    have hp : 1 < 2/m := (one_lt_div hm').mpr hu
    have hw : ∀ᶠ a in 𝓝[>] (0:ℝ), a < alphaZeroWindow N (2/m) :=
      (gt_mem_nhds (alphaZeroWindow_pos hn hp)).filter_mono nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin,hw] with a ha' ha
    have hpar := zeroParameters_isAdmissible hn hp le_rfl ha' ha.le
    rw [←show 2/(2/m) = m by field_simp] at hD h₁ h₂
    obtain ⟨hi,hi'⟩:=patchIntegrate (e:=e) (t:=t)
      (hD.pair_int h₁ ha' hpar.alpha_lt_N hpar) (hD.pair_int h₂ ha' hpar.alpha_lt_N hpar)
    refine ⟨hi,?_⟩
    rw [hi',mixedSlope,mixedSlope,heq];unfold R;ring
  have hlim := ((mixed_limit hn hm' hu hD h₂).sub (mixed_limit hn hm' hu hD h₁)).const_mul 2
  rw [hmix,sub_self,mul_zero] at hlim
  exact patch_asym hn hm hu hf e he t ht (patchAxis hn he ht hr hs ha hf.2.1
    (H.mono fun _ h=>h.1) (hlim.congr' (H.mono fun _ h=>h.2.symm)))

theorem noPlateau (hn:1≤N) (hm:1 < m) (hu:m<2) (hf:maxer (offset N) m f) :
    ∃ S:Set (Space N), (∀ᵐ x ∂volume,x∈S) ∧ (∀ x∈S,0<f x) ∧
      ∀x∈S,∀ y∈S,‖x‖<‖y‖→f y<f x := by
  obtain ⟨F,hF,hE⟩:=hf.2.1
  let S:={x | f x=F ‖x‖ ∧ 0≤f x}
  have hS:∀ᵐ x ∂volume,x∈S := hE.and hf.1.2.1
  have hstrict (x) (hx:x∈S) (y) (hy:y∈S) (hl:‖x‖<‖y‖) : f y<f x := by
    by_contra! he
    rw [hx.1,hy.1] at he
    obtain ⟨e,t,c,r,he',ht,hr,hs,hb⟩:=patchGeom hn (norm_nonneg x) hl
    apply patchFlat hn hm hu hf he' ht c hr hs
    filter_upwards [hE,(reflection_measurePreserving e t).quasiMeasurePreserving.ae hE] with z hz hz' h
    obtain ⟨a,b,d,k⟩:=hb z h
    rw [hz,hz']
    exact le_antisymm ((hF (norm_nonneg _) (norm_nonneg _) a).trans
      (he.trans (hF (norm_nonneg _) (norm_nonneg _) k)))
      ((hF (norm_nonneg _) (norm_nonneg _) d).trans (he.trans (hF (norm_nonneg _) (norm_nonneg _) b)))
  refine ⟨S,hS,?_,hstrict⟩
  have : NeZero N := ⟨by omega⟩
  intro x hx
  have hO : IsOpen {y:TfcTf000.Space N | ‖x‖<‖y‖} := isOpen_lt continuous_const continuous_norm
  obtain ⟨y,hy⟩:=exists_norm_eq (Space N) (show 0≤‖x‖+1 by positivity)
  have hp := (hO.measure_pos volume ⟨y,show ‖x‖<‖y‖ by linarith⟩).ne'
  by_contra! h
  apply hp
  have ha : ∀ᵐ z:TfcTf000.Space N, ¬‖x‖<‖z‖ := hS.mono fun z hz hh => (h.trans hz.2).not_gt (hstrict x hx z hz hh)
  simpa only [not_not] using ae_iff.mp ha

theorem oneZero (hn:1≤N) (hm:1 < m) (hu:m<2) (hf:maxer (offset N) m f) {h:Profile N}
    (h1:Integrable (fun x=>f x*h x)) (h2:Integrable (fun x=>f x^(m-1)*h x))
    (h3:dot f h=0) (h4:(∫x,f x^(m-1)*h x)=0)
    (ho:∃ S:Set (Space N),(∀ᵐ x ∂volume,x∈S) ∧
      ∀ x∈S,∀ y∈S,‖x‖<‖y‖→h x<0→0<h y→False) : h =ᵐ[volume] 0 := by
  obtain ⟨F,_,hF⟩:=hf.2.1
  exact oneMoment hn hu (noPlateau hn hm hu hf) ⟨F,hF⟩ h1 h2 h3 h4 ho
end TF45
