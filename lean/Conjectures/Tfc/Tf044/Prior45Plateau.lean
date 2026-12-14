import Mathlib
import Conjectures.Tfc.Tf000
import Conjectures.Tfc.Tf039.AlphaZeroCorrelation
import Conjectures.Tfc.Tf039.AlphaZeroKernelConstants
import Conjectures.Tfc.Tf044.Prior45PlateauMoment
import Conjectures.Tfc.Tf042.Variation

-- Adapted from Goldbach Proofs Tf045.PlateauGap (Apache-2.0).
section Prior45PlateauGap
noncomputable section
namespace TF45
open MeasureTheory Real TfcTf000 TfcTf000.AlphaZero Filter Set Topology
open TfcTf000.HalfspacePolarization
variable {N : ℕ} {m t : ℝ} {e : Space N} {f w : Profile N}

lemma patchZero {Ω : Type} [MeasurableSpace Ω] {μ:Measure Ω}
    (F : ℝ → Ω → ℝ)
    (hi : ∀ᶠ a in 𝓝[>] (0:ℝ), Integrable (F a) μ ∧ 0 ≤ᵐ[μ] F a)
    (ht : Tendsto (fun a=>∫ z,F a z ∂μ) (𝓝[>] 0) (𝓝 0)) :
    ∀ᵐ z ∂μ, ∀ L:ℝ, Tendsto (fun a=> F a z) (𝓝[>] 0) (𝓝 L) → L=0 := by
  obtain ⟨a,ha⟩:=exists_seq_tendsto (𝓝[>] (0:ℝ))
  have ht' : Tendsto (fun i=>eLpNorm (F (a i) - (fun _=> (0:ℝ))) 1 μ) atTop (𝓝 0) := by
    have hh := (ENNReal.tendsto_ofReal (ht.comp ha))
    rw [ENNReal.ofReal_zero] at hh
    refine hh.congr' ?_
    filter_upwards [ha.eventually hi] with i h
    change ENNReal.ofReal (∫ z,F (a i) z ∂μ) = eLpNorm (F (a i)-0) 1 μ
    rw [sub_zero,eLpNorm_one_eq_lintegral_eNorm h.1.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm h.1]
    apply congrArg
    apply integral_congr_ae
    filter_upwards [h.2] with z hz
    exact (Real.norm_of_nonneg hz).symm
  obtain ⟨b,hb,hl⟩ := (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero ht').exists_seq_tendsto_ae
  filter_upwards [hl] with z hz L hL
  exact tendsto_nhds_unique (hL.comp (ha.comp hb.tendsto_atTop)) hz

def patchGap (e:Space N) (t:ℝ) (f w:Profile N) (a:ℝ) (z:Space N × Space N) :=
  (f (reflection e t z.1)-f z.1) *
    (rieszKernel N a (z.1-z.2) - rieszKernel N a (z.1-reflection e t z.2))*w z.2/a

lemma patchOrient (he : ‖e‖=1) (ht:0<t) (x y : Space N)
    (hy : y∈side e t) (h : f x ≠ f (reflection e t x))
    (ho : ‖x‖≤‖reflection e t x‖ → f (reflection e t x)≤f x)
    (ho' : ‖reflection e t x‖≤‖x‖ → f x≤f (reflection e t x)) :
    (f x < f (reflection e t x) ∧ ‖x-y‖ < ‖x-reflection e t y‖) ∨
    (f (reflection e t x)<f x ∧ ‖x-reflection e t y‖ < ‖x-y‖) := by
  have H:=cross_distance_sq_gap he t 0 x
  simp only [zero_sub,norm_neg,inner_zero_right] at H
  change t < inner ℝ e y at hy
  have hxy := cross_distance_sq_gap he t x y
  rcases lt_or_gt_of_ne h with ha|ha
  · have hh : t < inner ℝ e x := by
      by_contra! hx
      apply ha.not_ge
      apply ho
      nlinarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) ht.le,norm_nonneg x,
        norm_nonneg (reflection e t x)]
    exact Or.inl ⟨ha,same_side_distance_lt_cross he hh hy⟩
  have hh : inner ℝ e x<t := by
    by_contra! hx
    apply ha.not_ge
    apply ho'
    nlinarith [mul_nonneg (sub_nonneg.mpr hx) ht.le,norm_nonneg x,norm_nonneg (reflection e t x)]
  refine Or.inr ⟨ha,?_⟩
  nlinarith [mul_neg_of_neg_of_pos (sub_neg.mpr hh) (sub_pos.mpr hy),norm_nonneg (x-y),
    norm_nonneg (x-reflection e t y)]

lemma patchGapPos (he : ‖e‖=1) (ht:0<t) (x y : Space N)
    (hy : y∈side e t) (hw : w y = 1)
    (h : f x ≠ f (reflection e t x))
    (ho : ‖x‖≤‖reflection e t x‖ → f (reflection e t x)≤f x)
    (ho' : ‖reflection e t x‖≤‖x‖ → f x≤f (reflection e t x))
    (hd : x≠y) (hd' : x≠reflection e t y) {a:ℝ} (ha:a<(N:ℝ)) :
    0 < (f (reflection e t x)-f x)*(‖x-y‖^(a-(N:ℝ))-‖x-reflection e t y‖^(a-(N:ℝ)))*w y := by
  rw [hw,mul_one]
  rcases patchOrient he ht x y hy h ho ho' with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · exact mul_pos (sub_pos.mpr h₁) (sub_pos.mpr (Real.rpow_lt_rpow_of_neg
      (norm_pos_iff.mpr (sub_ne_zero.mpr hd)) h₂ (sub_neg.mpr ha)))
  exact mul_pos_of_neg_of_neg (sub_neg.mpr h₁) (sub_neg.mpr (Real.rpow_lt_rpow_of_neg
    (norm_pos_iff.mpr (sub_ne_zero.mpr hd')) h₂ (sub_neg.mpr ha)))

open TfcTf000.PolarizationOrbit hiding pairIntegrand in
lemma patchIntegrate {a:ℝ}
    (h₁ : Integrable (pairIntegrand (rieszKernel N a) f w) (volume.prod volume))
    (h₂ : Integrable (pairIntegrand (rieszKernel N a) f (w ∘ reflection e t)) (volume.prod volume)) :
    Integrable (patchGap e t f w a) (volume.prod volume) ∧
      (∫ z, patchGap e t f w a z ∂volume.prod volume) =
      2 * (pairEnergy (rieszKernel N a) f (w ∘ reflection e t) -
        pairEnergy (rieszKernel N a) f w)/a := by
  let R := reflection e t
  let A := pairIntegrand (rieszKernel N a) f w
  let B := pairIntegrand (rieszKernel N a) f (w ∘ R)
  let I := id (α:=Space N)
  have hR : MeasurePreserving R volume volume := reflection_measurePreserving e t
  have hI:=MeasurePreserving.id (volume:Measure (Space N))
  have hE:=reflection_measurableEmbedding e t
  have hJ : MeasurableEmbedding I := MeasurableEmbedding.id
  have hi₁ := ((hR.prod hR).integrable_comp_emb (hE.prodMap hE)).mpr h₂
  have hi₂ := ((hI.prod hR).integrable_comp_emb (hJ.prodMap hE)).mpr h₂
  have hi₃ := ((hR.prod hI).integrable_comp_emb (hE.prodMap hJ)).mpr h₁
  have he : patchGap e t f w a = fun z =>
      (B (Prod.map R R z) + B (Prod.map I R z) - (A z + A (Prod.map R I z)))/a := by
    funext z
    simp only [patchGap,A,B,pairIntegrand,I,R,Prod.map_fst,Prod.map_snd,Function.comp_apply,
      reflection_involutive e t z.2,kernel_reflection_left,id_eq]
    ring
  rw [he]
  refine ⟨((hi₁.add hi₂).sub (h₁.add hi₃)).div_const a,?_⟩
  have hA : Integrable (fun z => B (Prod.map R R z)) (volume.prod volume) := hi₁
  have hB : Integrable (fun z => B (Prod.map I R z)) (volume.prod volume) := hi₂
  have hC : Integrable (fun z => A (Prod.map R I z)) (volume.prod volume) := hi₃
  change Integrable A (volume.prod volume) at h₁
  rw [integral_div,integral_sub (f:=fun z => B (Prod.map R R z)+B (Prod.map I R z)) (g:=fun z => A z+A (Prod.map R I z)) (hA.add hB) (h₁.add hC),integral_add hA hB,integral_add h₁ hC]
  rw [(hR.prod hR).integral_comp (hE.prodMap hE) B,(hI.prod hR).integral_comp (hJ.prodMap hE) B,
    (hR.prod hI).integral_comp (hE.prodMap hJ) A]
  unfold pairEnergy lebesgue
  dsimp only [A,B,R]
  ring

lemma patchRewrite {a:ℝ} (ha:a<(N:ℝ)) (x y : Space N) :
    patchGap e t f w a (x,y) = rieszConstant N a / a *
      ((f (reflection e t x)-f x)*(‖x-y‖^(a-(N:ℝ))-‖x-reflection e t y‖^(a-(N:ℝ)))*w y) := by
  simp only [patchGap,rieszKernel_eq_norm_rpow ha]
  ring

end TF45
end
end Prior45PlateauGap

-- Adapted from Goldbach Proofs Tf045.PlateauAsym (Apache-2.0).
section Prior45PlateauAsym
noncomputable section
namespace TF45
open MeasureTheory Real TfcTf000 TfcTf000.AlphaZero Filter Set Topology
open TfcTf000.HalfspacePolarization
variable {N : ℕ} {m t : ℝ} {e : Space N} {f w : Profile N}

lemma patchAxis {c : Space N} {r:ℝ} (hn : 1≤N) (he : ‖e‖=1) (ht:0<t)
    (hr:0<r) (hu : Metric.ball c r ⊆ side e t)
    (ha : ∀ᵐ y ∂volume, y∈Metric.ball c r → f y=f (reflection e t y))
    (hf : ∃ F:ℝ→ℝ, AntitoneOn F (Ici 0) ∧ ∀ᵐ x ∂volume,f x=F ‖x‖)
    (hi : ∀ᶠ a in 𝓝[>] 0, Integrable (patchGap e t f (patch c r) a) (volume.prod volume))
    (hl : Tendsto (fun a=>∫ z,patchGap e t f (patch c r) a z ∂volume.prod volume)
      (𝓝[>] 0) (𝓝 0)) :
    ∀ᵐ y ∂volume, f y=f (reflection e t y) := by
  let R:=reflection e t
  have hN : (0:ℝ)<N := by exact_mod_cast hn
  have hs : ∀ᶠ a in 𝓝[>] (0:ℝ), a<(N:ℝ) := (gt_mem_nhds hN).filter_mono nhdsWithin_le_nhds
  obtain ⟨F,hF,hf⟩ := hf
  have ho : ∀ᵐ x ∂volume, (‖x‖≤‖R x‖ → f (R x)≤f x) ∧ (‖R x‖≤‖x‖ → f x≤f (R x)) := by
    filter_upwards [hf,(reflection_measurePreserving e t).quasiMeasurePreserving.ae hf] with x hx hy
    rw [hx,show f (R x) = F ‖R x‖ from hy]
    exact ⟨hF (norm_nonneg _) (norm_nonneg _),hF (norm_nonneg _) (norm_nonneg _)⟩
  have hb (x y: Space N) (hx : f x≠f (R x)) (h : f y=f (R y)) :
      x≠y ∧ x≠R y := by
    constructor
    · rintro rfl; exact hx h
    rintro rfl
    rw [show R (R y)=y from reflection_involutive e t y] at hx
    exact hx h.symm
  have hpos : ∀ᶠ a in 𝓝[>] (0:ℝ), Integrable (patchGap e t f (patch c r) a)
      (volume.prod volume) ∧ 0 ≤ᵐ[volume.prod volume] patchGap e t f (patch c r) a := by
    filter_upwards [hi,hs,self_mem_nhdsWithin] with a hia haa hpa
    refine ⟨hia,?_⟩
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae ho,Measure.quasiMeasurePreserving_snd.ae ha]
      with z hx hy
    rcases z with ⟨x,y⟩
    change 0 ≤ patchGap e t f (patch c r) a (x,y)
    by_cases hxy : y∈Metric.ball c r
    · by_cases hxx : f x=f (R x)
      · simp only [patchGap,← show f x=f (reflection e t x) from hxx,sub_self,zero_mul,zero_div,le_refl]
      obtain ⟨hd,hd'⟩ := hb x y hxx (hy hxy)
      rw [patchRewrite haa]
      exact (mul_pos (div_pos (rieszConstant_pos hpa haa) hpa)
        (patchGapPos he ht x y (hu hxy) (indicator_of_mem hxy _) hxx hx.1 hx.2 hd hd' haa)).le
    simp [patchGap,patch,indicator_of_notMem hxy]
  have H := Measure.ae_ae_of_ae_prod (patchZero _ hpos hl)
  filter_upwards [ho,H] with x hx hL
  by_contra hh
  have hball : volume (Metric.ball c r) ≠ 0 :=
    (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr hr)).ne'
  obtain ⟨y,hy,hy'⟩ : ∃ y∈Metric.ball c r, (y∈Metric.ball c r → f y=f (reflection e t y)) ∧
      ∀ L:ℝ,Tendsto (fun a=>patchGap e t f (patch c r) a (x,y)) (𝓝[>] 0) (𝓝 L) → L=0 := by
    by_contra Hn
    apply hball
    have hm : ∀ᵐ y ∂volume, y∉Metric.ball c r := by
      filter_upwards [ha,hL] with y hh hll hy
      exact Hn ⟨y,hy,hh,hll⟩
    simpa only [not_not,ofPred_mem_eq] using ae_iff.mp hm
  obtain ⟨hd,hd'⟩ := hb x y hh (hy'.1 hy)
  have h1 := norm_pos_iff.mpr (sub_ne_zero.mpr hd)
  have h2 := norm_pos_iff.mpr (sub_ne_zero.mpr hd')
  have hpow (b:ℝ) (hb:0<b) : Tendsto (fun a:ℝ=>b^(a-(N:ℝ))) (𝓝[>] 0)
      (𝓝 (b^(0-(N:ℝ)))) :=
    tendsto_const_nhds.rpow ((tendsto_id.mono_left nhdsWithin_le_nhds) |>.sub_const _) (Or.inl hb.ne')
  have ht' := (rieszConstant_div_alpha_tendsto hn).mul
    ((((hpow _ h1).sub (hpow _ h2)).const_mul (f (R x)-f x)).mul_const (patch c r y))
  have heq := hy'.2 _ (ht'.congr' (hs.mono fun a h => (patchRewrite h x y).symm))
  exact (mul_pos (div_pos one_pos (sphereCoefficient_pos hn))
    (patchGapPos he ht x y (hu hy) (indicator_of_mem hy _) hh hx.1 hx.2 hd hd' hN)).ne' heq
end TF45
end
end Prior45PlateauAsym

-- Adapted from Goldbach Proofs Tf045.Plateau (Apache-2.0).
section Prior45Plateau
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
end
end Prior45Plateau
