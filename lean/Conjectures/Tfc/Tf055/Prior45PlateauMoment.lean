import Conjectures.Tfc.Tf055.Prior041Midpoint
import Conjectures.Tfc.Tf000.ReflectionDirection
import Mathlib
import Conjectures.Tfc.Tf000
import Conjectures.Tfc.Tf039.AlphaZeroCorrelation
import Conjectures.Tfc.Tf039.AlphaZeroKernelConstants
import Conjectures.Tfc.Tf042.Obstruction

-- Adapted from Goldbach Proofs Conjectures.Tfc.Tf045.Ball (Apache-2.0).
section UnitConjecturesTfcTf045Ball
noncomputable section
open MeasureTheory TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open TfcTf000.HalfspacePolarization TfcTf000.ReflectionDirection
open scoped RealInnerProductSpace
namespace TF45
variable {N : ℕ}

def patch (x : Space N) (r : ℝ) : Profile N := (Metric.ball x r).indicator (fun _ => 1)

theorem patch_eq (x : Space N) (r : ℝ) :
    patch x r = TfcTf000.translate x (ballIndicator N r) := by
  funext y
  simp [patch,ballIndicator,TfcTf000.translate,Set.indicator,Metric.mem_ball,dist_eq_norm]

theorem patch_near (hn : 1≤N) (x : Space N) {r : ℝ} (hr : 0<r) :
    FiniteNearForm (patch x r) := by
  have ht : 0<r/unitRadius N := div_pos hr (unitRadius_pos N)
  have he : ballIndicator N r = P2Mass.amplitude 1
      (dilate (r/unitRadius N) (ballTrial N)) := by
    funext y
    have hy : ‖(r/unitRadius N)⁻¹ • y‖ < unitRadius N ↔ ‖y‖ < r := by
      rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr ht.le),inv_mul_lt_iff₀ ht,
        div_mul_cancel₀ _ (unitRadius_pos N).ne']
    simp only [P2Mass.amplitude,one_mul,dilate,ballTrial,ballIndicator,Set.indicator,
      Metric.mem_ball,dist_zero_right,hy]
  have hf : FiniteNearForm (ballIndicator N r) := by
    rw [he]
    exact Tf55Prior041.Height041.near_scale_general ht (ballTrial_zero_near_integrable hn)
      (ballIndicator_memLp N 2 _)
  have ht' : translationError (patch x r) = translationError (ballIndicator N r) := by
    funext z
    have h : patch x r - TfcTf000.translate z (patch x r) =
        TfcTf000.translate x (ballIndicator N r - TfcTf000.translate z (ballIndicator N r)) := by
      funext y
      simp only [patch_eq,TfcTf000.translate,Pi.sub_apply,sub_right_comm y z x]
    unfold translationError
    rw [h,massL2_translate]
  unfold FiniteNearForm nearIntegrand
  rw [ht']
  exact hf

theorem asym {f : Profile N} (h : ∃ F : ℝ → ℝ, ∀ᵐ y ∂volume, f y=F ‖y‖)
    (hm : (∫ y, |f y|^2) = 1) (e : Space N) (he : ‖e‖=1) (t : ℝ) (ht : 0<t) :
    ¬(∀ᵐ y ∂volume, f y=f (reflection e t y)) := by
  intro hs
  obtain ⟨F,hF⟩ := h
  have hi : Integrable (fun y => |f y|^2) volume := by
    by_contra hn
    rw [integral_undef hn] at hm
    exact zero_ne_one hm
  have hr : MeasurePreserving (reflection e 0) volume volume := reflection_measurePreserving e 0
  have pp : 0 < inner ℝ e ((2*(t-0)) • e) := by
    rw [real_inner_smul_right,real_inner_self_eq_norm_sq,he,sub_zero]
    positivity
  have hh := integral_zero_of_translation_invariance hi pp (by
    filter_upwards [hF,hr.quasiMeasurePreserving.ae hF,hr.quasiMeasurePreserving.ae hs]
      with y hy hy' hy''
    change f (reflection e 0 y) = F ‖reflection e 0 y‖ at hy'
    change f (reflection e 0 y) = f (reflection e t (reflection e 0 y)) at hy''
    change |f y|^2 = |f (y+(2*(t-0)) • e)|^2
    rw [← reflection_parallel_comp he,←hy'',hy,hy']
    simp [reflection])
  exact zero_ne_one (hh.symm.trans hm)
end TF45
end
end UnitConjecturesTfcTf045Ball

-- Adapted from Goldbach Proofs Conjectures.Tfc.Tf045.PlateauGap (Apache-2.0).
section UnitConjecturesTfcTf045PlateauGap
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
end UnitConjecturesTfcTf045PlateauGap

-- Adapted from Goldbach Proofs Conjectures.Tfc.Tf045.PlateauBall (Apache-2.0).
section UnitConjecturesTfcTf045PlateauBall
noncomputable section
open MeasureTheory TfcTf000 TfcTf000.HalfspacePolarization
open Tf042Selection.Selection033 Dot042
namespace TF45
variable {N : ℕ} {f : Profile N}
theorem patch_dom (hn : 1≤N) {m : ℝ} (x : TfcTf000.Space N) {r : ℝ} (hr : 0<r) :
    Domain m (patch x r) := by
  have ht (s) : MemLp (patch x r) s (lebesgue N) := by
    rw [patch_eq]
    exact memLp_translate (ballIndicator_memLp N s r) x
  exact ⟨ht _,ht _,patch_near hn x hr⟩

theorem patch_asym (_hn : 1≤N) {m : ℝ} (_hm : 1 < m) (_hu : m<2)
    (hf : maxer (offset N) m f) (e : TfcTf000.Space N) (he : ‖e‖=1) (t : ℝ) (ht : 0<t) :
    ¬(∀ᵐ y ∂volume, f y=f (reflection e t y)) := by
  obtain ⟨F,_,hF⟩ := hf.2.1
  exact asym ⟨F,hF⟩ hf.1.2.2.2 e he t ht
end TF45
end
end UnitConjecturesTfcTf045PlateauBall

-- Adapted from Goldbach Proofs Conjectures.Tfc.Tf045.PlateauGeom (Apache-2.0).
section UnitConjecturesTfcTf045PlateauGeom
noncomputable section
namespace TF45
open MeasureTheory Real TfcTf000 TfcTf000.AlphaZero Filter Set Topology
open TfcTf000.HalfspacePolarization
variable {N : ℕ} {m t : ℝ} {e : Space N} {f w : Profile N}


lemma patchGeom (hn:1≤N) {a b:ℝ} (ha:0≤a) (hab:a<b) :
    ∃ (e:Space N) (t:ℝ) (c:Space N) (r:ℝ), ‖e‖=1 ∧ 0<t ∧ 0<r ∧
      Metric.ball c r ⊆ side e t ∧
      ∀x∈Metric.ball c r,a≤‖x‖ ∧ ‖x‖≤b ∧ a≤‖reflection e t x‖ ∧ ‖reflection e t x‖≤b := by
  have : NeZero N := ⟨by omega⟩
  obtain ⟨e,he⟩:=exists_norm_eq (Space N) one_pos.le
  let t:=(a+b)/2
  let u:=(a+3*b)/4
  let r:=(b-a)/8
  have ht : 0<t := by unfold t;linarith
  have hu : 0<u := by unfold u;linarith
  have hr : 0<r := by unfold r;linarith
  let c := u • e
  have hc : ‖c‖=u := by rw [show c=u • e from rfl,norm_smul,he,Real.norm_of_nonneg hu.le,mul_one]
  have hce : inner ℝ e c =u := by
    rw [show c=u • e from rfl,real_inner_smul_right,real_inner_self_eq_norm_sq,he,one_pow,mul_one]
  have hc' : ‖reflection e t c‖ = 2*t-u := by
    rw [reflection_apply he,hce,show c=u • e from rfl,←sub_smul,norm_smul,he,mul_one,
      Real.norm_of_nonneg (by unfold t u;linarith)]
    ring
  have H (x:Space N) (hx:x∈Metric.ball c r) :
      |‖x‖-u|<r ∧ |‖reflection e t x‖-(2*t-u)|<r := by
    rw [Metric.mem_ball,dist_eq_norm] at hx
    exact ⟨by rw [←hc];exact (abs_norm_sub_norm_le _ _).trans_lt hx,
      by rw [←hc'];exact (abs_norm_sub_norm_le _ _).trans_lt (by rw [reflection_sub_norm]; exact hx)⟩
  refine ⟨e,t,c,r,he,ht,hr,?_,?_⟩
  · intro x hx
    have hi := real_inner_le_norm e (c-x)
    rw [inner_sub_right,hce,he,one_mul,norm_sub_rev] at hi
    rw [Metric.mem_ball,dist_eq_norm] at hx
    change t < inner ℝ e x
    unfold u at hi
    unfold r at hx
    unfold t;linarith
  intro x hx
  obtain ⟨h,k⟩:=H x hx
  rw [abs_lt] at h k
  unfold t u r at *
  constructor <;> [linarith; constructor <;> [linarith; constructor <;> linarith]]

lemma patchReflect (e c:Space N) (t r:ℝ) : patch c r ∘ reflection e t = patch (reflection e t c) r := by
  funext x
  have h := reflection_sub_norm e t x (reflection e t c)
  rw [reflection_involutive e t c] at h
  simp only [Function.comp_apply,patch,indicator,Metric.mem_ball,dist_eq_norm,h]

end TF45
end
end UnitConjecturesTfcTf045PlateauGeom

-- Adapted from Goldbach Proofs Conjectures.Tfc.Tf045.PlateauMoment (Apache-2.0).
section UnitConjecturesTfcTf045PlateauMoment
noncomputable section
namespace TF45
open MeasureTheory Real TfcTf000 TfcTf000.AlphaZero Filter Set Topology
open TfcTf000.HalfspacePolarization
variable {N : ℕ} {m t : ℝ} {e : Space N} {f w : Profile N}

theorem oneMoment (hn:1≤N) (hu:m<2) {h:Profile N}
    (hf:∃ S:Set (Space N), (∀ᵐ x ∂volume,x∈S) ∧ (∀ x∈S,0<f x) ∧
      ∀x∈S,∀ y∈S,‖x‖<‖y‖→f y<f x)
    (hrad:∃ F:ℝ→ℝ,∀ᵐ x ∂volume,f x=F ‖x‖)
    (h1:Integrable (fun x=>f x*h x)) (h2:Integrable (fun x=>f x^(m-1)*h x))
    (h3:(∫x,f x*h x)=0) (h4:(∫x,f x^(m-1)*h x)=0)
    (ho:∃ S:Set (Space N),(∀ᵐ x ∂volume,x∈S) ∧
      ∀ x∈S,∀ y∈S,‖x‖<‖y‖→h x<0→0<h y→False) : h =ᵐ[volume] 0 := by
  have : NeZero N := ⟨by omega⟩
  obtain ⟨S,hS,hp,hs⟩ := hf
  obtain ⟨T₀,hT₀,ht₀⟩ := ho
  obtain ⟨F,hF⟩:=hrad
  let T:=T₀ ∩ {x| f x=F ‖x‖}
  have hT: ∀ᵐ x, x∈T := hT₀.and hF
  have ht (x) (hx:x∈T) (y) (hy:y∈T) := ht₀ x hx.1 y hy.1
  by_contra he
  have P : ∃x∈S∩T,0<h x := by
    by_contra! ha
    have hh : (fun x=>f x*h x) ≤ᵐ[volume] 0 := by
      filter_upwards [hS,hT] with x hx hy
      exact mul_nonpos_of_nonneg_of_nonpos (hp x hx).le (ha x ⟨hx,hy⟩)
    have hz := (integral_eq_iff_of_ae_le h1 (integrable_zero _ _ _) hh).mp (by simpa using h3)
    apply he
    filter_upwards [hS,hz] with x hx hxx
    exact (mul_eq_zero.mp hxx).resolve_left (hp x hx).ne'
  have Q : ∃x∈S∩T,h x<0 := by
    by_contra! ha
    have hh : 0 ≤ᵐ[volume] (fun x=>f x*h x) := by
      filter_upwards [hS,hT] with x hx hy
      exact mul_nonneg (hp x hx).le (ha x ⟨hx,hy⟩)
    have hz := (integral_eq_zero_iff_of_nonneg_ae hh h1).mp h3
    apply he
    filter_upwards [hS,hz] with x hx hxx
    exact (mul_eq_zero.mp hxx).resolve_left (hp x hx).ne'
  let G (x:Space N):= f x^(m-2)
  let A := {a:ℝ | ∃x∈S∩T,0<h x ∧ a=G x}
  let c := sSup A
  obtain ⟨x₀,hx₀,h₀⟩:=P
  have hA : A.Nonempty := ⟨_,x₀,hx₀,h₀,rfl⟩
  have hd (x) (hx:x∈S) (y) (hy:y∈S) (hl:‖x‖<‖y‖) : G x<G y :=
    Real.rpow_lt_rpow_of_neg (hp y hy) (hs x hx y hy hl) (sub_neg.mpr hu)
  have H (y) (hy:y∈S∩T) (hny:h y<0) : G y ∈ upperBounds A := by
    rintro _ ⟨x,hx,hpx,rfl⟩
    have hneq : ‖x‖≠‖y‖ → G x ≤ G y := by
      intro hn
      exact (hd x hx.1 y hy.1 (lt_of_le_of_ne (le_of_not_gt
        (fun hxy => ht y hy.2 x hx.2 hxy hny hpx)) hn)).le
    by_cases hxy : ‖x‖ = ‖y‖
    · have H : f x=f y := (show f x=F ‖x‖ from hx.2.2).trans ((congrArg F hxy).trans (show f y=F ‖y‖ from hy.2.2).symm)
      exact le_of_eq (by unfold G;rw [H])
    exact hneq hxy
  obtain ⟨y₀,hy₀,hn₀⟩:=Q
  have hB : BddAbove A := ⟨_,H y₀ hy₀ hn₀⟩
  let D := fun x=>c*(f x*h x)-f x^(m-1)*h x
  have eq (x) (hx:x∈S) : D x=(c-G x)*(f x*h x) := by
    unfold D G
    rw [sub_mul,←mul_assoc (f x ^ (m-2)),←Real.rpow_add_one (hp x hx).ne',show m-2+1=m-1 by ring]
  have hD : 0 ≤ᵐ[volume] D := by
    filter_upwards [hS,hT] with x hx hy
    change 0 ≤ D x
    rw [eq x hx]
    rcases lt_trichotomy (h x) 0 with hl|hl|hl
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (csSup_le hA (H x ⟨hx,hy⟩ hl)))
        (mul_nonpos_of_nonneg_of_nonpos (hp x hx).le hl.le)
    · simp [hl]
    exact mul_nonneg (sub_nonneg.mpr (le_csSup hB ⟨x,⟨hx,hy⟩,hl,rfl⟩)) (mul_nonneg (hp x hx).le hl.le)
  have hz := (integral_eq_zero_iff_of_nonneg_ae hD ((h1.const_mul c).sub h2)).mp (by
    unfold D; rw [integral_sub (h1.const_mul c) h2,integral_const_mul,h3,h4,mul_zero,sub_zero])
  have hG : ∀ᵐ x ∂volume,h x≠0 → G x=c := by
    filter_upwards [hS,hz] with x hx hy hh
    exact (sub_eq_zero.mp ((mul_eq_zero.mp ((eq x hx).symm.trans hy)).resolve_right
      (mul_ne_zero (hp x hx).ne' hh))).symm
  obtain ⟨z,hz,hzz⟩ : ∃z∈S,G z=c := by
    by_contra! hh
    apply he
    filter_upwards [hS,hG] with x hx hy
    exact by_contra fun h => hh x hx (hy h)
  have hz' : ∀ᵐ x:Space N,‖x‖≠‖z‖ := by
    apply ae_iff.mpr
    simpa [Metric.sphere] using Measure.addHaar_sphere (volume:Measure (Space N)) (0:Space N) ‖z‖
  apply he
  filter_upwards [hS,hG,hz'] with x hx hy hh
  by_contra hh'
  have hc := (hy hh').trans hzz.symm
  rcases lt_or_gt_of_ne hh with hl|hl
  · exact (hd x hx z hz hl).ne hc
  exact (hd z hz x hx hl).ne hc.symm
end TF45
end
end UnitConjecturesTfcTf045PlateauMoment

-- Adapted from Goldbach Proofs Conjectures.Tfc.Tf045.PlateauAsym (Apache-2.0).
section UnitConjecturesTfcTf045PlateauAsym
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
end UnitConjecturesTfcTf045PlateauAsym
