import Conjectures.Tfc.Tf044.Prior041Midpoint
import Conjectures.Tfc.Tf000.ReflectionDirection
import Conjectures.Tfc.Tf042.Obstruction

-- Adapted from Goldbach Proofs Tf045.Ball (Apache-2.0).
section Prior45Ball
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
    exact Tf44Prior041.Height041.near_scale_general ht (ballTrial_zero_near_integrable hn)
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
end Prior45Ball

-- Adapted from Goldbach Proofs Tf045.PlateauBall (Apache-2.0).
section Prior45PlateauBall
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
end Prior45PlateauBall

-- Adapted from Goldbach Proofs Tf045.PlateauGeom (Apache-2.0).
section Prior45PlateauGeom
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
end Prior45PlateauGeom

-- Adapted from Goldbach Proofs Tf045.PlateauMoment (Apache-2.0).
section Prior45PlateauMoment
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
end Prior45PlateauMoment
