import Conjectures.Tfc.Tf052.Prior45Ball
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
