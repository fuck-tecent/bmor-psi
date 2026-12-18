import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.SigmaKernel

noncomputable section
open Metric Set Filter MeasureTheory Real Topology
namespace Shift18.Sig

def U := 3 * Real.exp 40 + 1

theorem U_one : 1 ≤ U := by
  unfold U
  linarith [Real.exp_pos 40]

structure Good (f : ℂ → ℂ) (m : ℝ) (z : ℂ) : Prop where
  pos : 0 < m
  diff : DifferentiableOn ℂ f disk
  bound : ∀ x ∈ disk, ‖f x‖ ≤ U*m
  center : ‖z‖ ≤ 4
  large : m/2 ≤ ‖f z‖

theorem Good.at_z {f m z} (hf : Good f m z) : ‖f z‖ ≤ U*m :=
  hf.bound z (by
    rw [disk, mem_closedBall,dist_zero_right]
    exact hf.center.trans (by norm_num))

theorem Good.W_le {f m z} (hf : Good f m z) {x : ℝ} (hx : x ∈ seg)
    (h : 0 < ‖f x‖) : W f m x ≤ U := by
  unfold W
  rw [←Real.log_div h.ne' hf.pos.ne']
  have hm := hf.pos
  have hb := (div_le_iff₀ hm).mpr (hf.bound x (in_disk hx))
  linarith [Real.log_le_sub_one_of_pos (div_pos h hm)]

def cut (f : ℂ → ℂ) (a : ℝ) : ℂ → ℂ := fun w => 15 * dslope f a w

theorem cut_dist (f : ℂ → ℂ) (a : ℝ) (w : ℂ) :
    ‖w-(a:ℂ)‖ * ‖cut f a w‖ = 15 * ‖f w-f a‖ := by
  have he : (w-(a:ℂ))*cut f a w = (15:ℂ)*(f w-f a) := by
    rw [←sub_smul_dslope f (a:ℂ) w,smul_eq_mul]
    unfold cut
    ring
  rw [←norm_mul,he,norm_mul]
  norm_num

lemma cut_small {f m z} (hf : Good f m z) {a : ℝ} (ha : a ∈ seg) :
    DifferentiableOn ℂ (cut f a) disk ∧ ∀ w ∈ disk, ‖cut f a w‖ ≤ U*m := by
  have hd : disk ∈ 𝓝 (a:ℂ) := by
    apply closedBall_mem_nhds_of_mem
    rw [mem_ball,dist_zero_right]
    exact lt_of_le_of_lt (in_seg ha) (by norm_num)
  have hg : DifferentiableOn ℂ (cut f a) disk :=
    ((Complex.differentiableOn_dslope hd).mpr hf.diff).const_mul _
  refine ⟨hg,?_⟩
  intro w hw
  refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    (hg.diffContOnCl_ball (c := 0) (R := 40) subset_rfl) ?_ ?_
  · intro b hb
    rw [frontier_ball _ (by norm_num)] at hb
    have hu := hf.bound b (sphere_subset_closedBall hb)
    rw [mem_sphere,dist_zero_right] at hb
    have h1 : 33 ≤ ‖b-(a:ℂ)‖ := by
      linarith [norm_sub_norm_le b (a:ℂ),in_seg ha]
    have h2 : ‖b-(a:ℂ)‖ * ‖cut f a b‖ ≤ 15 * (U*m+U*m) := by
      rw [cut_dist]
      exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
        (add_le_add hu (hf.bound _ (in_disk ha)))) (by norm_num)
    linarith [mul_le_mul_of_nonneg_right h1 (norm_nonneg (cut f a b)),norm_nonneg (f b)]
  · rwa [closure_ball _ (by norm_num)]

theorem cut_step {f m z} (hf : Good f m z) {a : ℝ} (ha : a ∈ seg)
    (ha' : ‖f a‖ ≤ m/20) :
    Good (cut f a) m z ∧ (6/5:ℝ) * ‖f z‖ ≤ ‖cut f a z‖ := by
  obtain ⟨hd,hb⟩ := cut_small hf ha
  have h1 : ‖z-(a:ℂ)‖ ≤ 11 :=
    (norm_sub_le _ _).trans (by linarith [hf.center,in_seg ha])
  have h2 := mul_le_mul_of_nonneg_right h1 (norm_nonneg (cut f a z))
  rw [cut_dist] at h2
  have h3 : (6/5:ℝ) * ‖f z‖ ≤ ‖cut f a z‖ := by
    linarith [norm_sub_norm_le (f z) (f a),hf.large,norm_nonneg (f z)]
  exact ⟨⟨hf.pos,hd,hb,hf.center,by linarith [hf.large,hf.pos]⟩,h3⟩

theorem real_min {f m z} (hf : Good f m z) :
    ∃ a ∈ seg, ∀ x ∈ seg, ‖f a‖ ≤ ‖f x‖ := by
  have h : ContinuousOn (fun t : ℝ => ‖f t‖) seg :=
    (hf.diff.continuousOn.comp Complex.continuous_ofReal.continuousOn (fun _ hx => in_disk hx)).norm
  obtain ⟨a,ha,hlo⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (by positivity : (0:ℝ) ≤ 2*Real.pi)) h
  exact ⟨a,ha,fun x hx => hlo hx⟩

theorem cut_lower {f m z} (_hf : Good f m z) {a x : ℝ} (h : ‖f a‖ ≤ ‖f x‖)
    (hx : x ≠ a) (hg : 0 < ‖cut f a x‖) :
    0 < ‖f x‖ ∧ W (cut f a) m x + Real.log |x-a| - Real.log 30 ≤ W f m x := by
  have hd : 0 < |x-a| := abs_pos.mpr (sub_ne_zero.mpr hx)
  have hq : |x-a| * ‖cut f a x‖ ≤ 30 * ‖f x‖ := by
    have e := cut_dist f a x
    rw [←Complex.ofReal_sub, Complex.norm_real,Real.norm_eq_abs] at e
    linarith [norm_sub_le (f x) (f a)]
  have hp : 0 < ‖f x‖ := by linarith [mul_pos hd hg]
  refine ⟨hp,?_⟩
  have ht := Real.log_le_log (mul_pos hd hg) hq
  rw [Real.log_mul hd.ne' hg.ne', Real.log_mul (by norm_num) hp.ne'] at ht
  unfold W
  linarith

end Shift18.Sig
