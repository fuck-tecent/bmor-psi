import Mathlib
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.KernelBounds
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.AffineContinuation
open scoped Topology Classical
open Complex Set Metric
open GouMainAnalytic GouKernelBounds GouAffineContinuation
namespace GouMainBound
noncomputable section

theorem height_pos (a b s t:ℂ) : 1≤height a b s t := by
  dsimp [height]
  linarith [abs_nonneg a.im,abs_nonneg b.im,abs_nonneg s.im,abs_nonneg t.im]

theorem arg_im (A c:ℝ) (z:ℂ) : (GouAffineContinuation.arg A c z).im=A+c*z.im := by
  simp [GouAffineContinuation.arg,Complex.mul_im]

theorem height_near (A B c d:ℝ) (hc:|c|≤1) (hd:|d|≤1) (s t w z:ℂ)
    (hwz:‖w-z‖≤1/2) :
    height (GouAffineContinuation.arg A c w) (GouAffineContinuation.arg B d w) s t ≤
      2*height (GouAffineContinuation.arg A c z) (GouAffineContinuation.arg B d z) s t := by
  have hi0 : |w.im-z.im|≤‖w-z‖ := by simpa only [Complex.sub_im] using Complex.abs_im_le_norm (w-z)
  have hi : |w.im-z.im|≤1/2 := hi0.trans hwz
  have ha : |A+c*w.im|≤|A+c*z.im|+1/2 := by
    have he : A+c*w.im=(A+c*z.im)+c*(w.im-z.im) := by ring
    rw [he]
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    have hh:=mul_le_mul hc hi (abs_nonneg _) (by norm_num : (0:ℝ)≤1)
    linarith
  have hb : |B+d*w.im|≤|B+d*z.im|+1/2 := by
    have he : B+d*w.im=(B+d*z.im)+d*(w.im-z.im) := by ring
    rw [he]
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    have hh:=mul_le_mul hd hi (abs_nonneg _) (by norm_num : (0:ℝ)≤1)
    linarith
  simp only [height,arg_im]
  linarith [abs_nonneg (A+c*z.im),abs_nonneg (B+d*z.im),abs_nonneg s.im,abs_nonneg t.im]

theorem numerator_at_pole (q:ℕ) [NeZero q] (A B c d:ℝ) (hc:|c|≤1)
    (hcd:c+d≠0) (s t:ℂ) :
    numerator q (GouAffineContinuation.arg A c (pole A B c d))
      (GouAffineContinuation.arg B d (pole A B c d)) s t=0 := by
  have he := arg_sum_identity A B c d hcd (pole A B c d)
  rw [sub_self,mul_zero] at he
  have hb : GouAffineContinuation.arg B d (pole A B c d)=1-GouAffineContinuation.arg A c (pole A B c d) := by
    linear_combination he
  rw [hb]
  have hr := arg_range A c hc (pole_mem A B c d)
  exact numerator_reflect q _ s t (by linarith) (by linarith)

theorem main_bound (hGRH:GouRatioBounds.GRH) (η:ℝ) (hη:0<η) :
    ∃ K:ℝ, 0<K ∧ ∀ (q:ℕ) [NeZero q], ∀ A B c d:ℝ,
      |c|≤1 → |d|≤1 → 1≤|c+d| → ∀ s t:ℂ, s.re=1/2+η → t.re=1/2+η →
      ∀ z:ℂ, z∈strip →
      ‖mainAlong q (GouAffineContinuation.arg A c) (GouAffineContinuation.arg B d) s t
        (pole A B c d) ((c+d:ℝ):ℂ) z‖ ≤
        K*(q:ℝ)^9*(height (GouAffineContinuation.arg A c z) (GouAffineContinuation.arg B d z) s t)^9 := by
  obtain ⟨K,hK,hN⟩ := numerator_bound hGRH η hη
  refine ⟨4096*K,by positivity,?_⟩
  intro q _ A B c d hc hd hcd s t hs ht z hz
  let p := pole A B c d
  let f := fun w:ℂ=>numerator q (GouAffineContinuation.arg A c w) (GouAffineContinuation.arg B d w) s t
  let W := height (GouAffineContinuation.arg A c z) (GouAffineContinuation.arg B d z) s t
  have hW : 1≤W := height_pos _ _ _ _
  have hcd0 : c+d≠0 := by intro he; rw [he,abs_zero] at hcd; linarith
  have hf0 : f p=0 := numerator_at_pole q A B c d hc hcd0 s t
  have hfn (w:ℂ) (hw:w∈strip) : ‖f w‖≤K*(q:ℝ)^9*(height (GouAffineContinuation.arg A c w) (GouAffineContinuation.arg B d w) s t)^9 :=
    hN q _ _ _ _ (arg_range A c hc hw).1.le (arg_range A c hc hw).2.le
      (arg_range B d hd hw).1.le (arg_range B d hd hw).2.le hs ht
  have hball : ball p (1/8) ⊆ strip := by
    intro w hw
    have hn : ‖w-p‖<1/8 := by simpa only [mem_ball,dist_eq_norm] using hw
    have hr := Complex.abs_re_le_norm (w-p)
    have hp : p.re=0 := pole_re A B c d
    simp only [Complex.sub_re,hp,sub_zero] at hr
    change |w.re|<1/4
    linarith
  have hds : ‖dslope f p z‖≤4096*K*(q:ℝ)^9*W^9 := by
    by_cases hnear : ‖z-p‖<1/16
    · have hdif : DifferentiableOn ℂ f (ball p (1/8)) :=
        (path_numerator_diff hGRH q A B c d hc hd s t (by rw [hs]; linarith) (by rw [ht]; linarith)).mono hball
      have hmaps : MapsTo f (ball p (1/8)) (closedBall (f p) (K*(q:ℝ)^9*(2*W)^9)) := by
        intro w hw
        rw [mem_closedBall,dist_eq_norm,hf0,sub_zero]
        apply (hfn w (hball hw)).trans
        have hn : ‖w-p‖<1/8 := by simpa only [mem_ball,dist_eq_norm] using hw
        have hwz : ‖w-z‖≤1/2 := by
          have hh:=norm_sub_le_norm_sub_add_norm_sub w p z
          rw [norm_sub_rev p z] at hh
          linarith
        have hh:=height_near A B c d hc hd s t w z hwz
        gcongr
        exact (height_pos _ _ _ _).trans' (by norm_num)
      have hzball : z∈ball p (1/8) := by rw [mem_ball,dist_eq_norm]; linarith
      have hh:=Complex.norm_dslope_le_div_of_mapsTo_ball hdif hmaps hzball
      apply hh.trans
      dsimp [W]
      ring_nf
      exact le_rfl
    · have hn : (1/16:ℝ)≤‖z-p‖ := le_of_not_gt hnear
      have hzp : z≠p := by intro he; rw [he,sub_self,norm_zero] at hn; norm_num at hn
      rw [dslope_of_ne f hzp,slope_def_field,hf0,sub_zero,norm_div]
      apply (div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hzp))).mpr
      calc
        _ ≤ K*(q:ℝ)^9*W^9 := hfn z hz
        _ ≤ (4096*K*(q:ℝ)^9*W^9)*‖z-p‖ := by
          have hp : 0≤K*(q:ℝ)^9*W^9 := by positivity
          nlinarith
  change ‖dslope f p z/((c+d:ℝ):ℂ)‖≤_
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs]
  apply (div_le_iff₀ (by linarith : 0 < |c+d|)).mpr
  exact hds.trans (le_mul_of_one_le_right (by positivity) hcd)

end
end GouMainBound
