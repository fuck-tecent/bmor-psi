import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.Defs

open Set Filter Topology

namespace Shift18

-- The logarithm branch construction from Shift63.gamma_log.
open Complex in
theorem existsG : ∃ G, SM23.IsLogGamma G := by
  let U := {w : ℂ | 0 < w.re}
  have hn : (1/4:ℂ) ∈ U := by norm_num [U]
  have hu : IsOpen U := isOpen_lt continuous_const continuous_re
  have hc : Convex ℝ U := convex_halfSpace_gt Complex.reCLM.isLinear 0
  let := hc.contractibleSpace ⟨_,hn⟩
  have hs : IsSimplyConnected U := inferInstanceAs (SimplyConnectedSpace U)
  have hd (w : ℂ) (hw : w ∈ U) : DifferentiableAt ℂ Gamma w := by
    apply differentiableAt_Gamma
    intro n en
    have : 0 < w.re := hw
    rw [en] at this
    simp at this
    exact (not_lt_of_ge (Nat.cast_nonneg n : (0:ℝ) ≤ n)) this
  obtain ⟨g,hg,he⟩ := exists_continuousOn_eqOn_exp_comp hs hu
    (continuousOn_of_forall_continuousAt (fun w hw => (hd w hw).continuousAt))
    (by rintro ⟨w,hw,h⟩;exact Gamma_ne_zero_of_re_pos hw h)
  have hg' (w : ℂ) (hw : w ∈ U) : exp (g w) = Gamma w := he hw
  have hgD (w : ℂ) (hw : w ∈ U) : DifferentiableAt ℂ g w := by
    have hnz := Gamma_ne_zero_of_re_pos (show 0 < w.re from hw)
    have hq : Gamma w/Gamma w ∈ slitPlane := by rw [div_self hnz];exact one_mem_slitPlane
    have hdr := (((hd w hw).div_const (Gamma w)).clog hq).add_const (g w)
    apply hdr.congr_of_eventuallyEq
    have ht : Tendsto (fun z => (g z - g w).im) (𝓝 w) (𝓝 0) := by
      have hf : ContinuousAt (fun z => g z - g w) w :=
        (hg.continuousAt (hu.mem_nhds hw)).sub continuousAt_const
      simpa [Function.comp_def] using (Complex.continuous_im.continuousAt.comp hf).tendsto
    filter_upwards [hu.mem_nhds hw,ht (Ioo_mem_nhds (neg_lt_zero.mpr Real.pi_pos)
      Real.pi_pos)] with z hz hz'
    rw [← hg' z hz,← hg' w hw,← exp_sub,log_exp hz'.1 hz'.2.le,sub_add_cancel]
  let c := (Real.log ‖Gamma (1/4)‖:ℂ)
  have hc0 : exp c = Gamma (1/4) := by
    have hpos := Real.Gamma_pos_of_pos (show 0 < (1/4:ℝ) by norm_num)
    have heq : Gamma (1/4) = (Real.Gamma (1/4):ℂ) := by
      rw [← Gamma_ofReal];norm_num
    unfold c
    rw [← Complex.ofReal_exp,heq,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hpos,
      Real.exp_log hpos]
  refine ⟨fun w => g w - g (1/4) + c,by simp [c],fun w hw =>
    ⟨((hgD w hw).sub_const _).add_const _,?_⟩⟩
  rw [exp_add,exp_sub,hg' w hw,hg' _ hn,hc0,div_mul_cancel₀ _ (Gamma_ne_zero_of_re_pos hn)]

end Shift18
