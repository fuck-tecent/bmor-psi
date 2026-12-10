import Mathlib
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.Residual
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.LogDerivative
open scoped Topology Classical
open Complex Set Metric Filter
open GouMainAnalytic GouMainParity GouParityRecovery GouDoubleMellin GouReflectedKernel GouResidual GouLogDerivative
namespace GouResidualIdentification
noncomputable section

def reflectedPiece (q:ℕ) [NeZero q] (a b s t:ℂ) : ℂ :=
  signedH q a b*Z q (2-a-b)*B q (1-b) (1-a) s t

theorem reflected_curve_diff (hGRH:GouRatioBounds.GRH) (q:ℕ) [NeZero q]
    {η:ℝ} (hη:0<η) (hη1:η≤1/16) {U:Set ℂ} (hU:IsOpen U) {a b:ℂ→ℂ}
    (ha:DifferentiableOn ℂ a U) (hb:DifferentiableOn ℂ b U)
    (haR:∀z∈U,1/2+3*η/4≤(a z).re ∧ (a z).re≤1/2+5*η/4)
    (hbR:∀z∈U,1/2+3*η/4≤(b z).re ∧ (b z).re≤1/2+5*η/4)
    (s t:ℂ) (hs:s.re=1/2+η) (ht:t.re=1/2+η) :
    DifferentiableOn ℂ (fun z=>reflectedPiece q (a z) (b z) s t) U := by
  have hC:=coefficient_curve_diff q hη hη1 hU ha hb haR hbR s t hs ht
  have hA : DifferentiableOn ℂ (fun z=>GouReciprocalKernel.invZetaQ q (1-a z+s)) U := by
    intro z hz
    have hi:1/2<(1-a z+s).re := by
      simp only [Complex.add_re,Complex.sub_re,Complex.one_re,hs]
      linarith [(haR z hz).2]
    exact ((invZetaQ_analytic hGRH q _ hi).differentiableAt).comp_differentiableWithinAt z
      (((differentiableWithinAt_const (1:ℂ)).sub (ha z hz)).add_const s)
  have hB : DifferentiableOn ℂ (fun z=>GouReciprocalKernel.invZetaQ q (1-b z+t)) U := by
    intro z hz
    have hi:1/2<(1-b z+t).re := by
      simp only [Complex.add_re,Complex.sub_re,Complex.one_re,ht]
      linarith [(hbR z hz).2]
    exact ((invZetaQ_analytic hGRH q _ hi).differentiableAt).comp_differentiableWithinAt z
      (((differentiableWithinAt_const (1:ℂ)).sub (hb z hz)).add_const t)
  apply ((hC.mul hB).mul hA).congr
  intro z hz
  dsimp only [Pi.mul_apply]
  unfold reflectedPiece coefficient B
  ring

theorem mixed_identity (hGRH:GouRatioBounds.GRH) (q:ℕ) [NeZero q] (hq:1<q)
    {η:ℝ} (hη:0<η) (hη1:η≤1/16) (s t:ℂ) (hs:s.re=1/2+η) (ht:t.re=1/2+η) :
    mixedResidual q s t=doubleMellin s t*(logRatioSum q s t-signedH q s t*kernel q s t) := by
  have hh := ((parity_mixed_hasDerivAt q hq s t).sub
    (reflected_mixed_hasDerivAt q hη hη1 s t hs ht)).const_mul (doubleMellin s t)
  have heq : (fun v:ℂ=>deriv (fun u:ℂ=>residual q (s+u) (t+v) s t) 0)=ᶠ[𝓝 0]
      (fun v:ℂ=>doubleMellin s t*(deriv (fun u:ℂ=>parityRatio q (s+u) (t+v) s t) 0-
        deriv (fun u:ℂ=>reflectedPiece q (s+u) (t+v) s t) 0)) := by
    filter_upwards [ball_mem_nhds (0:ℂ) (show 0<η/4 by positivity)] with v hv
    have hvn:‖v‖≤η/4 := (by simpa only [mem_ball,dist_zero_right] using hv : ‖v‖<η/4).le
    have heqU : (fun u:ℂ=>residual q (s+u) (t+v) s t)=ᶠ[𝓝 0]
        (fun u:ℂ=>doubleMellin s t*(parityRatio q (s+u) (t+v) s t-reflectedPiece q (s+u) (t+v) s t)) := by
      filter_upwards [ball_mem_nhds (0:ℂ) (show 0<η/4 by positivity)] with u hu
      have hun:‖u‖≤η/4 := (by simpa only [mem_ball,dist_zero_right] using hu : ‖u‖<η/4).le
      have hsu:=GouDiskBounds.shift_geometry hη hη1 hs hun
      have htv:=GouDiskBounds.shift_geometry hη hη1 ht hvn
      exact residual_eq q hq (s+u) (t+v) s t
        (by linarith [hsu.1.1]) (by linarith [hsu.1.2])
        (by linarith [htv.1.1]) (by linarith [htv.1.2])
        (by linarith [hsu.2.1.1,htv.2.1.1]) (by linarith [hsu.2.1.2,htv.2.1.2])
    rw [heqU.deriv_eq]
    have hp : DifferentiableAt ℂ (fun u:ℂ=>parityRatio q (s+u) (t+v) s t) 0 :=
      (parity_curve_diff q hq (U:=univ) ((differentiableOn_const s).add differentiableOn_id)
        (differentiableOn_const (t+v)) s t).differentiableAt (by simp)
    have hr : DifferentiableAt ℂ (fun u:ℂ=>reflectedPiece q (s+u) (t+v) s t) 0 := by
      have hd : DifferentiableOn ℂ (fun u:ℂ=>reflectedPiece q (s+u) (t+v) s t) (ball 0 (η/4)) := by
        apply reflected_curve_diff hGRH q hη hη1 isOpen_ball
          ((differentiableOn_const s).add differentiableOn_id) (differentiableOn_const (t+v))
        · intro u hu
          exact (GouDiskBounds.shift_geometry hη hη1 hs (by simpa only [mem_ball,dist_zero_right] using hu : ‖u‖<η/4).le).2.1
        · intro u hu
          exact (GouDiskBounds.shift_geometry hη hη1 ht hvn).2.1
        · exact hs
        · exact ht
      exact hd.differentiableAt (ball_mem_nhds _ (by positivity))
    exact ((hp.hasDerivAt.sub hr.hasDerivAt).const_mul _).deriv
  have hg := hh.congr_of_eventuallyEq heq
  exact hg.deriv


theorem weighted_log_error_from_RC (hGRH:GouRatioBounds.GRH) {ω:ℝ} (hω:ω≤1/2) (hRC:GouRatiosInput.RC ω) :
    ∃ η₁:ℝ, 0<η₁ ∧ ∀ η:ℝ, 0<η → η<η₁ → ∀ ε:ℝ, 0<ε →
    ∃ C:ℝ, 0<C ∧ ∀ (q:ℕ) [NeZero q], 3≤q → ∀ s t:ℂ,
      s.re=1/2+η → t.re=1/2+η → |s.im|≤5*Real.log (2*(q:ℝ)) → |t.im|≤5*Real.log (2*(q:ℝ)) →
      ‖doubleMellin s t*(logRatioSum q s t-signedH q s t*kernel q s t)‖≤
        C*(q:ℝ)^(1-ω+105*η+ε)*(1+|s.im|)^3*(1+|t.im|)^3 := by
  obtain ⟨η₁,hη₁,hh⟩:=GouResidual.mixed_from_RC hGRH hω hRC
  refine ⟨min η₁ (1/16),lt_min hη₁ (by norm_num),?_⟩
  intro η hη hη1 ε hε
  obtain ⟨C,hC,hbound⟩:=hh η hη (lt_of_lt_of_le hη1 (min_le_left _ _)) ε hε
  refine ⟨C,hC,?_⟩
  intro q _ hq s t hs ht hS hT
  rw [← mixed_identity hGRH q (by omega) hη (lt_of_lt_of_le hη1 (min_le_right _ _)).le s t hs ht]
  exact hbound q hq s t hs ht hS hT

end
end GouResidualIdentification
