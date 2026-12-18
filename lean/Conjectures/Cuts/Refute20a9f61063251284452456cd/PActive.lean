import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.PUniform
import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.PBad
import Conjectures.Cuts.Refute20a9f61063251284452456cd.TriView
import Conjectures.Cuts.Refute20a9f61063251284452456cd.ActualReg
import Conjectures.Cuts.Refute20a9f61063251284452456cd.Model

open Filter MeasureTheory Set Metric
noncomputable section
namespace Shift20

open Shift18

set_option maxHeartbeats 1100000 in
theorem accurate (G : ℂ → ℂ) (hG : SM23.IsLogGamma G) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ K : ℕ in atTop, ∀ c y L : ℝ, base K+(49/10)*(K:ℝ) ≤ c → c ≤ base K+(247/50)*(K:ℝ) →
      -(624/100:ℝ)*(K:ℝ) ≤ y → y ≤ -(615/100:ℝ)*(K:ℝ) → Real.log K ≤ L → L ≤ 3*Real.log K →
      (∫ v in Icc (-2/L) (2/L), pressure K y v) ≤ (Real.log K)^4 →
      let f := active G K c y
      let g := model G K c y
      Integrable (alog f) (law L) ∧
      (∀ᵐ σ ∂volume.restrict seg, ∀ z ∈ D L,
        AnalyticAt ℂ (f σ) z ∧ analyticOrderAt (f σ) z ≠ ⊤) ∧
      (∫ p, |alog f p| ∂law L) ≤ δ ∧
      (∫ z in D L, ‖proj f z - proj g z‖) ≤ δ/L := by
  classical
  obtain ⟨R,hR,ε,he,hu⟩ := uniform_active (δ/112) (by positivity)
  obtain ⟨R',hR',hm⟩ := model_reg
  have ht := tri_view_scale G hG ε he
  have hsmall := strip_small (δ/(2*(R+R'))) (by positivity)
  have hlog := strip_log_small (δ/14) (by positivity)
  have hcast := tendsto_natCast_atTop_atTop (R := ℝ)
  have hlg := Real.tendsto_log_atTop.comp hcast
  filter_upwards [ht,actual_reg G hG,hsmall,hlog,
    hlg.eventually_ge_atTop 100,hlg.eventually_ge_atTop (R*112/δ),
    hcast.eventually_ge_atTop (100:ℝ)] with K htri hreg hs hw h100 hδK hdK
  intro c y L hc hc' hy hy' hL hL' hp f g
  change 100 ≤ Real.log K at h100
  change R*112/δ ≤ Real.log K at hδK
  have hlgK : 0 < Real.log K := by linarith
  have hl := hlgK.trans_le hL
  have hy₀ : 2*Real.pi ≤ |y| := by
    rw [abs_of_nonpos (by linarith)]
    linarith [Real.pi_lt_four]
  have hb : Real.log K/3 ≤ Real.log K-b y := by
    rw [← b_neg y]
    have h₁ : 0 < -y/(2*Real.pi) := div_pos (by linarith) (by positivity)
    have h₂ : -y/(2*Real.pi) ≤ K := by
      apply (div_le_iff₀ (by positivity)).2
      have hh := mul_le_mul_of_nonneg_right Real.pi_gt_d2.le (Nat.cast_nonneg K : 0 ≤ (K:ℝ))
      nlinarith only [hy,hh,show 0 ≤ (K:ℝ) from Nat.cast_nonneg K]
    unfold b
    linarith [Real.log_le_log h₁ h₂]
  obtain ⟨hmint,_,hmp⟩ := hm G K c y L hy₀ hb h100 hL
  obtain ⟨hcont,hord⟩ := hreg c y L hc hc' hL
  specialize htri c y hc hc' hy hy'
  have hsct (z : ℂ) (hz : z ∈ D L) := htri z hz.1
    (hz.2.trans (div_le_div_of_nonneg_left (by norm_num) hlgK hL))
  choose! A B C hABC using hsct
  let U (z : ℂ) := max (max ‖A z‖ ‖B z‖) ‖C z‖
  have hu' (z : ℂ) (hz : z ∈ D L) := hu G K c y z (A z) (B z) (C z)
    (hABC z hz).1 (hABC z hz).2.2.2.2.1 (hABC z hz).2.2.2.2.2.1
  obtain ⟨W,hwint,hwmaj,hwsmall⟩ := hw y L hL hL' hp U (by
    intro z hz
    obtain ⟨_,h₁,h₂,h₃,_⟩ := hABC z hz
    exact ⟨h₁,h₂,h₃⟩)
  have hr : R*112 ≤ δ*L := by
    rw [mul_comm δ]
    exact (div_le_iff₀ hδ).mp (hδK.trans hL)
  obtain ⟨hf,habs⟩ := joint_small (f := f) hl hr hcont hwint hwsmall (by
    intro z hz
    obtain ⟨_,hi,hb',_⟩ := hu' z hz
    exact ⟨hi,hb'.trans (by gcongr; exact hwmaj z hz)⟩)
  refine ⟨hf,?_,habs,?_⟩
  · have hz₀ : (0:ℂ) ∈ D L := by
      simp only [D,mem_setOf_eq,Complex.zero_re,Complex.zero_im,abs_zero]
      constructor <;> positivity
    filter_upwards [ae_restrict_mem (show MeasurableSet seg from measurableSet_Icc),
      (hu' 0 hz₀).1] with σ hσ hne
    exact hord σ hσ hne
  · let E := {z : ℂ | ‖F K (y+z)‖ ≤ (K:ℝ)^(-(1:ℝ)/5)}
    have hE : MeasurableSet E :=
      (isClosed_le ((F_cont K).comp (continuous_const.add continuous_id)).norm
        continuous_const).measurableSet
    refine bad_cap hl hδ hR hR' hE (hs y L hL hL' hp) hf hmint
      (fun z hz => (hu' z hz).2.2.2.1) hmp ?_
    intro z hz hne
    exact (hu' z hz).2.2.2.2 ((hABC z hz).2.2.2.2.2.2 (lt_of_not_ge hne))

end Shift20
