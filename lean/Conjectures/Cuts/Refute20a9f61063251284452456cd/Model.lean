import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.PJoint
import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.HarmonicLog

open MeasureTheory Real Set Metric
noncomputable section
namespace Shift20

open Shift18

theorem model_reg : ∃ R : ℝ, 0<R ∧ ∀ (G : ℂ → ℂ) (K : ℕ) (c y L : ℝ),
    (2*Real.pi ≤ |y|) → Real.log K/3 ≤ Real.log K-b y → 100 ≤ Real.log K → Real.log K ≤ L →
    Integrable (alog (model G K c y)) (law L) ∧
    (∀ σ ∈ seg, ∀ z ∈ D L, AnalyticAt ℂ (model G K c y σ) z ∧
      analyticOrderAt (model G K c y σ) z ≠ ⊤) ∧
    (∀ z ∈ D L, ‖proj (model G K c y) z‖ ≤ R) := by
  obtain ⟨R,hR,H⟩ := cos_uniform
  refine ⟨R,hR,?_⟩
  intro G K c y L hy hb hk hl
  have ht : 0 < L := by linarith
  have h₀ : 0 ≤ b y := by
    unfold b
    have h₁ : 1 ≤ |y / (2*Real.pi)| := by
      rw [abs_div, abs_of_pos (by positivity : 0 < 2*Real.pi)]
      exact (one_le_div (by positivity)).2 hy
    rw [← Real.log_abs]
    exact div_nonneg (Real.log_nonneg h₁) (by norm_num)
  have hp : 0 < Real.log K-b y := by linarith
  have h₁ : Real.log K-b y ≤ L := by linarith
  have hz (z : ℂ) (hd : z ∈ D L) : |(Real.log K-b y)*z.im| ≤ 5 := by
    rw [abs_mul,abs_of_pos hp]
    refine (mul_le_mul h₁ hd.2 (abs_nonneg _) ht.le).trans ?_
    rw [mul_div_cancel₀ _ ht.ne']
    norm_num
  have hc : ContinuousOn (Function.uncurry (model G K c y)) (seg ×ˢ D L) := by
    unfold Function.uncurry model cosPart
    fun_prop
  have hD : IsCompact (D L) := by
    have hd : IsClosed (D L) :=
      (isClosed_le Complex.continuous_re.abs continuous_const).inter
        (isClosed_le Complex.continuous_im.abs continuous_const)
    refine (isCompact_closedBall (0:ℂ) 9).of_isClosed_subset hd ?_
    intro z hz
    rw [mem_closedBall,dist_zero_right]
    have he : 2/L ≤ 2 := (div_le_iff₀ ht).mpr (by linarith)
    linarith [hz.1,hz.2,Complex.norm_le_abs_re_add_abs_im z]
  have hi : IntegrableOn (fun _ : ℂ => R) (D L) :=
    continuousOn_const.integrableOn_compact hD
  have hsec (z : ℂ) (hd : z ∈ D L) :
      IntegrableOn (fun t => alog (model G K c y) (t,z)) seg ∧
      (∫ t in seg, |alog (model G K c y) (t,z)|) ≤ R :=
    H _ _ _ (hz z hd)
  refine ⟨(joint hc hi hsec).1,fun _ _ z _ => Ideal.cos_reg hp z,?_⟩
  intro z hd
  have ij := hsec z hd
  unfold proj coefficient
  refine (norm_integral_le_of_norm_le ij.1.abs ?_).trans ij.2
  filter_upwards with t
  simp [e_norm,Real.norm_eq_abs]

end Shift20
