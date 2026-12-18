import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.ActualReg
import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.TriView
import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.PStable
import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.Model
import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.StripLog

open MeasureTheory Set Filter Metric
noncomputable section
namespace Shift18

theorem uniform_active (δ : ℝ) (hd : 0 < δ) : ∃ R : ℝ, 0<R ∧ ∃ ε : ℝ, 0<ε ∧
    ∀ (G : ℂ → ℂ) (K : ℕ) (c y : ℝ) (z A B C : ℂ),
    let m := max (max ‖A‖ ‖B‖) ‖C‖
    let f := active G K c y
    0 < m → AnalyticOnNhd ℂ (fun σ => actual G K c y σ z) (closedBall 0 40) →
    (∀ σ∈closedBall (0:ℂ) 40, ‖actual G K c y σ z-tri A B C σ‖≤ε*m) →
    (∀ᵐ σ ∂volume.restrict seg, f σ z ≠ 0) ∧
    IntegrableOn (fun σ => alog f (σ,z)) seg ∧
    (∫ σ in seg, |alog f (σ,z)|) ≤ R+7*|Real.log m| ∧
    ‖proj f z‖ ≤ R ∧
    ((∀ σ∈closedBall (0:ℂ) 40, ‖ideal G K c y σ z-tri A B C σ‖≤ε*m) →
      ‖proj f z-proj (model G K c y) z‖≤δ) := by
  obtain ⟨η,hη,hst⟩ := stable δ hd
  obtain ⟨R,hR,hu⟩ := log_uniform
  refine ⟨R,hR,min η (1/10),lt_min hη (by norm_num),?_⟩
  intro G K c y z A B C m f hm ha h₁
  obtain ⟨hn,hi,hb,hp⟩ := hu A B C (fun σ => actual G K c y σ z) hm ha (by
    intro σ hσ
    exact (h₁ σ hσ).trans ((mul_le_mul_of_nonneg_right (min_le_right η (1/10)) hm.le).trans_eq (by ring)))
  refine ⟨hn,hi,hb,hp,?_⟩
  have hh := mul_le_mul_of_nonneg_right (min_le_left η (1/10)) hm.le
  intro h₂
  exact hst G K c y z A B C hm ha (fun σ hσ => (h₁ σ hσ).trans hh)
    (fun σ hσ => (h₂ σ hσ).trans hh)

theorem joint_small {L R δ : ℝ} (hL : 0 < L) (hh : R*112 ≤ δ*L)
    {f : ℝ → ℂ → ℂ} {W : ℂ → ℝ} (hc : ContinuousOn (Function.uncurry f) (seg ×ˢ D L))
    (hi : IntegrableOn W (D L)) (hw : (∫ z in D L, W z) ≤ δ/14)
    (hl : ∀ z ∈ D L, IntegrableOn (fun σ => alog f (σ,z)) seg ∧
      (∫ σ in seg, |alog f (σ,z)|) ≤ R+7*W z) :
    Integrable (alog f) (law L) ∧ (∫ p, |alog f p| ∂law L) ≤ δ := by
  have hfin : volume (D L) ≠ ⊤ := by
    have hv := D_vol hL
    unfold Measure.real at hv
    intro h
    rw [h,ENNReal.toReal_top] at hv
    exact (by positivity : 0 < 56/L).ne hv
  have hR : IntegrableOn (fun _ : ℂ => R) (D L) := integrableOn_const hfin
  obtain ⟨hf,hb⟩ := joint hc (hR.add (hi.const_mul (7:ℝ))) hl
  refine ⟨hf,hb.trans ?_⟩
  change (∫ z in D L, R+7*W z) ≤ δ
  rw [integral_add hR (hi.const_mul (7:ℝ)),integral_const_mul,integral_const,
      Measure.real, Measure.restrict_apply_univ, ← Measure.real,D_vol hL,smul_eq_mul]
  have h : 56/L*R ≤ δ/2 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hL]
    linarith
  linarith

end Shift18
