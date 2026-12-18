import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.PWeights

open Set Filter MeasureTheory

noncomputable section
namespace Shift18.Circle

theorem slide {L C r A : ℝ} {f : ℝ → ℂ → ℂ} (hL : 100 ≤ L)
    (hf : Integrable (alog f) (law L)) (_hC : 0 < C)
    (hj : ∀ σ ∈ seg, ∀ z : ℂ, ‖J L 0 r z‖ ≤ C*L^2 ∧
      ‖J L (σ/A) r z‖ ≤ C*L^2 ∧ ‖J L (σ/A) r z - J L 0 r z‖ ≤ C*L) :
    ‖(∫ p, e (4*p.1)*(alog f p:ℂ)*J L (p.1/A) r p.2 ∂law L) -
      (∫ p, e (4*p.1)*(alog f p:ℂ)*J L 0 r p.2 ∂law L)‖ ≤
    (∫ p, |alog f p| ∂law L)*(C*L) := by
  let E (p : ℝ × ℂ) := e (4*p.1)*(alog f p:ℂ)
  let J₀ (p : ℝ × ℂ) := J L 0 r p.2
  let J₁ (p : ℝ × ℂ) := J L (p.1/A) r p.2
  have hE : AEStronglyMeasurable E (law L) := by
    unfold E
    exact (e_cont.comp (continuous_const.mul continuous_fst)).aestronglyMeasurable.mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hf.aestronglyMeasurable)
  have hEn (p : ℝ × ℂ) : ‖E p‖ = |alog f p| := by
    simp only [E,norm_mul,e_norm,one_mul,Complex.norm_real,Real.norm_eq_abs]
  have h₀ : Continuous J₀ := continuous hL continuous_const r
  have h₁ : Continuous J₁ := continuous hL (continuous_id.div_const A) r
  have hs : ∀ᵐ p : ℝ × ℂ ∂law L, p.1 ∈ seg := by
    unfold law
    apply (Measure.quasiMeasurePreserving_fst (μ := volume.restrict seg)
      (ν := volume.restrict (D L))).ae
    exact ae_restrict_mem (s := seg) measurableSet_Icc
  have hb : Integrable (fun p => |alog f p|) (law L) := by simpa [Real.norm_eq_abs] using hf.norm
  have hprod {F : (ℝ × ℂ) → ℂ} (hF : Continuous F) (hB : ∀ p : ℝ × ℂ, p.1 ∈ seg → ‖F p‖ ≤ C*L^2) :
      Integrable (fun p => E p * F p) (law L) := by
    refine (hb.mul_const (C*L^2)).mono' (hE.mul hF.aestronglyMeasurable) ?_
    filter_upwards [hs] with p hp
    rw [norm_mul,hEn]
    exact mul_le_mul (le_rfl : |alog f p| ≤ |alog f p|) (hB p hp) (norm_nonneg _) (abs_nonneg _)
  have hf₀ := hprod h₀ (fun p hp => (hj p.1 hp p.2).1)
  have hf₁ := hprod h₁ (fun p hp => (hj p.1 hp p.2).2.1)
  change ‖(∫ p, E p*J₁ p ∂law L) - (∫ p, E p*J₀ p ∂law L)‖ ≤ _
  rw [← integral_sub hf₁ hf₀, ← integral_mul_const]
  refine norm_integral_le_of_norm_le (hb.mul_const (C*L)) ?_
  filter_upwards [hs] with p hp
  rw [← mul_sub,norm_mul,hEn]
  exact mul_le_mul_of_nonneg_left (hj p.1 hp p.2).2.2 (abs_nonneg _)

end Shift18.Circle
