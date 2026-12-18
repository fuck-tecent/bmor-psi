import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.PWeights

open MeasureTheory Real Filter Set Mesh12.Jensen
open scoped Topology
noncomputable section
namespace Shift18.Circle

def row (f : ℝ → ℂ → ℂ) (h : ℝ → ℝ) (L r : ℝ) (σ : ℝ) :=
  ∫ z in D L, (alog f (σ,z):ℂ) * J L (h σ) r z

def jointVal (f : ℝ → ℂ → ℂ) (h : ℝ → ℝ) (L r : ℝ) (p : ℝ × ℂ) :=
  e (4*p.1) * (alog f p:ℂ) * J L (h p.1) r p.2

private lemma row_meas {L : ℝ} (hL : 100 ≤ L) {f : ℝ → ℂ → ℂ}
    (hf : Integrable (alog f) (law L)) {h : ℝ → ℝ} (hh : Continuous h) (r : ℝ) :
    AEStronglyMeasurable (row f h L r) (volume.restrict seg) := by
  have hi := Complex.continuous_ofReal.comp_aestronglyMeasurable hf.aestronglyMeasurable
  exact (hi.mul (continuous hL hh r).aestronglyMeasurable).integral_prod_right'

private lemma row_int {L C r : ℝ} (hL : 100 ≤ L) {f : ℝ → ℂ → ℂ}
    (hf : Integrable (alog f) (law L)) {h : ℝ → ℝ} (hh : Continuous h)
    (hj : ∀ σ∈seg, ∀ z:ℂ, ‖J L (h σ) r z‖ ≤ C*L^2) :
    Integrable (jointVal f h L r) (law L) := by
  have he : Continuous (fun p : ℝ × ℂ => e (4*p.1)) := e_cont.comp (by fun_prop)
  have hi := Complex.continuous_ofReal.comp_aestronglyMeasurable hf.aestronglyMeasurable
  refine (hf.norm.mul_const (C*L^2)).mono'
    ((he.aestronglyMeasurable.mul hi).mul (continuous hL hh r).aestronglyMeasurable) ?_
  have hs : MeasurableSet seg := measurableSet_Icc
  have hmem : ∀ᵐ p ∂law L, p.1 ∈ seg := by
    unfold law
    rw [Measure.prod_restrict]
    have hd : MeasurableSet (D L) :=
      ((isClosed_le Complex.continuous_re.abs continuous_const).inter
        (isClosed_le Complex.continuous_im.abs continuous_const)).measurableSet
    exact (ae_restrict_mem (hs.prod hd)).mono (fun _ hp => hp.1)
  filter_upwards [hmem] with p hp
  simp only [jointVal,norm_mul,e_norm,one_mul,Complex.norm_real]
  exact mul_le_mul_of_nonneg_left (hj _ hp _) (norm_nonneg _)

theorem limit_joint {L C : ℝ} {f : ℝ → ℂ → ℂ} {h : ℝ → ℝ}
    (hL : 100 ≤ L) (hc : IsCompact (D L)) (hh : Continuous h)
    (hf : Integrable (alog f) (law L))
    (ha : ∀ᵐ σ ∂volume.restrict seg, ∀ z∈D L, AnalyticAt ℂ (f σ) z ∧
      analyticOrderAt (f σ) z ≠ ⊤)
    (hw : ∀ σ∈seg, Test (D L) (w L (h σ)))
    (hj : ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ σ∈seg, ∀ z:ℂ, ‖J L (h σ) r z‖ ≤ C*L^2) :
    IntegrableOn (fun σ => T L (h σ) (f σ)) seg ∧
      Tendsto (fun r => ∫ p, jointVal f h L r p ∂law L)
        (𝓝[>] (0:ℝ)) (𝓝 (trCoeff f L h)) := by
  let μ := volume.restrict seg
  let ν := volume.restrict (D L)
  let X := fun σ => T L (h σ) (f σ)
  let B := fun σ => (∫ z, ‖alog f (σ,z)‖ ∂ν) * (C*L^2)
  have hi : Integrable (alog f) (μ.prod ν) := hf
  have hb : Integrable B μ := hi.integral_norm_prod_left.mul_const _
  have hs : ∀ᵐ σ ∂μ, σ ∈ seg := ae_restrict_mem measurableSet_Icc
  have hm : ∀ᵐ σ ∂μ, Tendsto (fun r => row f h L r σ) (𝓝[>] 0) (𝓝 (X σ)) := by
    filter_upwards [hi.prod_right_ae,ha,hs] with σ hiσ haσ hσ
    exact limit hc (hw σ hσ) haσ hiσ
  have hu (r : ℝ) (hr : r∈Ioo (0:ℝ) 1) (σ : ℝ) (hσ : σ∈seg)
      (hiσ : Integrable (fun z => alog f (σ,z)) ν) :
      ‖row f h L r σ‖ ≤ B σ := by
    refine (norm_integral_le_integral_norm _).trans ?_
    dsimp [B]
    rw [← integral_mul_const]
    apply integral_mono_of_nonneg (ae_of_all _ (fun _ => norm_nonneg _)) (hiσ.norm.mul_const _)
    refine ae_of_all _ fun z => ?_
    simp only [norm_mul,Complex.norm_real]
    exact mul_le_mul_of_nonneg_left (hj r hr.1 hr.2.le σ hσ z) (norm_nonneg _)
  have hr : Ioo (0:ℝ) 1 ∈ 𝓝[>] 0 := Ioo_mem_nhdsGT one_pos
  have hme : AEStronglyMeasurable X μ :=
    aestronglyMeasurable_of_tendsto_ae (𝓝[>] 0) (row_meas hL hf hh) hm
  refine ⟨hb.mono' hme ?_,?_⟩
  · filter_upwards [hm,hi.prod_right_ae,hs] with σ hmσ hiσ hσ
    apply le_of_tendsto hmσ.norm
    filter_upwards [hr] with r hr'
    exact hu r hr' σ hσ hiσ
  have he : Continuous (fun t : ℝ => e (4*t)) := e_cont.comp (by fun_prop)
  have ht : Tendsto (fun r : ℝ => ∫ σ, e (4*σ)*row f h L r σ ∂μ)
      (𝓝[>] 0) (𝓝 (trCoeff f L h)) := by
    refine tendsto_integral_filter_of_dominated_convergence B ?_ ?_ hb ?_
    · exact Eventually.of_forall fun r => he.aestronglyMeasurable.mul (row_meas hL hf hh r)
    · filter_upwards [hr] with r hr'
      filter_upwards [hi.prod_right_ae,hs] with σ hiσ hσ
      rw [norm_mul,e_norm,one_mul]
      exact hu r hr' σ hσ hiσ
    · filter_upwards [hm] with σ hmσ
      exact tendsto_const_nhds.mul hmσ
  refine ht.congr' ?_
  filter_upwards [hr] with r hr'
  have hp := row_int hL hf hh (hj r hr'.1 hr'.2.le)
  rw [law, integral_prod _ hp]
  apply integral_congr_ae
  refine ae_of_all _ fun σ => ?_
  simp only [row,jointVal,mul_assoc,integral_const_mul]
end Shift18.Circle
