import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.ProjectDefs
import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.Test
import Conjectures.TriangleLogSaving.SM12.JApproach
import Conjectures.TriangleLogSaving.SM12.JShift

open MeasureTheory Real Filter Set Mesh12.Jensen
open scoped Topology
noncomputable section
namespace Shift18
namespace Circle

def J (L h r : ℝ) (z : ℂ) :=
    (Real.circleAverage (w L h) z r - w L h z) / (mass r:ℂ)

theorem weightContinuous (L : ℝ) (hL : 100 ≤ L) :
    Continuous (fun p : ℝ × ℂ => w L p.1 p.2) := by
  have hw := (Mesh12.weight a 0 L a_pos (by linarith)).1
  have he (t : ℝ) (z : ℂ) : w L t z =
      Mesh12.w a 0 L (z+(t:ℂ)) * e (-(L*t)) := by
    simp only [w,Mesh12.w,e,Complex.add_re,Complex.ofReal_re,Complex.add_im,
      Complex.ofReal_im,add_zero,sub_zero,sub_neg_eq_add,mul_assoc,← Complex.exp_add]
    congr 2
    push_cast
    ring
  simp_rw [he]
  exact (hw.comp (by fun_prop)).mul (e_cont.comp (by fun_prop))

theorem continuous {L : ℝ} (hL : 100 ≤ L) {h : ℝ → ℝ} (hh : Continuous h) (r : ℝ) :
    Continuous (fun p : ℝ × ℂ => J L (h p.1) r p.2) := by
  let H (p : ℝ × ℂ) (t : ℝ) := w L (h p.1) (circleMap p.2 r t)
  have hw := weightContinuous L hL
  have hc : Continuous (Function.uncurry H) := by
    change Continuous ((fun p : ℝ × ℂ => w L p.1 p.2) ∘
      fun p : (ℝ × ℂ) × ℝ => (h p.1.1,circleMap p.1.2 r p.2))
    apply hw.comp
    unfold circleMap
    fun_prop
  have ht : Continuous (fun p => ∫ t in 0..(2*π), H p t) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hc continuous_const
  have hu := hw.comp (show Continuous (fun p : ℝ × ℂ => (h p.1,p.2)) by fun_prop)
  have out := ((ht.const_smul ((2*π)⁻¹)).sub hu).div_const (mass r:ℂ)
  simp only [J,Real.circleAverage_def]
  simpa only [Function.comp_def,Pi.sub_apply,Pi.smul_apply,H] using out

theorem limit {f : ℂ → ℂ} {L h : ℝ}
    (hD : IsCompact (D L)) (hw : Test (D L) (w L h))
    (hf : ∀ z ∈ D L, AnalyticAt ℂ f z ∧ analyticOrderAt f z ≠ ⊤)
    (hi : IntegrableOn (fun z => Real.log ‖f z‖) (D L)) :
    Tendsto (fun r => ∫ z in D L, (Real.log ‖f z‖:ℂ)*J L h r z)
      (𝓝[>] (0:ℝ)) (𝓝 (T L h f)) := by
  apply (approach hD hw hf).congr
  intro r
  let H := (D L).indicator (fun z => Real.log ‖f z‖)
  have he := (shift (w L h) hw.1 hw.2.1 H (hi.integrable_indicator hD.measurableSet) r).2
  rw [he, ← integral_div,← integral_indicator hD.measurableSet]
  apply integral_congr_ae
  apply ae_of_all
  intro z
  by_cases hz : z ∈ D L <;> simp [H,J,hz,mul_div_assoc]

theorem kernels : ∃ C : ℝ, 0<C ∧ ∀ L A : ℝ, 100 ≤ A → A ≤ L → L ≤ 3*A →
    IsCompact (D L) ∧ ∀ σ∈seg, Test (D L) (w L 0) ∧ Test (D L) (w L (σ/A)) ∧
    ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ z : ℂ,
    ‖J L 0 r z‖ ≤ C*L^2 ∧ ‖J L (σ/A) r z‖ ≤ C*L^2 ∧
    ‖J L (σ/A) r z - J L 0 r z‖ ≤ C*L := by
  obtain ⟨C,hC,h⟩ := test_scaled
  obtain ⟨b,hb,hm⟩ := mass_lower
  refine ⟨25*C/b,by positivity,?_⟩
  intro L A ha hl hu
  have hA : 0 < A := by linarith
  have hL : 0 < L := by linarith
  obtain ⟨hd,w₀,h₀,_⟩ := h L 0 (by linarith) (by norm_num)
  refine ⟨hd,?_⟩
  intro σ hs
  have hσ : |σ/A| ≤ 7/A := by
    rw [abs_of_nonneg (div_nonneg hs.1 hA.le)]
    exact div_le_div_of_nonneg_right (by linarith [hs.2,Real.pi_lt_d2]) hA.le
  obtain ⟨_,w₁,h₁,h₂⟩ := h L (σ/A) (by linarith)
    (hσ.trans ((div_le_iff₀ hA).mpr (by linarith)))
  refine ⟨w₀,w₁,?_⟩
  intro r hr hr1 z
  have hm' := hm r hr hr1
  have hm0 : 0 < mass r := lt_of_lt_of_le (by positivity) hm'
  have hdv {a : ℂ} {u : ℝ} (hu : 0 ≤ u) (h : ‖a‖ ≤ C*u*r^2) :
      ‖a/(mass r:ℂ)‖ ≤ C/b*u := by
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hm0,div_le_iff₀ hm0]
    refine h.trans ?_
    calc
      C*u*r^2 = C/b*u*(b*r^2) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hm' (by positivity)
  have hg : C/b*L^2 ≤ 25*C/b*L^2 := by
    gcongr
    linarith
  refine ⟨(hdv (sq_nonneg L) (second w₀.1 h₀ hr hr1 z)).trans hg,
    (hdv (sq_nonneg L) (second w₁.1 h₁ hr hr1 z)).trans hg,?_⟩
  have hs₂ := second (w₁.1.sub w₀.1) h₂ hr hr1 z
  rw [Real.circleAverage_sub (w₁.1.continuousOn.circleIntegrable hr.le)
    (w₀.1.continuousOn.circleIntegrable hr.le),Pi.sub_apply,sub_sub_sub_comm] at hs₂
  unfold J
  rw [← sub_div]
  refine (hdv (by positivity) hs₂).trans ?_
  have hg' : L*|σ/A| ≤ 21 := by
    have ht := (le_div_iff₀ hA).mp hσ
    nlinarith [mul_le_mul_of_nonneg_right hu (abs_nonneg (σ/A))]
  calc
    _ ≤ C/b*(25*L) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith [mul_le_mul_of_nonneg_left hg' hL.le]
    _ = _ := by ring

end Circle
end Shift18
