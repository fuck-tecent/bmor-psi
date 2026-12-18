import Conjectures.TriangleLogSaving.SM12.JDefs
import Conjectures.TriangleLogSaving.SM12.JMass
import Conjectures.TriangleLogSaving.SM12.JShift

open Filter MeasureTheory Set Real
open scoped Topology

noncomputable section
namespace Mesh12.Jensen

def smooth (D : Set ℂ) (w f : ℂ → ℂ) (r : ℝ) : ℂ :=
  let g := D.indicator (fun z => Real.log ‖f z‖)
  (∫ z : ℂ, ((Real.circleAverage g z r - g z : ℝ):ℂ) * w z) / (mass r:ℂ)

private theorem bound_integral {w : ℂ → ℂ} (hw : Test (univ : Set ℂ) w)
    {C : ℝ} (_hC : 0 < C)
    (h : ∀ z u : ℂ, ‖u‖ ≤ 1 → ‖w (z+u)+w (z-u)-2*w z‖ ≤ C * ‖u‖^2)
    (F G : ℂ → ℝ) (hF : Integrable F) (hG : Integrable G)
    {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    ‖(∫ z : ℂ, ((Real.circleAverage F z r - F z : ℝ):ℂ) * w z) -
      (∫ z : ℂ, ((Real.circleAverage G z r - G z : ℝ):ℂ) * w z)‖ ≤
      (∫ z, |F z-G z|) * (C*r^2) := by
  rw [(shift w hw.1 hw.2.1 F hF r).2, (shift w hw.1 hw.2.1 G hG r).2,
    ← integral_sub (shift_int w hw.1 hw.2.1 F hF r) (shift_int w hw.1 hw.2.1 G hG r)]
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [← integral_mul_const]
  apply integral_mono_of_nonneg (ae_of_all _ (fun _ => norm_nonneg _))
    ((hF.sub hG).abs.mul_const (C*r^2))
  apply ae_of_all
  intro z
  dsimp only [Pi.sub_apply]
  rw [← sub_mul, ← Complex.ofReal_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (second hw.1 h hr hr1 z) (abs_nonneg _)

theorem compare {D : Set ℂ} (hD : IsCompact D) {w : ℂ → ℂ} (hw : Test D w) :
    ∃ B : ℝ, 0 < B ∧ ∀ f g : ℂ → ℂ,
      IntegrableOn (fun z => log ‖f z‖) D → IntegrableOn (fun z => log ‖g z‖) D →
      Tendsto (smooth D w f) (𝓝[>] 0) (𝓝 (trace D w f)) →
      Tendsto (smooth D w g) (𝓝[>] 0) (𝓝 (trace D w g)) →
      ‖trace D w f - trace D w g‖ ≤ B * cost D f g := by
  obtain ⟨b,hb,hb'⟩ := mass_lower
  obtain ⟨C,hC,h⟩ := hw.2.2.2
  refine ⟨C/b,by positivity,fun f g hf hg ht hu => ?_⟩
  let F := D.indicator (fun z => log ‖f z‖)
  let G := D.indicator (fun z => log ‖g z‖)
  have hF : Integrable F := hf.integrable_indicator hD.measurableSet
  have hG : Integrable G := hg.integrable_indicator hD.measurableSet
  have he : (∫ z, |F z-G z|) = cost D f g := by
    rw [cost,← integral_indicator hD.measurableSet]
    apply integral_congr_ae
    apply ae_of_all
    intro z
    by_cases hz : z ∈ D <;> simp [F,G,hz]
  have hp : 0 ≤ cost D f g := integral_nonneg (fun _ => abs_nonneg _)
  have hw' : Test univ w :=
    ⟨hw.1,hw.2.1,⟨1,one_pos,fun _ _ => subset_univ _⟩,⟨C,hC,h⟩⟩
  apply le_of_tendsto (ht.sub hu).norm
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with r hr
  have h₀ := hr.1
  have h₁ := hr.2.le
  have hm : 0 < mass r := (show 0 < b*r^2 by positivity).trans_le (hb' r h₀ h₁)
  have he' := bound_integral hw' hC h F G hF hG h₀ h₁
  rw [he] at he'
  dsimp only [smooth]
  rw [← sub_div,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hm,div_le_iff₀ hm]
  refine he'.trans ?_
  calc
    _ = C/b * cost D f g * (b*r^2) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (hb' r h₀ h₁) (by positivity)

end Mesh12.Jensen
