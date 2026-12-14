import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.ErrorBudget
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.Physical

noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace AquilaSpline
namespace Fit

def coloredTerm (R c : ℝ) (f : ℝ → ℝ) :=
  signedDouble (qDensity c (3/4)) (withAtoms R (hardDensity c (3/4)) f) +
    ∫ x in Ioo 0 R, qDensity c (3/4) x*qDensity c (3/4) (R-x)*(f x*f (R-x))

theorem colored_le {R c : ℝ} (hc : 0 < c) (hc' : c ≤ 1/1000) (hR : 499/500 ≤ R) (hR' : R ≤ 1)
    {f : ℝ → ℝ} (hf : intervalTest f (R/2-width R) (R/2+width R)) :
    coloredTerm R c f ≤ coreConstant (3/4) c (R/2)*(fullSq (spectralValue c f)+localError c*fullSq f) := by
  let z := R/2
  let w := width R
  obtain ⟨hz₀,hz₁,hw₀,hw₁⟩ := width_range hR hR'
  have hz : 0 < z := by dsimp only [z]; linarith
  have hw : 0 ≤ w := hw₀
  have hL : 137/500 ≤ z-11/50-w := by dsimp only [z,w]; linarith
  have hE (m : ℝ) (hm : 0 ≤ m) (hm' : m ≤ 11/50) :
      coreError (3/4) c z w (11/50) m ≤ 1/2500+(17/2)*c+(8/5)*m := by
    apply max_le
    · exact (near_lower_linear hc.le hc' hL).trans (by linarith only [hm])
    · exact near_upper_linear hc.le hc' hz₀ hm hm' hw hw₁
  have h := energy_localized (c := c) (T := 11/50) hc hz hw (by linarith) (by dsimp only [w]; linarith)
    (show 0 ≤ 13*c^(3/4:ℝ) by positivity) (fun x hx ↦ far_q_bound hc hc' hw₁ hx.le) hf
    (show (0:ℝ) ≤ 1/2500+(17/2)*c by positivity) (by norm_num) hE
  have ht := remainder_budget hc hc' hz hz₁ hw hw₁
  have he := h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right ht (fullSq_nonneg f)))
  rw [show 2*z = R by dsimp [z]; ring] at he
  change coloredTerm R c f ≤ _
  apply he.trans_eq
  ring

end Fit
end AquilaSpline
