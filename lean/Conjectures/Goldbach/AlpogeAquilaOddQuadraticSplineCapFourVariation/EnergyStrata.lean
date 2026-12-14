import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.FourEnergy
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.ProfileEnergy
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.OrderedIntegrals

noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace AquilaSpline
namespace Fit

theorem squareMass_budget {R c : ℝ} (hc : 0 < c) (hc' : c ≤ 1/1000) (hr : 499/500 ≤ R) (hR : R ≤ 1)
    {f : ℝ → ℝ} (hf : intervalTest f (R/2-width R) (R/2+width R)) :
    squareMass c R (3/4) f ≤ ENNReal.ofReal (coreConstant (3/4) c (R/2) *
      (fullSq (spectralValue c f)+localError c*fullSq f)) := by
  have hrs := width_range hr hR
  have hzero := hf.off (x := 0) (fun hh ↦ by linarith [hh.1,hrs.1,hrs.2.2.2])
  rw [squareMass_four_colors hc (by norm_num) (by norm_num) R hf.field hf.lp hzero]
  exact ENNReal.ofReal_le_ofReal (colored_le hc hc' hr hR hf)

def eventEstimate : Prop :=
  ∀ (m : ℕ) (c R : ℝ), 0 < c → c ≤ 1/1000 → 499/500 ≤ R → R ≤ 1 →
    eventSum m c R (R/2-width R) (R/2+width R) (4/3) ≤ ENNReal.ofReal (eventBound c R)

theorem floor_from_event (h : eventEstimate) : floorEstimate := by
  intro m R s F hr hR hs hs' hf href
  have hc := mul_pos eps_pos hs
  have hc' : eps*s ≤ 1/1000 := by
    have he := mul_le_mul_of_nonneg_left hs' eps_pos.le
    norm_num [eps] at he ⊢
    linarith
  exact stratum_reduce hs hr hR hf href (h m _ _ hc hc' hr hR) (squareMass_budget hc hc' hr hR hf)

end Fit
end AquilaSpline
