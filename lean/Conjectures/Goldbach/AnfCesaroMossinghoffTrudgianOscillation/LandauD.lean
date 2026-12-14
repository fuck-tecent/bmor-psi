import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.Landau
import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.Generate
import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.MellinD

/-! Applying Landau's theorem to the continued Mellin transform of D. -/

namespace CesOsc

theorem good01_D_of_lowerD {s : ℝ} (hs : s = 1 ∨ s = -1) (hl : lowerD s)
    (z : ℂ) (hz : 1 / 2 < z.re) : good01 D z :=
  good01_D_of_landau hs hl continuousOn_D mellDCont analyticAt_mellDCont_real
    good01_D mellDCont_eq_mell01_D hz

theorem analyticAt_mell01_D_of_lowerD {s : ℝ} (hs : s = 1 ∨ s = -1) (hl : lowerD s)
    {z : ℂ} (hz : 1 / 2 < z.re) : AnalyticAt ℂ (mell01 D) z :=
  analyticAt_mell01 continuousOn_D (good01_D_of_lowerD hs hl) hz

end CesOsc
