import Conjectures.Goldbach.KcTargetThm12Existence.Section17Box
import Conjectures.Goldbach.KcTargetThm12Existence.RoughWindow
import Conjectures.Goldbach.KcTargetThm12Existence.VLowerOfRh
import Conjectures.Goldbach.KcTargetThm12Existence.C7MinContrAt
import Conjectures.Goldbach.KcTargetThm12Existence.FixedKRectangular
import Conjectures.Goldbach.KcTargetThm12Existence.InteriorFullFromGrh
import Conjectures.Goldbach.KcTargetThm12Existence.V26Major
import Conjectures.Goldbach.KcTargetThm12Existence.V26MinorFiber
import Conjectures.Goldbach.KcTargetThm12Existence.V26MinorBad
import Conjectures.Goldbach.KcTargetThm12Existence.V26MinorTransfer

namespace KcSieveInterior

open KcThm26 KcThm26.MinRed

set_option maxHeartbeats 5000000 in
theorem frozen_checked (hGRH : Goldbach.GRH) (hRh : RiemannHypothesis)
    (h23 : CharacterEstimate23) (h25 : CharacterEstimate25) : FrozenExistence := by
  apply frozen_of_grh_and_interior_boxes hGRH hRh
  apply enhanced_eventualSevenBoxes
  intro hZF ε hε hε9
  let p := KCSevenEnhanced.parameters ε
  change FixedKRoughWindowBound p.theta p.zeta p.C p.E (7 ^ (6 : ℕ)) (ε / 2) 7
  obtain ⟨hC, hE, hθ, hθ2, hθζ, hζ, hι, hιρ, hρ, hF, hFt, _, hti, htρ⟩ :=
    KCSevenEnhanced.parameters_admissible ε hε hε9
  have hF0 : 0 < p.F := by
    change 3 < p.F at hF
    linarith
  have hF1 : p.F < p.iota * (7 : ℝ) / 2 := by
    change p.F < p.t at hFt
    change 2 * p.t < 7 * p.iota at hti
    linarith only [hFt, hti]
  have hF2 : p.F < p.iota * (7 : ℝ) - p.rho := by
    change p.F < p.t at hFt
    change p.t + p.rho < 7 * p.iota at htρ
    linarith only [hFt, htρ]
  let A₀ := p.F + 2
  have hA₀ : 0 < A₀ := by
    dsimp only [A₀]
    linarith
  have hAcc : p.E + 4 * p.C - 2 * p.zeta ≤ p.F := by
    unfold KCSevenEnhanced.Parameters.F
    linarith
  have hContr := minContrAt_strong (ζ := p.zeta) (k := 7) (by norm_num) hθ hθ2 hι hιρ hρ
    hF0 (by simpa only [Nat.cast_ofNat] using hF1) (by simpa only [Nat.cast_ofNat] using hF2)
    bump0 cutoff0 isBump_bump0 isCutoff_cutoff0
  have hMin := prop34_mass_of_split hθ hθ2 hθζ hζ hι hιρ hρ hC hE hF0 hAcc hA₀
    (by norm_num : 1 ≤ (7 : ℕ)) isBump_bump0 isCutoff_cutoff0
    (minBad_of_fiber fiberEqui) (minTransfer_of_fiber fiberEqui) hContr
  have hRect := fixedK_rectangular_of_blocks hZF hθ hθ2 hθζ hζ hC hE hA₀
    (by norm_num : 0 < (7 : ℝ) ^ (6 : ℕ)) (by positivity : 0 ≤ ε / 2)
    (by norm_num : 1 ≤ (7 : ℕ)) prop33 hMin (vLowerOfRh hRh)
  exact window_of_rectangular hZF hθ hθ2 hθζ hζ hC (by norm_num) hA₀ h23 h25 hRect (vLowerOfRh hRh)

end KcSieveInterior
