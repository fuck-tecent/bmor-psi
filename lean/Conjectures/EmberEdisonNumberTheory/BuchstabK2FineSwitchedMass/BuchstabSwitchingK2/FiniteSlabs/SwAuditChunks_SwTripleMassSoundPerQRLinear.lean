import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedMass.BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks_SwTripleMassSoundPerQR

/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) Visio-Vanitas (Buchstab Switching).
https://github.com/Visio-Vanitas/buchstab-switching
Source BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwTripleMassSoundPerQRLinear (9cd39507d69a9b9029674950f834f6fdfc7be926).
Adapted for Goldbach Proofs.
-/

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs
open scoped BigOperators
noncomputable section

theorem linearProfilePerQR_valid (hGRH : CitedPremises.UpstreamGRHPremise)
    {N fQ fR yf yfR : ℕ} {bQ yQ : RatQ} {M : ℝ} (hM : 0 < M) (hf : 0 < fQ) (hr : 0 < fR)
    (hyQ : (yf : ℝ)/fQ = yQ.val) (hyR : (yfR : ℝ)/fR = yQ.val) (hy8 : 8 ≤ yQ.val) :
    ProfilePerQRValid N fQ fR yf yfR true bQ yQ M
      (linearProfilePerQR M (profileSharpPrimes N yQ.val)) := by
  let P := profileSharpPrimes N yQ.val
  let F := linearProfilePerQR M P
  have Hn : ∀ q r, 0 ≤ F q r := linearProfilePerQR_nonneg M P
  have Hs : ∀ {q r : ℕ}, 0 < q → 0 < r → M < (q:ℝ)*r*r → F q r = 0 := fun hq hr => linearProfilePerQR_support hq hr
  have Ha : ∀ {q r : ℕ} {rLo : ℝ}, 0 < q → 0 < r → 8 ≤ rLo → Real.exp rLo < (r:ℝ) →
      (q:ℝ)*r*r ≤ M → let t := Real.log (M/((q:ℝ)*r))
      F q r ≤ klExact t - Real.exp (-(2*(t-rLo)))*normPrimePowerReal 1 rLo := by
    intro q r rLo hq hr' h8 hl hm
    exact linearProfilePerQR_bound (P := P) hGRH (fun _ h => (Finset.mem_filter.mp h).2) hM hq hr' h8 hl hm
  change ProfilePerQRValid N fQ fR yf yfR true bQ yQ M F
  clear_value F
  apply ProfilePerQRValid.of_bounds hf hr hyQ hyR hy8 Hn Hs
  intro q r rLo hq hr' h8 hl hm
  dsimp only [keptEnv, ↓reduceIte]
  exact ⟨Ha hq hr' h8 hl hm,Ha hq hr' h8 hl hm⟩

end
end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
