import Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.Core
import Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.M5RandGraph.Expansion

/-!
# Module M5: Configuration Model, McKay Switching, Prescriptions & Diameter

Owner: Builder E.
Imports: ONLY `Core` and private submodules under `M5RandGraph/`.
Provides:
1. `girth_configs_nonempty`: McKay switching proves `Ω_r^c ≠ ∅` for all large `r`.
2. `conditioned_prescriptions`: conditioned prescription bound under girth conditioning.
3. `diameter_wop`: expansion `|∂U| ≥ |U| / 4` implies component diameters `≤ d0 * L`
   with probability `> 3 / 4` for all large `r`.
-/

namespace Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.M5RandGraph

open Conjectures.Cuts.Refute386f98f1c42de874af53aaf5

/-- For any two-part design and `0 < c < cStar D`, the girth-conditioned configuration
    set `Ω_r^c` is non-empty for all sufficiently large `r`. -/
theorem girth_configs_nonempty (D : TwoPartDesign) (c : ℝ)
    (hc0 : 0 < c) (hc1 : c < cStar D) :
    ∃ R : ℕ, ∀ r ≥ R, (GirthConfigs D r (girthScale D r c)).Nonempty :=
  girth_configs_nonempty_aux D c hc0 hc1

/-- Conditioned prescription bound under the uniform measure on `Ω_r^c`. -/
theorem conditioned_prescriptions (D : TwoPartDesign) (c : ℝ)
    (hc0 : 0 < c) (hc1 : c < cStar D)
    (C' : ℝ) (hC' : 0 < C') (η : ℝ) (hη : 0 < η) :
    ∃ R : ℕ, ∀ r ≥ R,
      let L := girthScale D r c
      ∀ S : Finset (Prescription D r), (S.card : ℝ) ≤ C' * (L : ℝ) →
        letI := Classical.decPred (fun Φ : ConfigSpace D r => ∀ e ∈ S, e.holds Φ)
        (((GirthConfigs D r L).filter (fun Φ => ∀ e ∈ S, e.holds Φ)).card : ℝ) ≤
          ((GirthConfigs D r L).card : ℝ) * Real.exp (η * (L : ℝ)) *
            ∏ e ∈ S, ((e.partSize : ℝ)⁻¹) :=
  conditioned_prescriptions_aux D c hc0 hc1 C' hC' η hη

/-- Expansion implies every component has diameter at most `d0 * L` with probability `> 3/4`. -/
theorem diameter_wop (D : TwoPartDesign) (c : ℝ)
    (hc0 : 0 < c) (hc1 : c < cStar D) :
    ∃ d0 : ℕ, 1 ≤ d0 ∧ ∃ R : ℕ, ∀ r ≥ R,
      let L := girthScale D r c
      letI := Classical.decPred (fun Φ : ConfigSpace D r => ¬ DiameterLe (configGraph D r Φ) (d0 * L))
      (((GirthConfigs D r L).filter (fun Φ => ¬ DiameterLe (configGraph D r Φ) (d0 * L))).card : ℝ) <
        (1 / 4 : ℝ) * ((GirthConfigs D r L).card : ℝ) :=
  diameter_wop_aux D c hc0 hc1

end Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.M5RandGraph
