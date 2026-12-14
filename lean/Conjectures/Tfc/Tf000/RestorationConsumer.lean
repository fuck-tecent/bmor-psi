import Conjectures.Tfc.Tf000.Covariance
import Conjectures.Tfc.Tf000.Restoration

-- Adapted from the TFC 4.32.1 reference source published by Goldbach Proofs.
-- Changes adapt the module paths and proofs to the 4.36.0 checker.
-- See the repository license and commit attribution.

/-!
# Original-function consumer of spatial restoration

This module uses the actual full-real L2/Lq competitor definition. Positive
local and interaction costs are explicit inputs; proving them in every source
class (including nonlocal well-definedness) remains a separate obligation.
No boundedness, radiality, H1, mass constraint or amplitude equivalence is added.
-/

noncomputable section
open MeasureTheory MeasureTheory.Measure
open scoped ENNReal

namespace TfcTf000

theorem memLp_dilate {N : ℕ} {u : Profile N} {r : ℝ≥0∞}
    (hu : MemLp u r (lebesgue N)) {t : ℝ} (ht : 0 < t) :
    MemLp (dilate t u) r (lebesgue N) := by
  have hmap : MemLp u r (Measure.map (fun x : Space N => t⁻¹ • x) (lebesgue N)) := by
    rw [lebesgue, map_addHaar_smul _ (inv_ne_zero ht.ne')]
    exact hu.smul_measure ENNReal.ofReal_ne_top
  exact hmap.comp_of_map (by fun_prop)

theorem AdmissibleFunction.dilate {params : Parameters} {u : Profile params.N}
    (hu : AdmissibleFunction params u) {t : ℝ} (ht : 0 < t) :
    AdmissibleFunction params (TfcTf000.dilate t u) :=
  ⟨memLp_dilate hu.1 ht, memLp_dilate hu.2 ht⟩

theorem NonzeroAE.dilate {N : ℕ} {u : Profile N} (hu : NonzeroAE u)
    {t : ℝ} (ht : 0 < t) : NonzeroAE (TfcTf000.dilate t u) := by
  intro hz
  apply hu
  have hz' : ∀ᵐ x ∂(volume : Measure (Space N)), TfcTf000.dilate t u x = 0 := hz
  have hcomp := (quasiMeasurePreserving_smul (volume : Measure (Space N)) ht.ne').ae hz'
  filter_upwards [hcomp] with x hx
  change u x = 0
  simpa only [TfcTf000.dilate, smul_smul, inv_mul_cancel₀ ht.ne', one_smul] using hx

/-- Exact positive spatial restoration, not an allowed equivalence of solutions. -/
def originalRestoringScale (params : Parameters) (w : Profile params.N) : ℝ :=
  Restoration.restoringScale (params.N : ℝ) params.alpha params.p
    (localEnergy params w) (interaction params w)

theorem originalRestoringScale_pos {params : Parameters} (hparams : params.IsAdmissible)
    (w : Profile params.N) (hC : 0 < localEnergy params w) (hD : 0 < interaction params w) :
    0 < originalRestoringScale params w := by
  have hN : 0 < (params.N : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hparams.1)
  have hp : 0 < params.p := lt_trans
    (div_pos (add_pos hN hparams.2.1) hN) hparams.2.2.2.1
  exact Restoration.restoringScale_pos hN hparams.2.1 hp hC hD

theorem original_restoration_pohozaev {params : Parameters} (hparams : params.IsAdmissible)
    (w : Profile params.N) (hC : 0 < localEnergy params w) (hD : 0 < interaction params w) :
    pohozaev params (dilate (originalRestoringScale params w) w) = 0 := by
  have hN : 0 < (params.N : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hparams.1)
  have hp : 0 < params.p := lt_trans
    (div_pos (add_pos hN hparams.2.1) hN) hparams.2.2.2.1
  have ht := originalRestoringScale_pos hparams w hC hD
  rw [pohozaev_eq_localEnergy, localEnergy_dilate params w ht, interaction_dilate params w ht]
  simpa [Restoration.scalarPohozaev, originalRestoringScale, Real.rpow_natCast] using
    Restoration.restoringScale_pohozaev_zero hN hparams.2.1 hp hC hD

theorem original_restoration_energy {params : Parameters} (hparams : params.IsAdmissible)
    (w : Profile params.N) (hC : 0 < localEnergy params w) (hD : 0 < interaction params w) :
    energy params (dilate (originalRestoringScale params w) w) =
      Restoration.restoredEnergy (params.N : ℝ) params.alpha params.p
        (localEnergy params w) (interaction params w) := by
  have hN : 0 < (params.N : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hparams.1)
  have hp : 0 < params.p := lt_trans
    (div_pos (add_pos hN hparams.2.1) hN) hparams.2.2.2.1
  have ht := originalRestoringScale_pos hparams w hC hD
  rw [energy_eq_localEnergy, localEnergy_dilate params w ht, interaction_dilate params w ht]
  simpa [Restoration.scalarEnergy, originalRestoringScale, Real.rpow_natCast] using
    Restoration.restoringScale_energy hN hparams.2.1 hp hC hD

/-- The restored function is an actual competitor on its own constraint. -/
theorem original_restoration_competitor {params : Parameters} (hparams : params.IsAdmissible)
    (w : Profile params.N) (hw : AdmissibleFunction params w) (hnz : NonzeroAE w)
    (hC : 0 < localEnergy params w) (hD : 0 < interaction params w) :
    IsPohozaevCompetitor params (dilate (originalRestoringScale params w) w) := by
  have ht := originalRestoringScale_pos hparams w hC hD
  exact ⟨hw.dilate ht, hnz.dilate ht, original_restoration_pohozaev hparams w hC hD⟩

/-- Full-real global minimality applies to the restored original function.
The positive-cost assumptions are explicit analytic inputs, not conclusions
about every admissible profile. -/
theorem ground_le_restored_energy {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) (w : Profile params.N)
    (hw : AdmissibleFunction params w) (hnz : NonzeroAE w)
    (hC : 0 < localEnergy params w) (hD : 0 < interaction params w) :
    energy params u ≤ Restoration.restoredEnergy (params.N : ℝ) params.alpha params.p
      (localEnergy params w) (interaction params w) := by
  rw [← original_restoration_energy hu.isAdmissible w hC hD]
  exact hu.minimizes _ (original_restoration_competitor hu.isAdmissible w hw hnz hC hD)

end TfcTf000
