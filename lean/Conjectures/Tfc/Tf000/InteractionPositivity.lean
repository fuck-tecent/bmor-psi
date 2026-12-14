import Conjectures.Tfc.Tf000.UniversalIntegrability
import Conjectures.Tfc.Tf000.RestorationConsumer
import Mathlib.MeasureTheory.Measure.Prod

-- Adapted from the TFC 4.32.1 reference source published by Goldbach Proofs.
-- Changes adapt the module paths and proofs to the 4.36.0 checker.
-- See the repository license and commit attribution.

/-!
# Strict positive original interaction and unrestricted restoration consumers

Claim TfcTf000-F017.  Every nonzero original admissible real L2 / Lq profile has
strictly positive interaction, using genuine universal Coulomb integrability
and the exact normalized kernel away from its null diagonal.  No equation or
Pohozaev constraint is used for this positivity result.

The actual spatial-restoration and ground-minimum consumers below obtain
their positive C,D inputs from the original hypotheses.  The frozen full-real
competitor predicate and the fixed coefficients are unchanged.
-/

noncomputable section

open MeasureTheory

namespace TfcTf000

/-- Strict Coulomb positivity on the complete original real profile class.
Nonzero is interpreted in the almost-everywhere quotient. -/
theorem AdmissibleFunction.interaction_pos {params : Parameters}
    {u : Profile params.N} (hu : AdmissibleFunction params u)
    (hp : params.IsAdmissible) (hnz : NonzeroAE u) :
    0 < interaction params u := by
  letI : SFinite (lebesgue params.N) := by unfold lebesgue; infer_instance
  letI : Nonempty (Fin params.N) := ⟨⟨0, hp.N_pos⟩⟩
  have hnonneg (z : Space params.N × Space params.N) :
      0 ≤ absPow params.p u z.1 *
        (rieszKernel params.N params.alpha (z.1 - z.2) * absPow params.p u z.2) :=
    mul_nonneg (Real.rpow_nonneg (abs_nonneg (u z.1)) _)
      (mul_nonneg (rieszKernel_nonneg hp.alpha_pos hp.alpha_lt_N _)
        (Real.rpow_nonneg (abs_nonneg (u z.2)) _))
  have hDnonneg : 0 ≤ interaction params u := by
    rw [hu.interaction_eq_coulomb hp]
    exact integral_nonneg hnonneg
  have hDne : interaction params u ≠ 0 := by
    intro hzero
    have hproduct_zero : (fun z : Space params.N × Space params.N =>
        absPow params.p u z.1 *
          (rieszKernel params.N params.alpha (z.1 - z.2) * absPow params.p u z.2))
        =ᵐ[(lebesgue params.N).prod (lebesgue params.N)] 0 := by
      apply (integral_eq_zero_iff_of_nonneg_ae
        (Filter.Eventually.of_forall hnonneg) (hu.coulomb_integrable hp)).1
      rw [← hu.interaction_eq_coulomb hp]
      exact hzero
    have hrows := MeasureTheory.Measure.ae_ae_of_ae_prod hproduct_zero
    apply hnz
    filter_upwards [hrows] with x hx
    change u x = 0
    by_contra hux
    have hfirst : 0 < absPow params.p u x :=
      Real.rpow_pos_of_pos (abs_pos.mpr hux) _
    apply hnz
    have haway : ∀ᵐ y ∂lebesgue params.N, y ≠ x := by
      simpa only [lebesgue] using (volume : Measure (Space params.N)).ae_ne x
    filter_upwards [hx, haway] with y hxy_zero hyx
    change u y = 0
    by_contra huy
    have hsecond : 0 < absPow params.p u y :=
      Real.rpow_pos_of_pos (abs_pos.mpr huy) _
    have hdiff : x - y ≠ 0 := by
      intro hdiff_zero
      exact hyx (sub_eq_zero.mp hdiff_zero).symm
    have hkernel := rieszKernel_pos_of_ne_zero hp.alpha_pos hp.alpha_lt_N hdiff
    have hpositive := mul_pos hfirst (mul_pos hkernel hsecond)
    change absPow params.p u x *
      (rieszKernel params.N params.alpha (x - y) * absPow params.p u y) = 0 at hxy_zero
    exact hpositive.ne' hxy_zero
  exact lt_of_le_of_ne hDnonneg hDne.symm

/-- Every original admissible nonzero profile has a positive actual restoring
scale; both positive costs are consequences rather than added premises. -/
theorem AdmissibleFunction.restoringScale_pos {params : Parameters}
    {w : Profile params.N} (hw : AdmissibleFunction params w)
    (hp : params.IsAdmissible) (hnz : NonzeroAE w) :
    0 < originalRestoringScale params w :=
  originalRestoringScale_pos hp w (hw.localEnergy_pos hp hnz) (hw.interaction_pos hp hnz)

/-- The exact restored original profile has its own Pohozaev functional zero. -/
theorem AdmissibleFunction.restoration_pohozaev {params : Parameters}
    {w : Profile params.N} (hw : AdmissibleFunction params w)
    (hp : params.IsAdmissible) (hnz : NonzeroAE w) :
    pohozaev params (TfcTf000.dilate (originalRestoringScale params w) w) = 0 :=
  original_restoration_pohozaev hp w
    (hw.localEnergy_pos hp hnz) (hw.interaction_pos hp hnz)

/-- The actual restored function's energy equals the frozen scalar restored
energy on every original admissible nonzero real profile. -/
theorem AdmissibleFunction.restoration_energy {params : Parameters}
    {w : Profile params.N} (hw : AdmissibleFunction params w)
    (hp : params.IsAdmissible) (hnz : NonzeroAE w) :
    energy params (TfcTf000.dilate (originalRestoringScale params w) w) =
      Restoration.restoredEnergy (params.N : ℝ) params.alpha params.p
        (localEnergy params w) (interaction params w) :=
  original_restoration_energy hp w
    (hw.localEnergy_pos hp hnz) (hw.interaction_pos hp hnz)

/-- Complete S1 legal-competitor consumer: all nonzero real original L2 / Lq
profiles restore into the unchanged full-real own-P comparison class. -/
theorem AdmissibleFunction.restoration_competitor {params : Parameters}
    {w : Profile params.N} (hw : AdmissibleFunction params w)
    (hp : params.IsAdmissible) (hnz : NonzeroAE w) :
    IsPohozaevCompetitor params (TfcTf000.dilate (originalRestoringScale params w) w) :=
  original_restoration_competitor hp w hw hnz
    (hw.localEnergy_pos hp hnz) (hw.interaction_pos hp hnz)

/-- Original full-real global minimality against every restored original
admissible nonzero profile, with no separate positive-cost hypotheses. -/
theorem IsGroundState.le_restored_energy {params : Parameters}
    {u w : Profile params.N} (hu : IsGroundState params u)
    (hw : AdmissibleFunction params w) (hnz : NonzeroAE w) :
    energy params u ≤ Restoration.restoredEnergy (params.N : ℝ) params.alpha params.p
      (localEnergy params w) (interaction params w) :=
  ground_le_restored_energy hu w hw hnz
    (hw.localEnergy_pos hu.isAdmissible hnz) (hw.interaction_pos hu.isAdmissible hnz)

end TfcTf000
