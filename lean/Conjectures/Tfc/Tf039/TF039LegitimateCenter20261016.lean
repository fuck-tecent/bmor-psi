import Conjectures.Tfc.Tf000.OriginalRearrangement
import Conjectures.Tfc.Tf000.Representatives
import Conjectures.Tfc.Tf039.OriginalRadial
import Conjectures.Tfc.Tf039.TF039FullM1CaptureBridge20261016

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

/-! Actual legitimate centers and the canonical Schwarz AE class. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace TfcTf000.TF039LegitimateCenter20261016

open FullP

def centeredOriginalRoot {N : ℕ} (alpha : ℝ) (u : Profile N)
    (a : Space N) : Profile N :=
  fun x => AlphaZero.normalizingAmplitude (AlphaZero.zeroParameters N 2 4 alpha) u *
    u (a + AlphaZero.normalizingRadius (AlphaZero.zeroParameters N 2 4 alpha) u • x)

def centeredOriginalDensity {N : ℕ} (alpha : ℝ) (u : Profile N)
    (a : Space N) : Profile N := fun x => centeredOriginalRoot alpha u a x ^ 2

theorem legitimate_centers_exist {N : ℕ} {alpha : ℝ} {u : Profile N}
    (hu : IsGroundState (AlphaZero.zeroParameters N 2 4 alpha) u) :
    ∃ a : Space N, Nonempty (RadialBoundary.WeakRadialWitness (TfcTf000.translate (-a) u)) := by
  let params : Parameters := AlphaZero.zeroParameters N 2 4 alpha
  obtain ⟨a, f, hanti, hnonneg, hae⟩ :=
    OriginalSymmetry.original_ground_translated_weak_radial hu
  have hmp : MeasurePreserving (fun x : Space params.N => x + a)
      (lebesgue params.N) (lebesgue params.N) := by
    unfold lebesgue
    exact measurePreserving_add_right volume a
  have hshift : TfcTf000.translate (-a) u =ᵐ[lebesgue params.N] fun x => f ‖x‖ := by
    have h := hmp.quasiMeasurePreserving.ae hae
    filter_upwards [h] with x hx
    simpa only [TfcTf000.translate, sub_neg_eq_add, add_sub_cancel_right] using hx
  have hw : Nonempty (RadialBoundary.WeakRadialWitness (TfcTf000.translate (-a) u)) :=
    ⟨{ radial := f, antitone := hanti, nonnegative := hnonneg, ae_eq := hshift }⟩
  exact ⟨a, hw⟩

theorem schwarz_eq_of_legitimate_center {N : ℕ} {alpha : ℝ} {u : Profile N}
    (hu : IsGroundState (AlphaZero.zeroParameters N 2 4 alpha) u)
    {a : Space N} (w : RadialBoundary.WeakRadialWitness (TfcTf000.translate (-a) u)) :
    OriginalRearrangement.schwarzRearrangement u =ᵐ[lebesgue N] TfcTf000.translate (-a) u := by
  let params : Parameters := AlphaZero.zeroParameters N 2 4 alpha
  have hmin : Minimizer params u := minimizer_of_ground hu
  have hN : 1 ≤ N := hu.isAdmissible.1
  let vstar : Profile N := OriginalRearrangement.radialRepresentative w.radial
  have hwstar : TfcTf000.translate (-a) u =ᵐ[lebesgue N] vstar :=
    OriginalRearrangement.weakRadialWitness_ae_radialRepresentative hN w
  have hvstar : Minimizer params vstar :=
    (hmin.translate (-a)).congr_ae hwstar
  have hut : u =ᵐ[lebesgue N] TfcTf000.translate a vstar := by
    simpa only [TfcTf000.translate_translate, add_neg_cancel, TfcTf000.translate_zero] using
      TfcTf000.translate_ae_eq a hwstar
  have hum : AEMeasurable u (lebesgue N) :=
    hmin.competitor.1.1.aestronglyMeasurable.aemeasurable
  have hvm : AEMeasurable vstar (lebesgue N) :=
    hvstar.competitor.1.1.aestronglyMeasurable.aemeasurable
  have hid := OriginalRearrangement.identDistrib_of_ae_translation hum hvm a hut
  have hrepr : OriginalRearrangement.IsSymmetricDecreasingRearrangement u vstar := by
    refine ⟨hum, hmin.nonnegative, fun _ ht =>
      OriginalRearrangement.positive_superlevel_finite hmin.competitor.1 hmin.nonnegative ht,
      hvm, OriginalRearrangement.radialRepresentative_nonnegative w.nonnegative, ?_, ?_⟩
    · refine ⟨w.radial, w.antitone, w.nonnegative, ?_⟩
      intro x hx
      simp only [vstar, OriginalRearrangement.radialRepresentative, if_neg hx]
    · intro t ht
      exact (hid.measure_mem_eq measurableSet_Ioi).symm
  exact (OriginalRearrangement.schwarzRearrangement_ae_eq_of_spec hN hrepr).trans
    hwstar.symm


/- Append after the first two frozen heads and two definitions inside
   TfcTf000.TF039LegitimateCenter20261016. -/

private theorem ae_eq_comp_smul {N : ℕ} {f g : Profile N} {r : ℝ}
    (hr : r ≠ 0) (hfg : f =ᵐ[lebesgue N] g) :
    (fun x : Space N => f (r • x)) =ᵐ[lebesgue N]
      (fun x : Space N => g (r • x)) := by
  haveI : (lebesgue N).IsAddHaarMeasure := by
    unfold lebesgue
    infer_instance
  simpa only [Function.comp_def] using
    (Measure.quasiMeasurePreserving_smul (lebesgue N) hr).ae_eq hfg

theorem centeredOriginalRoot_eq_canonical {N : ℕ} {alpha : ℝ} {u : Profile N}
    (hu : IsGroundState (AlphaZero.zeroParameters N 2 4 alpha) u)
    {a : Space N} (w : RadialBoundary.WeakRadialWitness (TfcTf000.translate (-a) u)) :
    centeredOriginalRoot alpha u a =ᵐ[lebesgue N]
      CriticalProfile.centeredNormalizedRoot N 2 alpha u := by
  let params : Parameters := AlphaZero.zeroParameters N 2 4 alpha
  let v : Profile N := OriginalRearrangement.schwarzRearrangement u
  have hv : v =ᵐ[lebesgue N] TfcTf000.translate (-a) u :=
    schwarz_eq_of_legitimate_center hu w
  have hmass : massL2 v = massL2 u :=
    (massL2_congr_ae hv).trans (massL2_translate (-a) u)
  have hlocal : localLq 4 v = localLq 4 u :=
    (localLq_congr_ae hv 4).trans (localLq_translate (-a) 4 u)
  have hc : AlphaZero.normalizingAmplitude params v =
      AlphaZero.normalizingAmplitude params u := by
    change (massL2 v / localLq 4 v) ^ ((4 : ℝ) - 2)⁻¹ =
      (massL2 u / localLq 4 u) ^ ((4 : ℝ) - 2)⁻¹
    rw [hmass, hlocal]
  have hell : AlphaZero.normalizingRadius params v =
      AlphaZero.normalizingRadius params u := by
    change (AlphaZero.normalizingAmplitude params v ^ 2 * massL2 v) ^ ((N : ℝ)⁻¹) =
      (AlphaZero.normalizingAmplitude params u ^ 2 * massL2 u) ^ ((N : ℝ)⁻¹)
    rw [hc, hmass]
  have hellPos : 0 < AlphaZero.normalizingRadius params u :=
    AlphaZero.normalizingRadius_pos hu.isAdmissible
      hu.isPohozaevCompetitor.1 hu.isPohozaevCompetitor.2.1
  have hscaled :
      (fun x : Space N => v (AlphaZero.normalizingRadius params u • x)) =ᵐ[lebesgue N]
        (fun x : Space N => TfcTf000.translate (-a) u
          (AlphaZero.normalizingRadius params u • x)) :=
    ae_eq_comp_smul hellPos.ne' hv
  filter_upwards [hscaled] with x hx
  change AlphaZero.normalizingAmplitude params u *
      u (a + AlphaZero.normalizingRadius params u • x) =
        AlphaZero.normalizedProfile
          (AlphaZero.zeroParameters N 2 (2 * (2 : ℝ)) alpha) v x
  rw [show (2 : ℝ) * 2 = 4 by norm_num]
  refine Eq.trans ?_ (AlphaZero.normalizedProfile_apply params v x).symm
  calc
    _ = AlphaZero.normalizingAmplitude params u *
        TfcTf000.translate (-a) u (AlphaZero.normalizingRadius params u • x) := by
      congr 1
      simp only [TfcTf000.translate, sub_neg_eq_add, add_comm]
    _ = AlphaZero.normalizingAmplitude params u *
        v (AlphaZero.normalizingRadius params u • x) :=
      congrArg (fun y : ℝ => AlphaZero.normalizingAmplitude params u * y) hx.symm
    _ = _ := congrArg₂ (· * ·) hc.symm
      (congrArg (fun z : ℝ => v (z • x)) hell.symm)

theorem centeredOriginalDensity_eq_canonical {N : ℕ} {alpha : ℝ} {u : Profile N}
    (hu : IsGroundState (AlphaZero.zeroParameters N 2 4 alpha) u)
    {a : Space N} (w : RadialBoundary.WeakRadialWitness (TfcTf000.translate (-a) u)) :
    centeredOriginalDensity alpha u a =ᵐ[lebesgue N]
      CriticalProfile.centeredNormalizedDensity N 2 alpha u := by
  filter_upwards [centeredOriginalRoot_eq_canonical hu w] with x hx
  simpa only [centeredOriginalDensity, CriticalProfile.centeredNormalizedDensity,
    absPow, Real.rpow_two, sq_abs] using congrArg (fun y : ℝ => y ^ 2) hx

theorem centeredOriginalDensity_literal_formula {N : ℕ} {alpha : ℝ} {u : Profile N}
    (hu : IsGroundState (AlphaZero.zeroParameters N 2 4 alpha) u)
    (a x : Space N) :
    centeredOriginalDensity alpha u a x =
      (massL2 u / localLq 4 u) *
        u (a + AlphaZero.normalizingRadius (AlphaZero.zeroParameters N 2 4 alpha) u • x) ^ 2 := by
  let params : Parameters := AlphaZero.zeroParameters N 2 4 alpha
  have hc := AlphaZero.normalizingAmplitude_root hu.isAdmissible
    hu.isPohozaevCompetitor.1 hu.isPohozaevCompetitor.2.1
  have hc2 : AlphaZero.normalizingAmplitude params u ^ 2 =
      massL2 u / localLq 4 u := by
    change AlphaZero.normalizingAmplitude params u ^ ((4 : ℝ) - 2) =
      massL2 u / localLq 4 u at hc
    rw [show (4 : ℝ) - 2 = 2 by norm_num, Real.rpow_two] at hc
    exact hc
  change (AlphaZero.normalizingAmplitude params u *
      u (a + AlphaZero.normalizingRadius params u • x)) ^ 2 = _
  rw [mul_pow, hc2]

end TfcTf000.TF039LegitimateCenter20261016
