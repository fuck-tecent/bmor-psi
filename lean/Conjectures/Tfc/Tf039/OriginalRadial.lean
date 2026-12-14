import Conjectures.Tfc.Tf000.OriginalSymmetry
import Conjectures.Tfc.Tf004.SolutionRegularity

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# The literal all-radii original-ground symmetry interface

Claim TfcTf000-F029, additive completion of the frozen weak positive-radius
symmetry chain. The existing original solution theorem supplies L-infinity
membership. A positive-volume inner strip transfers its finite essential
cap to every positive radius of the actual antitone weak representative.
Assigning that derived cap at radius zero yields the literal NNReal
antitone representative without changing the original profile off a null
set. No origin bound, radiality or extra regularity is an input to the
final original-ground consumer.

All preceding passed source files remain unchanged. Root owns promotion
and actual trust-zero checks; independent proof/fidelity acceptance is
separate from this author candidate.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace TfcTf000.RadialBoundary

open ShellAverages

theorem WeakRadialWitness.radial_le_of_ae_bound {N : ℕ} {u : Profile N}
    (w : WeakRadialWitness u) (hN : 1 ≤ N) {M : ℝ}
    (hbound : ∀ᵐ x ∂lebesgue N, u x ≤ M) {r : ℝ} (hr : 0 < r) :
    w.radial r ≤ M := by
  have hP : ∀ᵐ x ∂lebesgue N, u x = w.radial ‖x‖ ∧ u x ≤ M :=
    w.ae_eq.and hbound
  obtain ⟨x, hxstrip, hxeq, hxbound⟩ := exists_mem_innerStrip_of_ae hN hr
    (half_pos hr) (half_lt_self hr) hP
  have hx0 : 0 < ‖x‖ := by
    have hxlo : r - r / 2 < ‖x‖ := hxstrip.1
    linarith
  have hxr : ‖x‖ < r := hxstrip.2
  have hle : w.radial r ≤ w.radial ‖x‖ := w.antitone hx0 hr hxr.le
  rw [← hxeq] at hle
  exact hle.trans hxbound

theorem WeakRadialWitness.radialNonincreasingAtOrigin_of_ae_bound
    {N : ℕ} {u : Profile N} (w : WeakRadialWitness u) (hN : 1 ≤ N) {M : ℝ}
    (hbound : ∀ᵐ x ∂lebesgue N, u x ≤ M) :
    RadialNonincreasingAtOrigin u := by
  classical
  let f : NNReal → ℝ := fun r => if r = 0 then M else w.radial (r : ℝ)
  have hf : Antitone f := by
    intro r s hrs
    by_cases hr : r = 0
    · by_cases hs : s = 0
      · simp only [f, hr, hs, if_pos rfl, le_refl]
      · have hs0 : (0 : ℝ) < (s : ℝ) := by
          exact_mod_cast (pos_iff_ne_zero.mpr hs : 0 < s)
        simpa only [f, hr, if_pos rfl, if_neg hs] using
          w.radial_le_of_ae_bound hN hbound hs0
    · have hr0 : (0 : ℝ) < (r : ℝ) := by
        exact_mod_cast (pos_iff_ne_zero.mpr hr : 0 < r)
      have hspos : (0 : NNReal) < s := (pos_iff_ne_zero.mpr hr).trans_le hrs
      have hs : s ≠ 0 := hspos.ne'
      have hs0 : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hspos
      simp only [f, if_neg hr, if_neg hs]
      exact w.antitone hr0 hs0 (by exact_mod_cast hrs)
  letI : Nonempty (Fin N) := ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hN⟩⟩
  have hne : ∀ᵐ x ∂lebesgue N, x ≠ 0 := by
    simpa [lebesgue] using (volume : Measure (Space N)).ae_ne (0 : Space N)
  refine ⟨f, hf, ?_⟩
  filter_upwards [w.ae_eq, hne] with x hx hxne
  have hxnorm : ‖x‖₊ ≠ 0 := nnnorm_ne_zero_iff.mpr hxne
  change u x = if ‖x‖₊ = 0 then M else w.radial (‖x‖₊ : ℝ)
  simpa only [if_neg hxnorm, coe_nnnorm] using hx

theorem WeakRadialWitness.radialNonincreasingAtOrigin_of_original_ground
    {params : Parameters} {u : Profile params.N} (w : WeakRadialWitness u)
    (hu : IsGroundState params u) : RadialNonincreasingAtOrigin u := by
  have hess : eLpNormEssSup u (lebesgue params.N) < ⊤ := by
    exact eLpNormEssSup_le_eLpNorm_top.trans_lt (hu.isSolution.memLp_top hu.isAdmissible).eLpNorm_lt_top
  obtain ⟨C, hC⟩ := eLpNormEssSup_lt_top_iff_isBoundedUnder.1 hess
  have hbound : ∀ᵐ x ∂lebesgue params.N, u x ≤ (C : ℝ) := by
    filter_upwards [hC] with x hx
    have hxnorm : ‖u x‖ ≤ (C : ℝ) := by
      simpa only [coe_nnnorm] using (NNReal.coe_le_coe.mpr hx)
    exact (le_abs_self (u x)).trans (by simpa only [Real.norm_eq_abs] using hxnorm)
  exact w.radialNonincreasingAtOrigin_of_ae_bound hu.isAdmissible.1 hbound

end TfcTf000.RadialBoundary

namespace TfcTf000.OriginalSymmetry

open RadialBoundary

/-- The exact frozen U-SYMMETRY predicate, with the original ground input and
all real own-P competitors retained. The radius-zero cap is proved above. -/
theorem everyGroundStateHasRadialTranslation (params : Parameters) :
    EveryGroundStateHasRadialTranslation params := by
  intro u hu
  obtain ⟨v, hv, htrans, hw⟩ := original_ground_has_translated_weakRadialWitness hu
  obtain ⟨w⟩ := hw
  obtain ⟨f, hf, hfae⟩ := w.radialNonincreasingAtOrigin_of_original_ground hv
  obtain ⟨a, ha⟩ := htrans
  have hshift : translate (-a) u =ᵐ[lebesgue params.N] v := by
    simpa only [translate_neg_translate] using translate_ae_eq (-a) ha
  exact ⟨-a, f, hf, hshift.trans hfae⟩

end TfcTf000.OriginalSymmetry
