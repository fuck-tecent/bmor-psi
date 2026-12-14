import Conjectures.Tfc.Tf000.OriginalRearrangement
import Conjectures.Tfc.Tf039.AlphaZeroMoments
import Conjectures.Tfc.Tf039.CriticalProfileDefinitions

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# Every original ground supplies the literal centered two-moment density

F042 / TF029, Sections 1 and 3. The source gauge is unchanged. The existing
all-original-state rearrangement theorem is consumed at its actual scope,
then scalar positivity and the literal dilation formula produce a centered
radial nonincreasing density. No near-origin bound, support radius, branch
choice, continuity or equation condition is added to that radial witness.
This module does not assert original existence or subsequential compactness.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal

namespace TfcTf000.CriticalProfile

/-- The exact critical density class follows from actual normalized root
moments for every nonzero real original-domain root. -/
theorem normalized_critical_density_class {params : Parameters} (hparams : params.IsAdmissible)
    {u : Profile params.N} (hu : AdmissibleFunction params u) (hnz : NonzeroAE u)
    (hq : params.q = 2 * params.p) :
    DensityClass params.N (2 / params.p) (absPow params.p (AlphaZero.normalizedProfile params u)) := by
  have hw := AlphaZero.normalizedProfile_admissible hparams hu hnz
  have he : params.p * (2 / params.p) = 2 := by field_simp [hparams.p_pos.ne']
  have hr : 0 < 2 / params.p := div_pos two_pos hparams.p_pos
  refine ⟨Eventually.of_forall (fun x => Real.rpow_nonneg (abs_nonneg _) _),
    hw.density_memLp hparams hr (by rw [he]) (by rw [he]; exact hparams.q_gt_two.le),
    AlphaZero.density_memLp_two hparams hw hq.ge, ?_, ?_⟩
  · rw [AlphaZero.density_m_moment hparams.p_pos, AlphaZero.normalizedProfile_massL2 hparams hu hnz]
  · rw [AlphaZero.density_massL2, ← hq, AlphaZero.normalizedProfile_localLq hparams hu hnz]

/-- Original canonical rearrangement plus the actual positive gauge yields
an AE centered radial witness; the null origin gets the harmless value zero. -/
theorem normalized_rearranged_density_centered {params : Parameters}
    (hparams : params.IsAdmissible) {u v : Profile params.N}
    (hv : AdmissibleFunction params v) (hvz : NonzeroAE v)
    (hrepr : OriginalRearrangement.IsSymmetricDecreasingRearrangement u v) :
    CenteredRadial (absPow params.p (AlphaZero.normalizedProfile params v)) := by
  classical
  letI : Nonempty (Fin params.N) := ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hparams.1⟩⟩
  obtain ⟨f, hf, hfnn, hvf⟩ := hrepr.target_radial
  let c := AlphaZero.normalizingAmplitude params v
  let ell := AlphaZero.normalizingRadius params v
  have hc : 0 < c := AlphaZero.normalizingAmplitude_pos hparams hv hvz
  have hell : 0 < ell := AlphaZero.normalizingRadius_pos hparams hv hvz
  let U : ℝ → ℝ := fun r => c ^ params.p * f (ell * r) ^ params.p
  have hUnn (r : ℝ) (hr : 0 < r) : 0 ≤ U r :=
    mul_nonneg (Real.rpow_nonneg hc.le _) (Real.rpow_nonneg (hfnn _ (mul_pos hell hr)) _)
  have hU : AntitoneOn U (Ioi 0) := by
    intro a ha b hb hab
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hc.le params.p)
    exact Real.rpow_le_rpow (hfnn _ (mul_pos hell hb))
      (hf (mul_pos hell ha) (mul_pos hell hb) (mul_le_mul_of_nonneg_left hab hell.le)) hparams.p_pos.le
  have hpoint (x : Space params.N) (hx : x ≠ 0) :
      absPow params.p (AlphaZero.normalizedProfile params v) x = U ‖x‖ := by
    rw [absPow, AlphaZero.normalizedProfile_apply]
    change |c * v (ell • x)| ^ params.p = U ‖x‖
    rw [hvf (ell • x) (smul_ne_zero hell.ne' hx), norm_smul, Real.norm_eq_abs, abs_of_pos hell]
    have hfx : 0 ≤ f (ell * ‖x‖) := hfnn _ (mul_pos hell (norm_pos_iff.mpr hx))
    rw [abs_of_nonneg (mul_nonneg hc.le hfx), Real.mul_rpow hc.le hfx]
  have hne : ∀ᵐ x ∂lebesgue params.N, x ≠ (0 : Space params.N) := by
    simpa only [lebesgue] using (volume : Measure (Space params.N)).ae_ne (0 : Space params.N)
  refine ⟨U, hU, hUnn, ?_⟩
  filter_upwards [hne] with x hx
  simpa only [OriginalRearrangement.radialRepresentative, if_neg hx] using hpoint x hx

/-- BOTH original unit-density integrals are paid for EVERY ground choice. -/
theorem every_original_centered_density_class {N : ℕ} {p alpha : ℝ} {u : Profile N}
    (hu : IsGroundState (AlphaZero.zeroParameters N p (2 * p) alpha) u) :
    DensityClass N (2 / p) (centeredNormalizedDensity N p alpha u) := by
  have hv := (OriginalRearrangement.original_ground_rearrangement hu).1
  have hclass := normalized_critical_density_class hv.isAdmissible
    hv.isPohozaevCompetitor.1 hv.isPohozaevCompetitor.2.1 rfl
  exact Eq.mp (by rfl) hclass

/-- Every actual original ground is centered by the paid canonical AE class,
not by a barycenter or a chosen radial ground branch. -/
theorem every_original_centered_density_radial {N : ℕ} {p alpha : ℝ} {u : Profile N}
    (hu : IsGroundState (AlphaZero.zeroParameters N p (2 * p) alpha) u) :
    CenteredRadial (centeredNormalizedDensity N p alpha u) := by
  have hrepr := OriginalRearrangement.original_ground_rearrangement hu
  have hrad := normalized_rearranged_density_centered hrepr.1.isAdmissible
    hrepr.1.isPohozaevCompetitor.1 hrepr.1.isPohozaevCompetitor.2.1 hrepr.2.1
  exact Eq.mp (by rfl) hrad

end TfcTf000.CriticalProfile
