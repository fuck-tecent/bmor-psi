import Conjectures.Tfc.Tf005.P2MassOriginalEnergy
import Conjectures.Tfc.Tf005.P2MassInteractionStrictness
import Conjectures.Tfc.Tf000.OriginalSymmetry
import Conjectures.Tfc.Tf001.FinalRadialJump

-- Ported from the official TFC Apache-2.0 4.32.1 reference archive
-- (commit 243c7a8980cd5688cb28803d8a461ec88d290945) to the 4.36.0 toolchain.

/-!
# The literal original p=2 uniqueness consumer

Different actual canonical densities give a strict upper energy chord.
Their legal closed height curve has the original common minimum energy,
so the midpoint forces equality of the canonical densities.  The common
positive mass and the proved square-root reconstruction recover the
centered original functions almost everywhere.  The original symmetry
consumer then yields translation equivalence for every original ground.

All admissible dimensions including N=1 and every real q>=4 including
q=4 are retained.  Original IsGroundState inputs supply N>=1 and
0<alpha<N; its quantified competitors remain all real L2/Lq profiles on
their own Pohozaev manifold.  There is no original fixed mass, radial,
H1, energy-continuity, convexity or uniqueness premise.
-/

noncomputable section
open MeasureTheory Set

namespace TfcTf000.P2Mass

open RadialBoundary OriginalPositiveInverse OriginalSymmetry

theorem densityCurve_original_probabilityEnergy_strict {params : Parameters}
    {u v : Profile params.N} (hu : IsGroundState params u) (hv : IsGroundState params v)
    (hp2 : params.p = 2) (hq : 4 ≤ params.q)
    (wu : WeakRadialWitness u) (wv : WeakRadialWitness v)
    (hne : canonicalDensity (params := params) wu ≠ canonicalDensity (params := params) wv)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    probabilityEnergy params (massL2 u) (densityCurve params.N
      (canonicalDensity (params := params) wu) (canonicalDensity (params := params) wv) t) <
      (1 - t) * probabilityEnergy params (massL2 u) (canonicalDensity (params := params) wu) +
        t * probabilityEnergy params (massL2 u) (canonicalDensity (params := params) wv) := by
  have hA := hu.isPohozaevCompetitor.1.massL2_pos hu.isPohozaevCompetitor.2.1
  have hm := entropyExponent_ge_two hq
  have hden : 0 < entropyExponent params - 1 := by linarith
  have hcoeff : 0 < gamma params (massL2 u) / 2 := div_pos (gamma_pos hq hA) two_pos
  have hentropy := densityCurve_original_entropy_convex hu hv hp2 hq wu wv ⟨ht.1.le, ht.2.le⟩
  have hinteraction := densityCurve_original_interaction_strict hu hv hp2 wu wv hne ht
  have hgeneric (I0 I1 It D0 D1 Dt : ℝ)
      (hI : It ≤ (1 - t) * I0 + t * I1)
      (hD : (1 - t) * D0 + t * D1 < Dt) :
      It / (entropyExponent params - 1) - gamma params (massL2 u) / 2 * Dt <
        (1 - t) * (I0 / (entropyExponent params - 1) - gamma params (massL2 u) / 2 * D0) +
          t * (I1 / (entropyExponent params - 1) - gamma params (massL2 u) / 2 * D1) := by
    have hIdiv := div_le_div_of_nonneg_right hI hden.le
    have hDmul := mul_lt_mul_of_pos_left hD hcoeff
    calc
      _ < ((1 - t) * I0 + t * I1) / (entropyExponent params - 1) -
          gamma params (massL2 u) / 2 * ((1 - t) * D0 + t * D1) := by
        linarith only [hIdiv, hDmul]
      _ = _ := by ring
  simp only [probabilityEnergy_eq]
  exact hgeneric _ _ _ _ _ _ hentropy hinteraction

theorem original_canonicalDensity_eq {params : Parameters}
    {u v : Profile params.N} (hu : IsGroundState params u) (hv : IsGroundState params v)
    (hp2 : params.p = 2) (hq : 4 ≤ params.q)
    (wu : WeakRadialWitness u) (wv : WeakRadialWitness v) :
    canonicalDensity (params := params) wu = canonicalDensity (params := params) wv := by
  classical
  by_contra hne
  have ht : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have hstrict := densityCurve_original_probabilityEnergy_strict hu hv hp2 hq wu wv hne ht
  have hconstant := densityCurve_original_probabilityEnergy_constant hu hv hp2 hq wu wv
    (show (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 from ⟨ht.1.le, ht.2.le⟩)
  have hends := original_canonical_probabilityEnergy_eq hu hv hp2 hq wu wv
  rw [hconstant, ← hends] at hstrict
  linarith

theorem original_centered_p2_ground_ae_eq {params : Parameters}
    {u v : Profile params.N} (hu : IsGroundState params u) (hv : IsGroundState params v)
    (hp2 : params.p = 2) (hq : 4 ≤ params.q)
    (wu : WeakRadialWitness u) (wv : WeakRadialWitness v) :
    u =ᵐ[lebesgue params.N] v := by
  have haeu := (ground_canonical_p_eq_two wu hu hp2).1
  have haev := (ground_canonical_p_eq_two wv hv hp2).1
  have hmass : massL2 u = massL2 v := (original_common_moments hu hv).2.2.1
  have hAu := hu.isPohozaevCompetitor.1.massL2_pos hu.isPohozaevCompetitor.2.1
  have hAv := hv.isPohozaevCompetitor.1.massL2_pos hv.isPohozaevCompetitor.2.1
  have hRu : 0 < massL2 (quadraticGroundRepresentative (params := params) wu) := by
    rw [← massL2_congr_ae haeu]
    exact hAu
  have hRv : 0 < massL2 (quadraticGroundRepresentative (params := params) wv) := by
    rw [← massL2_congr_ae haev]
    exact hAv
  have hnnu : NonnegativeAE (quadraticGroundRepresentative (params := params) wu) :=
    Filter.Eventually.of_forall (quadraticGroundRepresentative_nonnegative wu)
  have hnnv : NonnegativeAE (quadraticGroundRepresentative (params := params) wv) :=
    Filter.Eventually.of_forall (quadraticGroundRepresentative_nonnegative wv)
  have hlu := liftDensity_normalizedDensity hnnu hRu
  have hlv := liftDensity_normalizedDensity hnnv hRv
  change liftDensity (massL2 (quadraticGroundRepresentative (params := params) wu))
    (canonicalDensity (params := params) wu) =ᵐ[lebesgue params.N]
      quadraticGroundRepresentative (params := params) wu at hlu
  change liftDensity (massL2 (quadraticGroundRepresentative (params := params) wv))
    (canonicalDensity (params := params) wv) =ᵐ[lebesgue params.N]
      quadraticGroundRepresentative (params := params) wv at hlv
  rw [← massL2_congr_ae haeu] at hlu
  rw [← massL2_congr_ae haev, ← hmass] at hlv
  have hcanonical := original_canonicalDensity_eq hu hv hp2 hq wu wv
  rw [← hcanonical] at hlv
  exact haeu.trans (hlu.symm.trans (hlv.trans haev.symm))

/-- The exact original translation-only uniqueness predicate for p=2,
every real q>=4, and every original admissible dimension and alpha. -/
theorem original_p2_groundStateUniqueness {params : Parameters}
    (hp2 : params.p = 2) (hq : 4 ≤ params.q) : GroundStateUniqueness params := by
  intro u v hu hv
  obtain ⟨u0, hu0, htu, hwu⟩ := original_ground_has_translated_weakRadialWitness hu
  obtain ⟨v0, hv0, htv, hwv⟩ := original_ground_has_translated_weakRadialWitness hv
  obtain ⟨wu⟩ := hwu
  obtain ⟨wv⟩ := hwv
  have heq := original_centered_p2_ground_ae_eq hu0 hv0 hp2 hq wu wv
  have hcenter : TranslationEquivalent u0 v0 := by
    refine ⟨0, ?_⟩
    simpa only [translate_zero] using heq
  exact htu.trans (hcenter.trans htv.symm)

/-- The exact original same-center radial uniqueness predicate for p=2,
every real q>=4, and every original admissible dimension and alpha. -/
theorem original_radial_p2_groundStateUniqueness {params : Parameters}
    (hp2 : params.p = 2) (hq : 4 ≤ params.q) : RadialGroundStateUniqueness params := by
  intro u v hu hv hru hrv
  obtain ⟨wu⟩ := exists_weakRadialWitness_of_radialNonincreasingAtOrigin hru hu.isSolution.2.1
  obtain ⟨wv⟩ := exists_weakRadialWitness_of_radialNonincreasingAtOrigin hrv hv.isSolution.2.1
  exact original_centered_p2_ground_ae_eq hu hv hp2 hq wu wv

end TfcTf000.P2Mass
