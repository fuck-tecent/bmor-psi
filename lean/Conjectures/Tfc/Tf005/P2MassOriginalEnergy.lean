import Conjectures.Tfc.Tf005.P2MassInteractionConcavity
import Conjectures.Tfc.Tf005.P2MassProbabilityEnergy

-- Ported from the official TFC Apache-2.0 4.32.1 reference archive
-- (commit 243c7a8980cd5688cb28803d8a461ec88d290945) to the 4.36.0 toolchain.

/-!
# The original-ground closed energy consumer

The canonical densities of two actual original p=2 grounds minimize the
same probability energy because the original common mass is proved.  The
legal closed height curve has an entropy upper chord and an interaction
lower chord.  Global minimality therefore makes its actual energy constant
on [0,1], and its closed energy continuity follows.

This is the original-ground consumer, not a continuity theorem for every
pair of probability densities.  No fixed original mass, endpoint-energy
stationarity, H1 condition, continuity assumption or strictness premise is
added.  Strict interaction and the final translation-only conclusion are
separate consumers.
-/

noncomputable section
open MeasureTheory Set
open scoped Topology

namespace TfcTf000.P2Mass

open RadialBoundary OriginalPositiveInverse

theorem canonicalDensity_probabilityEnergy_minimizes {params : Parameters}
    {u : Profile params.N} (hu : IsGroundState params u) (hp2 : params.p = 2)
    (hq : 4 ≤ params.q) (wu : WeakRadialWitness u)
    {sigma : Profile params.N} (hsigma : DensityDomain params sigma) :
    probabilityEnergy params (massL2 u) (canonicalDensity (params := params) wu) ≤
      probabilityEnergy params (massL2 u) sigma := by
  have hae := (ground_canonical_p_eq_two wu hu hp2).1
  have hrep := (isGroundState_congr_ae hae).mp hu
  have hmass := massL2_congr_ae hae
  have hmin := ground_probabilityEnergy_minimizes hrep hp2 hq hsigma
  rw [← hmass] at hmin
  exact hmin

theorem original_canonical_probabilityEnergy_eq {params : Parameters}
    {u v : Profile params.N} (hu : IsGroundState params u) (hv : IsGroundState params v)
    (hp2 : params.p = 2) (hq : 4 ≤ params.q)
    (wu : WeakRadialWitness u) (wv : WeakRadialWitness v) :
    probabilityEnergy params (massL2 u) (canonicalDensity (params := params) wu) =
      probabilityEnergy params (massL2 u) (canonicalDensity (params := params) wv) := by
  have hmass : massL2 u = massL2 v := (original_common_moments hu hv).2.2.1
  have hforward := canonicalDensity_probabilityEnergy_minimizes hu hp2 hq wu
    (canonicalDensity_domain hv hp2 wv)
  have hback := canonicalDensity_probabilityEnergy_minimizes hv hp2 hq wv
    (canonicalDensity_domain hu hp2 wu)
  rw [← hmass] at hback
  exact le_antisymm hforward hback

theorem densityCurve_original_probabilityEnergy_chord {params : Parameters}
    {u v : Profile params.N} (hu : IsGroundState params u) (hv : IsGroundState params v)
    (hp2 : params.p = 2) (hq : 4 ≤ params.q)
    (wu : WeakRadialWitness u) (wv : WeakRadialWitness v)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    probabilityEnergy params (massL2 u) (densityCurve params.N
      (canonicalDensity (params := params) wu) (canonicalDensity (params := params) wv) t) ≤
      (1 - t) * probabilityEnergy params (massL2 u) (canonicalDensity (params := params) wu) +
        t * probabilityEnergy params (massL2 u) (canonicalDensity (params := params) wv) := by
  have hA := hu.isPohozaevCompetitor.1.massL2_pos hu.isPohozaevCompetitor.2.1
  have hm := entropyExponent_ge_two hq
  have hden : 0 < entropyExponent params - 1 := by linarith
  have hcoeff : 0 ≤ gamma params (massL2 u) / 2 :=
    (div_pos (gamma_pos hq hA) two_pos).le
  have hentropy := densityCurve_original_entropy_convex hu hv hp2 hq wu wv ht
  have hinteraction := densityCurve_original_interaction_concave hu hv hp2 wu wv ht
  have hgeneric (I0 I1 It D0 D1 Dt : ℝ)
      (hI : It ≤ (1 - t) * I0 + t * I1)
      (hD : (1 - t) * D0 + t * D1 ≤ Dt) :
      It / (entropyExponent params - 1) - gamma params (massL2 u) / 2 * Dt ≤
        (1 - t) * (I0 / (entropyExponent params - 1) - gamma params (massL2 u) / 2 * D0) +
          t * (I1 / (entropyExponent params - 1) - gamma params (massL2 u) / 2 * D1) := by
    calc
      _ ≤ ((1 - t) * I0 + t * I1) / (entropyExponent params - 1) -
          gamma params (massL2 u) / 2 * ((1 - t) * D0 + t * D1) :=
        sub_le_sub (div_le_div_of_nonneg_right hI hden.le)
          (mul_le_mul_of_nonneg_left hD hcoeff)
      _ = _ := by ring
  simp only [probabilityEnergy_eq]
  exact hgeneric _ _ _ _ _ _ hentropy hinteraction

theorem densityCurve_original_probabilityEnergy_constant {params : Parameters}
    {u v : Profile params.N} (hu : IsGroundState params u) (hv : IsGroundState params v)
    (hp2 : params.p = 2) (hq : 4 ≤ params.q)
    (wu : WeakRadialWitness u) (wv : WeakRadialWitness v)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    probabilityEnergy params (massL2 u) (densityCurve params.N
      (canonicalDensity (params := params) wu) (canonicalDensity (params := params) wv) t) =
      probabilityEnergy params (massL2 u) (canonicalDensity (params := params) wu) := by
  have hlower := canonicalDensity_probabilityEnergy_minimizes hu hp2 hq wu
    (densityCurve_original_domain hu hv hp2 wu wv ht)
  have hchord := densityCurve_original_probabilityEnergy_chord hu hv hp2 hq wu wv ht
  have hends := original_canonical_probabilityEnergy_eq hu hv hp2 hq wu wv
  have hupper : probabilityEnergy params (massL2 u) (densityCurve params.N
      (canonicalDensity (params := params) wu) (canonicalDensity (params := params) wv) t) ≤
      probabilityEnergy params (massL2 u) (canonicalDensity (params := params) wu) := by
    calc
      _ ≤ (1 - t) * probabilityEnergy params (massL2 u) (canonicalDensity (params := params) wu) +
          t * probabilityEnergy params (massL2 u) (canonicalDensity (params := params) wv) := hchord
      _ = _ := by rw [← hends]; ring
  exact le_antisymm hupper hlower

theorem densityCurve_original_probabilityEnergy_continuousOn {params : Parameters}
    {u v : Profile params.N} (hu : IsGroundState params u) (hv : IsGroundState params v)
    (hp2 : params.p = 2) (hq : 4 ≤ params.q)
    (wu : WeakRadialWitness u) (wv : WeakRadialWitness v) :
    ContinuousOn (fun t : ℝ => probabilityEnergy params (massL2 u) (densityCurve params.N
      (canonicalDensity (params := params) wu) (canonicalDensity (params := params) wv) t))
      (Icc (0 : ℝ) 1) := by
  apply (continuousOn_const : ContinuousOn (fun _ : ℝ =>
    probabilityEnergy params (massL2 u) (canonicalDensity (params := params) wu))
      (Icc (0 : ℝ) 1)).congr
  intro t ht
  exact densityCurve_original_probabilityEnergy_constant hu hv hp2 hq wu wv ht

end TfcTf000.P2Mass
