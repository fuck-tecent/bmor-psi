import Conjectures.Tfc.Tf029.AlphaZeroGroundCapture
import Conjectures.Tfc.Tf029.AlphaZeroThreshold
import Mathlib.Topology.Order.Basic
import Mathlib.Tactic.Linarith

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# Every-original-ground threshold error tends to zero

F040, strict shape-proof Section 2. Nonnegativity of the actual normalized
profile is transported through its genuine positive spatial scale. The
scalar constant is chosen before any alpha/state is selected. The literal
source deficit, already captured for every original ground, then forces
both actual integral errors to zero along an arbitrary filter. No error
limit, compactness, measurable representative or fixed branch is an input.
This is the threshold-error consumer, not yet its centered-ball geometry.
-/

noncomputable section
open MeasureTheory Filter
open scoped Topology

namespace TfcTf000.AlphaZero

theorem ground_normalizedProfile_nonnegativeAE {params : Parameters}
    {u : Profile params.N} (hu : IsGroundState params u) :
    NonnegativeAE (normalizedProfile params u) := by
  have hp := hu.isAdmissible
  have had := hu.isPohozaevCompetitor.1
  have hnz := hu.isPohozaevCompetitor.2.1
  have hc := normalizingAmplitude_pos hp had hnz
  have hell := normalizingRadius_pos hp had hnz
  have hnonnegative : NonnegativeAE u := hu.isSolution.2.1
  have hscaled := (Measure.quasiMeasurePreserving_smul
    (volume : Measure (Space params.N)) hell.ne').ae hnonnegative
  filter_upwards [hscaled] with x hx
  rw [normalizedProfile_apply]
  exact mul_nonneg hc.le hx

theorem ground_normalized_phase_error_integrable {params : Parameters}
    {u : Profile params.N} (hu : IsGroundState params u) (hq : 2 * params.p < params.q) :
    Integrable (fun x => |(normalizedProfile params u - phaseProfile (normalizedProfile params u)) x| ^ 2)
      (lebesgue params.N) ∧
    Integrable (absPow params.q
      (normalizedProfile params u - phaseProfile (normalizedProfile params u))) (lebesgue params.N) := by
  have hp := hu.isAdmissible
  have had := hu.isPohozaevCompetitor.1
  have hnz := hu.isPohozaevCompetitor.2.1
  have hs : (2 : ℝ) < 2 * params.p := by linarith [hp.p_gt_one]
  obtain ⟨C, hC, hi2, hiq, hbound⟩ := normalized_phase_error_bound hp
    (normalizedProfile_admissible hp had hnz) (ground_normalizedProfile_nonnegativeAE hu)
    hs hq (normalizedProfile_massL2 hp had hnz)
    (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1 / 2)
  exact ⟨hi2, hiq⟩

/-- The same constant controls every alpha and every original ground in
this arbitrary family; both error integrals are literal original quantities. -/
theorem ground_normalized_phase_error_tendsto {ι : Type*} {l : Filter ι}
    {N : ℕ} (hN : 1 ≤ N) {p q : ℝ} (hp : 1 < p) (hq : 2 * p < q)
    {alpha : ι → ℝ} {u : ι → Profile N}
    (ha : Tendsto alpha l (𝓝 (0 : ℝ))) (hpos : ∀ᶠ i in l, 0 < alpha i)
    (hu : ∀ᶠ i in l, IsGroundState (zeroParameters N p q (alpha i)) (u i)) :
    Tendsto (fun i => massL2 (normalizedProfile (zeroParameters N p q (alpha i)) (u i) -
      phaseProfile (normalizedProfile (zeroParameters N p q (alpha i)) (u i))) +
      localLq q (normalizedProfile (zeroParameters N p q (alpha i)) (u i) -
        phaseProfile (normalizedProfile (zeroParameters N p q (alpha i)) (u i)))) l (𝓝 (0 : ℝ)) := by
  have hs : (2 : ℝ) < 2 * p := by linarith
  have hPhi := ground_normalized_scalarDeficit_tendsto hN hp hq.le ha hpos hu
  apply tendsto_order.mpr
  constructor
  · intro b hb
    exact Eventually.of_forall fun i => hb.trans_le
      (add_nonneg (massL2_nonneg _) (localLq_nonneg _ _))
  · intro b hb
    let delta : ℝ := min (1 / 4) (b / 32)
    have hd : 0 < delta := lt_min (by norm_num) (by positivity)
    have hdfour : delta ≤ (1 / 4 : ℝ) := min_le_left _ _
    have hdb : delta ≤ b / 32 := min_le_right _ _
    have hdhalf : delta < (1 / 2 : ℝ) := hdfour.trans_lt (by norm_num)
    have hnear : 8 * delta ^ 2 < b / 2 := by
      nlinarith [mul_nonneg hd.le (sub_nonneg.mpr hdfour)]
    obtain ⟨C, hC, hbound⟩ := normalized_phase_error_bound_uniform hs hq hd hdhalf
    have hsmall : ∀ᶠ i in l, (∫ x, scalarDeficit q (2 * p)
        |normalizedProfile (zeroParameters N p q (alpha i)) (u i) x| ∂lebesgue N) < (b / 2) / C :=
      hPhi.eventually (eventually_lt_nhds (div_pos (half_pos hb) hC))
    filter_upwards [hu, hsmall] with i hui hi
    have hparams := hui.isAdmissible
    have had := hui.isPohozaevCompetitor.1
    have hnz := hui.isPohozaevCompetitor.2.1
    have hI := (hbound (zeroParameters N p q (alpha i)) rfl hparams
      (normalizedProfile (zeroParameters N p q (alpha i)) (u i))
      (normalizedProfile_admissible hparams had hnz) (ground_normalizedProfile_nonnegativeAE hui)
      (normalizedProfile_massL2 hparams had hnz)).2.2
    have htail : C * (∫ x, scalarDeficit q (2 * p)
        |normalizedProfile (zeroParameters N p q (alpha i)) (u i) x| ∂lebesgue N) < b / 2 := by
      simpa only [mul_comm] using (lt_div_iff₀ hC).mp hi
    have hmargin : 8 * delta ^ 2 + C * (∫ x : Space N, scalarDeficit q (2 * p)
        |normalizedProfile (zeroParameters N p q (alpha i)) (u i) x| ∂lebesgue N) < b := by
      linarith
    exact hI.trans_lt hmargin

theorem ground_normalized_phase_massL2_tendsto {ι : Type*} {l : Filter ι}
    {N : ℕ} (hN : 1 ≤ N) {p q : ℝ} (hp : 1 < p) (hq : 2 * p < q)
    {alpha : ι → ℝ} {u : ι → Profile N}
    (ha : Tendsto alpha l (𝓝 (0 : ℝ))) (hpos : ∀ᶠ i in l, 0 < alpha i)
    (hu : ∀ᶠ i in l, IsGroundState (zeroParameters N p q (alpha i)) (u i)) :
    Tendsto (fun i => massL2 (normalizedProfile (zeroParameters N p q (alpha i)) (u i) -
      phaseProfile (normalizedProfile (zeroParameters N p q (alpha i)) (u i)))) l (𝓝 (0 : ℝ)) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (ground_normalized_phase_error_tendsto hN hp hq ha hpos hu) ?_ ?_
  · exact Eventually.of_forall fun _ => massL2_nonneg _
  · exact Eventually.of_forall fun _ => le_add_of_nonneg_right (localLq_nonneg q _)

theorem ground_normalized_phase_localLq_tendsto {ι : Type*} {l : Filter ι}
    {N : ℕ} (hN : 1 ≤ N) {p q : ℝ} (hp : 1 < p) (hq : 2 * p < q)
    {alpha : ι → ℝ} {u : ι → Profile N}
    (ha : Tendsto alpha l (𝓝 (0 : ℝ))) (hpos : ∀ᶠ i in l, 0 < alpha i)
    (hu : ∀ᶠ i in l, IsGroundState (zeroParameters N p q (alpha i)) (u i)) :
    Tendsto (fun i => localLq q (normalizedProfile (zeroParameters N p q (alpha i)) (u i) -
      phaseProfile (normalizedProfile (zeroParameters N p q (alpha i)) (u i)))) l (𝓝 (0 : ℝ)) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (ground_normalized_phase_error_tendsto hN hp hq ha hpos hu) ?_ ?_
  · exact Eventually.of_forall fun _ => localLq_nonneg q _
  · exact Eventually.of_forall fun _ => le_add_of_nonneg_left (massL2_nonneg _)

end TfcTf000.AlphaZero
