import Conjectures.Tfc.Tf029.CriticalProfilePolarizationScore

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# A genuine weighted-maximizing finite-polarization sequence

The classical supporting consumer in TF029 Section 1, from Burchard
Proposition 2.13. A scalar supremum of ACTUAL finite inward words produces
an ACTUAL maximizing sequence. The proved orbit compactness and score
continuity give a uniform limit at that supremum. Appending every strict
inward polarization to the words gives the same upper bound, so actual
equality forces that limit fixed pointwise. No orbit-closure maximizer,
compactness, fixedness or rearrangement convergence is a premise.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace

namespace TfcTf000.CriticalProfile
open HalfspacePolarization

/-- Actual finite words yield a uniform limit fixed by EVERY strict
origin-containing polarization. This does not yet assert equimeasurability
or Riesz comparison; those need their actual remaining consumers. -/
theorem exists_fixed_finite_inward_uniform_limit {N : ℕ} {f : Profile N}
    {K : NNReal} {B R : ℝ} (hR : 0 ≤ R) (hf : LipschitzWith K f)
    (hB : ∀ x, 0 ≤ f x ∧ f x ≤ B)
    (hsupport : ∀ x, R < ‖x‖ → f x = 0) :
    ∃ v : Profile N, LipschitzWith K v ∧ (∀ x, 0 ≤ v x ∧ v x ≤ B) ∧
      (∀ x, R < ‖x‖ → v x = 0) ∧
      (∀ n : Space N, ‖n‖ = 1 → ∀ t : ℝ, t < 0 → polarize n t v = v) ∧
      ∃ g : ℕ → Profile N, (∀ j, FiniteInwardPolarization f (g j)) ∧
        TendstoUniformly g v atTop := by
  classical
  let S : Set ℝ := {a | ∃ g : Profile N, FiniteInwardPolarization f g ∧ radialScore g = a}
  have hne : S.Nonempty := ⟨radialScore f, f, FiniteInwardPolarization.refl, rfl⟩
  have hbd : BddAbove S := by
    refine ⟨0, ?_⟩
    rintro a ⟨g, hg, rfl⟩
    exact radialScore_nonpos (fun x => ((hg.test_class hf hB hsupport).2.1 x).1)
  obtain ⟨a, haMono, haLimit, haMem⟩ := exists_seq_tendsto_sSup hne hbd
  have hex (j : ℕ) : ∃ g : Profile N, FiniteInwardPolarization f g ∧ radialScore g = a j :=
    haMem j
  choose g hg hscore using hex
  obtain ⟨sigma, hsigma, v, hvLip, hvB, hvSupport, hUniform⟩ :=
    finite_inward_orbit_uniform_subsequence hf hB hsupport hg
  have hdata (j : ℕ) := (hg (sigma j)).test_class hf hB hsupport
  have hScoreV : Tendsto (fun j => radialScore (g (sigma j))) atTop (𝓝 (radialScore v)) :=
    radialScore_tendsto_of_uniform hR (fun j => (hdata j).1.continuous)
      (fun j => (hdata j).2.1) (fun j => (hdata j).2.2) hUniform
  have hScoreSup : Tendsto (fun j => radialScore (g (sigma j))) atTop (𝓝 (sSup S)) := by
    simpa only [Function.comp_def, hscore] using haLimit.comp hsigma.tendsto_atTop
  have hVSup : radialScore v = sSup S := tendsto_nhds_unique hScoreV hScoreSup
  have hfixed (n : Space N) (hn : ‖n‖ = 1) (t : ℝ) (ht : t < 0) :
      polarize n t v = v := by
    have hPolUniform : TendstoUniformly (fun j => polarize n t (g (sigma j)))
        (polarize n t v) atTop := polarize_tendstoUniformly hUniform n t
    have hPolData (j : ℕ) :=
      (FiniteInwardPolarization.step (hg (sigma j)) n t hn ht.le).test_class hf hB hsupport
    have hPolScore : Tendsto (fun j => radialScore (polarize n t (g (sigma j)))) atTop
        (𝓝 (radialScore (polarize n t v))) :=
      radialScore_tendsto_of_uniform hR (fun j => (hPolData j).1.continuous)
        (fun j => (hPolData j).2.1) (fun j => (hPolData j).2.2) hPolUniform
    have hUpper : radialScore (polarize n t v) ≤ sSup S := by
      apply le_of_tendsto hPolScore
      apply Eventually.of_forall
      intro j
      exact le_csSup hbd ⟨polarize n t (g (sigma j)),
        FiniteInwardPolarization.step (hg (sigma j)) n t hn ht.le, rfl⟩
    have hLower : radialScore v ≤ radialScore (polarize n t v) :=
      radialScore_polarize_ge hvLip (fun x => (hvB x).1) hvSupport hn ht.le
    have hEqual : radialScore (polarize n t v) = radialScore v :=
      le_antisymm (hUpper.trans_eq hVSup.symm) hLower
    exact polarize_eq_of_radialScore_eq hvLip (fun x => (hvB x).1) hvSupport hn ht hEqual
  exact ⟨v, hvLip, hvB, hvSupport, hfixed, (fun j => g (sigma j)),
    (fun j => hg (sigma j)), hUniform⟩

end TfcTf000.CriticalProfile
