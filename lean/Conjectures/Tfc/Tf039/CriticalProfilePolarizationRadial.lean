import Conjectures.Tfc.Tf000.BallRadial
import Conjectures.Tfc.Tf039.CriticalProfilePolarizationScore

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

section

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
end
end


section

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# Actual radial geometry of the fixed inward-polarization limit

Burchard Lemma 2.11 / Proposition 2.13, the classical supporting dependency
of original TF029 Section 1. Reuse the proved actual midpoint-reflection
geometry from BallRadial. Strict unequal radii give a genuine inward plane;
continuous outward perturbations pay equal radii. No radiality, prescribed
rearrangement or origin bound is an input to the final finite-orbit consumer.
The full finite-power approximation and Riesz comparison remain separate.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace

namespace TfcTf000.CriticalProfile
open HalfspacePolarization PolarizationOrbit

theorem reflection_neg_normal {N : ℕ} {n : Space N} (hn : ‖n‖ = 1)
    (t : ℝ) (x : Space N) : reflection (-n) (-t) x = reflection n t x := by
  have hn' : ‖-n‖ = 1 := by simpa only [norm_neg] using hn
  rw [reflection_apply hn', reflection_apply hn]
  have hc : 2 * (⟪-n, x⟫_ℝ - (-t)) = -(2 * (⟪n, x⟫_ℝ - t)) := by
    simp only [inner_neg_left]
    ring
  rw [hc, neg_smul, smul_neg, neg_neg]

/-- Reuse the actual midpoint reflection, then choose its orientation
from the genuine strict norm gap. The plane strictly contains the origin
on the preferred side, and really sends the nearer point to the farther. -/
theorem exists_strict_inward_reflection_of_norm_lt {N : ℕ} {x y : Space N}
    (hxy : ‖x‖ < ‖y‖) :
    ∃ n : Space N, ‖n‖ = 1 ∧ ∃ t : ℝ, t < 0 ∧
      t < ⟪n, x⟫_ℝ ∧ reflection n t x = y := by
  let a : Space N := (1 / 2 : ℝ) • (x + y)
  have hne : x ≠ y := by intro he; simpa only [he, lt_self_iff_false] using hxy
  have hr : ‖x - a‖ = ‖y - a‖ := by
    have hv : y - a = -(x - a) := by dsimp [a]; module
    rw [hv, norm_neg]
  obtain ⟨n, hn, hswap⟩ := BallRadial.exists_reflection_of_same_center_norm hne hr
  let t : ℝ := ⟪n, a⟫_ℝ
  have hswap' : reflection n t x = y := hswap
  have hgap : 0 < ‖y‖ ^ 2 - ‖x‖ ^ 2 :=
    sub_pos.mpr ((sq_lt_sq₀ (norm_nonneg x) (norm_nonneg y)).mpr hxy)
  have hprod : 0 < 4 * (⟪n, x⟫_ℝ - t) * (-t) := by
    rw [← reflection_norm_sq_gap hn t x, hswap']
    exact hgap
  have htne : t ≠ 0 := by
    intro he
    simp only [he, neg_zero, mul_zero, lt_self_iff_false] at hprod
  have hpreferred (n' : Space N) (hn' : ‖n'‖ = 1) (t' : ℝ)
      (ht' : t' < 0) (hswap'' : reflection n' t' x = y) : t' < ⟪n', x⟫_ℝ := by
    have hp : 0 < 4 * (⟪n', x⟫_ℝ - t') * (-t') := by
      rw [← reflection_norm_sq_gap hn' t' x, hswap'']
      exact hgap
    by_contra! hle
    have hnp : 4 * (⟪n', x⟫_ℝ - t') * (-t') ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (sub_nonpos.mpr hle))
        (neg_nonneg.mpr ht'.le)
    exact (not_lt_of_ge hnp) hp
  by_cases ht : t < 0
  · exact ⟨n, hn, t, ht, hpreferred n hn t ht hswap', hswap'⟩
  · have htpos : 0 < t := lt_of_le_of_ne (le_of_not_gt ht) htne.symm
    have hn' : ‖-n‖ = 1 := by simpa only [norm_neg] using hn
    have hswap'' : reflection (-n) (-t) x = y :=
      (reflection_neg_normal hn t x).trans hswap'
    have ht' : -t < 0 := by linarith
    exact ⟨-n, hn', -t, ht', hpreferred (-n) hn' (-t) ht' hswap'', hswap''⟩

theorem norm_strict_order_of_fixed_inward {N : ℕ} {v : Profile N}
    (hfixed : ∀ n : Space N, ‖n‖ = 1 → ∀ t : ℝ, t < 0 → polarize n t v = v)
    {x y : Space N} (hxy : ‖x‖ < ‖y‖) : v y ≤ v x := by
  obtain ⟨n, hn, t, ht, hx, hswap⟩ := exists_strict_inward_reflection_of_norm_lt hxy
  have hp := congrFun (hfixed n hn t ht) x
  rw [polarize_of_height_ge hn hx.le, hswap] at hp
  exact (le_max_right _ _).trans_eq hp

/-- Equal radii are paid by actual outward perturbations and continuity,
not by incorrectly asserting a strict zero-offset score gain. -/
theorem norm_order_of_fixed_inward {N : ℕ} {v : Profile N} (hv : Continuous v)
    (hfixed : ∀ n : Space N, ‖n‖ = 1 → ∀ t : ℝ, t < 0 → polarize n t v = v)
    {x y : Space N} (hxy : ‖x‖ ≤ ‖y‖) : v y ≤ v x := by
  by_cases hy : y = 0
  · have hx : x = 0 := norm_eq_zero.mp (le_antisymm (by simpa only [hy, norm_zero] using hxy)
      (norm_nonneg x))
    simp only [hx, hy, le_refl]
  · have hypos : 0 < ‖y‖ := norm_pos_iff.mpr hy
    let c : ℕ → ℝ := fun j => 1 + 1 / ((j : ℝ) + 1)
    let z : ℕ → Space N := fun j => c j • y
    have hc : Tendsto c atTop (𝓝 (1 : ℝ)) := by
      simpa only [add_zero] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).add
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hz : Tendsto z atTop (𝓝 y) := by
      simpa only [one_smul] using hc.smul
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => y) atTop (𝓝 y))
    apply le_of_tendsto (hv.tendsto y |>.comp hz)
    apply Eventually.of_forall
    intro j
    have hcpos : 0 < c j := by dsimp [c]; positivity
    have hcgt : 1 < c j := by
      dsimp [c]
      have he : 0 < 1 / ((j : ℝ) + 1) := by positivity
      linarith
    have hynorm : ‖y‖ < ‖z j‖ := by
      change ‖y‖ < ‖c j • y‖
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hcpos]
      nlinarith
    exact norm_strict_order_of_fixed_inward hfixed (hxy.trans_lt hynorm)

/-- Actual pointwise radial decreasing content of the continuous fixed
profile, on every positive radius and at every nonzero spatial point. -/
theorem radial_content_of_fixed_inward {N : ℕ} (hN : 1 ≤ N) {v : Profile N}
    (hv : Continuous v) (hnn : ∀ x, 0 ≤ v x)
    (hfixed : ∀ n : Space N, ‖n‖ = 1 → ∀ t : ℝ, t < 0 → polarize n t v = v) :
    ∃ U : ℝ → ℝ, AntitoneOn U (Ioi 0) ∧ (∀ r, 0 < r → 0 ≤ U r) ∧
      (∀ x : Space N, x ≠ 0 → v x = U ‖x‖) := by
  let i : Fin N := ⟨0, by omega⟩
  let e : Space N := ReflectionCenter.axis i
  have he : ‖e‖ = 1 := ReflectionCenter.axis_norm i
  let U : ℝ → ℝ := fun r => v (r • e)
  have hnorm (r : ℝ) (hr : 0 ≤ r) : ‖r • e‖ = r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr, he, mul_one]
  refine ⟨U, ?_, fun r _ => hnn (r • e), ?_⟩
  · intro r hr s hs hrs
    exact norm_order_of_fixed_inward hv hfixed
      (by simpa only [hnorm r hr.le, hnorm s hs.le] using hrs)
  · intro x hx
    have heq : ‖x‖ = ‖‖x‖ • e‖ := (hnorm ‖x‖ (norm_nonneg x)).symm
    exact le_antisymm (norm_order_of_fixed_inward hv hfixed heq.symm.le)
      (norm_order_of_fixed_inward hv hfixed heq.le)

/-- The actual finite inward-polarization construction now supplies the
radial content as a conclusion. Positive-superlevel distributions and the
Riesz integral comparison are still separately required. -/
theorem exists_radial_finite_inward_uniform_limit {N : ℕ} (hN : 1 ≤ N)
    {f : Profile N} {K : NNReal} {B R : ℝ} (hR : 0 ≤ R) (hf : LipschitzWith K f)
    (hB : ∀ x, 0 ≤ f x ∧ f x ≤ B) (hsupport : ∀ x, R < ‖x‖ → f x = 0) :
    ∃ v : Profile N, LipschitzWith K v ∧ (∀ x, 0 ≤ v x ∧ v x ≤ B) ∧
      (∀ x, R < ‖x‖ → v x = 0) ∧
      (∃ U : ℝ → ℝ, AntitoneOn U (Ioi 0) ∧ (∀ r, 0 < r → 0 ≤ U r) ∧
        ∀ x : Space N, x ≠ 0 → v x = U ‖x‖) ∧
      ∃ g : ℕ → Profile N, (∀ j, FiniteInwardPolarization f (g j)) ∧
        TendstoUniformly g v atTop := by
  obtain ⟨v, hv, hVB, hVR, hfix, g, hg, hlim⟩ :=
    exists_fixed_finite_inward_uniform_limit hR hf hB hsupport
  exact ⟨v, hv, hVB, hVR, radial_content_of_fixed_inward hN hv.continuous
    (fun x => (hVB x).1) hfix, g, hg, hlim⟩

end TfcTf000.CriticalProfile
end
end
