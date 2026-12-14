import Conjectures.Tfc.Tf029.CriticalProfilePolarizationExtremum
import Conjectures.Tfc.Tf000.BallRadial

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
