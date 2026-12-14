import Conjectures.Tfc.Tf004.OriginalInverse
import Conjectures.Tfc.Tf010.Pgt2NearNewtonParameters
import Mathlib.Tactic

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

/-!
# The genuine positive trial inverse across the original jump level

F047 / TF010, matched component Sections 1 and 3. The constructed generic
inverse from OriginalInverse is reused on the ray starting strictly between
the turning amplitude and the actual jump. Thus beta is an INTERIOR image
value, and arbitrary nearby trial inputs a little below beta are legal.
No smooth continuation of the physical exterior zero density is asserted.
The original ground inverse is recovered at every input at least beta.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace TfcTf000.Pgt2NearNewton
open TfcTf000.BoundaryScalar TfcTf000.OriginalPositiveInverse

def trialLower (p q : ℝ) : ℝ :=
  (lambdaStar p q + jumpValue p q) / 2

def trialInverse (p q : ℝ) : ℝ → ℝ :=
  branchInverse p q (trialLower p q)

def trialDensity (p q t : ℝ) : ℝ :=
  branchDensity p q (trialLower p q) t

theorem trialLower_bounds {p q : ℝ} (hp : 2 < p) (hpq : p < q) :
    0 < trialLower p q ∧ lambdaStar p q < trialLower p q ∧
      trialLower p q < jumpValue p q := by
  have hstar := lambdaStar_pos hp hpq
  have hgap := strict_threshold_of_power hp hpq (TfcTf000.Endpoint.jumpValue_pos hp hpq)
    (TfcTf000.Endpoint.jumpValue_power hp hpq)
  unfold trialLower
  constructor
  · linarith
  constructor <;> linarith

theorem boundary_derivative_pos_above_turning {p q s : ℝ}
    (hp : 2 < p) (hpq : p < q) (hs : lambdaStar p q < s) :
    0 < deriv (boundaryNonlinearity p q) s := by
  have hs0 := (lambdaStar_pos hp hpq).trans hs
  have hpow := Real.rpow_lt_rpow (lambdaStar_pos hp hpq).le hs
    (by linarith : 0 < q - 2)
  rw [lambdaStar_power hp hpq] at hpow
  have hmul := (div_lt_iff₀ (sub_pos.mpr hpq)).mp hpow
  rw [(hasDerivAt_boundaryNonlinearity hs0).deriv]
  apply mul_pos (Real.rpow_pos_of_pos hs0 _)
  nlinarith

theorem trialBoundary_strictMonoOn {p q : ℝ} (hp : 2 < p) (hpq : p < q) :
    StrictMonoOn (boundaryNonlinearity p q) (Ici (trialLower p q)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _)
  · intro s hs
    have hs0 := (trialLower_bounds hp hpq).1.trans_le (Set.mem_Ici.mp hs)
    exact (hasDerivAt_boundaryNonlinearity hs0).continuousAt.continuousWithinAt
  · intro s hs
    exact boundary_derivative_pos_above_turning hp hpq
      ((trialLower_bounds hp hpq).2.1.trans_le (Set.mem_Ici.mp (interior_subset hs)))

theorem trialBoundary_continuousOn {p q : ℝ} (hp : 2 < p) (hpq : p < q) :
    ContinuousOn (boundaryNonlinearity p q) (Ici (trialLower p q)) := by
  intro s hs
  exact (hasDerivAt_boundaryNonlinearity
    ((trialLower_bounds hp hpq).1.trans_le (Set.mem_Ici.mp hs))).continuousAt.continuousWithinAt

theorem trialCutoff_lt_beta {p q : ℝ} (hp : 2 < p) (hpq : p < q) :
    boundaryNonlinearity p q (trialLower p q) < jumpLevel p q := by
  exact trialBoundary_strictMonoOn hp hpq (Set.mem_Ici.mpr le_rfl)
    (Set.mem_Ici.mpr (trialLower_bounds hp hpq).2.2.le)
    (trialLower_bounds hp hpq).2.2

theorem trialInverse_left {p q s : ℝ} (hp : 2 < p) (hpq : p < q)
    (hs : trialLower p q ≤ s) :
    trialInverse p q (boundaryNonlinearity p q s) = s :=
  branchInverse_left (trialBoundary_strictMonoOn hp hpq) hs

theorem trialInverse_mem_and_right {p q t : ℝ} (hp : 2 < p) (hpq : p < q)
    (ht : boundaryNonlinearity p q (trialLower p q) < t) :
    trialLower p q < trialInverse p q t ∧
      boundaryNonlinearity p q (trialInverse p q t) = t := by
  exact ⟨branchInverse_gt (trialBoundary_strictMonoOn hp hpq)
      (trialBoundary_continuousOn hp hpq) hpq ht,
    (branchInverse_mem_and_right (trialBoundary_strictMonoOn hp hpq)
      (trialBoundary_continuousOn hp hpq) hpq ht.le).2⟩

theorem trialInverse_contDiffAt {p q t : ℝ} (hp : 2 < p) (hpq : p < q)
    (ht : boundaryNonlinearity p q (trialLower p q) < t) :
    ContDiffAt ℝ ∞ (trialInverse p q) t := by
  apply branchInverse_contDiffAt (trialLower_bounds hp hpq).1.le
    (trialBoundary_strictMonoOn hp hpq) (trialBoundary_continuousOn hp hpq) hpq _ ht
  intro s hs
  exact boundary_derivative_pos_above_turning hp hpq
    ((trialLower_bounds hp hpq).2.1.trans hs)

theorem trialInverse_hasDerivAt {p q t : ℝ} (hp : 2 < p) (hpq : p < q)
    (ht : boundaryNonlinearity p q (trialLower p q) < t) :
    HasDerivAt (trialInverse p q)
      (deriv (boundaryNonlinearity p q) (trialInverse p q t))⁻¹ t := by
  apply branchInverse_hasDerivAt (trialLower_bounds hp hpq).1.le
    (trialBoundary_strictMonoOn hp hpq) (trialBoundary_continuousOn hp hpq) hpq _ ht
  intro s hs
  exact boundary_derivative_pos_above_turning hp hpq
    ((trialLower_bounds hp hpq).2.1.trans hs)

theorem trialInverse_eq_jumpInverse {p q t : ℝ} (hp : 2 < p) (hpq : p < q)
    (ht : jumpLevel p q ≤ t) :
    trialInverse p q t = branchInverse p q (jumpValue p q) t := by
  have hc : ContinuousOn (boundaryNonlinearity p q) (Ici (jumpValue p q)) := by
    intro s hs
    exact (hasDerivAt_boundaryNonlinearity
      ((TfcTf000.Endpoint.jumpValue_pos hp hpq).trans_le (Set.mem_Ici.mp hs))).continuousAt.continuousWithinAt
  obtain ⟨hs, heq⟩ := branchInverse_mem_and_right
    (TfcTf000.Endpoint.boundary_strictMonoOn_jump_branch hp hpq) hc hpq ht
  have h := trialInverse_left hp hpq ((trialLower_bounds hp hpq).2.2.le.trans hs)
  rw [heq] at h
  exact h

theorem trialInverse_at_beta {p q : ℝ} (hp : 2 < p) (hpq : p < q) :
    trialInverse p q (jumpLevel p q) = jumpValue p q :=
  trialInverse_left hp hpq (trialLower_bounds hp hpq).2.2.le

theorem trialDensity_contDiffAt {p q t : ℝ} (hp : 2 < p) (hpq : p < q)
    (ht : boundaryNonlinearity p q (trialLower p q) < t) :
    ContDiffAt ℝ ∞ (trialDensity p q) t := by
  apply branchDensity_contDiffAt (trialLower_bounds hp hpq).1.le
    (trialBoundary_strictMonoOn hp hpq) (trialBoundary_continuousOn hp hpq) hpq _ ht
  intro s hs
  exact boundary_derivative_pos_above_turning hp hpq
    ((trialLower_bounds hp hpq).2.1.trans hs)

theorem trialDensity_hasDerivAt {p q t : ℝ} (hp : 2 < p) (hpq : p < q)
    (ht : boundaryNonlinearity p q (trialLower p q) < t) :
    HasDerivAt (trialDensity p q)
      (p * (trialInverse p q t) ^ (p - 1) /
        deriv (boundaryNonlinearity p q) (trialInverse p q t)) t := by
  apply branchDensity_hasDerivAt (trialLower_bounds hp hpq).1.le
    (trialBoundary_strictMonoOn hp hpq) (trialBoundary_continuousOn hp hpq) hpq _ ht
  intro s hs
  exact boundary_derivative_pos_above_turning hp hpq
    ((trialLower_bounds hp hpq).2.1.trans hs)

theorem trialInverse_open_margin {p q : ℝ} (hp : 2 < p) (hpq : p < q) :
    ∃ epsilon : ℝ, 0 < epsilon ∧ ∀ t : ℝ, jumpLevel p q - epsilon ≤ t →
      ContDiffAt ℝ ∞ (trialInverse p q) t ∧
      0 < trialInverse p q t ∧ boundaryNonlinearity p q (trialInverse p q t) = t := by
  have hgap := trialCutoff_lt_beta hp hpq
  refine ⟨(jumpLevel p q - boundaryNonlinearity p q (trialLower p q)) / 2,
    by linarith, ?_⟩
  intro t ht
  have htcut : boundaryNonlinearity p q (trialLower p q) < t := by linarith
  obtain ⟨hmem, hright⟩ := trialInverse_mem_and_right hp hpq htcut
  exact ⟨trialInverse_contDiffAt hp hpq htcut,
    (trialLower_bounds hp hpq).1.trans hmem, hright⟩

end TfcTf000.Pgt2NearNewton
