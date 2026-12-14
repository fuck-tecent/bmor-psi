import Conjectures.Tfc.Tf000.BoundaryScalar
import Conjectures.Tfc.Tf004.EndpointEquation
import Conjectures.Tfc.Tf010.NearNewtonParameters
import Mathlib.Tactic

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

/-!
# Original p>2 near-Newton parameter interval

F047 / TF010, compactness component Section 1. The original N,p,q
conditions choose a two-sided alpha interval before every ground choice.
The existing generic admissibility API is reused at its literal scope.
No q-versus-2p split, reference-ground existence or weighted p<2 API enters.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace TfcTf000.Pgt2NearNewton

open TfcTf000.NearNewtonParameters TfcTf000.BoundaryScalar

def jumpLevel (p q : ℝ) : ℝ :=
  boundaryNonlinearity p q (jumpValue p q)

private theorem p_gt_two_source_lower {N : ℕ} {p : ℝ}
    (hN : 3 ≤ N) (hp : 2 < p) : 1 + 2 / (N : ℝ) < p := by
  have hNr : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN0 : 0 < (N : ℝ) := by linarith
  have hd : 2 / (N : ℝ) < 1 :=
    (div_lt_iff₀ hN0).mpr (by linarith)
  linarith

theorem newton_admissible {N : ℕ} {p q : ℝ}
    (hN : 3 ≤ N) (hp : 2 < p)
    (hq : 2 * (N : ℝ) * p / ((N : ℝ) + 2) < q) :
    (nearParameters N p q 2).IsAdmissible :=
  TfcTf000.NearNewtonParameters.newton_admissible hN (p_gt_two_source_lower hN hp) hq

theorem exists_admissible_window {N : ℕ} {p q : ℝ}
    (hN : 3 ≤ N) (hp : 2 < p)
    (hq : 2 * (N : ℝ) * p / ((N : ℝ) + 2) < q) :
    ∃ epsilon : ℝ, 0 < epsilon ∧ ∀ alpha : ℝ, |alpha - 2| < epsilon →
      (nearParameters N p q alpha).IsAdmissible :=
  TfcTf000.NearNewtonParameters.exists_admissible_window hN (p_gt_two_source_lower hN hp) hq

theorem exists_closed_parameter_interval {N : ℕ} {p q : ℝ}
    (hN : 3 ≤ N) (hp : 2 < p)
    (hq : 2 * (N : ℝ) * p / ((N : ℝ) + 2) < q) :
    ∃ a b : ℝ, 0 < a ∧ a < 2 ∧ 2 < b ∧ b < (N : ℝ) ∧
      b < ((N : ℝ) + 2) / 2 ∧
      ∀ alpha : ℝ, alpha ∈ Icc a b →
        (nearParameters N p q alpha).IsAdmissible := by
  obtain ⟨epsilon, he, hadm⟩ := exists_admissible_window hN hp hq
  have hNr : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  let d : ℝ := min (epsilon / 2) (min (1 / 2) (((N : ℝ) - 2) / 4))
  have hd0 : 0 < d := by
    exact lt_min (by linarith) (lt_min (by norm_num) (by linarith))
  have hde : d ≤ epsilon / 2 := min_le_left _ _
  have hd1 : d ≤ (1 : ℝ) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hdN : d ≤ ((N : ℝ) - 2) / 4 := (min_le_right _ _).trans (min_le_right _ _)
  have hdel : d < epsilon := by linarith
  refine ⟨2 - d, 2 + d, by linarith, by linarith, by linarith,
    by linarith, by linarith, ?_⟩
  intro alpha halpha
  have ha : |alpha - 2| ≤ d := abs_le.mpr ⟨by linarith [halpha.1], by linarith [halpha.2]⟩
  exact hadm alpha (ha.trans_lt hdel)

theorem jumpLevel_pos {p q : ℝ} (hp : 2 < p) (hpq : p < q) :
    0 < jumpLevel p q := by
  have hL := TfcTf000.Endpoint.jumpValue_pos hp hpq
  exact add_pos (Real.rpow_pos_of_pos hL _) (Real.rpow_pos_of_pos hL _)

end TfcTf000.Pgt2NearNewton
