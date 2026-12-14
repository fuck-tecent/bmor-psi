import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.OctMoment
import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.OctDuplicate

/-!
Quantitative edge deletion. The pointwise estimate for the second moment
uses the quadratic identity from the independent four-slot check.
-/

namespace GBDiag.Oct
open Finset
open scoped BigOperators

private theorem square_envelope {t u : ℝ} (h : |t| ≤ u) :
    t ^ 2 ≤ 2 * |t| + (u - 1)^2 := by
  have hmul := mul_nonneg (abs_nonneg t) (sub_nonneg.mpr h)
  nlinarith only [sq_nonneg (|t| - (u - 1)), hmul, sq_abs t]

variable {G : Type} [Fintype G] [AddCommGroup G]
variable {η τ : ℝ} {ρ : G → ℝ} {S : Finset Edge}
variable {h : Edge → Trip G → ℝ}

private theorem dens_sq_le (hlf : Grid ρ η)
    (hh : ∀ e v, |h e v| ≤ envelope ρ S e v)
    (hd : (𝔼 y, |dens h y|) ≤ τ) :
    (𝔼 y, (dens h y)^2) ≤ 2 * τ + 3 * η := by
  calc
    _ ≤ 𝔼 y, (2 * |dens h y| + (dens (envelope ρ S) y - 1)^2) :=
      expect_le_expect fun y _ => square_envelope (dens_envelope hh y)
    _ ≤ _ := by
      rw [expect_add_distrib, ← mul_expect]
      exact add_le_add (mul_le_mul_of_nonneg_left hd (by norm_num)) (hlf.envelope_variance S)

private theorem strong_cost {v : ℝ} (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hτ : 0 ≤ τ) (hη8 : 2^7 * 256 * η ≤ τ^8)
    (hs : |v| ^ 8 ≤ (1 + η)^7 * (256 * η)) : v ≤ τ := by
  have hv : |v| ^ 8 ≤ τ ^ 8 := by
    refine hs.trans (le_trans ?_ hη8)
    rw [mul_assoc ((2 : ℝ) ^ 7)]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  exact (le_abs_self v).trans (le_of_pow_le_pow_left₀ (by norm_num : (8 : ℕ) ≠ 0) hτ hv)

theorem edge_step (hlf : Grid ρ η) (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hη3 : 3 * η ≤ τ) (hη8 : 2^7 * 256 * η ≤ τ^8)
    (hh : ∀ e v, |h e v| ≤ envelope ρ S e v)
    (hd : (𝔼 y, |dens h y|) ≤ τ)
    (hs : |𝔼 y : Trip G, (ρ (∑ i, y i) - 1) * (dens h y)^2|^8 ≤
      (1 + η)^7 * (256 * η))
    (a : Trip G → ℝ) (ha : ∀ y, |a y| ≤ ρ (∑ i, y i)) :
    (𝔼 y, a y * dens h y)^2 ≤ 8 * τ := by
  have hτ : 0 ≤ τ := by linarith
  have hst := strong_cost hη hη1 hτ hη8 hs
  have hvar : (𝔼 y, ρ (∑ i, y i) * (dens h y)^2) ≤ 4 * τ := by
    simp_rw [sub_mul, one_mul] at hst
    rw [expect_sub_distrib] at hst
    linarith only [hst, dens_sq_le hlf hh hd, hη3]
  have hpos : 0 ≤ 𝔼 y, ρ (∑ i, y i) * (dens h y)^2 :=
    expect_nonneg fun _ _ => mul_nonneg (hlf.1 _) (sq_nonneg _)
  have hm : (𝔼 y : Trip G, ρ (∑ i, y i)) ≤ 2 := by
    linarith only [hlf.trip_mean, hη1]
  refine (weighted_square a _ (dens h) ha).trans ?_
  exact (mul_le_mul hm hvar hpos (by norm_num)).trans_eq (by ring)

end GBDiag.Oct
