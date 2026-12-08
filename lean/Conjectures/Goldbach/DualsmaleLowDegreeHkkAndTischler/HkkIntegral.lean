import Conjectures.Goldbach.DualsmaleLowDegreeHkkAndTischler.HkkDisk
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open scoped BigOperators
open DualSmale MeasureTheory Metric

namespace DualSmaleHkk

private theorem weighted_monomial (j : ℕ) :
    (∫ t in (0 : ℝ)..1, (1 - (t : ℂ)) * (t : ℂ) ^ j) =
      1 / (((j + 1) * (j + 2) : ℕ) : ℂ) := by
  have hR : (∫ t in (0 : ℝ)..1, (1 - t) * t ^ j) =
      1 / (((j + 1) * (j + 2) : ℕ) : ℝ) := by
    simp_rw [sub_mul, one_mul, ← pow_succ']
    rw [intervalIntegral.integral_sub, integral_pow, integral_pow]
    · push_cast
      simp only [one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero]
      have hj1 : (j : ℝ) + 1 ≠ 0 := by positivity
      have hj2 : (j : ℝ) + 2 ≠ 0 := by positivity
      field_simp
      ring
    all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _
  simpa only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow,
    Complex.ofReal_div, Complex.ofReal_natCast] using
    (intervalIntegral.integral_ofReal (f := fun t => (1 - t) * t ^ j)).trans
      (congrArg Complex.ofReal hR)

theorem g_eq_integral {n : ℕ} (hn : 1 ≤ n) (w : ℂ) :
    g n w = ((n + 1 : ℕ) : ℂ) *
      ∫ t in (0 : ℝ)..1, ((1 - t : ℝ) : ℂ) * (1 - w * (t : ℂ)) ^ (n - 1) := by
  have hsize : n + 1 - 2 = n - 1 := by omega
  have hlen : n - 1 + 1 = n := by omega
  rw [g_eq_gn hn]
  congr 1
  unfold GnPoly P1Form symMultiaffine
  simp only [hsize, hlen, elemSym_const]
  have hexpand (t : ℝ) : ((1 - t : ℝ) : ℂ) * (1 - w * (t : ℂ)) ^ (n - 1) =
      ∑ j ∈ Finset.range n, ((-1 : ℂ) ^ j * (Nat.choose (n - 1) j : ℂ) * w ^ j) *
        ((1 - (t : ℂ)) * (t : ℂ) ^ j) := by
    have h := prod_one_sub_eq_sum_elemSym (n - 1) (fun _ => w) (t : ℂ)
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hlen, elemSym_const] at h
    rw [h, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    push_cast
    ring
  simp_rw [hexpand]
  rw [intervalIntegral.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro j _
    rw [intervalIntegral.integral_const_mul, weighted_monomial]
    ring
  · intro j _
    exact Continuous.intervalIntegrable (by fun_prop) _ _

theorem firstConjunct :
    ∀ (n : ℕ) (w : ℂ), 1 ≤ n → n ≤ 6 → w ∈ Metric.closedBall (0 : ℂ) 1 →
      1 ≤ ((n + 1 : ℕ) : ℝ) *
        ‖intervalIntegral (fun t : ℝ => ((1 - t : ℝ) : ℂ) *
          (1 - w * (t : ℂ)) ^ (n - 1)) 0 1 MeasureTheory.volume‖ := by
  intro n w hn hn6 hw
  have h := g_disk hn hn6 (mem_closedBall_zero_iff.mp hw)
  rwa [g_eq_integral hn, norm_mul, Complex.norm_natCast] at h

end DualSmaleHkk
