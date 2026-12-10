import Mathlib
import Conjectures.Goldbach.KcDeviationNearPointComparisonShift.Power.WeylFinitePigeonholeV1

open Finset
open scoped Classical

namespace KcNpcShift

theorem exists_bounded_int_fiber (S : Finset ℕ) (z : ℕ → ℤ) (Q : ℝ)
    (hQ : 1 ≤ Q) (hz : ∀ h ∈ S, |(z h : ℝ)| ≤ 3 * Q) :
    ∃ a : ℤ, (S.card : ℝ) / (7 * Q) ≤
      ((S.filter (fun h => z h = a)).card : ℝ) := by
  let n : ℤ := Int.floor (3 * Q)
  let F := Icc (-n) n
  have hn : 0 ≤ n := Int.floor_nonneg.mpr (by linarith)
  have hF : F.Nonempty := ⟨0, Finset.mem_Icc.mpr ⟨by omega, hn⟩⟩
  have hmap : ∀ h ∈ S, z h ∈ F := by
    intro h hh
    have hzh := abs_le.mp (hz h hh)
    have hpos : z h ≤ n := Int.le_floor.mpr hzh.2
    have hneg : -z h ≤ n := by
      apply Int.le_floor.mpr
      push_cast
      linarith [hzh.1]
    exact Finset.mem_Icc.mpr ⟨by omega, hpos⟩
  have hFcI : (F.card : ℤ) = n + 1 - (-n) := by
    simpa only [F] using Int.card_Icc_of_le (-n) n (by omega)
  have hFcR : (F.card : ℝ) = (n : ℝ) + 1 - (-(n : ℝ)) := by
    exact_mod_cast hFcI
  have hFc : (F.card : ℝ) ≤ 7 * Q := by
    have hfloor : (n : ℝ) ≤ 3 * Q := Int.floor_le (3 * Q)
    linarith
  have hFc0 : (0 : ℝ) < F.card := by
    exact_mod_cast Finset.card_pos.mpr hF
  obtain ⟨a, ha, hc⟩ := exists_real_large_fiber S F z hF hmap
  exact ⟨a, (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hFc0 hFc).trans hc⟩

end KcNpcShift
