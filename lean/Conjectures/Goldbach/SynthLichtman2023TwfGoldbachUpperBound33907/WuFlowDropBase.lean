import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuFlow
import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuTailLayers

/-!
SPDX-License-Identifier: Apache-2.0

An even path only encounters the logarithmic fee. Its final ratio
lies between 3 and 3.065. No correction of the other kind can occur
at the same node.
-/
noncomputable section
namespace WuChen.Flow
open WuChen.Tree Mesh Pack Finset
open scoped Classical

def stops (n : ℕ) (xs : List ℕ) : Finset ℕ :=
  (Tree.next n xs).filter (Drop (top n) D xs)

def logFee (u : ℝ) := Real.log (u - 2) + 1/400

theorem log_regular : Tail.Regular 3 logFee := by
  refine ⟨?_,fun u hu => add_nonneg (Real.log_nonneg (by linarith)) (by norm_num)⟩
  exact ((show ContinuousOn (fun u : ℝ => u-2) (Set.Ici 3) by fun_prop).log
    (by intro x hx; rw [Set.mem_Ici] at hx; linarith)).add continuousOn_const

theorem log_mono : MonotoneOn logFee (Set.Ici 3) := by
  intro x hx y _ hxy
  rw [Set.mem_Ici] at hx
  exact add_le_add (Real.log_le_log (by linarith) (by linarith only [hxy])) le_rfl

theorem stop_range {n i : ℕ} {xs : List ℕ} (s : Active n xs) (hi : i ∈ stops n xs) :
    3 ≤ left n xs / top n i ∧ left n xs / top n i ≤ Tail.point 200 3 13 := by
  obtain ⟨ht,hd⟩ := mem_filter.mp hi
  rw [show Tail.point 200 3 13 = 3065/1000 by norm_num [Tail.point]]
  exact hd.ratio_bounds (s.frame_snoc ht)

theorem stop_bound {n : ℕ} {xs : List ℕ} (s : Active n xs) (hx : xs ≠ [])
    (he : Even xs.length) :
    (∑ i ∈ Tree.next n xs, (wt n i * rate n xs i) * fee n xs i) ≤
      4/D * (∑ i ∈ stops n xs, wt n i * (mult n 0 (xs ++ [i]) * logFee (left n xs / top n i))) := by
  rw [stops,sum_filter,mul_sum]
  apply sum_le_sum
  intro i hi
  have hn : ¬ Charge (top n) xs i := fun hp => (Nat.not_even_iff_odd.mpr hp.odd) he
  rw [rate,ite_eq_right hx,mul_one,fee,ite_eq_right hn]
  split
  · have hR := (s.toState.next hi).drop_pos
    have hD : 0 < D := by norm_num [D]
    have hh : 4 / left n (xs ++ [i]) * Real.log (left n xs / top n i - 2) ≤
        4 / left n (xs ++ [i]) * logFee (left n xs / top n i) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by norm_num)) (by positivity)
    refine (mul_le_mul_of_nonneg_left hh (wt_nn n i (next_sub _ _ hi))).trans_eq ?_
    rw [mult,ite_eq_left rfl]
    field_simp
  simp

theorem stop_layer (k n : ℕ) :
    debit n (2*k+4) ≤ 4/D * (layer n (wt n) (2*k+4) fun xs =>
      ∑ i ∈ stops n xs, wt n i * (mult n 0 (xs ++ [i]) * logFee (left n xs / top n i))) := by
  rw [debit,← layer_mul]
  apply layer_mono (wt_nn n)
  intro xs hx s
  have hne : xs ≠ [] := by intro hn; simp [hn] at hx
  exact stop_bound s hne (by rw [hx,Nat.even_iff]; omega)

end WuChen.Flow
end
