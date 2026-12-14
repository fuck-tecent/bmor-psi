import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuFlow
import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuTailWeight

/-!
SPDX-License-Identifier: Apache-2.0

The reciprocal change of variable reverses the order of the cells.
Use half-open intervals so shared endpoints are counted only once.
-/

noncomputable section

namespace WuChen.Flow

open WuChen.Tree Mesh Pack MeasureTheory Set

theorem cells_cover {n : ℕ} {xs : List ℕ} {a b : ℝ} {f : ℝ → ℝ} {S : Finset ℕ}
    (s : Active n xs) (hab : a ≤ b) (hi : IntegrableOn f (Ioc a b))
    (hn : ∀ u, a ≤ u → 0 ≤ f u) (hs : S ⊆ Tree.next n xs)
    (hl : ∀ i ∈ S, a ≤ left n xs / top n i)
    (hu : ∀ i ∈ S, left n xs / bot n i ≤ b) :
    (∑ i ∈ S, ∫ u in left n xs / top n i..left n xs / bot n i, f u) ≤
      ∫ u in a..b, f u := by
  let J (i : ℕ) := Ioc (left n xs / top n i) (left n xs / bot n i)
  have hp (i : ℕ) (hi : i ∈ S) : 0 < bot n i :=
    h_pos.trans_le (bot_ge (edge_h n) (hs hi))
  have hsub (i : ℕ) (hi : i ∈ S) : J i ⊆ Ioc a b :=
    Ioc_subset_Ioc (hl i hi) (hu i hi)
  have hsep {i j : ℕ} (hi : i ∈ S) (hij : i < j) : Disjoint (J j) (J i) :=
    Ioc_disjoint_Ioc_of_le (div_le_div_of_nonneg_left s.drop_pos.le
      ((hp i hi).trans (bot_lt n i)) (top_gap hij))
  have hd : (↑S : Set ℕ).PairwiseDisjoint J := by
    intro i hi j hj hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact (hsep hi h).symm
    exact hsep hj h
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc a b)] f :=
    (ae_restrict_mem measurableSet_Ioc).mono fun x hx => hn x hx.1.le
  have hall : (⋃ i ∈ S, J i) ⊆ Ioc a b := iUnion₂_subset hsub
  rw [intervalIntegral.integral_of_le hab]
  apply le_trans _ (setIntegral_mono_set hi hnn hall.eventuallySubset)
  rw [integral_biUnion_finset S (fun _ _ => measurableSet_Ioc) hd
    (fun i hi' => hi.mono_set (hsub i hi'))]
  apply le_of_eq
  exact Finset.sum_congr rfl fun i hi' => intervalIntegral.integral_of_le
    (div_le_div_of_nonneg_left s.drop_pos.le (hp i hi') (bot_lt n i).le)

theorem cells_parent {n r : ℕ} {xs : List ℕ} {a b : ℝ} {B : ℝ → ℝ} {S : Finset ℕ}
    (s : Active n xs) (ha : 2 ≤ a) (hab : a ≤ b) (hf : Tail.Regular a B)
    (hs : S ⊆ Tree.next n xs)
    (hl : ∀ i ∈ S, a ≤ left n xs / top n i)
    (hu : ∀ i ∈ S, left n xs / bot n i ≤ b) :
    (∑ i ∈ S, ∫ u in left n xs / top n i..left n xs / bot n i,
      mult n r xs / (u - 1 + r) * B u) ≤
      ∫ u in a..b, mult n r xs / (u - 1 + r) * B u := by
  have hm : 0 ≤ mult n r xs := by
    unfold mult
    split
    · exact div_nonneg (by norm_num [D]) s.drop_pos.le
    exact zero_le_one
  have hw (u : ℝ) (hu : a ≤ u) : 0 < u - 1 + r :=
    Tail.weight_pos ha (Nat.cast_nonneg r) hu
  apply cells_cover s hab _ _ hs hl hu
  · have hc := Tail.weight_cont ha (Nat.cast_nonneg (α := ℝ) r)
      (show ContinuousOn (fun _ : ℝ => mult n r xs) (Ici a) from continuousOn_const)
    exact (ContinuousOn.intervalIntegrable_of_Icc hab
      ((hc.mul hf.cont).mono fun _ h => h.1) (μ := volume)).1
  exact fun u hu => mul_nonneg (div_nonneg hm (hw u hu).le) (hf.nn u hu)

theorem cells_integral {n r : ℕ} {xs : List ℕ} {a b : ℝ} {B : ℝ → ℝ} {S : Finset ℕ}
    (s : Active n xs) (hr : r ≤ 1) (ha : 2 ≤ a) (hab : a ≤ b) (hf : Tail.Regular a B)
    (hmono : MonotoneOn B (Set.Ici a)) (hs : S ⊆ Tree.next n xs)
    (hl : ∀ i ∈ S, a ≤ left n xs / top n i)
    (hu : ∀ i ∈ S, left n xs / bot n i ≤ b) :
    (∑ i ∈ S, wt n i * (mult n r (xs ++ [i]) * B (left n xs / top n i))) ≤
      (1 + err n) * (∫ u in a..b, mult n r xs / (u - 1 + r) * B u) := by
  have he : 0 ≤ 1 + err n := add_nonneg zero_le_one (err_pos n).le
  apply le_trans _ (mul_le_mul_of_nonneg_left (cells_parent (r := r) s ha hab hf hs hl hu) he)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  have hI : Set.Ici (left n xs / top n i) ⊆ Set.Ici a := Ici_subset_Ici.mpr (hl i hi)
  exact cell_integral s (hs hi) hr (ha.trans (hl i hi))
    ⟨hf.cont.mono hI, fun u hu => hf.nn u ((hl i hi).trans hu)⟩
    (fun _ hu _ hv huv => hmono (hI hu) (hI hv) huv)

end WuChen.Flow
end
