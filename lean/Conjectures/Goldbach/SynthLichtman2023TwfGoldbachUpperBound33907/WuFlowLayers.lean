import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuFlowLayersCore
import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuFlowCells

/-
SPDX-License-Identifier: Apache-2.0
Integrate the cell estimate over one complete layer of the signed tree.
The cutoff for each path is retained before the layer is summed.
-/

noncomputable section
namespace WuChen.Flow
open WuChen.Tree Mesh Finset MeasureTheory
open scoped Classical

theorem cells_slice_integral {n r : ℕ} {a b : ℝ} {B : ℝ → ℝ}
    {xs : List ℕ} {q : List ℕ → Prop} {S : Finset ℕ}
    (s : Active n xs) (hx : xs ≠ []) (hr : r ≤ 1) (ha : 2 ≤ a) (hab : a ≤ b)
    (hf : Tail.Regular a B) (hmono : MonotoneOn B (Set.Ici a))
    (hs : S ⊆ Tree.next n xs) (hq : ∀ i ∈ S, q xs)
    (hl : ∀ i ∈ S, a ≤ left n xs / top n i)
    (hu : ∀ i ∈ S, left n xs / bot n i ≤ b) :
    (∑ i ∈ S, wt n i * (mult n r (xs ++ [i]) * B (left n xs / top n i))) ≤
      (1 + err n) * (∫ u in a..b, slice n r q xs u / (u - 1 + r) * B u) := by
  have hpos := add_nonneg zero_le_one (err_pos n).le
  rcases S.eq_empty_or_nonempty with he|⟨i, hi⟩
  · rw [he, sum_empty]
    apply mul_nonneg hpos
    apply intervalIntegral.integral_nonneg hab
    exact fun _ hu' => slice_weight_nonneg s.toState ha hf hu'.1
  let c := max a (left n xs / cut n xs)
  have hac : a ≤ c := le_max_left _ _
  have hcut : left n xs / cut n xs ≤ c := le_max_right _ _
  have hc (k : ℕ) (hk : k ∈ S) : c ≤ left n xs / top n k := by
    apply max_le (hl k hk)
    have ht := h_pos.trans (mem_cells.mp (hs hk)).2.2.1
    exact div_le_div_of_nonneg_left s.toState.drop_pos.le ht (top_le_cut (hs hk) hx)
  have hcb : c ≤ b := by
    have hb' := h_pos.trans_le (bot_ge (edge_h n) (hs hi))
    exact (hc i hi).trans ((div_le_div_of_nonneg_left s.toState.drop_pos.le hb'
      (bot_lt n i).le).trans (hu i hi))
  have hsub : Set.Ici c ⊆ Set.Ici a := fun _ h' => hac.trans h'
  have hf' : Tail.Regular c B := ⟨hf.cont.mono hsub, fun u h' => hf.nn u (hac.trans h')⟩
  apply (cells_integral s hr (ha.trans hac) hcb hf' (hmono.mono hsub) hs hc hu).trans
  exact mul_le_mul_of_nonneg_left (slice_integral_le s.toState ha hac hcb hf (hq i hi) hcut) hpos

theorem layers_integral {n r j : ℕ} {a b : ℝ} {B F : ℝ → ℝ}
    {q : List ℕ → Prop} {S : List ℕ → Finset ℕ}
    (hj : 1 ≤ j) (hr : r ≤ 1) (ha : 2 ≤ a) (hab : a ≤ b)
    (hf : Tail.Regular a B) (hmono : MonotoneOn B (Set.Ici a)) (hg : Tail.Regular a F)
    (hbound : ∀ u, a ≤ u → dist n r j q u ≤ F u)
    (hs : ∀ xs : List ℕ, xs.length = j → Active n xs → S xs ⊆ Tree.next n xs)
    (hq : ∀ xs : List ℕ, xs.length = j → Active n xs → ∀ i ∈ S xs, q xs)
    (hl : ∀ xs : List ℕ, xs.length = j → Active n xs → ∀ i ∈ S xs, a ≤ left n xs / top n i)
    (hu : ∀ xs : List ℕ, xs.length = j → Active n xs → ∀ i ∈ S xs, left n xs / bot n i ≤ b) :
    (layer n (wt n) j fun xs => ∑ i ∈ S xs,
        wt n i * (mult n r (xs ++ [i]) * B (left n xs / top n i))) ≤
      (1 + err n) * (∫ u in a..b, F u / (u - 1 + r) * B u) := by
  calc
    _ ≤ layer n (wt n) j (fun xs =>
        (1 + err n) * (∫ u in a..b, slice n r q xs u / (u - 1 + r) * B u)) := by
      apply layer_mono (wt_nn n)
      intro xs hx s
      have hne : xs ≠ [] := by
        intro he
        subst xs
        simp at hx
        omega
      exact cells_slice_integral s hne hr ha hab hf hmono
        (hs xs hx s) (hq xs hx s) (hl xs hx s) (hu xs hx s)
    _ ≤ _ := by
      rw [layer_mul]
      exact mul_le_mul_of_nonneg_left (layer_slices_le ha hab hf hg hbound)
        (add_nonneg zero_le_one (err_pos n).le)

end WuChen.Flow
end
