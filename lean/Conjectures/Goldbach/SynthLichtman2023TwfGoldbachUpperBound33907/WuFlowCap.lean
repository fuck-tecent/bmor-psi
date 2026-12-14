import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuFlowCapBase
import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuFlowLimit
import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuFlowLayers

/-!
SPDX-License-Identifier: Apache-2.0

Pass from a uniform bound on the distribution of parents to an
asymptotic upper bound for the sum of one kind of terminal payment.
-/
noncomputable section
namespace WuChen.Flow
open WuChen.Tree Mesh Finset Filter
open scoped Classical

theorem layer_limsup {j l r : ℕ} {a b : ℝ} {B f : ℝ → ℝ}
    {q : ℕ → List ℕ → Prop} {S : ℕ → List ℕ → Finset ℕ}
    (hj : 1 ≤ j) (hr : r ≤ 1) (ha : 2 ≤ a) (hab : a ≤ b)
    (hf : Tail.Regular a B) (hmono : MonotoneOn B (Set.Ici a)) (hg : Tail.Regular a f)
    (hbound : ∀ n u, a ≤ u → dist n r j (q n) u ≤ major n l f u)
    (hs : ∀ (n : ℕ) (xs : List ℕ), xs.length = j → Active n xs → S n xs ⊆ Tree.next n xs)
    (hq : ∀ (n : ℕ) (xs : List ℕ), xs.length = j → Active n xs → ∀ i ∈ S n xs, q n xs)
    (hl : ∀ (n : ℕ) (xs : List ℕ), xs.length = j → Active n xs → ∀ i ∈ S n xs, a ≤ left n xs / top n i)
    (hu : ∀ (n : ℕ) (xs : List ℕ), xs.length = j → Active n xs → ∀ i ∈ S n xs, left n xs / top n i ≤ b)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (layer n (wt n) j fun xs =>
        ∑ i ∈ S n xs, wt n i * (mult n r (xs ++ [i]) * B (left n xs / top n i))) ≤
        (∫ u in a..b, f u / (u - 1 + r) * B u) + ε := by
  have ht := major_limit l r ha hab hg hf
  filter_upwards [ht.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))] with n hn
  have hu' (xs : List ℕ) (hx : xs.length = j) (s : Active n xs)
      (i : ℕ) (hi : i ∈ S n xs) : left n xs / bot n i ≤ b + 1250 * err n :=
    end_bound s (hs n xs hx s hi) (hu n xs hx s i hi)
  have hh : a ≤ b + 1250 * err n := by linarith only [hab,err_pos n]
  exact (layers_integral hj hr ha hh hf hmono (major_regular n l hg)
    (hbound n) (hs n) (hq n) (hl n) hu').trans hn.le

end WuChen.Flow
end
