import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuLeafSizes
import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuLeafMain

/-!
SPDX-License-Identifier: Apache-2.0

Applying the marked sieve to the three kinds of leaves. The shifted
branch uses a strictly smaller level than its assigned budget. Its
sifting exponent stays fixed while the level approaches the budget
from the left. This keeps the target independent of the approximation.
-/

noncomputable section
namespace WuChen.Leaf
open Filter Mesh WuChen.Tree Pack WangSieve
open scoped Topology

variable {n i : ℕ} {xs : List ℕ} {B : ℝ}

theorem normal_upper (s : State n xs)
    (hdist : DistUpper n xs (left n xs) (min h (left n xs/3)))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, Even N →
      target n N xs (min h (left n xs/3)) ≤
        (Ideal.plus (left n xs) (min h (left n xs/3)) * (xs.map (wt n)).prod + ε) * base N := by
  have a := normal_upper_size s
  exact weighted_upper a.lower a.upper a.gap a.level a.nodup a.bot a.top hdist ε hε

theorem normal_lower (s : State n xs) (ho : Odd xs.length)
    (hdist : DistLower n xs (left n xs) h) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, Even N →
      -target n N xs h ≤ (Ideal.minus (left n xs) h * (xs.map (wt n)).prod + ε) * base N := by
  have a := normal_lower_size s ho
  exact weighted_lower a.lower a.upper a.gap a.level a.nodup a.bot a.top hdist ε hε

private theorem approach_budget (hB : 0 < B) (L : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ d ∈ Set.Ioo (2*(B/3)) B, Ideal.plus d (B/3) * L + ε/2 ≤ Ideal.plus B (B/3) * L + ε := by
  have hc : ContinuousAt (fun d : ℝ => 4 / d * L) B := by
    fun_prop (disch := exact hB.ne')
  have hb := hc.eventually (gt_mem_nhds (lt_add_of_pos_right _ (half_pos hε)))
  have h : ∀ᶠ d in 𝓝[<] B, 2*(B/3) < d ∧ d < B ∧ 4/d * L < 4/B * L + ε/2 := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by linarith : 2*(B/3) < B)),
      self_mem_nhdsWithin, hb.filter_mono nhdsWithin_le_nhds] with d hd hd' ht
    exact ⟨hd,hd',ht⟩
  obtain ⟨d,hd,hd',ht⟩ := h.exists
  refine ⟨d,⟨hd,hd'⟩,?_⟩
  rw [Ideal.plus_small (by linarith only [hd'] : d ≤ 3*(B/3)),Ideal.plus_third]
  linarith only [ht]

theorem weighted_shifted (a : Size n xs B (B/3))
    (hdist : ∀ d ∈ Set.Ioo (2*(B/3)) B, DistUpper n xs d (B/3))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, Even N →
      target n N xs (B/3) ≤ (Ideal.plus B (B/3) * (xs.map (wt n)).prod + ε) * base N := by
  obtain ⟨d,hd,ht⟩ := approach_budget (by linarith only [a.lower] : 0 < B)
    (xs.map (wt n)).prod hε
  have hw := weighted_upper a.lower a.upper hd.1.le (hd.2.le.trans a.level)
    a.nodup a.bot a.top (hdist d hd) (ε/2) (half_pos hε)
  filter_upwards [hw, eventually_gt_atTop 1] with N hw' hN heven
  exact (hw' heven).trans (mul_le_mul_of_nonneg_right ht (base_pos universal_half hN).le)

theorem shifted_upper (s : Active n xs) (hi : i ∈ Tree.next n xs)
    (hc : Charge (top n) xs i)
    (hdist : ∀ d ∈ Set.Ioo (2*(budget n xs i/3)) (budget n xs i),
      DistUpper n (xs ++ [i]) d (budget n xs i/3))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, Even N →
      target n N (xs ++ [i]) (budget n xs i/3) ≤
        (Ideal.plus (budget n xs i) (budget n xs i/3) *
          ((xs ++ [i]).map (wt n)).prod + ε) * base N :=
  weighted_shifted (shifted_size s hi hc) hdist ε hε

end WuChen.Leaf
end
