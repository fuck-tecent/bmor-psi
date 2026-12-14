import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuLeafTree
import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuLeafLayers
import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuExact
import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuIdealAccount

/-!
SPDX-License-Identifier: Apache-2.0

Comparison of the actual weighted tree and its limiting account.
The hypotheses concern only distribution estimates on reachable
paths. The path weights below come from disjoint prime bands.
-/

noncomputable section
namespace WuChen.Leaf
open Filter Finset Mesh WuChen.Tree Pack Peel WangSieve
open scoped Classical

variable {n i : ℕ} {xs : List ℕ}

theorem test_indicator (n N : ℕ) (xs : List ℕ) (z : ℝ) :
    test n N xs (fun m => I N m z) = target n N xs z := rfl

theorem test_negative (n N : ℕ) (xs : List ℕ) (z : ℝ) :
    test n N xs (fun m => -I N m z) = -target n N xs z := by
  rw [← test_indicator]
  simp only [test,mul_neg,sum_neg_distrib]

private theorem normal_major (s : Active n xs)
    (hu : Even xs.length → DistUpper n xs (left n xs) (min h (left n xs/3)))
    (hl : Odd xs.length → DistLower n xs (left n xs) h) :
    Major (fun N => test n N xs (fun m => normal n (Tree.read N m) xs))
      (normal n ideal xs * (xs.map (wt n)).prod) := by
  intro ε hε
  by_cases he : Even xs.length
  · filter_upwards [normal_upper s.toState (hu he) ε hε] with N hN heven
    simpa [normal,he,Tree.read,ideal,test_indicator] using hN heven
  have ho := Nat.not_even_iff_odd.mp he
  filter_upwards [normal_lower s.toState ho (hl ho) ε hε] with N hN heven
  simpa [normal,he,Tree.read,ideal,test_negative] using hN heven

private theorem paid_major (s : Active n xs) (hi : i ∈ Tree.next n xs)
    (hs : Charge (top n) xs i → ∀ d ∈ Set.Ioo (2*(budget n xs i/3)) (budget n xs i),
      DistUpper n (xs ++ [i]) d (budget n xs i/3)) :
    Major (fun N => test n N (xs ++ [i]) (fun m =>
      if Charge (top n) xs i then shifted n (Tree.read N m) xs i else 0))
      ((if Charge (top n) xs i then shifted n ideal xs i else 0) *
        ((xs ++ [i]).map (wt n)).prod) := by
  by_cases hc : Charge (top n) xs i
  · intro ε hε
    filter_upwards [shifted_upper s hi hc (hs hc) ε hε] with N hN heven
    simpa [hc,shifted,Tree.read,ideal,test_indicator] using hN heven
  simpa [hc,test_zero] using Major.zero

theorem outgoing_major (s : Active n xs)
    (hu : Even xs.length → DistUpper n xs (left n xs) (min h (left n xs/3)))
    (hl : Odd xs.length → DistLower n xs (left n xs) h)
    (hs : ∀ i ∈ Tree.next n xs, Charge (top n) xs i →
      ∀ d ∈ Set.Ioo (2*(budget n xs i/3)) (budget n xs i),
        DistUpper n (xs ++ [i]) d (budget n xs i/3)) :
    Major (fun N => test n N xs (fun m => outgoing n (X n N m) (Tree.read N m) xs))
      (outgoing n (wt n) ideal xs * (xs.map (wt n)).prod) := by
  unfold outgoing
  simp only [test_add,add_mul]
  exact (normal_major s hu hl).add (children n xs (Tree.next n xs)
    (fun N i m => if Charge (top n) xs i then shifted n (Tree.read N m) xs i else 0)
    (fun i => if Charge (top n) xs i then shifted n ideal xs i else 0)
    (fun i hi => paid_major s hi (hs i hi)))

theorem weighted_account (n : ℕ)
    (hu : ∀ xs, Active n xs → Even xs.length →
      DistUpper n xs (left n xs) (min h (left n xs/3)))
    (hl : ∀ xs, Active n xs → Odd xs.length → DistLower n xs (left n xs) h)
    (hs : ∀ xs, Active n xs → ∀ i ∈ Tree.next n xs, Charge (top n) xs i →
      ∀ d ∈ Set.Ioo (2*(budget n xs i/3)) (budget n xs i),
        DistUpper n (xs ++ [i]) d (budget n xs i/3))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, Even N →
      (∑ k ∈ Ico 1 N with Odd k, ArithmeticFunction.vonMangoldt k *
        account n (X n N (N-k)) (Tree.read N (N-k))) ≤
      (account n (wt n) ideal + ε) * base N := by
  have ha := Major.sum (range 729)
    (fun j N => ∑ k ∈ Ico 1 N with Odd k, ArithmeticFunction.vonMangoldt k *
      layer n (X n N (N-k)) j (outgoing n (X n N (N-k)) (Tree.read N (N-k))))
    (fun j => layer n (wt n) j (outgoing n (wt n) ideal))
    (fun j _ => layers n j (fun N m => outgoing n (X n N m) (Tree.read N m))
      (outgoing n (wt n) ideal) (fun xs _ s => outgoing_major s (hu xs s) (hl xs s) (hs xs s)))
  filter_upwards [ha ε hε] with N hN heven
  unfold account
  simp only [mul_sum]
  rw [sum_comm]
  exact hN heven

end WuChen.Leaf
end
