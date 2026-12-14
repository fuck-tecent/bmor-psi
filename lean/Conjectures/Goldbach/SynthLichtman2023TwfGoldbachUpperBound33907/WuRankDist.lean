import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuRankLeaves
import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuPrefixRank
import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuDist
import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuLeafAccount

/-!
SPDX-License-Identifier: Apache-2.0

Every requested progression estimate now follows from the hybrid
distribution theorem. An ordinary negative leaf needs both signs.
A shifted positive leaf only needs the upper sieve at each smaller level.
-/
noncomputable section
namespace WuChen.Rank
open WuChen.Tree Pack Mesh Leaf
open WangS7 (hybridShape hybrid_lower)
open Goldbach.Dyadic2k.HighModulus (DirichletGRH)
open Finset Filter Peel
open scoped Classical

variable {n i : ℕ} {xs : List ℕ} {d z : ℝ}

theorem mass_limit (n : ℕ) (xs : List ℕ) (hd : d ≤ left n xs) :
    (xs.map (top n)).sum + d ≤ 58249/100000 := by
  unfold left D mass at hd
  linarith only [hd]

theorem normal_split (s : Active n xs) (m : Size n xs (left n xs) z)
    (hz : z ≤ h) (t : Bool) : Separates hybridShape n xs (left n xs) z t := by
  have hz' : 0 < z := by linarith only [m.lower]
  have h9 : z ≤ 9/100 := hz.trans (by norm_num [h])
  exact separates_of_ranks s.cells h9 s.drop_pos (by linarith only [m.level])
    (ordinary s hz' hz m.gap t)

theorem all_upper (hgrh : DirichletGRH) (s : Active n xs) :
    DistUpper n xs (left n xs) (min h (left n xs/3)) := by
  have m := normal_upper_size s.toState
  exact dist_upper (sh := hybridShape) (hybrid_lower hgrh) (by linarith only [m.lower])
    m.gap m.nodup m.bot (mass_limit _ _ le_rfl) (normal_split s m (min_le_left _ _) true)

theorem all_lower (hgrh : DirichletGRH) (s : Active n xs) (ho : Odd xs.length) :
    DistLower n xs (left n xs) h := by
  have m := normal_lower_size s.toState ho
  exact dist_lower (sh := hybridShape) (hybrid_lower hgrh) h_pos m.gap m.nodup m.bot
    (mass_limit _ _ le_rfl) (normal_split s m le_rfl true) (normal_split s m le_rfl false)

theorem paid_upper (hgrh : DirichletGRH) (s : Active n xs) (hi : i ∈ Tree.next n xs)
    (hp : Charge (top n) xs i) (hd : d ∈ Set.Ioo (2*(budget n xs i/3)) (budget n xs i)) :
    DistUpper n (xs ++ [i]) d (budget n xs i/3) := by
  have m := shifted_size s hi hp
  have hb : Ready (top n) (xs ++ [i]) (333/1000) (budget n xs i) :=
    hp.ready (s.frame_snoc hi) s.clear le_rfl rfl le_rfl
  have hz : 0 < budget n xs i/3 := by linarith only [m.lower]
  have hd' : d ≤ left n (xs ++ [i]) := hd.2.le.trans (level_le _ _ _ _)
  refine dist_upper (sh := hybridShape) (hybrid_lower hgrh) hz hd.1.le m.nodup m.bot
    (mass_limit n _ hd') ?_
  exact separates_of_ranks (s.toState.next hi).cells (by linarith only [hb.small])
    (by linarith only [hz,hd.1]) (by linarith only [hd.2,hb.small])
    (Rank.shifted s hi hp hd)

theorem actual_account (hgrh : DirichletGRH) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, Even N →
      (∑ k ∈ Ico 1 N with Odd k, ArithmeticFunction.vonMangoldt k *
        account n (X n N (N-k)) (Tree.read N (N-k))) ≤
      (account n (wt n) ideal + ε) * WangSieve.base N :=
  weighted_account n (fun _ s _ => all_upper hgrh s) (fun _ s ho => all_lower hgrh s ho)
    (fun _ s _ hi hp _ hd => paid_upper hgrh s hi hp hd) ε hε

end WuChen.Rank
end
