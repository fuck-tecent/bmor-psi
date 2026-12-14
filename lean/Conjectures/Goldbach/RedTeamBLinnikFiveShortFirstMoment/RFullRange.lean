import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.RK11Area0
import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.RK11Area1
import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.RK11Area2
import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.RK11Area3
import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.ROrderTable
import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.RTableJoin
import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.RMomentLarge
import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.RTableHarmonic
import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.RAliasRemainder
import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.RTableHeadBound
import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.RTailOrbit
import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.RLocalSieve

/-! Short-shift estimates adapted from BlueLinnikSubpowerTripleVariance.FullRange
(Goldbach-Proofs, d602db3e9). -/

/- AliasK11Totals -/
section

/-! Bounds for the two order prefixes, the Euler sum, and the middle interval. -/

namespace GBLin.Alias
open Finset K11Data

private theorem fullValue : collect 0 150000 = checkedValue := by
  have ha : collect 0 75000 = 65175800805206219852267504887148544194087496182102417097623943507769749371393069954887323762620924732735058356 := by
    rw [collect_split 0 37500 37500, show (0:ℕ)+37500=37500 by decide, block0, block1]
  have hb : collect 75000 75000 = 65177662524423793316883210930495694093773851414473659195253586109236546113696345443834807245490888892858386292 := by
    rw [collect_split 75000 37500 37500,show (75000:ℕ)+37500=112500 by decide,block2,block3]
  rw [K11Data.checkedValue, collect_split 0 75000 75000, show (0:ℕ)+75000=75000 by decide,ha,hb]

private theorem allBounds :
    (∑ n ∈ Icc 1 150000, J n) ≤ 262111 ∧
    (10.87 ≤ ∑ d ∈ Icc 1 150000, A d) ∧
    (∑ d ∈ Icc 1 150000, A d) ≤ 10.88 ∧
    (9.83 ≤ ∑ d ∈ Icc 1 37500, A d) ∧
    (∑ d ∈ Icc 10001 150000, A d / (d:ℝ)) ≤ 0.000078 :=
  bounds (fun hn h => J_bounds hn h) fullValue

theorem sum_J : (∑ n ∈ Icc 1 150000, J n) ≤ 262111 := allBounds.1

theorem A_total_lower : 10.87 ≤ ∑ n ∈ Icc 1 150000, A n := allBounds.2.1

theorem A_total_upper : (∑ n ∈ Icc 1 150000, A n) ≤ 10.88 := allBounds.2.2.1

theorem A_small_lower : 9.83 ≤ ∑ n ∈ Icc 1 37500, A n := allBounds.2.2.2.1

theorem k11_middle_strong : (∑ n ∈ Icc 10001 150000, A n / (n:ℝ)) ≤ 0.000078 :=
  allBounds.2.2.2.2

theorem k11_middle : (∑ n ∈ Icc 10001 150000, A n / (n:ℝ)) ≤ 0.000138 :=
  k11_middle_strong.trans (by norm_num)

end GBLin.Alias

end

/- AliasK11 -/
section

/-! The three positive order estimates and the undiscounted tail. -/

namespace GBLin.Alias
open Finset

theorem tail_harmonic (S : Finset ℕ) (hS : ∀ q ∈ S, Odd q ∧ Squarefree q) :
    (∑ q ∈ S, tailLambda q / (q.totient:ℝ)) ≤ 23.0 :=
  k11_harmonic_bound tail_prod_known.2 A_total_upper A_small_lower S hS

theorem tail_quarter (S : Finset ℕ) (hS : ∀ q ∈ S, Odd q ∧ Squarefree q)
    (ht : ∀ q ∈ S, 150000 < tailOrder q) :
    (∑ q ∈ S, tailWeight q / tailOrder q *
      ((tailOrder q:ℝ) / 150000)^(1/4:ℝ)) ≤ 0.000158 :=
  (k11_high_bound tail_prod_known.1 A_total_lower S hS ht (1/4) (by norm_num)).trans
    (by norm_num)

theorem tail_half (S : Finset ℕ) (hS : ∀ q ∈ S, Odd q ∧ Squarefree q)
    (ht : ∀ q ∈ S, 150000 < tailOrder q) :
    (∑ q ∈ S, tailWeight q / tailOrder q *
      ((tailOrder q:ℝ) / 150000)^(1/2:ℝ)) ≤ 0.000170 :=
  (k11_high_bound tail_prod_known.1 A_total_lower S hS ht (1/2) (by norm_num)).trans
    (by norm_num)

theorem tail_unweighted (S : Finset ℕ) (hS : ∀ q ∈ S, Odd q ∧ Squarefree q)
    (ht : ∀ q ∈ S, 150000 < tailOrder q) :
    (∑ q ∈ S, tailWeight q / tailOrder q) ≤ 0.000152 := by
  have h := k11_high_bound tail_prod_known.1 A_total_lower S hS ht 0 (by norm_num)
  simp only [Real.rpow_zero, mul_one] at h
  exact h.trans (by norm_num)

end GBLin.Alias

end

/- AliasK11First -/
section

/-! Combine exact, omitted-prime and high-order contributions. -/

noncomputable section
namespace GBLin.Alias
open Finset
open scoped Classical

theorem k11 (S : Finset ℕ) (hS : ∀ q ∈ S, Odd q ∧ Squarefree q) :
    (∑ q ∈ S, tailMoment q 1) ≤ 1.27915 := by
  let L := S.filter (fun q => tailOrder q ≤ 150000)
  let H := S.filter (fun q => ¬tailOrder q ≤ 150000)
  have hL (q : ℕ) (hq : q ∈ L) := hS q (mem_filter.mp hq).1
  have hH (q : ℕ) (hq : q ∈ H) := hS q (mem_filter.mp hq).1
  have ht (q : ℕ) (hq : q ∈ L) : tailOrder q ≤ 150000 := (mem_filter.mp hq).2
  have hu (q : ℕ) (hq : q ∈ H) : 150000 < tailOrder q := lt_of_not_ge (mem_filter.mp hq).2
  have h₁ := k11_known_of_middle k11_middle (L.filter tailKnown)
    (fun q hq => hL q (mem_filter.mp hq).1)
    (fun q hq => ht q (mem_filter.mp hq).1)
    (fun _ hq => (mem_filter.mp hq).2)
  have h₂ := k11_unknown_of_J sum_J (L.filter (fun q => ¬tailKnown q))
    (fun q hq => hL q (mem_filter.mp hq).1)
    (fun q hq => ht q (mem_filter.mp hq).1)
    (fun _ hq => (mem_filter.mp hq).2)
  have h₃ : ∑ q ∈ H, tailMoment q 1 ≤ 0.000152 :=
    (sum_le_sum fun q hq => tailMoment_first (hH q hq).1).trans (tail_unweighted H hH hu)
  have hleft : (∑ q ∈ L, tailMoment q 1) ≤ 1.27863 + 0.00036 := by
    rw [← sum_filter_add_sum_filter_not L tailKnown]
    exact add_le_add h₁ h₂
  rw [← sum_filter_add_sum_filter_not S (fun q => tailOrder q ≤ 150000)]
  exact (add_le_add hleft h₃).trans (by norm_num)

end GBLin.Alias

end

end

/- AliasDMean -/
section

/-! The mean of the third balanced walk over primitive residues.
The saving already applies to arbitrary odd squarefree moduli. -/

namespace GBLin.Alias
open Finset GoldbachLiLiuCanonicalPrefix

theorem aliasD_mean_unrestricted {Q d : ℕ} [NeZero Q] [NeZero d] (ho : Odd Q)
    (hs : Squarefree Q) (h2 : 2 ^ d ≡ 1 [MOD Q]) :
    (∑ r ∈ openNumerators Q, aliasD Q d 3 r) / (Q.totient:ℝ) ≤ 1.01606 :=
  aliasD_mean_of_first k11 ho hs h2

theorem aliasD_mean {Q d : ℕ} [NeZero Q] [NeZero d] (ho : Odd Q) (hs : Squarefree Q)
    (_hB : 255*7*31*127 ∣ Q) (h2 : 2 ^ d ≡ 1 [MOD Q]) :
    (∑ r ∈ openNumerators Q, aliasD Q d 3 r) / (Q.totient:ℝ) ≤ 1.01606 :=
  aliasD_mean_unrestricted ho hs h2

end GBLin.Alias

end
