import Mathlib
import Conjectures.Goldbach.AgocImagZnegTwentysixAllplaneIrreducibleConjecture.BinMass104

open Finset Mine41
noncomputable section
namespace Disc104.Fine

open scoped Classical
variable {ι : Type*} [DecidableEq ι] {s d : Finset ι} {g w : ι → ℝ} {u v : ℝ} {i : ι}

theorem sum_insert_H (g w : ι → ℝ) (hi : i ∉ s) (u : ℝ) :
    H g w (insert i s) u = H g w s u + odds g i * H g w s (u-w i) := by
  unfold H cut
  rw [sum_filter,sum_powerset_insert hi,sum_filter,sum_filter,mul_sum]
  refine congrArg (_ + ·) (sum_congr rfl fun e he => ?_)
  have hn : i ∉ e := fun h => hi (mem_powerset.mp he h)
  rw [coeff_insert _ hn,wt,sum_insert hn,wt,mul_ite,mul_zero]
  simp only [le_sub_iff_add_le']

theorem H_nonnegative (hg : Regular g s) (w : ι → ℝ) (u : ℝ) : 0 ≤ H g w s u :=
  sum_nonneg fun _ hd => hg.coeff_nonneg (mem_cut.mp hd).1

theorem H_monotone (hg : Regular g s) (h : d ⊆ s) (hu : u ≤ v) :
    H g w d u ≤ H g w s v := by
  unfold H
  apply sum_le_sum_of_subset_of_nonneg
  · intro e he
    obtain ⟨ha,hb⟩ := mem_cut.mp he
    exact mem_cut.mpr ⟨ha.trans h,hb.trans hu⟩
  exact fun _ hd _ => hg.coeff_nonneg (mem_cut.mp hd).1

theorem H_gain (hg : Regular g (s ∪ d)) (hd : Disjoint s d)
    (hw : ∀ i ∈ d, v + w i ≤ u) :
    H g w s u + (∑ i ∈ d, g i) * H g w s v ≤ H g w (s ∪ d) u := by
  induction d using Finset.induction_on with
  | empty => simp
  | @insert i d hn ih =>
    have h₁ : i ∉ s := fun h => disjoint_left.mp hd h (mem_insert_self _ _)
    have h₂ : i ∉ s ∪ d := by simp only [mem_union,not_or];exact ⟨h₁,hn⟩
    have h₃ : Disjoint s d := disjoint_left.mpr fun _ ha hb =>
      disjoint_left.mp hd ha (mem_insert_of_mem hb)
    rw [union_insert] at hg ⊢
    have hr := hg.sub (subset_insert i (s ∪ d))
    have hi := ih hr h₃ (fun k hk => hw k (mem_insert_of_mem hk))
    have ht := hg.g_le_odds (mem_insert_self _ _)
    have hu : H g w s v ≤ H g w (s ∪ d) (u - w i) :=
      H_monotone hr subset_union_left (le_sub_iff_add_le.mpr (hw i (mem_insert_self _ _)))
    have hx := mul_le_mul ht hu (H_nonnegative (hr.sub subset_union_left) w v)
      (hg.odds_nonneg (mem_insert_self _ _))
    rw [sum_insert hn,sum_insert_H g w h₂]
    linarith only [hi,hx]

end Disc104.Fine
end

open Finset Filter Topology
noncomputable section
namespace Disc104.Fine

open NumberField Mine41 Real FineCert
open scoped Classical nonZeroDivisors

variable {B L M : ℝ} {p I J : Idl} {j : ℕ}

theorem levels_reg (hl : 0 < L) (hb : B ≤ L) (hb' : 2 ≤ B) (hj : j ≤ 1325) :
    Regular (weight L) (levels B L I j) := by
  intro p hp
  have h := levels_sub hl hb hj hp
  exact ⟨wt_nn _ _,(wt_le _ _).trans (reg hb' _ p h).2⟩

theorem v_lower (hl : 0 < L) (hb : B ≤ L) (hb' : 2 ≤ B) (hj : j ≤ 1325) :
    factor B (6*L) ≤ V (weight L) (levels B L I j) := by
  refine ((reg hb' (6*L)).V_le (levels_sub (I := I) hl hb hj)).trans ?_
  unfold V
  refine prod_le_prod₀ (fun p hp => ((reg hb' _).pos (levels_sub hl hb hj hp)).le) ?_
  exact fun p _ => sub_le_sub_left (wt_le _ _) _

theorem H_start (B L : ℝ) (I : Idl) (u : ℝ) :
    factor B L * H (weight L) ell (levels B L I 250) u = cdf g ell (band B L) u := by
  rw [levels_init,cdf_eq,factor]
  congr 1
  refine sum_congr rfl fun d hd => ?_
  exact prod_congr rfl fun p hp => by rw [odds,odds,weight_restrict ((mem_cut.mp hd).1 hp)]


end Disc104.Fine
end
