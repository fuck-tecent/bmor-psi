import Conjectures.Goldbach.Ogp12SieveQuarter.SqRough
import Conjectures.Goldbach.Ogp12SieveShift.SsOmit

namespace Conjectures.Goldbach.Ogp12SieveQuarter_aux

open Finset Filter Topology Ogp12ErdosTotal_aux Ogp12SieveShift_aux
open scoped Classical
noncomputable section

def sqClean (X : ℕ) := sqRough X \ ssLow X

lemma sqClean_mem {X p : ℕ} (hp : p ∈ sqClean X) :
    p.Prime ∧ (∃ u v : ℕ, u.Prime ∧ (X:ℝ)^(0.30:ℝ)<u ∧ p=u^2+v^2) ∧
    (X:ℝ)^(0.9999:ℝ)<p ∧ p≤X := by
  obtain ⟨hr,hl⟩ := Finset.mem_sdiff.mp hp
  obtain ⟨hb,hpr,⟨u,v,hu,he⟩,_⟩ := sqA_mem.mp (sqRough_mem.mp hr).1
  refine ⟨hpr,⟨u,v,hu,?_,he⟩,?_,hb⟩
  · by_contra! hle
    have hv : (v:ℝ) ≤ Real.sqrt X :=
      (Real.le_sqrt (by positivity) (by positivity)).mpr (by exact_mod_cast
        (show v^2 ≤ X by omega))
    exact hl (mem_union.mpr (Or.inr (mem_image.mpr
      ⟨(u,v),mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hle)),
        mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hv))⟩,he.symm⟩)))
  · by_contra! hle
    exact hl (mem_union.mpr (Or.inl (mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hle)))))

lemma sqSplit (X : ℕ) :
    sqPenalty X (sqRough X) 0.102 0.289 =
    sqPenalty X (sqClean X) 0.102 0.289 +
      sqPenalty X (sqRough X ∩ ssLow X) 0.102 0.289 := by
  simp only [sqSwap, sqClean]
  rw [← sum_union (disjoint_sdiff_inter _ _), sdiff_union_inter]

set_option maxHeartbeats 600000 in
lemma sqLow_small (h : SsVolume) :
    ∀ᶠ X : ℕ in atTop, sqPenalty X (sqRough X ∩ ssLow X) 0.102 0.289 ≤
      0.00004 * sqScale X := by
  obtain ⟨C,hC,hh⟩ := divisor_count_le_rpow (show (0 : ℝ) < 0.00005 by norm_num)
  filter_upwards [eventually_gt_atTop 1,
    sqPowSmall h (b:=0.99995) (by norm_num) (6*C*2^(0.00005:ℝ))
      (by norm_num : (0:ℝ) < 0.00004)] with X hx hs
  have hx0 : (0:ℝ) < X := by positivity
  rw [sqSwap]
  let B := sqRough X ∩ ssLow X
  calc
    _ ≤ ∑ _p ∈ B, C * (2*(X:ℝ))^(0.00005:ℝ) := by
      refine sum_le_sum fun p hp => ?_
      have ha := (sqRough_mem.mp (mem_inter.mp hp).1).1
      have hn := sqN_pos ha
      have ht : (sqN p:ℝ) ≤ 2*(X:ℝ) := by
        exact_mod_cast (show sqN p ≤ 2*X by have := sqN_le ha; omega)
      have hsub : ((ssBlock X 0.102 0.289).filter (fun q => q ∣ sqN p)) ⊆ (sqN p).divisors :=
        fun q hq => Nat.mem_divisors.mpr ⟨(mem_filter.mp hq).2,hn.ne'⟩
      have h1 := hh (sqN p) hn
      calc
        _ ≤ ∑ _q ∈ (ssBlock X 0.102 0.289).filter (fun q => q ∣ sqN p), (1:ℝ) :=
          sum_le_sum fun q hq => (ssWeight_mem hx (mem_filter.mp hq).1 (by norm_num) le_rfl).2
        _ ≤ ((sqN p).divisors.card : ℝ) := by
          rw [sum_const,nsmul_eq_mul,mul_one]
          exact Nat.cast_le.mpr (card_le_card hsub)
        _ ≤ _ := h1.trans (by gcongr)
    _ ≤ (6*(X:ℝ)^(0.9999:ℝ)) * (C * (2*(X:ℝ))^(0.00005:ℝ)) := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (card_le_card inter_subset_right)).trans
        (ssLow_card hx.le)) (by positivity)
    _ ≤ _ := by
      rw [show (0.99995:ℝ) = 0.9999+0.00005 by norm_num,Real.rpow_add hx0] at hs
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hx0.le]
      exact le_trans (le_of_eq (by ring)) hs

end
end Conjectures.Goldbach.Ogp12SieveQuarter_aux
