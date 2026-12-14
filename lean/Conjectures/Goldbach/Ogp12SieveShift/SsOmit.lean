import Conjectures.Goldbach.Ogp12SieveShift.SsRough

namespace Conjectures.Goldbach.Ogp12SieveShift_aux

open Finset Filter Topology Ogp12ErdosTotal_aux
noncomputable section

open scoped Classical

def ssLow (X : ℕ) : Finset ℕ :=
  range (⌊(X:ℝ)^(0.9999:ℝ)⌋₊+1) ∪
    (((range (⌊(X:ℝ)^(0.30:ℝ)⌋₊+1)) ×ˢ (range (⌊Real.sqrt X⌋₊+1))).image
      fun z : ℕ × ℕ => z.1^2 + z.2^2)

def ssClean (c : ℤ) (X : ℕ) := ssRough c X \ ssLow X

lemma ssLow_card {X : ℕ} (hx : 1 ≤ X) :
    ((ssLow X).card:ℝ) ≤ 6 * (X:ℝ)^(0.9999:ℝ) := by
  have hx1 : (1:ℝ) ≤ X := Nat.one_le_cast.mpr hx
  have hx0 : (0:ℝ) < X := by linarith
  have h (b : ℝ) (hb : 0 ≤ b) :
      (↑(⌊(X:ℝ)^b⌋₊+1) : ℝ) ≤ 2 * (X:ℝ)^b := by
    push_cast
    linarith [Nat.floor_le (by positivity : 0 ≤ (X:ℝ)^b), Real.one_le_rpow hx1 hb]
  unfold ssLow
  refine le_trans (Nat.cast_le.mpr ((card_union_le _ _).trans
    (Nat.add_le_add_left card_image_le _))) ?_
  rw [card_product, card_range, card_range, card_range, Nat.cast_add, Nat.cast_mul,Real.sqrt_eq_rpow]
  refine le_trans (add_le_add (h 0.9999 (by norm_num)) (mul_le_mul
    (h 0.30 (by norm_num)) (h (1/2) (by norm_num)) (by positivity) (by positivity))) ?_
  have ht := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (0.30:ℝ) + 1/2 ≤ 0.9999)
  rw [Real.rpow_add hx0] at ht
  linarith only [ht]

lemma ssClean_mem {c : ℤ} {X p : ℕ} (hp : p ∈ ssClean c X) :
    p.Prime ∧ (∃ u v : ℕ, u.Prime ∧ (X:ℝ)^(0.30:ℝ)<u ∧ p=u^2+v^2) ∧
    (X:ℝ)^(0.9999:ℝ)<p ∧ p≤X := by
  obtain ⟨hr,hl⟩ := Finset.mem_sdiff.mp hp
  obtain ⟨hb,hpr,⟨u,v,hu,he⟩,_⟩ := ssA_mem.mp (ssRough_mem.mp hr).1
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

lemma ssSplit (c : ℤ) (X : ℕ) :
    ssPenalty c X (ssRough c X) 0.102 0.289 =
    ssPenalty c X (ssClean c X) 0.102 0.289 +
      ssPenalty c X (ssRough c X ∩ ssLow X) 0.102 0.289 := by
  simp only [ssSwap, ssClean]
  rw [← sum_union (disjoint_sdiff_inter _ _), sdiff_union_inter]

set_option maxHeartbeats 600000 in
lemma ssLow_small (h : SsVolume) {c : ℤ} (hc : c ≠ 0) :
    ∀ᶠ X : ℕ in atTop, ssPenalty c X (ssRough c X ∩ ssLow X) 0.102 0.289 ≤
      0.00004 * ssScale c X := by
  obtain ⟨C,hC,hh⟩ := divisor_count_le_rpow (show (0 : ℝ) < 0.00005 by norm_num)
  filter_upwards [eventually_ge_atTop c.natAbs, eventually_gt_atTop 1,
    ssPowSmall h hc (b:=0.99995) (by norm_num) (6*C*2^(0.00005:ℝ))
      (by norm_num : (0:ℝ) < 0.00004)] with X hcx hx hs
  have hx0 : (0:ℝ) < X := by positivity
  rw [ssSwap]
  let B := ssRough c X ∩ ssLow X
  calc
    _ ≤ ∑ _p ∈ B, C * (2*(X:ℝ))^(0.00005:ℝ) := by
      refine sum_le_sum fun p hp => ?_
      have ha := (ssRough_mem.mp (mem_inter.mp hp).1).1
      have hn := ssN_pos ha
      have ht : (ssN c p:ℝ) ≤ 2*(X:ℝ) := by
        exact_mod_cast (show ssN c p ≤ 2*X by have := ssN_le ha; omega)
      have hsub : ((ssBlock X 0.102 0.289).filter (fun q => q ∣ ssN c p)) ⊆ (ssN c p).divisors :=
        fun q hq => Nat.mem_divisors.mpr ⟨(mem_filter.mp hq).2,hn.ne'⟩
      have h1 := hh (ssN c p) hn
      calc
        _ ≤ ∑ _q ∈ (ssBlock X 0.102 0.289).filter (fun q => q ∣ ssN c p), (1:ℝ) :=
          sum_le_sum fun q hq => (ssWeight_mem hx (mem_filter.mp hq).1 (by norm_num) le_rfl).2
        _ ≤ ((ssN c p).divisors.card : ℝ) := by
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
end Conjectures.Goldbach.Ogp12SieveShift_aux
