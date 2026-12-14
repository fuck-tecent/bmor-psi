import Mathlib
import Conjectures.Goldbach.Ogp03IntervalOne.Terms

open Finset Filter Topology ChowlaPoolTypeI
open scoped Classical
noncomputable section
namespace Ogp

open ASingle ArithmeticFunction
open scoped ArithmeticFunction.Moebius
open ADouble.TI (Weight)

def Compatible (z : ℕ) (G : ℕ → ℝ) : Prop :=
  ∀ n, 1 ≤ n → Squarefree (ChowlaCore.roughPart z n) →
    G n = G (ChowlaCore.smoothPart z n) * (moebius (ChowlaCore.roughPart z n) : ℝ)

def realSum [Weight] (pos : Bool) (ε : ℝ) (H k X h : ℕ) (F : ℕ → ℂ) : ℝ :=
  ∑ n ∈ (Ioo 0 X).filter (fun n => n.Coprime h ∧ Typical ε H k (step pos h n)),
    Weight.val n * (F (step pos h n)).re

private lemma liouville_sq {n : ℕ} (hn : 1 ≤ n) : (liouville n : ℝ) ^ 2 = 1 := by
  rw [liouville_apply (by omega)]
  push_cast
  rw [← pow_mul,mul_comm, pow_mul]
  norm_num

/- On nonsquarefree rough factors the subtracted term vanishes. On
the complementary set the identity is exact. Inserting two equal
Liouville signs thus reduces the exceptional set to a known bound. -/
lemma excise [Weight] {X z : ℕ} (hz : 4 ≤ z) (hw : Compatible z Weight.val)
    (S : Finset ℕ) (hs : S ⊆ Ioo 0 X) (F : ℕ → ℝ) (hF : ∀ n, |F n| ≤ 1) :
    |(∑ n ∈ S, Weight.val n * F n) - ∑ n ∈ S,
        Weight.val (ChowlaCore.smoothPart z n) * (moebius (ChowlaCore.roughPart z n) : ℝ) * F n| ≤
      2 * (X:ℝ) / z := by
  let V (v : ℕ) : ℝ := liouville (X-v) * (Weight.val (X-v) * F (X-v))
  have hv (v : ℕ) : |V v| ≤ 1 := by
    dsimp only [V]
    rw [abs_mul,abs_mul]
    exact (mul_le_of_le_one_left (by positivity)
      (ChowlaLiouvilleTypeI.abs_liouville_real_le_one _)).trans
      ((mul_le_of_le_one_left (by positivity) (Weight.bd _)).trans (hF _))
  have ho := ChowlaLiouvilleTop.excise_non_sqfree_rough_bound hz S hs V hv
  rw [← sum_sub_distrib] at ho ⊢
  refine le_trans (le_of_eq (congrArg abs (sum_congr rfl ?_))) ho
  intro n hn
  obtain ⟨hn1,hnX⟩ := mem_Ioo.mp (hs hn)
  have he : (liouville n:ℝ) * V (X-n) = Weight.val n * F n := by
    simp only [V,Nat.sub_sub_self hnX.le,← mul_assoc,← sq,liouville_sq hn1,one_mul]
  by_cases hsq : Squarefree (ChowlaCore.roughPart z n)
  · have hm : moebius (ChowlaCore.roughPart z n) = liouville (ChowlaCore.roughPart z n) := by
      rw [moebius_apply_of_squarefree hsq,liouville_apply hsq.ne_zero]
    have hl : (liouville (ChowlaCore.smoothPart z n):ℝ) *
        moebius (ChowlaCore.roughPart z n) = (liouville n:ℝ) := by
      rw [hm,← Int.cast_mul,← liouville_apply_mul,ChowlaCore.smoothPart_mul_roughPart z n hn1]
    rw [hl,sub_self,hw n hn1 hsq,sub_self]
  · rw [moebius_eq_zero_of_not_squarefree hsq,Int.cast_zero,mul_zero,zero_mul,mul_zero,zero_mul,he]

end Ogp
end
