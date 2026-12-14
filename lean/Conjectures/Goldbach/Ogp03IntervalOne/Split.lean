import Conjectures.Goldbach.Ogp03IntervalOne.Terms
import Conjectures.Goldbach.Anon03Double.Vaughan
/-!
SPDX-License-Identifier: Apache-2.0
Adapted from Goldbach-Proofs contributors, Anon03Double.Combine.
Vaughan decomposition with either orientation of the test function.
-/

open Finset ArithmeticFunction Filter ChowlaPoolTypeI ASingle
open scoped Classical ArithmeticFunction.Moebius
noncomputable section
namespace Ogp
open ASingle.TI (rough smooth)
open ADouble.TI (Weight skipSet)
variable (pos : Bool) [Weight]
private lemma split_vaughan {X h z S W : ℕ}
    (hX : 1 ≤ X) (hh : 1 ≤ h) (hle : h ≤ X) (hW : 1 ≤ W) (F : ℕ → ℂ) :
    (∑ n ∈ (Ioo 0 X).filter (fun n => n.Coprime h ∧
        ChowlaCore.smoothPart z n ≤ S ∧ W < ChowlaCore.roughPart z n),
      (Weight.val (ChowlaCore.smoothPart z n)) *
        (moebius (ChowlaCore.roughPart z n) : ℝ) * (F (step pos h n)).re) =
    -first pos z S W h X F + second pos z S W h X F := by
  have hs := ADouble.TI.vaughan_smooth_rough_split (z := z) (S₀ := S) hX hh hle hW
    ∅ (by simp) (fun _ => True) (fun n => (F (step pos h (n-h))).re)
  have hsm : (Icc 1 S).filter (fun s => ChowlaCore.isSmooth z s ∧ s ≤ S ∧
      s.Coprime h) = smooth z S h := by
    ext s
    simp only [ASingle.TI.smooth, mem_filter, mem_Icc]
    tauto
  simpa only [Nat.add_sub_cancel, first, second, ASingle.TI.rough, Finset.notMem_empty, false_implies,
    implies_true, true_and, and_true, hsm] using hs

private lemma sum_masked {ε : ℝ} {H k : ℕ} (hk : 1 ≤ k) (F : ℕ → ℂ) (v : ℕ) :
    (if Typical ε H k v then (F v).re else 0) =
      ∑ J ∈ (range (poolB ε H)).powersetCard (3*k),
        (masked ε H F J (skipSet J) v).re := by
  have ht : (if Typical ε H k v then (1 : ℝ) else 0) =
      ∑ J ∈ (range (poolB ε H)).powersetCard (3*k),
        if ChowlaCore.phiJ (hitH ε H) J v then (1 : ℝ) else 0 :=
    by
      rw [← ChowlaCore.typ_eq_sum_phiJ (poolB ε H) (3*k) (by omega) (hitH ε H) v]
      simp only [Typical, ChowlaCore.hitSet]
      congr 1
  have hphi (J : Finset ℕ) : ChowlaCore.phiJ (hitH ε H) J v ↔
      (∀ j ∈ J, hitH ε H j v) ∧ (∀ j ∈ skipSet J, ¬ hitH ε H j v) := by
    simp only [skipSet, Finset.mem_sdiff, Finset.mem_range, Finset.lt_sup_iff, id_eq, and_imp,
      ChowlaCore.phiJ]
  calc
    _ = (if Typical ε H k v then (1 : ℝ) else 0) * (F v).re := by
      split <;> simp
    _ = _ := by
      rw [ht, sum_mul]
      refine sum_congr rfl fun J _ => ?_
      by_cases hp : ChowlaCore.phiJ (hitH ε H) J v
      · rw [masked, ite_eq_left hp, ite_eq_left ((hphi J).mp hp), one_mul]
      · rw [masked, ite_eq_right hp, ite_eq_right (mt (hphi J).mpr hp), zero_mul, Complex.zero_re]

lemma inner_split {ε : ℝ} {H X h k z S W : ℕ} (hk : 1 ≤ k) (hX : 1 ≤ X)
    (hh : 1 ≤ h) (hle : h ≤ X) (hW : 1 ≤ W) (F : ℕ → ℂ) :
    trimmed pos ε H k X h z S W F =
      ∑ J ∈ (range (poolB ε H)).powersetCard (3*k),
        (-first pos z S W h X (masked ε H F J (skipSet J)) +
          second pos z S W h X (masked ε H F J (skipSet J))) := by
  let U := (Ioo 0 X).filter (fun n => n.Coprime h ∧
    ChowlaCore.smoothPart z n ≤ S ∧ W < ChowlaCore.roughPart z n)
  have hdom : (Ioo 0 X).filter (fun n => n.Coprime h ∧ Typical ε H k (step pos h n) ∧
      ChowlaCore.smoothPart z n ≤ S ∧ W < ChowlaCore.roughPart z n) =
      U.filter (fun n => Typical ε H k (step pos h n)) := by
    ext n
    simp only [U, mem_filter]
    tauto
  rw [trimmed, hdom, sum_filter]
  calc
    _ = ∑ n ∈ U, (Weight.val (ChowlaCore.smoothPart z n)) *
        (moebius (ChowlaCore.roughPart z n) : ℝ) *
          ∑ J ∈ (range (poolB ε H)).powersetCard (3*k),
            (masked ε H F J (skipSet J) (step pos h n)).re := by
      refine sum_congr rfl fun n _ => ?_
      rw [← sum_masked hk F (step pos h n)]
      split <;> simp
    _ = _ := by
      simp_rw [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun J _ =>
        split_vaughan pos hX hh hle hW (masked ε H F J (skipSet J))


end Ogp
end
