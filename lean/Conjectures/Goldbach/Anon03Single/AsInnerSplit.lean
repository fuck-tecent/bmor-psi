import Conjectures.Goldbach.Anon03Single.AsCombineDefs
import Conjectures.Goldbach.ChowlaLiouvilleUniformShifts.CuVaughan

/-!
Adapted from Goldbach-Proofs, ChowlaLiouvilleUniformShifts/CuTypicalCore.lean
and CuVaughan.lean (Apache-2.0), in turn based on
ChowlaLiouvilleTop.kcl_typical_all in KcRadicalChowlaLiouville and
ChowlaTypicalLiouvilleCancellation. The pattern decomposition uses an arbitrary
complex shifted weight through its real part. There is no extra smooth mask.
-/

open Finset ArithmeticFunction ChowlaPoolTypeI
open scoped Classical ArithmeticFunction.Moebius
noncomputable section
namespace ASingle.TI

private lemma split_vaughan {X h z S W : ℕ}
    (hX : 1 ≤ X) (hh : 1 ≤ h) (hle : h ≤ X) (hW : 1 ≤ W) (F : ℕ → ℂ) :
    (∑ n ∈ (Ioo 0 X).filter (fun n => n.Coprime h ∧
        ChowlaCore.smoothPart z n ≤ S ∧ W < ChowlaCore.roughPart z n),
      (liouville (ChowlaCore.smoothPart z n) : ℝ) *
        (moebius (ChowlaCore.roughPart z n) : ℝ) * (F (n-h)).re) =
    -first z S W h X F + second z S W h X F := by
  have hs := CU.vaughan_smooth_rough_split (z := z) (S₀ := S) hX hh hle hW
    ∅ (by simp) (fun _ => True) (fun n => (F n).re)
  have hsm : (Icc 1 S).filter (fun s => ChowlaCore.isSmooth z s ∧ s ≤ S ∧
      s.Coprime h) = smooth z S h := by
    ext s
    simp only [smooth, mem_filter, mem_Icc]
    tauto
  simpa only [first, second, rough, Finset.notMem_empty, false_implies,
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
    simp only [skipSet, mem_sdiff, mem_range, Finset.lt_sup_iff, id_eq, and_imp,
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
    trimmed ε H k X h z S W F =
      ∑ J ∈ (range (poolB ε H)).powersetCard (3*k),
        (-first z S W h X (masked ε H F J (skipSet J)) +
          second z S W h X (masked ε H F J (skipSet J))) := by
  let U := (Ioo 0 X).filter (fun n => n.Coprime h ∧
    ChowlaCore.smoothPart z n ≤ S ∧ W < ChowlaCore.roughPart z n)
  have hdom : (Ioo 0 X).filter (fun n => n.Coprime h ∧ Typical ε H k (n-h) ∧
      ChowlaCore.smoothPart z n ≤ S ∧ W < ChowlaCore.roughPart z n) =
      U.filter (fun n => Typical ε H k (n-h)) := by
    ext n
    simp only [U, mem_filter]
    tauto
  rw [trimmed, hdom, sum_filter]
  calc
    _ = ∑ n ∈ U, (liouville (ChowlaCore.smoothPart z n) : ℝ) *
        (moebius (ChowlaCore.roughPart z n) : ℝ) *
          ∑ J ∈ (range (poolB ε H)).powersetCard (3*k),
            (masked ε H F J (skipSet J) (n-h)).re := by
      refine sum_congr rfl fun n _ => ?_
      rw [← sum_masked hk F (n-h)]
      split <;> simp
    _ = _ := by
      simp_rw [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun J _ =>
        split_vaughan hX hh hle hW (masked ε H F J (skipSet J))

end ASingle.TI
end
