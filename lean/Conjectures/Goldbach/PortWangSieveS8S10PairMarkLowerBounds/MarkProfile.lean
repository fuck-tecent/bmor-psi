import Conjectures.Goldbach.PortWangSieveS8S10PairMarkLowerBounds.MarkLimits

/-! Adapted from PortWangSieveSbbSameBandPairLowerPremise.MarkCombine, Apache-2.0.
The admissible marked boxes give the three-block partition.
Adapted from WeakChenLi2026S2SieveLower/RosserAllocation.lean
(goldbach-proofs af9cab63c3166acd61386b8627e2019becb05e4d, Apache-2.0). -/

open Finset Dyadic2k.RI
open scoped Classical
open WangS1.Split (mass acc acc_fin acc_succ initial mem_initial term_fin)
noncomputable section
open BB.Mark (labels)
namespace PM.Mark
variable {c : Cell}
variable {r k D : ℕ} {s t ν : ℝ} {A B P : Finset ℕ}

private lemma ordinary_cap (f : Data c k D s t A B P) (hk : 100000 ≤ k)
    {p : ℕ} (hp : p ∈ P) : Wang2.Sort.bin k p ≤ 0.09001 := by
  have hp0 := (f.f.prime p hp).pos
  have hk0 : 0 < k := by omega
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL : 0 < Real.log (2^k:ℝ) := by rw [Real.log_pow]; positivity
  have hc := Real.log_le_log (by exact_mod_cast hp0 : (0:ℝ)<p) (f.cap p hp)
  rw [Real.log_rpow (by positivity)] at hc
  have he : 100000 * Real.log 2 ≤ Real.log (2^k:ℝ) := by
    rw [Real.log_pow]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk) h2.le
  apply le_of_mul_le_mul_right _ hL
  unfold Wang2.Sort.bin
  linarith only [he,hc,JointTenth.Sort.bin_log hk0 hp0]

theorem profile (f : Data c k D s t A B P) (hd : CanPack c) (hk : (r+4)*100000 ≤ k)
    (hν : 0.024 ≤ ν) (hν' : ν ≤ 0.4045)
    {j : Fin r → ℕ} (hj : j ∈ Wang2.Sort.boxes c.pass false k D r P)
    (hf : 0.495 ≤ s + t + ∑ i, Wang2.Sort.tagWeight k (j i)) :
    let v := labels (s-1/(k:ℝ)) (t-1/(k:ℝ)) (fun i => Wang2.Sort.tagWeight k (j i))
    ∃ l w d : List (Fin (r+2)), (List.finRange (r+2)).Perm (l ++ w ++ d) ∧
      BB.Pack.Limits ν (mass v l) (mass v w) (mass v d) := by
  have hk0 : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hmδ : 1/(k:ℝ) ≤ 0.00001 := by
    rw [div_le_iff₀ hk0]
    linarith only [show (100000:ℝ) ≤ k by exact_mod_cast (show 100000 ≤ k by omega)]
  have hg := (mem_filter.mp hj).2.resolve_left (by decide)
  obtain ⟨x,hx,ht⟩ := (mem_filter.mp (mem_filter.mp hj).1).2
  have hp (i : Fin r) := (mem_filter.mp (Fintype.mem_piFinset.mp hx i)).1
  have hpos (i : Fin r) := (f.f.prime (x i) (hp i)).pos
  refine limits_adjust hd (fun i => Wang2.Sort.tagWeight k (j i)) (by positivity)
    hmδ hν hν' f.lo f.shi f.tlo f.hi f.st ?_ ?_ ?_ ?_ hg hf
  · intro i
    exact le_min (by norm_num) (by positivity)
  · intro i
    have hw := congrFun (JointTenth.Sort.weight_eq (k:=k) hx) i
    exact hw.symm.trans_le (ordinary_cap f (by omega) (hp i))
  · rw [← JointTenth.Sort.weight_eq (k:=k) hx]
    exact fun _ _ hij => JointTenth.Sort.bin_mono k (ht.1.antitone hij)
  · intro i ho
    have hj := ht.2.2 i ho
    have he : Iic i = initial r (i.val+1) := by
      ext z
      rw [mem_Iic,mem_initial]
      exact (Nat.lt_succ_iff (m:=z.val) (n:=i.val)).symm
    rw [he] at hj
    have h₀ := JointTenth.Sort.prefix_log_bound
      (Nat.le_trans (Nat.mul_le_mul_right 100000 (show r+2 ≤ r+4 by omega)) hk) hpos f.f.cost _ _ hj
    rw [← acc_fin (show i.val+1 ≤ r from i.isLt),acc_succ,term_fin i.isLt] at h₀
    have hw := JointTenth.Sort.weight_eq (k:=k) hx
    rw [hw, show JointTenth.Sort.bin k (x i) = _ from congrFun hw i] at h₀
    linarith only [h₀]
end PM.Mark
end
