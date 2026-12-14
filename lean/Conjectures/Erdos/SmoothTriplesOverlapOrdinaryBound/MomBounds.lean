import Conjectures.Erdos.SmoothTriplesOverlapOrdinaryBound.MomBasic

namespace OrdinaryPairInput
open Finset

theorem wt_nonneg (X : ℝ) (p : ℕ) : 0 ≤ wt X p := by
  unfold wt
  split <;> positivity

theorem S_nonneg (X : ℝ) (n : ℕ) : 0 ≤ S X n :=
  sum_nonneg fun p _ => wt_nonneg X p

theorem F_range (X t : ℝ) (ht : 0 ≤ t) (n : ℕ) : F X t n ∈ Set.Icc (0:ℝ) 1 :=
  ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) (S_nonneg X n))⟩

theorem center_range (X t : ℝ) (ht : 0 ≤ t) (hX : 0 < X) :
    center X t ∈ Set.Icc (0:ℝ) 1 := by
  unfold center avg
  refine ⟨div_nonneg (sum_nonneg fun n _ => (F_range X t ht n).1) hX.le,
    (div_le_one hX).mpr ?_⟩
  calc
    _ ≤ ∑ _n ∈ Icc 1 ⌊X⌋₊, (1:ℝ) := sum_le_sum fun n _ => (F_range X t ht n).2
    _ = (⌊X⌋₊:ℝ) := by simp
    _ ≤ X := Nat.floor_le hX.le

theorem F_mul (X t : ℝ) (a b : ℕ) (hc : Nat.Coprime a b) (ha : 0 < a) (hb : 0 < b) :
    F X t (a*b) = F X t a * F X t b := by
  unfold F S
  rw [Nat.primeFactors_mul ha.ne' hb.ne', sum_union hc.disjoint_primeFactors,
    mul_add, Real.exp_add]

theorem F_one (X t : ℝ) : F X t 1 = 1 := by
  simp [F, S]

theorem F_small (X t : ℝ) (k n : ℕ) (hk : 0 < k)
    (hk' : Real.log (k:ℝ) ≤ Real.sqrt (Real.log X)) (hn : 0 < n) :
    F X t (k*n) = F X t n := by
  have hs : S X n = S X (k*n) := by
    unfold S
    rw [Nat.primeFactors_mul hk.ne' hn.ne']
    refine sum_subset subset_union_right fun p hpn hp => ?_
    have hpk := (mem_union.mp hpn).resolve_right hp
    have hp0 : 0 < p := (Nat.prime_of_mem_primeFactors hpk).pos
    have hle : Real.log (p:ℝ) ≤ Real.sqrt (Real.log X) :=
      (Real.log_le_log (by positivity) (Nat.cast_le.mpr (Nat.le_of_mem_primeFactors hpk))).trans hk'
    exact ite_eq_right (not_lt.mpr hle)
  unfold F
  rw [hs]

end OrdinaryPairInput
