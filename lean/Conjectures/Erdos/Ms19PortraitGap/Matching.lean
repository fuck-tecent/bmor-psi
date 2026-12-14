import Conjectures.Erdos.Ms19PortraitGap.PrimeMask

/-! In the sieve, every Fourier term that survives has positive sign. -/

namespace Portrait.Sieve
open Finset

variable {m n : ℕ}

def offset (n : ℕ) (s : Finset ℕ) : ℕ := ∑ p ∈ s, n/p

def shiftMask (m : ℕ) (s : Finset ℕ) : ℕ := ∑ p ∈ s, mask m p

lemma order_eq_add {a : ZMod m} {b : ZMod n}
    (h : ∀ k : ℕ, a^k = 1 ↔ k • b = 0) :
    orderOf a = addOrderOf b := by
  apply Nat.dvd_antisymm
  · rw [orderOf_dvd_iff_pow_eq_one,h,← addOrderOf_dvd_iff_nsmul_eq_zero]
  · rw [addOrderOf_dvd_iff_nsmul_eq_zero,← h,← orderOf_dvd_iff_pow_eq_one]

lemma order_pow (h : orderOf (2 : ZMod m) = n) (i : ℕ) :
    orderOf ((2 : ZMod m)^i) = addOrderOf (i : ZMod n) := by
  apply order_eq_add
  intro k
  rw [← pow_mul, ← orderOf_dvd_iff_pow_eq_one,h,nsmul_eq_mul,← Nat.cast_mul,
    ZMod.natCast_eq_zero_iff,Nat.mul_comm]

lemma order_complement {a b : ZMod m} (he : a+b=1) (hb : b^2 = 0) :
    orderOf a = addOrderOf b := by
  have ha : a = 1-b := eq_sub_of_add_eq he
  have aux (k : ℕ) : a^k = 1 - k • b := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ,ih,ha,succ_nsmul,nsmul_eq_mul]
      linear_combination (k : ZMod m) * hb
  apply order_eq_add
  intro k
  rw [aux,sub_eq_self]

lemma matching (hn : 0 < n) (h : orderOf (2 : ZMod m) = n)
    {s t : Finset ℕ} (hs : s ⊆ n.primeFactors) (ht : t ⊆ m.primeFactors)
    (he : ((2^offset n s + shiftMask m t : ℕ) : ZMod m) = 1) : s=t := by
  have hc : Nat.Coprime (2^offset n s) m := by
    rw [← ZMod.isUnit_iff_coprime,Nat.cast_pow,Nat.cast_ofNat]
    exact (IsUnit.of_pow_eq_one (a := (2 : ZMod m)) (by rw [← h, pow_orderOf_eq_one]) hn.ne').pow _
  rw [Nat.cast_add,shiftMask,Nat.cast_sum] at he
  have hsq := sum_square ht _ hc he
  rw [Nat.cast_pow,Nat.cast_ofNat] at he
  have ho := order_complement he hsq
  have hsp : ∀ i ∈ s, Nat.Prime i := fun _ hi => (Nat.mem_primeFactors.mp (hs hi)).1
  have htp : ∀ i ∈ t, Nat.Prime i := fun _ hi => (Nat.mem_primeFactors.mp (ht hi)).1
  rw [order_pow h, offset, Nat.cast_sum, sum_order _ hsp (fun _ hi => order_offset (hs hi)),
    sum_order _ htp (fun _ hi => mask_order (ht hi))] at ho
  exact (Nat.primeFactors_prod hsp).symm.trans
    ((congrArg Nat.primeFactors ho).trans (Nat.primeFactors_prod htp))

end Portrait.Sieve
