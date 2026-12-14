import Conjectures.Erdos.Ms19PortraitGap.Matching
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Algebra.Ring.GeomSum

/-!
Sieve for an exact cycle of the squaring map. After the auxiliary product
kills the non-units, every surviving geometric sum has coefficient +1.
The pair of empty subsets always survives.
-/
noncomputable section
namespace Portrait.Sieve

open Finset
variable {K : Type} [Field K] {α : K} {m n : ℕ}

def wave (n : ℕ) (α : K) :=
  ∑ s ∈ n.primeFactors.powerset, (-1 : K)^s.card * α^(2^offset n s)

def guardSum (m : ℕ) (α : K) :=
  ∑ t ∈ m.primeFactors.powerset, (-1 : K)^t.card * α^(shiftMask m t)

lemma guard_eq (m : ℕ) (α : K) :
    guardSum m α = ∏ p ∈ m.primeFactors, (1-α^(mask m p)) := by
  rw [Finset.prod_sub (fun _ => (1:K)) (fun p => α^(mask m p))]
  simp [guardSum,shiftMask,prod_pow_eq_pow_sum]

lemma guard_nonunit (hm : 0 < m) (hα : IsPrimitiveRoot α m) {k : ℕ}
    (hk : ¬ Nat.Coprime k m) : guardSum m (α^k) = 0 := by
  obtain ⟨p,hp,hk',hm'⟩ := Nat.Prime.not_coprime_iff_dvd.mp hk
  have hi := Nat.mem_primeFactors.mpr ⟨hp,hm',hm.ne'⟩
  rw [guard_eq]
  apply Finset.prod_eq_zero hi
  rw [← pow_mul,sub_eq_zero,eq_comm,← orderOf_dvd_iff_pow_eq_one,← hα.eq_orderOf]
  exact (mask_killed hi).trans (Nat.mul_dvd_mul_right hk' _)

lemma root_eq (hm : 0 < m) (hα : IsPrimitiveRoot α m) (a : ℕ) :
    α^a = α ↔ (a : ZMod m) = 1 := by
  have e : α^a = α^1 ↔ a ≡ 1 [MOD orderOf α] :=
    (hα.isOfFinOrder hm.ne').pow_eq_pow_iff_modEq
  rw [pow_one,← hα.eq_orderOf,← ZMod.natCast_eq_natCast_iff, Nat.cast_one] at e
  exact e

lemma geometric (hm : 0 < m) (hα : IsPrimitiveRoot α m) (a : ℕ) :
    ∑ k ∈ range m, (α^a / α)^k = if (a : ZMod m) = 1 then (m : K) else 0 := by
  have h0 := hα.ne_zero hm.ne'
  split
  next h =>
    rw [(root_eq hm hα a).mpr h,div_self h0]
    simp
  next h =>
    have hne : α^a / α - 1 ≠ 0 :=
      sub_ne_zero.mpr (fun e => h ((root_eq hm hα a).mp ((div_eq_one_iff_eq h0).mp e)))
    apply mul_right_cancel₀ hne
    rw [geom_sum_mul,div_pow,pow_right_comm,hα.pow_eq_one,one_pow,div_one,sub_self,zero_mul]

def freq (m n : ℕ) (s t : Finset ℕ) : ℕ :=
  if ((2^offset n s + shiftMask m t : ℕ) : ZMod m) = 1 then m else 0

lemma pair_sum (hm : 0 < m) (hα : IsPrimitiveRoot α m) (hn : 0 < n)
    (ord : orderOf (2 : ZMod m) = n)
    {s t : Finset ℕ} (hs : s ⊆ n.primeFactors) (ht : t ⊆ m.primeFactors) :
    ∑ k ∈ range m, ((-1 : K)^s.card * (α^k)^(2^offset n s)) *
      ((-1 : K)^t.card * (α^k)^(shiftMask m t)) / α^k =
      (freq m n s t : K) := by
  let a := 2^offset n s + shiftMask m t
  have e (k : ℕ) :
      ((-1 : K)^s.card * (α^k)^(2^offset n s)) *
      ((-1 : K)^t.card * (α^k)^(shiftMask m t)) / α^k =
      ((-1 : K)^s.card * (-1 : K)^t.card) * (α^a/α)^k := by
    rw [div_pow,pow_right_comm α a k]
    unfold a
    rw [pow_add]
    ring
  simp_rw [e]
  rw [← mul_sum,geometric hm hα a]
  change _ = ((if (a : ZMod m) = 1 then m else 0 : ℕ) : K)
  split
  next he =>
    have eq := matching hn ord hs ht he
    rw [eq,← mul_pow,neg_mul_neg,one_mul,one_pow,one_mul]
  next => simp

theorem some_wave [CharZero K] (hm : 0 < m) (hα : IsPrimitiveRoot α m) (hn : 0 < n)
    (ord : orderOf (2 : ZMod m) = n) :
    ∃ k : ℕ, k.Coprime m ∧ wave n (α^k) ≠ 0 := by
  by_contra! h
  have bad (k : ℕ) : wave n (α^k) * guardSum m (α^k) / α^k = 0 := by
    by_cases hk : k.Coprime m
    · rw [h k hk,zero_mul,zero_div]
    · rw [guard_nonunit hm hα hk,mul_zero,zero_div]
  let num := ∑ s ∈ n.primeFactors.powerset, ∑ t ∈ m.primeFactors.powerset, freq m n s t
  have he : (num : K) = 0 := by
    trans (∑ k ∈ range m, wave n (α^k) * guardSum m (α^k) / α^k)
    · unfold num wave guardSum
      simp only [Nat.cast_sum,Finset.sum_mul]
      simp only [Finset.mul_sum,Finset.sum_div]
      rw [Finset.sum_comm (s := range m)]
      refine Finset.sum_congr rfl (fun s hs => ?_)
      rw [Finset.sum_comm (s := range m)]
      exact Finset.sum_congr rfl fun t ht =>
        (pair_sum hm hα hn ord (mem_powerset.mp hs) (mem_powerset.mp ht)).symm
    · simp [bad]
  have pos : 0 < num := by
    apply lt_of_lt_of_le _ (Finset.single_le_sum (f := fun s =>
      ∑ t ∈ m.primeFactors.powerset, freq m n s t) (fun _ _ => Nat.zero_le _)
      (mem_powerset.mpr (Finset.empty_subset n.primeFactors)))
    apply lt_of_lt_of_le _ (Finset.single_le_sum (f := freq m n ∅) (fun _ _ => Nat.zero_le _)
      (mem_powerset.mpr (Finset.empty_subset m.primeFactors)))
    simpa [freq,offset,shiftMask] using hm
  exact pos.ne' (Nat.cast_eq_zero.mp he)

end Portrait.Sieve
