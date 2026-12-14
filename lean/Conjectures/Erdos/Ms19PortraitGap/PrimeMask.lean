import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic

/-!
For each prime divisor p of m choose a residue of additive order p.
When p divides m just once make the residue 1 modulo p. The residues
from different primes are orthogonal, and each of the remaining residues
has square zero. This is used to prevent cancellation in a Fourier sum.
-/

namespace Portrait.Sieve
open Finset

variable {m n p q : ℕ}

lemma order_offset (hp : p ∈ m.primeFactors) :
    addOrderOf ((m/p : ℕ) : ZMod m) = p := by
  obtain ⟨_,h,h'⟩ := Nat.mem_primeFactors.mp hp
  rw [ZMod.addOrderOf_coe _ h',Nat.gcd_eq_right (Nat.div_dvd_of_dvd h),Nat.div_div_self h h']

lemma sum_order {s : Finset ℕ} (f : ℕ → ZMod m)
    (pr : ∀ p ∈ s, Nat.Prime p) (hf : ∀ p ∈ s, addOrderOf (f p) = p) :
    addOrderOf (∑ p ∈ s, f p) = ∏ p ∈ s, p := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p t h ih =>
    have hp := pr p (mem_insert_self _ _)
    have ht : ∀ q ∈ t, Nat.Prime q := fun q hq => pr q (mem_insert_of_mem hq)
    have hc : p.Coprime (∏ q ∈ t, q) :=
      Nat.Coprime.prod_right fun q hq => (Nat.coprime_primes hp (ht q hq)).mpr
        (fun e => h (e.symm ▸ hq))
    have e := ih ht (fun q hq => hf q (mem_insert_of_mem hq))
    have ep := hf p (mem_insert_self _ _)
    rw [sum_insert h, prod_insert h,
      (show AddCommute (f p) (∑ i ∈ t, f i) from add_comm _ _).addOrderOf_add_eq_mul_addOrderOf_of_coprime
        (by rwa [ep,e]), ep,e]

def mask (m p : ℕ) : ℕ :=
  if p ∣ m/p then m/p else m/p * (((m/p : ℕ) : ZMod p)⁻¹).val

lemma factor_mask (m p : ℕ) : m/p ∣ mask m p := by
  unfold mask
  split
  · exact dvd_refl _
  · exact dvd_mul_right _ _

lemma mask_killed (hp : p ∈ m.primeFactors) : m ∣ p * mask m p := by
  have h := (Nat.mem_primeFactors.mp hp).2.1
  simpa only [Nat.mul_div_cancel' h] using Nat.mul_dvd_mul_left p (factor_mask m p)

lemma mask_one (hp : p ∈ m.primeFactors) (hs : ¬p ∣ m/p) :
    (mask m p : ZMod p) = 1 := by
  let : Fact p.Prime := ⟨(Nat.mem_primeFactors.mp hp).1⟩
  have h : ((m/p : ℕ) : ZMod p) ≠ 0 := fun e => hs ((ZMod.natCast_eq_zero_iff ..).mp e)
  rw [mask,ite_eq_right hs,Nat.cast_mul,ZMod.natCast_zmod_val,mul_inv_cancel₀ h]

lemma other_prime (hq : q ∈ m.primeFactors) (hp : p ∈ m.primeFactors) (hne : q ≠ p) :
    p ∣ mask m q := by
  obtain ⟨pp,hp',_⟩ := Nat.mem_primeFactors.mp hp
  obtain ⟨pq,hq',_⟩ := Nat.mem_primeFactors.mp hq
  apply dvd_trans _ (factor_mask m q)
  have hh : p ∣ q * (m/q) := by rwa [Nat.mul_div_cancel' hq']
  exact ((Nat.coprime_primes pp pq).mpr hne.symm).dvd_of_dvd_mul_left hh

lemma mask_order (hp : p ∈ m.primeFactors) : addOrderOf (mask m p : ZMod m) = p := by
  by_cases hs : p ∣ m/p
  · rw [mask,ite_eq_left hs]
    exact order_offset hp
  let : Fact p.Prime := ⟨(Nat.mem_primeFactors.mp hp).1⟩
  refine addOrderOf_eq_prime ?_ ?_
  · rw [nsmul_eq_mul,← Nat.cast_mul,ZMod.natCast_eq_zero_iff]
    exact mask_killed hp
  · intro h
    have e := (Nat.mem_primeFactors.mp hp).2.1.trans ((ZMod.natCast_eq_zero_iff ..).mp h)
    exact one_ne_zero ((mask_one hp hs).symm.trans ((ZMod.natCast_eq_zero_iff ..).mpr e))

lemma sum_square {s : Finset ℕ} (hs : s ⊆ m.primeFactors) (a : ℕ) (h : a.Coprime m)
    (eq : (a : ZMod m) + (∑ q ∈ s, (mask m q : ZMod m)) = 1) :
    (∑ q ∈ s, (mask m q : ZMod m))^2 = 0 := by
  have aux (p : ℕ) (hp : p ∈ s) (q : ℕ) (hq : q ∈ s) : p ∣ mask m q := by
    by_cases he : q = p
    · subst q
      apply dvd_trans _ (factor_mask m p)
      by_contra e
      let f := ZMod.castHom (Nat.mem_primeFactors.mp (hs hp)).2.1 (ZMod p)
      have hh := congrArg f eq
      rw [map_add,map_sum,map_one,map_natCast] at hh
      simp only [map_natCast] at hh
      rw [sum_eq_single_of_mem p hp (fun i hi hin =>
        (ZMod.natCast_eq_zero_iff ..).mpr (other_prime (hs hi) (hs hp) hin)),mask_one (hs hp) e] at hh
      have ha : (a : ZMod p) = 0 := add_right_cancel (hh.trans (zero_add _).symm)
      have hdiv := (ZMod.natCast_eq_zero_iff ..).mp ha
      exact (Nat.mem_primeFactors.mp (hs hp)).1.not_dvd_one
        (h ▸ Nat.dvd_gcd hdiv (Nat.mem_primeFactors.mp (hs hp)).2.1)
    exact other_prime (hs hq) (hs hp) he
  rw [pow_two,Finset.sum_mul]
  apply Finset.sum_eq_zero
  intro p hp
  rw [Finset.mul_sum]
  apply Finset.sum_eq_zero
  intro q hq
  rw [← Nat.cast_mul,ZMod.natCast_eq_zero_iff]
  exact (mask_killed (hs hp)).trans (by
    rw [mul_comm p]
    exact Nat.mul_dvd_mul_left _ (aux p hp q hq))

end Portrait.Sieve
