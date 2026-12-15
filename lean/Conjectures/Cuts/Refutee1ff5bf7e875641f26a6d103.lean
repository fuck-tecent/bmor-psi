import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Bitwise
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Push
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
namespace FibMask
open Finset
def pat (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => let w := pat d k; w ||| (w <<< (d * 2^k))

lemma pattern (d k p : ℕ) (hd : 0 < d) :
    (pat d k).testBit p = true ↔ p < d * 2^k ∧ d ∣ p := by
  induction k generalizing p with
  | zero =>
    rw [pat, show (1:ℕ) = 2^0 by rfl, Nat.testBit_two_pow]
    simp only [decide_eq_true_eq, pow_zero, mul_one]
    constructor
    · rintro rfl; simp [hd]
    · rintro ⟨hl, h⟩
      by_contra he
      exact (not_le_of_gt hl) (Nat.le_of_dvd (by omega) h)
  | succ k ih =>
    simp only [pat, Nat.testBit_lor, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq, ih, pow_succ, ← mul_assoc]
    by_cases h : d * 2^k ≤ p
    · rw [Nat.dvd_sub_iff_left h (dvd_mul_right d _)]
      omega
    · omega

def sieve : ℕ → ℕ
  | 0 => 3
  | j+1 => let d := j+2
           sieve j ||| (pat d (17 - Nat.log 2 d) <<< (2*d))
def primes := (2^70728 - 1) ^^^ (sieve 269 &&& (2^70728-1))
lemma span (d : ℕ) (hd : 2 ≤ d) : 70759 ≤ d * 2^(17 - Nat.log 2 d) := by
  have e := Nat.pow_log_le_self 2 (x := d) (by omega)
  calc
    _ ≤ 2^17 := by decide
    _ ≤ 2^(Nat.log 2 d + (17 - Nat.log 2 d)) := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ _ := by rw [pow_add]; exact Nat.mul_le_mul_right _ e

lemma sieve_hit (p j : ℕ) (hp : p < 70728) :
    (sieve j).testBit p = true ↔ p < 2 ∨
      ∃ d, 2 ≤ d ∧ d ≤ j+1 ∧ 2*d ≤ p ∧ d ∣ p := by
  induction j with
  | zero =>
    rw [sieve, show (3:ℕ) = 2^2 - 1 by rfl, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
    exact ⟨Or.inl, by rintro (h|⟨d,h,h',-⟩) <;> omega⟩
  | succ j ih =>
    simp only [sieve, Nat.testBit_lor, Bool.or_eq_true, ih, Nat.testBit_shiftLeft,
      Bool.and_eq_true, decide_eq_true_eq, pattern (j+2) _ _ (by omega)]
    constructor
    · rintro ((h|⟨d,h,h',he⟩)|⟨h,-,he⟩)
      · exact .inl h
      · exact .inr ⟨d,h,by omega,he⟩
      · exact .inr ⟨j+2,by omega,by omega,h,(Nat.dvd_sub_iff_left h (dvd_mul_left _ _)).mp he⟩
    · rintro (h|⟨d,h,h',he,hv⟩)
      · exact .inl (.inl h)
      by_cases e : d = j+2
      · subst d
        have := span (j+2) (by omega)
        exact .inr ⟨he,by omega,(Nat.dvd_sub_iff_left he (dvd_mul_left _ _)).mpr hv⟩
      · exact .inl (.inr ⟨d,h,by omega,he,hv⟩)

lemma correct (p : ℕ) : primes.testBit p = true ↔ p < 70728 ∧ p.Prime := by
  simp only [primes, Nat.testBit_xor, Nat.testBit_land, Nat.testBit_two_pow_sub_one]
  by_cases hp : p < 70728
  · simp [hp, ← Bool.not_eq_true, sieve_hit p 269 hp]
    constructor
    · rintro ⟨h, he⟩
      refine Nat.prime_def_le_sqrt.mpr ⟨by omega, fun d hd hl hv => ?_⟩
      have hu := Nat.le_sqrt.mp hl
      have h2 := Nat.mul_le_mul_right d hd
      have h3 := Nat.sqrt_le_sqrt hp.le
      have h4 : Nat.sqrt 70728 ≤ 270 := by rw [← Nat.lt_succ_iff, ← not_le, Nat.le_sqrt];decide
      exact he d hd (by omega) (by omega) hv
    · intro a
      refine ⟨a.two_le, fun d hd _ h hv => ?_⟩
      have := a.eq_one_or_self_of_dvd _ hv;omega
  · simp [hp]

def count : ℕ → ℕ → ℕ
  | 0, x => x  %  2
  | k+1, x => if x = 0 then 0 else
    count k (x  %  (2^(2^k))) + count k (x >>> (2^k))
lemma pop (k x : ℕ) :
    count k x = ((range (2^k)).filter fun p => x.testBit p).card := by
  induction k generalizing x with
  | zero =>
    rw [count, pow_zero, range_one, filter_singleton]
    by_cases h : x % 2 = 1
    · simp [Nat.testBit_zero, h]
    · have e : x % 2 = 0 := by omega
      simp [Nat.testBit_zero, e]
  | succ k ih =>
    rw [count]
    split
    · subst x; simp
    rw [ih, ih]
    have aux (s : Finset ℕ) (f : ℕ → Bool) : (s.filter (fun i => f i)).card = ∑ i ∈ s, if f i then (1:ℕ) else 0 := by rw [sum_boole, Nat.cast_id]
    simp only [aux]
    rw [pow_succ, mul_two, sum_range_add]
    congr 1
    · apply sum_congr rfl
      intro i hi
      simp [Nat.testBit_mod_two_pow, mem_range.mp hi]
    · simp [Nat.testBit_shiftRight]

def revRow (d : ℕ) :=
  (pat d (17 - Nat.log 2 d) <<< (70758 % d)) &&& (2^(70759-2*d)-1)
def rev : ℕ → ℕ
  | 0 => 0
  | j+1 => rev j ||| revRow (j+2)
lemma revHit (p d : ℕ) (hp : p ≤ 70758) (hd : 2 ≤ d) :
    (revRow d).testBit p = true ↔ 2*d ≤ 70758-p ∧ d ∣ 70758-p := by
  have sp := span d hd
  simp only [revRow,Nat.testBit_land,Nat.testBit_two_pow_sub_one,Nat.testBit_shiftLeft,
    Bool.and_eq_true, decide_eq_true_eq, pattern _ _ _ (by omega : 0 < d)]
  rw [← Nat.modEq_iff_dvd' hp]
  constructor
  · rintro ⟨⟨h,-,he⟩,hu⟩
    exact ⟨by omega, ((Nat.modEq_iff_dvd' h).mpr he).symm.trans (Nat.mod_modEq _ _)⟩
  · rintro ⟨hu,h⟩
    have e : p % d = 70758 % d := h
    have he : 70758 % d ≤ p := e ▸ Nat.mod_le p d
    exact ⟨⟨he, by omega, (Nat.modEq_iff_dvd' he).mp ((Nat.mod_modEq _ _).trans h.symm)⟩,by omega⟩
lemma revOk (p j : ℕ) (hp : p ≤ 70755) :
    (rev j).testBit p = (sieve j).testBit (70758-p) := by
  induction j with
  | zero =>
    rw [rev,sieve,show (3:ℕ) = 2^2 - 1 by rfl,Nat.testBit_two_pow_sub_one]
    simp [show ¬ 70758-p < 2 by omega]
  | succ j ih =>
    have := span (j+2) (by omega)
    simp only [rev,sieve,Nat.testBit_lor,ih]
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp only [revHit p (j+2) (by omega) (by omega),Nat.testBit_shiftLeft,Bool.and_eq_true,
      decide_eq_true_eq,pattern (j+2) _ _ (by omega)]
    by_cases e : 2*(j+2) ≤ 70758-p
    · rw [Nat.dvd_sub_iff_left e (dvd_mul_left _ _)];omega
    · omega

def pool := (Ico 3 70728).filter Nat.Prime
def mask := (2^70728-1) ^^^ 7
def front := primes &&& mask
def clip := (2^70756-1) ^^^ (2^31-1)
def back := clip ^^^ (clip &&& rev 269)
lemma front_ok (p : ℕ) : front.testBit p = true ↔ p ∈ pool := by
  unfold front mask
  rw [show (7:ℕ) = 2^3-1 by rfl]
  simp only [pool,mem_filter,mem_Ico,Nat.testBit_land,Bool.and_eq_true,correct,
    Nat.testBit_xor,Nat.testBit_two_pow_sub_one]
  by_cases a : p < 70728 <;> by_cases b : p < 3 <;> simp [a,b,show 3 ≤ p ↔ ¬p < 3 by omega]
lemma back_ok (p : ℕ) : back.testBit p = true ↔ 70758-p ∈ pool := by
  simp only [pool,mem_filter,mem_Ico,back,clip,Nat.testBit_land,Nat.testBit_xor,
    Nat.testBit_two_pow_sub_one]
  by_cases a : p < 31
  · simp [a,show p < 70756 by omega,show ¬70758-p < 70728 by omega]
  by_cases b : p < 70756
  · have e := correct (70758-p)
    simp [primes,show 70758-p < 70728 by omega] at e
    simp [a,b,revOk p 269 (by omega), show 3 ≤ 70758-p by omega,
      show 70758-p < 70728 by omega,e]
  simp [a,b,show ¬3 ≤ 70758-p by omega]

abbrev I := Fin 16
def ok (i : I) := front &&& (back >>> (30-2*i.val))
lemma ok_bit (p : ℕ) (i : I) :
    (ok i).testBit p = true ↔ p ∈ pool ∧ 70728+2*i.val-p ∈ pool := by
  simp only [ok,Nat.testBit_land,Bool.and_eq_true,front_ok,Nat.testBit_shiftRight,back_ok]
  rw [show 70758 - (30-2*i.val+p) = 70728+2*i.val-p by omega]
set_option maxRecDepth 4096 in
lemma chk : count 17 (ok 0) = 2210 := by decide +kernel
def pairs (n : ℕ) (P : Finset ℕ) := P.filter (fun p => n-p ∈ P)
lemma number : (pairs 70728 pool).card = 2210 := by
  have e := chk
  rw [pop] at e
  refine Eq.trans ?_ e
  apply congrArg Finset.card
  ext p
  simp only [pairs,mem_filter,mem_range,ok_bit,Fin.val_zero,mul_zero,add_zero]
  have h : p ∈ pool → p < 2^17 := by
    intro e
    have := (mem_Ico.mp (mem_filter.mp e).1).2
    omega
  exact ⟨fun e => ⟨h e.1,e⟩,fun e => e.2⟩
lemma square (P : Finset ℕ) (h : ∀ p ∈ P, p ≤ 70728)
    (hc : (pairs 70728 P).card = 2210) :
    4 * (∑ p ∈ pairs 70728 P, p) + 1 = 17681^2 := by
  have hl (p) (hp : p ∈ pairs 70728 P) := h p (mem_filter.mp hp).1
  have eq (p) (hp : p ∈ pairs 70728 P) : 70728-(70728-p) = p := by have := hl p hp;omega
  have mem (p) (hp : p ∈ pairs 70728 P) : 70728-p ∈ pairs 70728 P :=
    mem_filter.mpr ⟨(mem_filter.mp hp).2,by rw [eq p hp];exact (mem_filter.mp hp).1⟩
  have e : (∑ p ∈ pairs 70728 P, (70728-p)) = ∑ p ∈ pairs 70728 P, p :=
    sum_bij' (fun p _ => 70728-p) (fun p _ => 70728-p) mem mem eq eq (fun _ _ => rfl)
  have u : (∑ p ∈ pairs 70728 P, p) + (∑ p ∈ pairs 70728 P, (70728-p)) =
      ∑ _ ∈ pairs 70728 P, 70728 := by
    rw [← sum_add_distrib]
    exact sum_congr rfl (fun p hp => Nat.add_sub_of_le (hl p hp))
  rw [e,sum_const,smul_eq_mul,hc] at u
  omega
end FibMask
open FibMask
theorem Conjectures.Cuts.Refutee1ff5bf7e875641f26a6d103 : ¬ (by
  classical
  exact
    ∀ n : ℕ, 65536 ≤ n → Even n →
      let k := Nat.log 2 n
      let P := (Finset.Ico 3 n).filter Nat.Prime
      let S := fun i : ℕ => P.filter (fun p => n+6*i-p ∈ P)
      let r := Nat.log 2 k
      let D := fun i : ℕ => 4*(∑ p ∈ S i, p)+1
      ∃ q : ℕ, Nat.Prime q ∧ k < q ∧ q ≤ k^3 ∧
        (∀ i ∈ Finset.range r, ∀ x : ℕ, x^2 % q ≠ D i % q) ∧
        ∀ i ∈ Finset.range r, ∀ j ∈ Finset.range r, D i % q = D j % q → i = j) := by

  intro H
  have bad (n : ℕ) (hn : 65536 ≤ n) (he : Even n) (hr : 0 < Nat.log 2 (Nat.log 2 n))
      (P : Finset ℕ) (hP : P = (Finset.Ico 3 n).filter Nat.Prime) :
      4 * (∑ p ∈ pairs n P, p) + 1 ≠ 17681^2 := by
    subst P
    obtain ⟨q,_,_,_,h,_⟩ := H n hn he
    intro e
    apply h 0 (Finset.mem_range.mpr hr) 17681
    simp only [mul_zero,add_zero]
    exact congrArg (fun z => z % q) e.symm
  exact bad 70728 (by decide) ⟨35364,rfl⟩ (by decide) pool rfl
    (FibMask.square pool (fun _ hp => (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).2.le) number)
