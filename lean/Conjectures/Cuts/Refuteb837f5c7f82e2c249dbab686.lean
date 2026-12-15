import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Bitwise
import Mathlib.Order.Interval.Finset.Nat






namespace FastBitmaskSieve


def repMask (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 =>
    let w := repMask d k
    w ||| (w <<< (d * 2 ^ k))

theorem testBit_repMask (d : ℕ) (hd : 0 < d) :
    ∀ k t : ℕ, (repMask d k).testBit t = decide (d ∣ t ∧ t < d * 2 ^ k)
  | 0, t => by
    simp only [repMask, Nat.pow_zero, mul_one]
    by_cases ht : t = 0
    · subst ht; simp [hd]
    · have hb : (1 : ℕ).testBit t = false := by
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
        have h1 : 1 < 2 ^ t := Nat.one_lt_two_pow ht
        rw [Nat.div_eq_of_lt h1]
        rfl
      rw [hb]
      symm
      rw [decide_eq_false_iff_not]
      intro ⟨hdiv, hlt⟩
      exact ht (Nat.eq_zero_of_dvd_of_lt hdiv hlt)
  | k + 1, t => by
    simp only [repMask, Nat.testBit_or, Nat.testBit_shiftLeft, testBit_repMask d hd k]
    by_cases hle : d * 2 ^ k ≤ t
    · have hlt_false : ¬ (t < d * 2 ^ k) := Nat.not_lt.mpr hle
      simp only [hlt_false, and_false, decide_false, Bool.false_or, ge_iff_le, hle, decide_true, Bool.true_and]
      have hsub : d ∣ t - d * 2 ^ k ↔ d ∣ t := by
        have hmul : d ∣ d * 2 ^ k := dvd_mul_right d _
        exact Nat.dvd_sub_iff_left hle hmul
      have hpow : d * 2 ^ (k + 1) = d * 2 ^ k + d * 2 ^ k := by
        rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
      simp only [hsub, hpow]
      have hlt_iff : t - d * 2 ^ k < d * 2 ^ k ↔ t < d * 2 ^ k + d * 2 ^ k := by omega
      simp [hlt_iff]
    · have hlt : t < d * 2 ^ k := Nat.lt_of_not_ge hle
      have hlt2 : t < d * 2 ^ (k + 1) := by
        have : d * 2 ^ k ≤ d * 2 ^ (k + 1) := Nat.mul_le_mul_left d (Nat.pow_le_pow_right (by omega) (by omega))
        omega
      simp [hle, hlt, hlt2]


def compRow (B d : ℕ) : ℕ :=
  (repMask d (Nat.log 2 (B / d) + 1)) <<< (2 * d)

theorem not_prime_of_testBit_compRow {B d t : ℕ} (hd : 2 ≤ d)
    (h : (compRow B d).testBit t = true) : ¬ Nat.Prime t := by
  simp only [compRow, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hle, hbit⟩ := h
  rw [testBit_repMask d (by omega)] at hbit
  simp only [decide_eq_true_eq] at hbit
  have hdvd : d ∣ t := by
    obtain ⟨m, hm⟩ := hbit.1
    refine ⟨m + 2, ?_⟩
    rw [Nat.mul_add]
    omega
  exact Nat.not_prime_of_dvd_of_lt hdvd hd (by omega)


def compMask (B : ℕ) : ℕ → ℕ
  | 0 => 3
  | j + 1 => compMask B j ||| compRow B (j + 2)

theorem not_prime_of_testBit_compMask {B t : ℕ} :
    ∀ j : ℕ, (compMask B j).testBit t = true → ¬ Nat.Prime t
  | 0, h => by
    have : t < 2 := by
      by_contra hge
      have hdiv : 3 / 2 ^ t = 0 := Nat.div_eq_of_lt (by
        have : 2 ^ 2 ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) (by omega)
        omega)
      simp [compMask, Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv] at h
    intro hp
    have := hp.two_le
    omega
  | j + 1, h => by
    simp only [compMask, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h1 | h2
    · exact not_prime_of_testBit_compMask j h1
    · exact not_prime_of_testBit_compRow (by omega) h2


def shiftCompRow (B M d : ℕ) : ℕ :=
  (repMask d (Nat.log 2 (B / d) + 1)) <<< (M % d)

theorem dvd_sub_of_testBit_shiftCompRow {B M d x : ℕ} (hd : 2 ≤ d) (hx : x ≤ M)
    (h : (shiftCompRow B M d).testBit x = true) : d ∣ (M - x) := by
  simp only [shiftCompRow, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hle, hbit⟩ := h
  rw [testBit_repMask d (by omega)] at hbit
  simp only [decide_eq_true_eq] at hbit
  obtain ⟨q, hq⟩ := hbit.1
  refine ⟨M / d - q, ?_⟩
  have hdiv : d * (M / d) + M % d = M := Nat.div_add_mod M d
  have hle_q : q ≤ M / d := by
    have : d * q ≤ d * (M / d) := by omega
    exact Nat.le_of_mul_le_mul_left this (by omega)
  rw [Nat.mul_sub]
  omega


theorem not_prime_sub_of_testBit_shiftCompRow {B M d x : ℕ} (hd : 2 ≤ d)
    (hx : x + 2 * d ≤ M) (h : (shiftCompRow B M d).testBit x = true) :
    ¬ Nat.Prime (M - x) := by
  have hdvd := dvd_sub_of_testBit_shiftCompRow hd (by omega) h
  exact Nat.not_prime_of_dvd_of_lt hdvd hd (by omega)

def rev : ℕ → ℕ
  | 0 => 0
  | j+1 => rev j ||| (shiftCompRow 65644 65644 (j+2) &&& ((1 <<< (65645 - 2*(j+2))) - 1))

def full : ℕ := (1 <<< 65644) - 1
def A := full ^^^ (full &&& (compMask 65644 255 ||| 4))
def B := full ^^^ (full &&& (rev 255 ||| (7 <<< 65642)))
def up := A &&& B
def flat := A ||| B
abbrev T := ℕ × ℕ × ℕ
def step (d : ℕ) (v : T) : T :=
  let x := v.1 <<< d
  let y := v.2.1 <<< d
  let z := v.2.2 <<< d
  (up ||| (flat &&& x) ||| y, (up &&& x) ||| (flat &&& y) ||| z, (up &&& y) ||| (flat &&& z))
def iter (d : ℕ) : ℕ → T
  | 0 => (0,0,0)
  | k+1 => step d (iter d k)
def good (d : ℕ) (v : T) : Prop :=
  (step d v).1 = v.1 ∧ (step d v).2.1 = v.2.1 ∧ (step d v).2.2 = v.2.2 ∧
  up &&& (v.2.2 <<< d) = 0 ∧ v.2.2 &&& v.2.1 = v.2.2 ∧ v.2.1 &&& v.1 = v.2.1

theorem cert (a : ℕ) (ha : 1 ≤ a) (hb : a ≤ 6) : good (6*a) (iter (6*a) 40) := by
  have h : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> unfold good <;> decide +kernel

theorem revSound (i : ℕ) (hp : Nat.Prime (65644-i)) (j : ℕ) :
    (rev j).testBit i = false := by
  induction j with
  | zero => simp [rev]
  | succ j ih =>
    rw [rev, Nat.testBit_or, ih, Bool.false_or, Nat.testBit_and, Nat.shiftLeft_eq 1,
      one_mul, Nat.testBit_two_pow_sub_one]
    by_cases h : i < 65645 - 2*(j+2)
    · have hf : (shiftCompRow 65644 65644 (j+2)).testBit i = false := by
        apply Bool.eq_false_iff.mpr
        intro ht
        exact not_prime_sub_of_testBit_shiftCompRow (by omega) (by omega) ht hp
      rw [hf, Bool.false_and]
    · simp [h]

def P := (Finset.Ico 3 65644).filter Nat.Prime

theorem cover (i : ℕ) (hi : i < 65644) :
    (i ∈ P → A.testBit i = true) ∧ (65644-i ∈ P → B.testBit i = true) := by
  have hf : full.testBit i = true := by
    rw [full, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one, decide_eq_true hi]
  constructor
  · intro h
    obtain ⟨hm,hp⟩ := Finset.mem_filter.mp h
    have h3 := (Finset.mem_Ico.mp hm).1
    have hc : (compMask 65644 255).testBit i = false :=
      Bool.eq_false_iff.mpr fun ht => not_prime_of_testBit_compMask 255 ht hp
    have h4 : (4:ℕ).testBit i = false := by
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (by
        have := Nat.pow_le_pow_right (n := 2) (by omega) h3
        omega)]
      rfl
    rw [A, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_or, hf, hc, h4]
    rfl
  · intro h
    obtain ⟨hm,hp⟩ := Finset.mem_filter.mp h
    have h3 := (Finset.mem_Ico.mp hm).1
    have ht : ¬ i ≥ 65642 := by omega
    rw [B, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_or, hf, revSound i hp,
      Nat.testBit_shiftLeft, decide_eq_false ht]
    rfl

def val (x y z : Bool) : ℤ := (x.toNat : ℤ) + y.toNat + z.toNat

theorem transition (a b x y z : Bool) (hy : (y && x) = y) (hz : (z && y) = z)
    (ho : (a && b && z) = false) :
    (a.toNat : ℤ) + b.toNat - 1 + val x y z ≤
    val ((a && b) || ((a || b) && x) || y)
      (((a && b) && x) || ((a || b) && y) || z)
      (((a && b) && y) || ((a || b) && z)) := by
  cases a <;> cases b <;> cases x <;> cases y <;> cases z <;>
    first | contradiction | decide

def V (v : T) (i : ℕ) := val (v.1.testBit i) (v.2.1.testBit i) (v.2.2.testBit i)

theorem localBound (d : ℕ) (v : T) (hg : good d v) (i : ℕ) :
    ((A.testBit i).toNat : ℤ) + (B.testBit i).toNat - 1 +
      (if d ≤ i then V v (i-d) else 0) ≤ V v i := by
  obtain ⟨h1,h2,h3,ho,hz,hy⟩ := hg
  have hy' := congrArg (fun m : ℕ => m.testBit i) (congrArg (fun m : ℕ => m <<< d) hy)
  have hz' := congrArg (fun m : ℕ => m.testBit i) (congrArg (fun m : ℕ => m <<< d) hz)
  have ho' := congrArg (fun m : ℕ => m.testBit i) ho
  simp only [up, Nat.testBit_and, Nat.zero_testBit] at ho'
  have hh : ∀ m n : ℕ, (m &&& n) <<< d = (m <<< d) &&& (n <<< d) := by
    intro m n
    apply Nat.eq_of_testBit_eq
    intro t
    simp only [Nat.testBit_and, Nat.testBit_shiftLeft]
    cases decide (t ≥ d) <;> simp
  simp only [hh, Nat.testBit_and] at hy' hz'
  have tr := transition _ _ _ _ _ hy' hz' ho'
  have hs : step d v = v := Prod.ext h1 (Prod.ext h2 h3)
  have ht : ((A.testBit i).toNat : ℤ) + (B.testBit i).toNat - 1 +
      val ((v.1 <<< d).testBit i) ((v.2.1 <<< d).testBit i) ((v.2.2 <<< d).testBit i)
      ≤ V (step d v) i := by
    simp only [V, step, up, flat, Nat.testBit_or, Nat.testBit_and]
    exact tr
  rw [hs] at ht
  by_cases h : d ≤ i
  · simpa only [Nat.testBit_shiftLeft, ge_iff_le, h, decide_true, Bool.true_and, ite_true, V] using ht
  · simpa only [Nat.testBit_shiftLeft, ge_iff_le, h, decide_false, Bool.false_and, ite_false,
      val, Bool.toNat_false, Nat.cast_zero, zero_add] using ht

def wt (i : ℕ) : ℤ :=
  (((if i ∈ P then 1 else 0 : ℕ) + (if 65644-i ∈ P then 1 else 0 : ℕ) : ℕ) : ℤ) - 1

theorem bound (d : ℕ) (v : T) (hg : good d v) (S : Finset ℕ) (hS : S ⊆ Finset.range 65644) :
    ∑ i ∈ S, wt i ≤ 3 * ((S.filter (fun i => i < d ∨ i-d ∉ S)).card : ℤ) := by
  let c := fun i => 3 - V v i
  have hc (i : ℕ) : 0 ≤ c i := by
    unfold c V val
    cases v.1.testBit i <;> cases v.2.1.testBit i <;> cases v.2.2.testBit i <;> decide
  let r := fun i => i < d ∨ i-d ∉ S
  let U := S.filter (fun i => ¬ r i)
  have sub : U.image (fun i => i-d) ⊆ S := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    exact of_not_not fun hn => (Finset.mem_filter.mp hi).2 (Or.inr hn)
  have inj : Set.InjOn (fun i => i-d) ↑U := by
    intro i hi j hj he
    have hi' : ¬ i < d := fun h => (Finset.mem_filter.mp hi).2 (Or.inl h)
    have hj' : ¬ j < d := fun h => (Finset.mem_filter.mp hj).2 (Or.inl h)
    dsimp at he
    omega
  have sumc : ∑ i ∈ U, c (i-d) ≤ ∑ i ∈ S, c i := by
    rw [← Finset.sum_image (f := c) inj]
    exact Finset.sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => hc i)
  have h : ∑ i ∈ S, wt i + ∑ i ∈ S, c i ≤
      (∑ _i ∈ S.filter r, (3 : ℤ)) + ∑ i ∈ U, c (i-d) := by
    unfold U
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i hi
    obtain ⟨hA,hB⟩ := cover i (Finset.mem_range.mp (hS hi))
    have helper (p : Prop) [Decidable p] (b : Bool) (hp : p → b = true) :
        (if p then 1 else 0 : ℕ) ≤ b.toNat := by
      by_cases h : p
      · simp [h, hp h]
      · simp [h]
    have ha := helper _ _ hA
    have hb := helper _ _ hB
    have hl := localBound d v hg i
    have hn : 0 ≤ V v (i-d) := by unfold V val; omega
    unfold wt c
    by_cases hr : r i
    · rw [if_pos hr, if_neg (not_not.mpr hr)]
      split at hl <;> omega
    · have hd : d ≤ i := Nat.le_of_not_lt fun h => hr (Or.inl h)
      rw [if_pos hd] at hl
      rw [if_neg hr, if_pos hr]
      omega
  rw [Finset.sum_const, nsmul_eq_mul, mul_comm] at h
  change ∑ i ∈ S, wt i ≤ 3 * ((S.filter r).card : ℤ)
  omega

end FastBitmaskSieve
open FastBitmaskSieve

theorem Conjectures.Cuts.Refuteb837f5c7f82e2c249dbab686 : ¬ (by
  classical
  exact
    ∀ n : ℕ, 65536 ≤ n → Even n →
      let P := (Finset.Ico 3 n).filter Nat.Prime
      let k := Nat.log 2 n + 1
      let h := fun i : ℕ => (if i ∈ P then 1 else 0 : ℕ) +
        (if n-i ∈ P then 1 else 0 : ℕ)
      let I := Finset.range n
      let E := fun (S : Finset ℕ) =>
        ∑ i ∈ S, ((h i:ℤ)-1)
      let R := fun (d : ℕ) (S : Finset ℕ) =>
        (S.filter (fun i => i < d ∨ i-d ∉ S)).card
      (∀ a : ℕ, 1 ≤ a → a ≤ 6 → ∀ S ⊆ I,
        E S ≤ 2*(k:ℤ)*(R (6*a) S:ℤ)) ∧
      ∃ a : ℕ, 1 ≤ a ∧ a ≤ 6 ∧ ∃ S ⊆ I,
        3*(R (6*a) S:ℤ) < E S) := by
  intro H
  have h := H 65644 (by omega) ⟨32822, by omega⟩
  obtain ⟨a,ha,hb,S,hS,hlt⟩ := h.2
  exact (not_lt_of_ge (bound (6*a) _ (cert a ha hb) S hS)) hlt
