import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Bitwise
import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace Gn51Gap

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

def mask : List ℕ → ℕ
  | [] => 0
  | a :: l =>
    let d := min a 200 + 2
    (compRow 40691 d ||| shiftCompRow 40691 80144 d) ||| mask l

theorem sound (p : ℕ) (hi : p ≤ 40691) (hp : Nat.Prime p)
    (hq : Nat.Prime (80144 - p)) (l : List ℕ) : (mask l).testBit p = false := by
  induction l with
  | nil => simp [mask]
  | cons a l ih =>
    rw [mask, Nat.testBit_or, ih, Bool.or_false, Nat.testBit_or]
    have ha : min a 200 ≤ 200 := min_le_right _ _
    apply Bool.eq_false_iff.mpr
    rw [Ne, Bool.or_eq_true]
    rintro (h | h)
    · exact not_prime_of_testBit_compRow (by omega) h hp
    · exact not_prime_sub_of_testBit_shiftCompRow (by omega) (by omega) h hq

def offsets : List ℕ :=
  [0,1,3,5,9,11,15,17,21,27,29,35,39,41,57,65,69,71,81,95,107,147,165,177,197]

theorem cover :
    (mask offsets >>> 39453) &&& (2 ^ 1239 - 1) = 2 ^ 1239 - 1 := by
  have shift (k : ℕ) : (2:ℕ) ^ k = 1 <<< k := by rw [Nat.shiftLeft_eq, one_mul]
  rw [shift]
  rfl

theorem gap (p : ℕ) (lo : 39453 ≤ p) (hi : p ≤ 40691) (hp : Nat.Prime p)
    (hq : Nat.Prime (80144 - p)) : False := by
  have h := congrArg (fun w : ℕ => w.testBit (p - 39453)) cover
  have hl : p - 39453 < 1239 := by omega
  rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
      decide_eq_true hl, Bool.and_true] at h
  have h₁ : 39453 + (p - 39453) = p := by omega
  rw [h₁, sound p hi hp hq offsets] at h
  contradiction

def cmd (i : ℕ) : ℚ := if i < 18498 then 0 else 1

theorem impossible (C : Finset ℕ)
    (hc : ∀ p ∈ C, Nat.Prime p ∧ Nat.Prime (80144 - p))
    (u : ℕ → ℕ) (hu : u 0 = 0)
    (step : ∀ i < 40072, u (i+1) = if 2*i+1 ∈ C then
       (if (1228 : ℚ) ≤ ∑ j ∈ Finset.range i, ((u (j+1):ℚ)-cmd j) then 0
        else if (∑ j ∈ Finset.range i, ((u (j+1):ℚ)-cmd j)) ≤ -(1228:ℚ) then 1
        else u i) else u i)
    (bound : ∀ t ≤ 40072, 2 * |∑ j ∈ Finset.range t, ((u (j+1):ℚ)-cmd j)| ≤ 3 * (1228:ℚ)) :
    False := by
  have trace : ∀ t ≤ 20346, u t = 0 ∧
      (∑ j ∈ Finset.range t, ((u (j+1):ℚ)-cmd j)) = -((t - 18498 : ℕ) : ℚ) := by
    intro t ht
    induction t with
    | zero => simp [hu]
    | succ i ih =>
      obtain ⟨hz, he⟩ := ih (by omega)
      have hn : u (i+1) = 0 := by
        rw [step i (by omega), he, hz]
        split
        next h =>
          have hi : i ≤ 19725 := by
            by_contra! hl
            obtain ⟨hp,hq⟩ := hc _ h
            exact gap (2*i+1) (by omega) (by omega) hp hq
          have hlt : ((i - 18498 : ℕ) : ℚ) < 1228 := by
            exact_mod_cast (show i - 18498 < 1228 by omega)
          rw [ite_eq_right (show ¬ -((i - 18498 : ℕ) : ℚ) ≤ -1228 by linarith)]
          simp
        next => rfl
      refine ⟨hn, ?_⟩
      rw [Finset.sum_range_succ, he, hn, Nat.cast_zero, cmd]
      split
      next h =>
        rw [Nat.sub_eq_zero_of_le (show i ≤ 18498 by omega),
          Nat.sub_eq_zero_of_le (show i+1 ≤ 18498 by omega)]
        simp
      next h =>
        rw [show i + 1 - 18498 = i - 18498 + 1 by omega, Nat.cast_add, Nat.cast_one]
        linarith
  have hb := bound 20346 (by omega)
  rw [(trace 20346 le_rfl).2] at hb
  norm_num at hb

end Gn51Gap

theorem Conjectures.Cuts.Refutea5b0b02af20d3ae6e8585f4c : ¬ (by
  classical
  exact
    ∀ n : ℕ, 65536 ≤ n → Even n →
      let P := (Finset.Ico 3 n).filter Nat.Prime
      let k := Nat.log 2 n + 1
      let C := P.filter (fun p => n-p ∈ P)
      let m := n/2
      let B : ℕ := k^3/4
      ∀ r : ℕ → ℚ, (∀ i < m, 0 ≤ r i ∧ r i ≤ 1) →
        ∃ u : ℕ → ℕ, u 0 = 0 ∧
          let E := fun t : ℕ => ∑ i ∈ Finset.range t, ((u (i+1):ℚ)-r i)
          (∀ i < m, u (i+1) = if 2*i+1 ∈ C then
            (if (B:ℚ) ≤ E i then 0 else if E i ≤ -(B:ℚ) then 1 else u i)
            else u i) ∧ (∀ t ≤ m, 2*|E t| ≤ 3*(B:ℚ)) ∧
          ((Finset.range m).filter (fun i => u (i+1) ≠ u i)).card ≤ 1+m/(2*B)) := by
  classical
  intro h
  have hlog : Nat.log 2 80144 = 16 :=
    Nat.log_eq_of_pow_le_of_lt_pow (by norm_num) (by norm_num)
  have H := h 80144 (by omega) ⟨40072, by omega⟩
  dsimp only at H
  rw [hlog] at H
  obtain ⟨u,hu,step,bound,_⟩ := H Gn51Gap.cmd (by
    intro i _
    unfold Gn51Gap.cmd
    split <;> norm_num)
  let P := (Finset.Ico 3 80144).filter Nat.Prime
  refine Gn51Gap.impossible (P.filter (fun p => 80144-p ∈ P)) ?_ u hu step bound
  intro p hp
  obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hp
  exact ⟨(Finset.mem_filter.mp h₁).2, (Finset.mem_filter.mp h₂).2⟩
