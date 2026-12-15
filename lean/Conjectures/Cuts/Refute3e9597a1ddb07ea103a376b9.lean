import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Bitwise
import Mathlib.Order.Interval.Finset.Nat






import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card
namespace FourTurn72272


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
  (repMask d (if d ≤ 6 then 15 else if d ≤ 28 then 13 else if d ≤ 100 then 11 else 9)) <<< (2 * d)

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
  (repMask d (if d ≤ 6 then 15 else if d ≤ 28 then 13 else if d ≤ 100 then 11 else 9)) <<< (M % d)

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



def cover : List ℕ → ℕ
  | [] => 3
  | d :: ds =>
    cover ds ||| compRow 27104 d ||| (compRow 45170 d >>> 18066) |||
      shiftCompRow 27104 72272 d ||| shiftCompRow 27104 54206 d

def Good (x : ℕ) : Prop :=
  Nat.Prime x ∧ Nat.Prime (x+18066) ∧ Nat.Prime (72272-x) ∧ Nat.Prime (54206-x)

theorem safeBit {x : ℕ} (lo : 3 ≤ x) (hi : x ≤ 27103) (h : Good x)
    (ds : List ℕ) (hd : ∀ d ∈ ds, 2 ≤ d ∧ d ≤ 223) :
    (cover ds).testBit x = false := by
  induction ds with
  | nil =>
    have hl : 2 ^ 2 ≤ 2 ^ x := Nat.pow_le_pow_right (by omega) (by omega)
    have hv : 3 / 2 ^ x = 0 := Nat.div_eq_of_lt (by omega)
    simp [cover, Nat.testBit, Nat.shiftRight_eq_div_pow, hv]
  | cons d ds ih =>
    obtain ⟨a,b⟩ := hd d (by simp)
    have he := ih (fun e he => hd e (List.mem_cons_of_mem _ he))
    rw [cover, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, he,
      Nat.testBit_shiftRight, Nat.add_comm 18066 x]
    by_contra hc
    simp only [Bool.false_or, Bool.not_eq_false, Bool.or_eq_true] at hc
    rcases hc with ((hc|hc)|hc)|hc
    · exact not_prime_of_testBit_compRow a hc h.1
    · exact not_prime_of_testBit_compRow a hc h.2.1
    · exact not_prime_sub_of_testBit_shiftCompRow a (by omega) hc h.2.2.1
    · exact not_prime_sub_of_testBit_shiftCompRow a (by omega) hc h.2.2.2

def ds0 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223]

def holes : ℕ := (1 <<< 853) ||| (1 <<< 1423) ||| (1 <<< 10663) ||| (1 <<< 12763)

theorem filled :
    ((((cover [2, 3, 5, 7, 11] ||| cover [13, 17, 19, 23, 29]) ||| (cover [31, 37, 41, 43, 47] ||| (cover [53, 59, 61, 67, 71] ||| cover [73, 79, 83, 89, 97]))) ||| ((cover [101, 103, 107, 109, 113] ||| cover [127, 131, 137, 139, 149]) ||| (cover [151, 157, 163, 167, 173] ||| (cover [179, 181, 191, 193, 197] ||| cover [199, 211, 223])))) ||| holes) &&& ((1 <<< 27104) - 1) = (1 <<< 27104) - 1 := by rfl

theorem half {x : ℕ} (lo : 3 ≤ x) (hi : x ≤ 27103) (h : Good x) :
    x = 853 ∨ x = 1423 ∨ x = 10663 ∨ x = 12763 := by
  have h0 := safeBit lo hi h [2, 3, 5, 7, 11] (by decide)
  have h1 := safeBit lo hi h [13, 17, 19, 23, 29] (by decide)
  have h2 := safeBit lo hi h [31, 37, 41, 43, 47] (by decide)
  have h3 := safeBit lo hi h [53, 59, 61, 67, 71] (by decide)
  have h4 := safeBit lo hi h [73, 79, 83, 89, 97] (by decide)
  have h5 := safeBit lo hi h [101, 103, 107, 109, 113] (by decide)
  have h6 := safeBit lo hi h [127, 131, 137, 139, 149] (by decide)
  have h7 := safeBit lo hi h [151, 157, 163, 167, 173] (by decide)
  have h8 := safeBit lo hi h [179, 181, 191, 193, 197] (by decide)
  have h9 := safeBit lo hi h [199, 211, 223] (by decide)

  have he := congrArg (fun t : ℕ => t.testBit x) filled
  rw [Nat.shiftLeft_eq, one_mul] at he
  have hx : x < 27104 := by omega
  simp only [Nat.testBit_and, Nat.testBit_or, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9,
    Nat.testBit_two_pow_sub_one, hx, decide_true, Bool.false_or, Bool.and_true] at he
  simp [holes, Nat.shiftLeft_eq, Nat.testBit_two_pow] at he
  omega

def starts : Finset ℕ := {853,1423,10663,12763,41443,43543,52783,53353}

theorem memStarts {x : ℕ} (lo : 3 ≤ x) (hi : x+18066 < 72272)
    (h : Good x) : x ∈ starts := by
  simp only [starts, Finset.mem_insert, Finset.mem_singleton]
  by_cases hx : x ≤ 27103
  · have := half lo hx h
    omega
  · have hy : 3 ≤ 54206-x := by
      have := h.2.2.2.two_le
      by_contra hn
      have he : 54206-x = 2 := by omega
      have hp := h.1
      rw [show x = 54204 by omega] at hp
      exact Nat.not_prime_of_dvd_of_lt (show 2 ∣ 54204 from ⟨27102,rfl⟩) (by omega) (by omega) hp
    have hg : Good (54206-x) := by
      unfold Good
      rw [show 54206-x+18066 = 72272-x by omega,
          show 72272-(54206-x) = x+18066 by omega, show 54206-(54206-x) = x by omega]
      exact ⟨h.2.2.2,h.2.2.1,h.2.1,h.1⟩
    have := half hy (by omega) hg
    omega

theorem countPairs :
    ((starts.product starts).filter (fun z => z.1 < z.2 ∧ z.2 < z.1+18066)).card = 12 := by
  rfl

theorem bound (C : Finset ℕ) (start : ∀ x ∈ C, x+18066 ∈ C → x ∈ starts)
    (h : 17 ≤ ((C.product C).filter (fun z =>
    z.1 < z.2 ∧ z.2 < z.1+18066 ∧ z.1+18066 < z.2+18066 ∧
    z.1+18066 ∈ C ∧ z.2+18066 ∈ C)).card) : False := by
  apply (show ¬ (17 : ℕ) ≤ 12 by omega)
  rw [← countPairs]
  refine h.trans (Finset.card_le_card ?_)
  intro z hz
  obtain ⟨hz,a,b,_,c,d⟩ := Finset.mem_filter.mp hz
  obtain ⟨e,f⟩ := Finset.mem_product.mp hz
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨start _ e c,start _ f d⟩,a,b⟩

end FourTurn72272
open FourTurn72272

theorem Conjectures.Cuts.Refute3e9597a1ddb07ea103a376b9 : ¬ (by
  classical
  exact
    ∀ n : ℕ, 65536 ≤ n → Even n →
      let P := (Finset.Ico 3 n).filter Nat.Prime
      let k := Nat.log 2 n + 1
      let C := P.filter (fun p => n-p ∈ P)
      let I := n/24
      ∀ j ≤ 2*k,
        let u := 6*(I+j-k)
        let v := 6*(I+k-j)
        k ≤ ((C.product C).filter (fun z =>
          z.1 < z.2 ∧ z.2 < z.1+u ∧ z.1+u < z.2+v ∧
          z.1+u ∈ C ∧ z.2+v ∈ C)).card) := by
  intro hall
  have hn : Even (72272 : ℕ) := ⟨36136,rfl⟩
  have hk : Nat.log 2 72272 + 1 = 17 := by rfl
  have h := hall 72272 (by omega) hn 17 (by rw [hk]; omega)
  dsimp only at h
  rw [hk] at h
  let P := (Finset.Ico 3 72272).filter Nat.Prime
  let C := P.filter (fun p => 72272-p ∈ P)
  rw [show 6*(72272/24+17-17 : ℕ) = 18066 by rfl] at h
  have start : ∀ x ∈ C, x+18066 ∈ C → x ∈ starts := by
    intro x hx hy
    simp only [C, P, Finset.mem_filter, Finset.mem_Ico] at hx hy
    exact memStarts hx.1.1.1 hy.1.1.2
      ⟨hx.1.2,hy.1.2,hx.2.2,by rw [show 54206-x = 72272-(x+18066) by omega]; exact hy.2.2⟩
  exact bound C start h
