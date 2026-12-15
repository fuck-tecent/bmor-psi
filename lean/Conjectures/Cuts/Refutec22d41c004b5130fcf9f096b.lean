import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Bitwise
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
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

def ds : List ℕ := [0, 1, 3, 5, 9, 11, 15, 17, 21, 27, 29, 35, 39, 41, 45, 51, 57, 59, 65, 69, 71, 77, 81, 87, 95, 99, 101, 105, 107, 111, 125, 129, 135, 137, 147, 149, 155, 161, 165, 171, 177, 179, 189, 191, 195, 197, 209, 221, 225, 227, 231, 237, 239, 249, 255]
def bad : List ℕ → ℕ
  | [] => 0
  | i :: is => bad is ||| compRow 67058 (i+2) |||
    (shiftCompRow 67058 67058 (i+2) % (1 <<< (67058 - (i+2))))

theorem good {x : ℕ} (hx : x < 67058) (p : Nat.Prime x) (q : Nat.Prime (67058-x)) :
    ∀ i, (bad i).testBit x = false
  | [] => by simp [bad]
  | i :: is => by
    have h : (compRow 67058 (i+2)).testBit x = false := by
      exact Bool.eq_false_iff.mpr fun ht => not_prime_of_testBit_compRow (by omega) ht p
    simp only [bad, Nat.testBit_or, good hx p q is, h, Bool.false_or,
      Nat.shiftLeft_eq, one_mul, Nat.testBit_mod_two_pow]
    apply Bool.eq_false_iff.mpr
    intro ht
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp ht
    have := of_decide_eq_true ha
    exact Nat.not_prime_of_dvd_of_lt
      (dvd_sub_of_testBit_shiftCompRow (by omega) hx.le hb) (by omega) (by omega) q

def exc : ℕ := (1 <<< 9391) ||| (1 <<< 13171) ||| (1 <<< 15271) ||| (1 <<< 20731) |||
  (1 <<< 21751) ||| (1 <<< 27211) ||| (1 <<< 29311) ||| (1 <<< 33091)

def chk (d e : ℕ) : ℕ :=
  (bad ds ||| (bad ds >>> d) ||| e) % (1 <<< (67058-d)) + 1

theorem cert : chk 8192 0 = 1 <<< 58866 ∧ chk 24576 exc = 1 <<< 42482 ∧
    chk 40960 0 = 1 <<< 26098 ∧ chk 57344 0 = 1 <<< 9714 :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem hit {x d e : ℕ} (h : chk d e = 1 <<< (67058-d))
    (hx : d+x < 67058) (a : (bad ds).testBit x = false)
    (b : (bad ds).testBit (d+x) = false) : e.testBit x = true := by
  unfold chk at h
  rw [Nat.shiftLeft_eq, one_mul] at h
  have ht := congrArg (fun v : ℕ => v.testBit x) (Nat.eq_sub_of_add_eq h)
  have hlt : x < 67058-d := by omega
  simpa only [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one, Nat.testBit_or,
    Nat.testBit_shiftRight, a, b, hlt, decide_true, Bool.true_and, Bool.false_or] using ht

def xs : List ℕ := [9391,13171,15271,20731,21751,27211,29311,33091]

theorem ord {x y : ℕ} (h : x ≤ y) (hy : y < 67058)
    (a : (bad ds).testBit x = false) (b : (bad ds).testBit y = false)
    (c : x % 16384 = (y+8192) % 16384) :
    x ∈ xs ∧ y = 24576+x := by
  have hd : y = 8192+x ∨ y = 24576+x ∨ y = 40960+x ∨ y = 57344+x := by omega
  rcases hd with rfl|rfl|rfl|rfl
  · have := hit cert.1 hy a b
    simp at this
  · refine ⟨?_,rfl⟩
    have hh := hit cert.2.1 hy a b
    simp only [exc, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, Nat.testBit_or, Bool.or_eq_true, decide_eq_true_eq] at hh
    simpa only [xs, List.mem_cons, List.not_mem_nil, or_false, or_assoc, eq_comm] using hh
  · have := hit cert.2.2.1 hy a b
    simp at this
  · have := hit cert.2.2.2 hy a b
    simp at this

theorem cube {x y : ℕ} (px : x % 2 = 1) (py : y % 2 = 1)
    (hc : x^3 % 16384 = (y^3+8192) % 16384) :
    x % 16384 = (y+8192) % 16384 := by
  let f := x*x+x*y+y*y
  have hf : f % 2 = 1 := by
    simp [f, Nat.add_mod, Nat.mul_mod, px, py]
  have ho : Odd f := ⟨f/2, by omega⟩
  have cp : Nat.Coprime 16384 f := (Nat.coprime_two_left.mpr ho).pow_left 14
  have he : 8192 ≡ 8192*f [MOD 16384] := by
    unfold Nat.ModEq
    omega
  apply Nat.ModEq.cancel_right_of_coprime cp
  have ht : x^3 ≡ y^3+8192 [MOD 16384] := hc
  rw [show x*f = x^3+(x*x*y+x*y*y) by unfold f; ring,
      show (y+8192)*f = y^3+8192*f+(x*x*y+x*y*y) by unfold f; ring]
  exact (ht.trans (he.add_left _)).add_right _

def pairs := xs.map (fun x => (x,24576+x)) ++ xs.map (fun x => (24576+x,x))

end FastBitmaskSieve
open FastBitmaskSieve


theorem Conjectures.Cuts.Refutec22d41c004b5130fcf9f096b : ¬ (by
  classical
  exact
    ∀ n : ℕ, 65536 ≤ n → Even n →
      let k := Nat.log 2 n + 1
      let S := (Finset.Ico 3 n).filter (fun p => Nat.Prime p ∧ Nat.Prime (n-p))
      let m := 2^(k-3)
      ∀ t : ℕ, t < m → Even t →
        k ≤ ((S.product S).filter (fun z => z.1^3 % m = (z.2^3+t) % m)).card) := by
  intro h
  have hh := h 67058 (by omega) ⟨33529,rfl⟩
  rw [show Nat.log 2 67058 = 16 from Nat.log_eq_of_pow_le_of_lt_pow (by norm_num) (by norm_num)] at hh
  have hk := hh 8192 (by norm_num) ⟨4096,rfl⟩
  generalize hn : (67058 : ℕ) = n at hk
  have hl : 17 ≤ pairs.length := by
    refine hk.trans ((Finset.card_le_card ?_).trans (List.toFinset_card_le pairs))
    rintro ⟨x,y⟩ hz
    obtain ⟨hp,hc⟩ := Finset.mem_filter.mp hz
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hp
    obtain ⟨hx0,px,qx⟩ := Finset.mem_filter.mp ha
    obtain ⟨hy0,py,qy⟩ := Finset.mem_filter.mp hb
    obtain ⟨hx,hx'⟩ := Finset.mem_Ico.mp hx0
    obtain ⟨hy,hy'⟩ := Finset.mem_Ico.mp hy0
    subst n
    have a := good hx' px qx ds
    have b := good hy' py qy ds
    have c := cube (px.eq_two_or_odd.resolve_left (by omega))
      (py.eq_two_or_odd.resolve_left (by omega)) hc
    rw [List.mem_toFinset, pairs, List.mem_append]
    rcases le_total x y with hxy|hyx
    · obtain ⟨hm,rfl⟩ := ord hxy hy' a b c
      exact Or.inl (List.mem_map.mpr ⟨x,hm,rfl⟩)
    · have cr : y % 16384 = (x+8192) % 16384 := by omega
      obtain ⟨hm,rfl⟩ := ord hyx hx' b a cr
      exact Or.inr (List.mem_map.mpr ⟨y,hm,rfl⟩)
  change 17 ≤ 16 at hl
  omega
