import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Bitwise
import Mathlib.Order.Interval.Finset.Nat






import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card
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


def ds : List (List ℕ) := [[0, 1, 3, 5, 9, 11, 15, 17, 21, 27, 29, 35, 39], [41, 45, 51, 57, 59, 65, 69, 71, 77, 81, 87, 95, 99], [101, 105, 107, 111, 125, 129, 135, 137, 147, 149, 155, 161, 165], [171, 177, 179, 189, 191, 195, 197, 209, 221, 225, 227, 231, 237], [239, 249, 255, 261, 267, 269, 275, 279, 281, 291, 305, 309, 311], [315, 329, 335, 345, 347, 351, 357, 365, 371, 377, 381, 387, 395], [399, 407, 417, 419, 429, 431, 437, 441, 447, 455, 459, 461, 465], [477, 485, 489, 497, 501, 507, 519, 521, 539, 545, 555, 561, 567], [569, 575, 585, 591, 597, 599, 605, 611, 615, 617, 629, 639, 641], [645, 651, 657, 659, 671, 675, 681, 689, 699, 707, 717, 725, 731], [737, 741, 749, 755, 759, 767, 771, 785, 795, 807, 809, 819, 821], [825, 827, 837, 851, 855, 857, 861, 875, 879, 881, 885, 905, 909], [917, 927, 935, 939, 945, 951, 965, 969, 975, 981, 989, 995, 1007], [1011, 1017, 1019, 1029, 1031, 1037, 1047, 1049, 1059, 1061]]
def hits : List ℕ := [521, 7703, 9551, 19463, 61121, 61151, 84467, 212897, 245741, 245771, 285221, 285251, 285281, 285311, 312101, 333161, 394007, 394037]
def joinRows (f : ℕ → ℕ) : List ℕ → ℕ
  | [] => 0
  | d :: t => f d ||| joinRows f t

def joinGroups (f : ℕ → ℕ) : List (List ℕ) → ℕ
  | [] => 0
  | g :: t => joinRows f g ||| joinGroups f t

def leftRow (d : ℕ) := compRow 524280 (d+2)
def rightRow (d : ℕ) := if d ≤ 1062 then shiftCompRow 524280 1131544 (d+2) else 0
def lim : ℕ := (1 <<< 524280) - 1
def invBits (v : ℕ) := lim ^^^ (lim &&& v)
def lBits := invBits (joinGroups leftRow ds ||| 3)
def rBits := invBits (joinGroups rightRow ds)
def both := lBits &&& rBits
def either := lBits ||| rBits

abbrev State := ℕ × ℕ × ℕ
def step (s : State) : State :=
  let a := s.1 <<< 30
  let b := s.2.1 <<< 30
  let c := s.2.2 <<< 30
  (both ||| (a &&& either) ||| b, (a &&& both) ||| (b &&& either) ||| c,
    (b &&& both) ||| (c &&& either))
def iter : ℕ → State
  | 0 => (0,0,0)
  | i+1 => step (iter i)
def cert := iter 25
theorem stable : step cert = cert := by
  exact Prod.ext (by rfl) (Prod.ext (by rfl) (by rfl))
theorem cap : (cert.2.2 <<< 30) &&& both = 0 := by rfl
theorem sparse : cert.2.2 = joinRows (fun d => 1 <<< d) hits := by rfl

theorem memberRow {f : ℕ → ℕ} {x : ℕ} {l : List ℕ}
    (h : (joinRows f l).testBit x = true) :
    ∃ d ∈ l, (f d).testBit x = true := by
  induction l with
  | nil => simp [joinRows] at h
  | cons d l ih =>
    simp only [joinRows, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with hd | ht
    · exact ⟨d, by simp, hd⟩
    obtain ⟨e, he, hb⟩ := ih ht
    exact ⟨e, by simp [he], hb⟩

theorem groupRow {f : ℕ → ℕ} {x : ℕ} {l : List (List ℕ)}
    (h : (joinGroups f l).testBit x = true) :
    ∃ d, (f d).testBit x = true := by
  induction l with
  | nil => simp [joinGroups] at h
  | cons g l ih =>
    simp only [joinGroups, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with hg | ht
    · obtain ⟨d, _, hd⟩ := memberRow hg
      exact ⟨d, hd⟩
    exact ih ht

theorem flipBit {x v : ℕ} (hx : x < 524280) (h : v.testBit x ≠ true) :
    (invBits v).testBit x = true := by
  have hl : lim.testBit x = true := by
    unfold lim
    rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true hx
  simp [invBits, Nat.testBit_xor, Nat.testBit_and, hl, h]

theorem leftOK {x : ℕ} (hx : x < 524280) (hp : Nat.Prime x) :
    lBits.testBit x = true := by
  apply flipBit hx
  simp only [ne_eq, Nat.testBit_or, Bool.or_eq_true]
  rintro (hg | h)
  · obtain ⟨d, hd⟩ := groupRow hg
    exact not_prime_of_testBit_compRow (d := d+2) (B := 524280) (by omega) hd hp
  exact not_prime_of_testBit_compMask (B := 524280) 0 h hp

theorem rightOK {x : ℕ} (hx : x < 524280) (hp : Nat.Prime (1131544-x)) :
    rBits.testBit x = true := by
  apply flipBit hx
  intro h
  obtain ⟨d, hd⟩ := groupRow h
  unfold rightRow at hd
  split at hd
  · exact not_prime_sub_of_testBit_shiftCompRow (d := d+2) (B := 524280)
      (M := 1131544) (x := x) (by omega) (by omega) hd hp
  simp at hd

def inc (x : ℕ) := if Nat.Prime x then (1:ℕ) else 0
def queue : ℕ → ℕ → ℕ
  | 0, _ => 0
  | i+1, r => queue i r + inc (30*i+r) + inc (1131544-(30*i+r)) - 1

def covers (x v : ℕ) (s : State) : Prop :=
  v ≤ 3 ∧ (1 ≤ v → s.1.testBit x = true) ∧
  (2 ≤ v → s.2.1.testBit x = true) ∧ (3 ≤ v → s.2.2.testBit x = true)

def prev : State := (cert.1 <<< 30, cert.2.1 <<< 30, cert.2.2 <<< 30)

theorem advance {x v : ℕ} (hx : x < 524280) (h : covers x v prev) :
    covers x (v + inc x + inc (1131544-x) - 1) cert := by
  obtain ⟨hv, ha, hb, hc⟩ := h
  have hl : inc x ≤ 1 := by unfold inc; split <;> omega
  have hr : inc (1131544-x) ≤ 1 := by unfold inc; split <;> omega
  have hl' : 1 ≤ inc x → lBits.testBit x = true := by
    unfold inc
    split
    · exact fun _ => leftOK hx ‹_›
    omega
  have hr' : 1 ≤ inc (1131544-x) → rBits.testBit x = true := by
    unfold inc
    split
    · exact fun _ => rightOK hx ‹_›
    omega
  have he : 1 ≤ inc x + inc (1131544-x) → either.testBit x = true := by
    rw [either, Nat.testBit_or, Bool.or_eq_true]
    intro ht
    by_cases h1 : 1 ≤ inc x
    · exact Or.inl (hl' h1)
    exact Or.inr (hr' (by omega))
  have hd : 2 ≤ inc x + inc (1131544-x) → both.testBit x = true := by
    rw [both, Nat.testBit_and, Bool.and_eq_true]
    intro ht
    exact ⟨hl' (by omega), hr' (by omega)⟩
  have hcap : v + inc x + inc (1131544-x) - 1 ≤ 3 := by
    by_contra hn
    have hbad : ((cert.2.2 <<< 30) &&& both).testBit x = true := by
      rw [Nat.testBit_and, Bool.and_eq_true]
      exact ⟨hc (by omega), hd (by omega)⟩
    simp [cap] at hbad
  rw [← stable]
  unfold covers step
  simp only [Nat.testBit_or, Nat.testBit_and, Bool.or_eq_true, Bool.and_eq_true]
  refine ⟨hcap, ?_, ?_, ?_⟩
  · intro ht
    by_cases h2 : 2 ≤ v
    · exact Or.inr (hb h2)
    by_cases h1 : 1 ≤ v
    · exact Or.inl (Or.inr ⟨ha h1, he (by omega)⟩)
    exact Or.inl (Or.inl (hd (by omega)))
  · intro ht
    by_cases h3 : 3 ≤ v
    · exact Or.inr (hc h3)
    by_cases h2 : 2 ≤ v
    · exact Or.inl (Or.inr ⟨hb h2, he (by omega)⟩)
    exact Or.inl (Or.inl ⟨ha (by omega), hd (by omega)⟩)
  · intro ht
    by_cases h3 : 3 ≤ v
    · exact Or.inr ⟨hc h3, he (by omega)⟩
    exact Or.inl ⟨hb (by omega), hd (by omega)⟩

theorem shiftCover {x v : ℕ} (h : covers x v cert) : covers (x+30) v prev := by
  simpa only [covers, prev, Nat.testBit_shiftLeft, Nat.add_sub_cancel,
    show x+30 ≥ 30 by omega, decide_true, Bool.true_and] using h

theorem bound {i r : ℕ} (hi : i < 17476) (hr : r < 30) :
    covers (30*i+r) (queue (i+1) r) cert := by
  induction i with
  | zero =>
    rw [queue]
    apply advance (by omega)
    rw [queue]
    exact ⟨by omega, by omega, by omega, by omega⟩
  | succ i ih =>
    rw [queue]
    apply advance (by omega)
    rw [show 30*(i+1)+r = 30*i+r+30 by omega]
    exact shiftCover (ih (by omega))

theorem location {i r : ℕ} (hi : i < 17476) (hr : r < 30)
    (h : 3 ≤ queue (i+1) r) : 30*i+r ∈ hits := by
  have ht := (bound hi hr).2.2.2 h
  rw [sparse] at ht
  obtain ⟨d, hd, he⟩ := memberRow ht
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, decide_eq_true_eq] at he
  exact he ▸ hd

end FastBitmaskSieve
open FastBitmaskSieve

theorem FastBitmaskSieve.tooFew (T : ℕ) (ht : T ≤ 17476)
    (lower : 20 ≤ (((Finset.range T).product (Finset.range 30)).filter
      (fun e => 3 ≤ queue (e.1+1) e.2)).card) : False := by
  let s := ((Finset.range T).product (Finset.range 30)).filter
    (fun e => 3 ≤ queue (e.1+1) e.2)
  change 20 ≤ s.card at lower
  have info : ∀ e ∈ s, e.1 < 17476 ∧ e.2 < 30 ∧ 3 ≤ queue (e.1+1) e.2 := by
    intro e he
    obtain ⟨hp, hq⟩ := Finset.mem_filter.mp he
    obtain ⟨hi, hr⟩ := Finset.mem_product.mp hp
    exact ⟨lt_of_lt_of_le (Finset.mem_range.mp hi) ht, Finset.mem_range.mp hr, hq⟩
  have upper : s.card ≤ hits.toFinset.card := by
    apply Finset.card_le_card_of_injOn (fun e => 30*e.1+e.2)
    · intro e he
      obtain ⟨hi, hr, hq⟩ := info e he
      exact List.mem_toFinset.mpr (location hi hr hq)
    · intro e he f hf hef
      have er := (info e he).2.1
      have fr := (info f hf).2.1
      change 30*e.1+e.2 = 30*f.1+f.2 at hef
      exact Prod.ext (by omega) (by omega)
  have small : hits.toFinset.card ≤ 18 := List.toFinset_card_le hits
  omega


theorem Conjectures.Cuts.Refute1d87111f8e4bb216477b7c5f : ¬ (by
  classical
  exact
    ∀ k : ℕ, 20 ≤ k →
      let N : ℕ := 2 ^ k
      ∀ n : ℕ, N ≤ n → n < 2*N → Even n →
        let T := N/60
        let inc := fun x : ℕ => if Nat.Prime x then (1:ℕ) else 0
        ∀ q : ℕ → ℕ → ℕ, (∀ r < 30, q 0 r = 0) →
          (∀ i < T, ∀ r < 30, q (i+1) r =
            q i r + inc (30*i+r) + inc (n-(30*i+r)) - 1) →
          k ≤ (((Finset.range T).product (Finset.range 30)).filter
            (fun e => 3 ≤ q (e.1+1) e.2)).card) := by
  intro h
  have lower := h 20 (by omega) 1131544 (by norm_num) (by norm_num)
    ⟨565772, by omega⟩ queue (fun _ _ => rfl) (fun i _ r _ => by rw [queue]; rfl)
  exact tooFew 17476 (by omega) lower
