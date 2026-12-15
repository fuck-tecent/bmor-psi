import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Bitwise
import Mathlib.Order.Interval.Finset.Nat






import Mathlib.Algebra.BigOperators.Group.Finset.Basic
namespace ExtractCert
open Finset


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


def row (d : ℕ) :=
  let r := repMask d (Nat.log 2 (278686 / d) + 1)
  (r <<< (2*d)) ||| (r <<< (278686 % d))

def sieve : ℕ → ℕ → ℕ
  | 0, d => row d
  | k+1, d => sieve k d ||| sieve k (d + 2^k)

def mask := ((1 <<< 139343) - 1) ^^^ ((sieve 10 2 ||| 31) &&& ((1 <<< 139343) - 1) : ℕ)

def pick : ℕ → ℕ
  | 1 | 3 => 1
  | 4 => 6
  | 5 | 6 => 7
  | 7 => 5
  | _ => 0

def score (j a : ℕ) := 1 + if pick j = a/2 % 8 then 2048 else 0
def tally : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, x, j, a => if x.testBit 0 then score j a else 0
  | k+1, x, j, a => if x = 0 then 0 else
    tally k (x &&& ((1 <<< (2^k))-1)) j a + tally k (x >>> (2^k)) (j + min k 1) (a+2^k)
theorem row_spec {d x : ℕ} (hd : 2 ≤ d) (hx : x < 139343) :
    (row d).testBit x = true ↔ (2*d ≤ x ∧ d ∣ x) ∨ d ∣ 278686-x := by
  have big : 278686 < d * 2^(Nat.log 2 (278686/d)+1) := by
    rw [Nat.mul_comm]
    exact (Nat.div_lt_iff_lt_mul (by omega)).mp (Nat.lt_pow_succ_log_self (by omega) _)
  have hm := Nat.mod_add_div 278686 d
  have hr : d ∣ 278686 - 278686 % d := by
    exact ⟨278686/d, by omega⟩
  have hs : 278686 % d ≤ x ∧ d ∣ x - 278686 % d ↔ d ∣ 278686-x := by
    by_cases h : 278686 % d ≤ x
    · have hh := Nat.dvd_sub_iff_right (show x - 278686 % d ≤ 278686 - 278686 % d by omega) hr
      rw [show 278686 - 278686 % d - (x - 278686 % d) = 278686-x by omega] at hh
      simp only [h, true_and, hh]
    · simp only [h, false_and, false_iff]
      intro hh
      have he := (Nat.dvd_sub_iff_left (show 278686 - 278686 % d ≤ 278686-x by omega) hr).mpr hh
      have := Nat.mod_lt 278686 (show 0 < d by omega)
      have := Nat.le_of_dvd (by omega) he
      omega
  simp only [row, Nat.testBit_or, Nat.testBit_shiftLeft, testBit_repMask d (by omega),
    Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    show x-2*d < d * 2^(Nat.log 2 (278686/d)+1) by omega,
    show x-278686 % d < d * 2^(Nat.log 2 (278686/d)+1) by omega, and_true, hs]
  by_cases h : 2*d ≤ x
  · rw [Nat.dvd_sub_iff_left h (dvd_mul_left d 2)]
  · simp [h]

theorem sieve_spec (x : ℕ) : ∀ k d : ℕ, (sieve k d).testBit x = true ↔
    ∃ i, d ≤ i ∧ i < d+2^k ∧ (row i).testBit x = true
  | 0, d => by
    simp only [sieve, Nat.pow_zero]
    exact ⟨fun h => ⟨d, le_rfl, by omega, h⟩, fun ⟨i,h,g,r⟩ => by
      rwa [show i = d by omega] at r⟩
  | k+1, d => by
    rw [sieve, Nat.testBit_or, Bool.or_eq_true, sieve_spec x k, sieve_spec x k, Nat.pow_succ]
    constructor
    · rintro (⟨i,h,g,r⟩|⟨i,h,g,r⟩) <;> exact ⟨i, by omega, by omega, r⟩
    · rintro ⟨i,h,g,r⟩
      by_cases l : i < d+2^k
      · exact Or.inl ⟨i,h,l,r⟩
      · exact Or.inr ⟨i,by omega,by omega,r⟩

def domain := (range 278686).filter (fun p => 5 ≤ p ∧ Nat.Prime p)
def pairs := domain.filter (fun p => 2*p<278686 ∧ 278686-p ∈ domain)

theorem mask_spec (x : ℕ) : mask.testBit x = true ↔ x ∈ pairs := by
  have e : (1 : ℕ) <<< 139343 = 2^139343 := by rw [Nat.shiftLeft_eq, one_mul]
  unfold mask
  rw [e, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_or, Nat.testBit_two_pow_sub_one,
    show (31 : ℕ) = 2^5-1 by rfl, Nat.testBit_two_pow_sub_one]
  simp only [pairs, domain, mem_filter, mem_range]
  by_cases hx : x < 139343
  · by_cases h : x < 5
    · simp [h,hx,show ¬5 ≤ x by omega]
    simp only [hx, h, decide_true, decide_false, Bool.or_false, Bool.and_true,
      Bool.true_xor, Bool.not_eq_true']
    rw [← Bool.not_eq_true, sieve_spec]
    constructor
    · intro hn
      have a : Nat.Prime x := by
        refine Nat.prime_def_le_sqrt.mpr ⟨by omega, ?_⟩
        intro d hd ds dv
        have u := Nat.sqrt_lt.mpr (show x < 1025*1025 by omega)
        have z : d*d ≤ x := Nat.le_trans (Nat.mul_self_le_mul_self ds) (Nat.sqrt_le _)
        exact hn ⟨d,hd,by omega,(row_spec hd hx).mpr (Or.inl
          ⟨Nat.le_trans (Nat.mul_le_mul_right d hd) z,dv⟩)⟩
      have b : Nat.Prime (278686-x) := by
        refine Nat.prime_def_le_sqrt.mpr ⟨by omega, ?_⟩
        intro d hd ds dv
        have u := Nat.sqrt_lt.mpr (show 278686-x < 1025*1025 by omega)
        exact hn ⟨d,hd,by omega,(row_spec hd hx).mpr (Or.inr dv)⟩
      exact ⟨⟨by omega,by omega,a⟩,by omega,by omega,by omega,b⟩
    · rintro ⟨⟨_,_,a⟩,_,_,_,b⟩ ⟨d,hd,hu,r⟩
      rcases (row_spec hd hx).mp r with ⟨l,v⟩|v
      · exact Nat.not_prime_of_dvd_of_lt v hd (by omega) a
      · exact Nat.not_prime_of_dvd_of_lt v hd (by omega) b
  · simp [hx,show ¬ 2*x < 278686 by omega]
theorem calcMask : tally 18 mask 0 0 = 89469 := by rfl
def wt (k p : ℕ) := ∑ i ∈ range k, if i = 0 then 0 else (p.testBit i).toNat

theorem wt_step (k i : ℕ) (h : i < 2^k) :
    wt (k+1) i = wt k i ∧ wt (k+1) (2^k+i) = min k 1 + wt k i := by
  have e : wt k (2^k+i) = wt k i := by
    unfold wt
    refine sum_congr rfl fun j hj => ?_
    rw [Nat.testBit_two_pow_add_gt (mem_range.mp hj)]
  unfold wt at *
  rw [sum_range_succ, sum_range_succ (fun j => if j = 0 then 0 else ((2^k+i).testBit j).toNat),
    e, Nat.testBit_two_pow_add_eq, Nat.testBit_eq_false_of_lt h]
  cases k <;> simp [Nat.add_comm]

theorem tally_spec (k x j a : ℕ) : tally k x j a =
    ∑ i ∈ range (2^k), if x.testBit i then score (j+wt k i) (a+i) else 0 := by
  induction k generalizing x j a with
  | zero => simp [tally,wt]
  | succ k ih =>
    rw [tally]
    split
    · subst x
      simp
    rw [ih,ih,Nat.pow_succ,Nat.mul_two,sum_range_add]
    congr 1
    · refine sum_congr rfl fun i hi => ?_
      have h := mem_range.mp hi
      rw [Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod, Nat.testBit_mod_two_pow,
        (wt_step k i h).1]
      simp [h]
    · refine sum_congr rfl fun i hi => ?_
      rw [Nat.testBit_shiftRight,(wt_step k i (mem_range.mp hi)).2,Nat.add_assoc,Nat.add_assoc]

theorem wt_eq (p : ℕ) (h : p < 2^18) :
    wt 18 p = ∑ i ∈ range 18, p/2/2^i % 2 := by
  rw [← (wt_step 18 p h).1]
  unfold wt
  rw [sum_range_succ' _ 18]
  simp only [Nat.add_zero, ↓reduceIte]
  refine sum_congr rfl fun i _ => ?_
  rw [if_neg (Nat.succ_ne_zero i), Nat.testBit_eq_decide_div_mod_eq, Nat.div_div_eq_div_mul,
    Nat.pow_succ']
  rcases Nat.mod_two_eq_zero_or_one (p / (2 * 2 ^ i)) with v|v <;> rw [v] <;> rfl

def selected (s : Finset ℕ) := s.filter fun p => pick (wt 18 p) = p/2 % 8

theorem totals : pairs.card + (selected pairs).card * 2048 = 89469 := by
  have e := calcMask
  rw [tally_spec] at e
  simp only [mask_spec, Nat.zero_add] at e
  rw [← sum_filter] at e
  have f : (range (2^18)).filter (fun p => p ∈ pairs) = pairs := by
    ext p
    simp only [mem_filter, mem_range, and_iff_right_iff_imp]
    intro hp
    have u := (mem_filter.mp hp).2.1
    omega
  rw [f] at e
  have g (s : Finset ℕ) : (∑ p ∈ s, score (wt 18 p) p) =
      s.card + (selected s).card * 2048 := by
    unfold score selected
    rw [sum_add_distrib, ← sum_filter]
    simp
  exact (g pairs).symm.trans e
theorem partitionCard (s : Finset ℕ) (f : ℕ → ℕ) (k : ℕ) (h : ∀ p ∈ s, f p < k) :
    s.card = ∑ i ∈ range k, (s.filter fun p => f p = i).card := by
  simpa using (sum_fiberwise_of_maps_to (s:=s) (t:=range k) (g:=f)
    (fun p hp => mem_range.mpr (h p hp)) (fun _ => (1 : ℕ))).symm

theorem balanced (s : Finset ℕ)
    (h : ∀ j ≤ 18, ∀ a < 8, ∀ b < 8,
      (s.filter (fun p => wt 18 p=j ∧ p/2 % 8=a)).card =
      (s.filter (fun p => wt 18 p=j ∧ p/2 % 8=b)).card) :
    s.card = 8 * (selected s).card := by
  have hw (p : ℕ) : wt 18 p < 19 := by
    have l : wt 18 p ≤ ∑ _i ∈ range 18, (1 : ℕ) := by
      apply sum_le_sum
      intro i _
      split
      · omega
      · cases p.testBit i <;> simp
    simpa using Nat.lt_succ_of_le l
  rw [partitionCard s (wt 18) 19 (fun p _ => hw p),
    partitionCard (selected s) (wt 18) 19 (fun p _ => hw p), mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have hj' := mem_range.mp hj
  have hp : pick j < 8 := by unfold pick; split <;> omega
  rw [partitionCard _ (fun p => p/2 % 8) 8 (fun p _ => Nat.mod_lt _ (by omega))]
  have e : ((selected s).filter fun p => wt 18 p = j) =
      s.filter (fun p => wt 18 p=j ∧ p/2 % 8=pick j) := by
    ext p
    simp only [selected,mem_filter]
    exact ⟨fun ⟨⟨u,v⟩,w⟩ => ⟨u,w,by rw [← w, v]⟩,
      fun ⟨u,w,v⟩ => ⟨⟨u,by rw [w,v]⟩,w⟩⟩
  rw [e]
  trans ∑ _a ∈ range 8, (s.filter fun p => wt 18 p=j ∧ p/2 % 8=pick j).card
  · refine sum_congr rfl fun a ha => ?_
    rw [filter_filter]
    exact h j (by omega) a (mem_range.mp ha) _ hp
  · simp

end ExtractCert
open ExtractCert
theorem Conjectures.Cuts.Refutec8e032493c7e25315d64e8ce : ¬ (by
  classical
  exact
    ∀ n : ℕ, 262144 ≤ n → Even n →
      let k := Nat.log 2 n
      let P := (Finset.range n).filter (fun p => 5 ≤ p ∧ Nat.Prime p)
      let D := P.filter (fun p => 2*p<n ∧ n-p ∈ P)
      let m := 2^(Nat.log 2 k - 1)
      let w := fun p : ℕ => ∑ i ∈ Finset.range k, (p/2/2^i) % 2
      ∃ S : Finset ℕ, S ⊆ D ∧ S.Nonempty ∧ D.card ≤ 4*S.card ∧
        ∀ j ≤ k, ∀ a < m, ∀ b < m,
          (S.filter (fun p => w p=j ∧ p/2 % m=a)).card =
          (S.filter (fun p => w p=j ∧ p/2 % m=b)).card) := by
  intro H
  specialize H 278686 (by omega) ⟨139343, by rfl⟩
  rw [show Nat.log 2 278686 = 18 by rfl] at H
  obtain ⟨s,hs,_,hc,he⟩ := H
  change s ⊆ pairs at hs
  change pairs.card ≤ 4*s.card at hc
  have b : s.card = 8 * (selected s).card := by
    apply balanced
    intro j hj a ha b hb
    have eq (r : ℕ) : (s.filter (fun p => wt 18 p=j ∧ p/2 % 8=r)) =
        s.filter (fun p => (∑ i ∈ Finset.range 18, p/2/2^i % 2)=j ∧ p/2 % 8=r) := by
      apply Finset.filter_congr
      intro p hp
      have u := (Finset.mem_filter.mp (hs hp)).2.1
      rw [wt_eq p (by omega)]
    rw [eq,eq]
    exact he j hj a ha b hb
  have l : (selected s).card ≤ (selected pairs).card :=
    Finset.card_le_card (Finset.filter_subset_filter _ hs)
  have t := totals
  omega
