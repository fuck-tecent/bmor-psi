import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Bitwise
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.ZMod.Basic

namespace SmithSieve
open Finset

def repMask (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 =>
    let w := repMask d k
    w ||| (w <<< (d * 2 ^ k))

def compRow (d : ℕ) : ℕ :=
  (repMask d ((263800 / d).log2 + 1)) <<< (2 * d)

def compMask : ℕ → ℕ
  | 0 => 3
  | j + 1 => compMask j ||| compRow (j + 2)

def primes : ℕ := ((1 <<< 263800) - 1) ^^^ (compMask 512 &&& ((1 <<< 263800) - 1))
def low (k x : ℕ) : ℕ := x &&& ((1 <<< (2 ^ k)) - 1)

def pc : ℕ → ℕ → ℕ
  | 0, x => x &&& 1
  | k+1, x => match x with
    | 0 => 0
    | z+1 => pc k (low k (z+1)) + pc k ((z+1) >>> (2 ^ k))

def tally : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, x, y, p, r =>
    ((x &&& y) &&& 1) <<< (11 * (p / 22 % 11) + r % 11)
  | k+1, x, y, p, r =>
    match x, y with
    | 0, _ => 0
    | _, 0 => 0
    | z+1, w+1 =>
      tally k (low k (z+1)) ((w+1) >>> (2 ^ k)) p r ^^^
      tally k ((z+1) >>> (2 ^ k)) (low k (w+1)) (p + 2 ^ k) (r + pc k (low k (z+1)))

def result := tally 19 (primes >>> 3) (primes <<< (524288 - 263798)) 3 0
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

theorem not_prime_of_testBit_compRow {d t : ℕ} (hd : 2 ≤ d)
    (h : (compRow d).testBit t = true) : ¬ Nat.Prime t := by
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

theorem not_prime_of_testBit_compMask {t : ℕ} :
    ∀ j : ℕ, (compMask j).testBit t = true → ¬ Nat.Prime t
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


theorem cover {t d : ℕ} (hd : 2 ≤ d) (ht : t < 263800)
    (hdv : d ∣ t) (hle : 2*d ≤ t) :
    ∀ j, d ≤ j+1 → (compMask j).testBit t = true := by
  intro j
  induction j with
  | zero => omega
  | succ j ih =>
    intro h
    rw [compMask, Nat.testBit_or, Bool.or_eq_true]
    by_cases hj : d ≤ j + 1
    · exact Or.inl (ih hj)
    right
    have he : j + 2 = d := by omega
    rw [he, compRow, Nat.testBit_shiftLeft, testBit_repMask _ (by omega)]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨hle, (Nat.dvd_sub_iff_left hle (dvd_mul_left d 2)).mpr hdv, ?_⟩
    rw [Nat.log2_eq_log_two]
    have hh := Nat.lt_pow_succ_log_self (b := 2) (by omega) (263800 / d)
    have := (Nat.div_lt_iff_lt_mul (by omega : 0 < d)).mp hh
    rw [mul_comm] at this
    exact lt_trans (by omega : t - 2*d < 263800) this

theorem prime_bits (t : ℕ) : primes.testBit t = true ↔ t < 263800 ∧ Nat.Prime t := by
  simp only [primes, Nat.shiftLeft_eq, one_mul, Nat.testBit_xor, Nat.testBit_and,
    Nat.testBit_two_pow_sub_one]
  by_cases ht : t < 263800
  · simp [ht]
    have hc : (compMask 512).testBit t = true ↔ ¬ Nat.Prime t := by
      refine ⟨not_prime_of_testBit_compMask _, fun hn => ?_⟩
      by_cases hsmall : t ≤ 1
      · have base : ∀ j, (compMask j).testBit t = true := by
          intro j
          induction j with
          | zero => rcases (show t = 0 ∨ t = 1 by omega) with h | h <;> subst t <;> rfl
          | succ j ih => simp [compMask, Nat.testBit_or, ih]
        exact base _
      have hm := (Nat.minFac_prime (n := t) (by omega)).two_le
      have hs := Nat.minFac_sq_le_self (n := t) (by omega) hn
      have hb : t.minFac ≤ 513 := by
        by_contra! hl
        have := Nat.pow_le_pow_left (by omega : 514 ≤ t.minFac) 2
        omega
      exact cover hm ht (Nat.minFac_dvd t)
        (by rw [sq] at hs; exact (Nat.mul_le_mul_right _ hm).trans hs) _ hb
    simpa using not_congr hc
  · simp [ht]

abbrev good (p : ℕ) := p < 263800 ∧ Nat.Prime p
abbrev num (a : ℕ) := ((Ico 3 a).filter good).card
abbrev pairs (p : ℕ) := good p ∧ Nat.Prime (263800 - p)
abbrev count (a b i j : ℕ) :=
  ((Ico a b).filter (fun p => pairs p ∧ p / 22 % 11 = i ∧ num p % 11 = j)).card

theorem glue (P : ℕ → Prop) [DecidablePred P] {a b c : ℕ} (h : a ≤ b) (g : b ≤ c) :
    ((Ico a c).filter P).card =
    ((Ico a b).filter P).card + ((Ico b c).filter P).card := by
  rw [← Ico_union_Ico_eq_Ico h g, filter_union, card_union_of_disjoint]
  exact Disjoint.mono (filter_subset _ _) (filter_subset _ _) (Ico_disjoint_Ico_consecutive _ _ _)

def front (k x a : ℕ) := ∀ t < 2^k, x.testBit t = true ↔ good (a+t)
def back (k y a : ℕ) :=
  ∀ t < 2^k, y.testBit (2^k-1-t) = true ↔ Nat.Prime (263800 - (a+t))

theorem low_bits {k t : ℕ} (x : ℕ) (h : t < 2^k) :
    (low k x).testBit t = x.testBit t := by
  simp [low, Nat.shiftLeft_eq, h]

theorem front_split {k x a : ℕ} (h : front (k+1) x a) :
    front k (low k x) a ∧ front k (x >>> (2^k)) (a+2^k) := by
  rw [front, pow_succ] at h
  constructor
  · intro t ht
    rw [low_bits _ ht]
    exact h t (by omega)
  · intro t ht
    rw [Nat.testBit_shiftRight, Nat.add_assoc]
    exact h _ (by omega)

theorem back_split {k y a : ℕ} (h : back (k+1) y a) :
    back k (y >>> (2^k)) a ∧ back k (low k y) (a+2^k) := by
  rw [back, pow_succ] at h
  constructor
  · intro t ht
    rw [Nat.testBit_shiftRight, show 2^k+(2^k-1-t) = 2^k*2-1-t by omega]
    exact h _ (by omega)
  · intro t ht
    rw [low_bits _ (by omega), Nat.add_assoc,
      show 2^k-1-t = 2^k*2-1-(2^k+t) by omega]
    exact h _ (by omega)

theorem pc_step (k x : ℕ) : pc (k+1) x =
    if x == 0 then 0 else pc k (low k x) + pc k (x >>> (2 ^ k)) := by
  cases x <;> simp [pc]

theorem tally_step (k x y p r : ℕ) : tally (k+1) x y p r =
    if x == 0 || y == 0 then 0 else
    tally k (low k x) (y >>> (2 ^ k)) p r ^^^
    tally k (x >>> (2 ^ k)) (low k y) (p + 2 ^ k) (r + pc k (low k x)) := by
  cases x <;> cases y <;> simp [tally]

theorem pc_spec {k x a : ℕ} (h : front k x a) :
    pc k x = ((Ico a (a+2^k)).filter good).card := by
  induction k generalizing x a with
  | zero =>
    have hz := h 0 (by simp)
    rw [add_zero, Nat.testBit, Nat.shiftRight_zero, Nat.and_comm] at hz
    have hb : x &&& 1 < 2 := Nat.lt_succ_of_le Nat.and_le_right
    by_cases hg : good a
    · have : x &&& 1 = 1 := by
        have he : x &&& 1 ≠ 0 := by simpa using hz.mpr hg
        omega
      rw [pc, this, pow_zero, Nat.Ico_succ_singleton, filter_singleton, ite_eq_left hg, card_singleton]
    · have : x &&& 1 = 0 := by simpa using (not_congr hz).mpr hg
      simp [pc, this, hg, Nat.Ico_succ_singleton, filter_singleton]
  | succ k ih =>
    rw [pc_step]
    split
    next hx =>
      have he : (Ico a (a+2^(k+1))).filter good = ∅ := by
        apply eq_empty_of_forall_notMem
        intro p hp
        obtain ⟨⟨ha, hb⟩, hg⟩ := (mem_filter.trans (and_congr_left' mem_Ico)).mp hp
        have hm := (h (p-a) (by omega)).mpr (by rwa [Nat.add_sub_of_le ha])
        simp [beq_iff_eq.mp hx] at hm
      rw [he, card_empty]
    next =>
      obtain ⟨hl, hr⟩ := front_split h
      rw [ih hl, ih hr, show a+2^(k+1) = a+2^k+2^k by rw [pow_succ]; omega]
      exact (glue good (Nat.le_add_right _ _) (Nat.le_add_right _ _)).symm

def bit (w b : ℕ) : ZMod 2 := if w.testBit b then 1 else 0

theorem bit_xor (x y b : ℕ) : bit (x ^^^ y) b = bit x b + bit y b := by
  unfold bit
  rw [Nat.testBit_xor]
  cases x.testBit b <;> cases y.testBit b <;> rfl

theorem unit_bit (x y l b : ℕ) :
    bit (((x &&& y) &&& 1) <<< l) b =
      if x.testBit 0 = true ∧ y.testBit 0 = true ∧ l = b then 1 else 0 := by
  unfold bit
  apply if_congr _ rfl rfl
  rw [Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_and,
    show (1 : ℕ).testBit (b-l) = decide (0 = b-l) from @Nat.testBit_two_pow 0 (b-l)]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  by_cases h : l = b
  · subst b
    simp
  · simp only [h, and_false]
    constructor
    · rintro ⟨hle, _, h0⟩
      omega
    · exact False.elim

theorem tally_spec {k x y a i j : ℕ} (ha : 3 ≤ a) (_hi : i < 11) (hj : j < 11)
    (hx : front k x a) (hy : back k y a) :
    bit (tally k x y a (num a)) (11*i+j) = (count a (a+2^k) i j : ZMod 2) := by
  induction k generalizing x y a with
  | zero =>
    have fx := hx 0 (by simp)
    have fy := hy 0 (by simp)
    simp only [pow_zero, Nat.sub_self, add_zero] at fx fy
    rw [tally, unit_bit, count, pow_zero, Nat.Ico_succ_singleton, filter_singleton]
    have hf : 11 * (a / 22 % 11) + num a % 11 = 11*i+j ↔
        a / 22 % 11 = i ∧ num a % 11 = j := by omega
    simp only [fx, fy, hf, pairs, and_assoc]
    split <;> simp only [card_singleton, card_empty, Nat.cast_one, Nat.cast_zero]
  | succ k ih =>
    rw [tally_step]
    split
    next hz =>
      have he : (Ico a (a+2^(k+1))).filter
          (fun p => pairs p ∧ p / 22 % 11 = i ∧ num p % 11 = j) = ∅ := by
        apply eq_empty_of_forall_notMem
        intro p hp
        obtain ⟨⟨h₁,h₂⟩, ⟨hp₁,hp₂⟩, _⟩ := (mem_filter.trans (and_congr_left' mem_Ico)).mp hp
        have hm := (hx (p-a) (by omega)).mpr (by rwa [Nat.add_sub_of_le h₁])
        have hn := (hy (p-a) (by omega)).mpr (by rwa [Nat.add_sub_of_le h₁])
        simp only [Bool.or_eq_true, beq_iff_eq] at hz
        rcases hz with h | h
        · simp [h] at hm
        · simp [h] at hn
      simp [bit, count, he]
    next =>
      obtain ⟨xl,xr⟩ := front_split hx
      obtain ⟨yl,yr⟩ := back_split hy
      have hn : num a + pc k (low k x) = num (a + 2^k) := by
        rw [pc_spec xl]
        exact (glue good ha (Nat.le_add_right _ _)).symm
      rw [bit_xor, hn, ih ha xl yl, ih (ha.trans (Nat.le_add_right _ _)) xr yr,
        show a+2^(k+1) = a+2^k+2^k by rw [pow_succ]; omega, ← Nat.cast_add]
      exact congrArg (Nat.cast : ℕ → ZMod 2)
        (glue _ (Nat.le_add_right _ _) (Nat.le_add_right _ _)).symm

theorem result_bits {i j : ℕ} (hi : i < 11) (hj : j < 11) :
    bit result (11*i+j) = (count 3 (3+2^19) i j : ZMod 2) := by
  have hx : front 19 (primes >>> 3) 3 := by
    intro t _
    rw [Nat.testBit_shiftRight]
    exact prime_bits _
  have hy : back 19 (primes <<< (524288 - 263798)) 3 := by
    intro t ht
    rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, prime_bits,
      show 2^19-1-t-(524288-263798) = 263800-(3+t) by omega]
    by_cases h : 3+t ≤ 263800
    · exact ⟨fun u => u.2.2, fun u => ⟨by omega, by omega, u⟩⟩
    · rw [Nat.sub_eq_zero_of_le (by omega : 263800 ≤ 3+t)]
      simp [Nat.not_prime_zero]
  have hn : num 3 = 0 := by simp [num]
  have ht := tally_spec (by omega) hi hj hx hy
  rw [hn] at ht
  exact ht

def word : ℕ := 658386119213305429330624902380856417

def row (i : ℕ) : ℕ :=
  [1121,100,1922,1322,890,1483,371,1370,286,414,507][i]?.getD 0

def edge (i j : ℕ) := bit (row i) j

theorem row_spec {i j : ℕ} (hi : i < 11) (hj : j < 11) :
    bit word (11*i+j) = edge i j := by
  have hr : row i = (word >>> (11*i)) % (2^11) := by
    interval_cases i <;> rfl
  unfold edge bit
  rw [hr, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, decide_eq_true hj, Bool.true_and]

def leftM : Matrix (Fin 10) (Fin 6) (ZMod 2) := Matrix.of fun i j =>
  bit ([0,1,2,4,8,13,16,32,25,7][i.val]?.getD 0) j.val

def rightM : Matrix (Fin 6) (Fin 10) (ZMod 2) := Matrix.of fun i j =>
  bit ([920,128,658,186,448,894][i.val]?.getD 0) j.val

def modLap (i j : ℕ) :=
  (if i = j then ∑ t ∈ range 11, (edge i t + edge t i) else 0) - edge i j - edge j i

set_option maxHeartbeats 800000 in
theorem factor : ∀ i j : Fin 10, modLap i.val j.val = (leftM * rightM) i j := by
  decide +kernel

def weight (i j : ℕ) : ℤ :=
  let S := (Ico 3 263800).filter (fun p => Nat.Prime p ∧ Nat.Prime (263800-p))
  let r := fun p : ℕ => ((Ico 3 p).filter Nat.Prime).card
  ((S.filter (fun p => p/22 % 11 = i ∧ r p % 11 = j)).card : ℤ)

def lap (i j : ℕ) : ℤ :=
  (if i = j then ∑ t ∈ range 11, (weight i t + weight t i) else 0) - weight i j - weight j i

theorem weight_eq (hw : result = word) {i j : ℕ} (hi : i < 11) (hj : j < 11) :
    (weight i j : ZMod 2) = edge i j := by
  rw [← row_spec hi hj, ← hw, result_bits hi hj]
  unfold weight
  dsimp only
  rw [Int.cast_natCast, filter_filter]
  unfold count
  apply congrArg (Nat.cast : ℕ → ZMod 2)
  apply congrArg Finset.card
  ext p
  simp only [mem_filter, mem_Ico, pairs, good]
  have hn (hp : p < 263800) : ((Ico 3 p).filter Nat.Prime).card = num p := by
    apply congrArg Finset.card
    apply filter_congr
    intro t ht
    exact ⟨fun u => ⟨lt_trans (mem_Ico.mp ht).2 hp, u⟩, fun u => u.2⟩
  by_cases hp : p < 263800
  · rw [hn hp]
    have hp' : p < 3 + 2^19 := by omega
    simp only [hp, hp', and_true, true_and]
  · simp [hp]

theorem lap_cast (hw : result = word) (i j : Fin 10) :
    (lap i.val j.val : ZMod 2) = (leftM * rightM) i j := by
  have hi : i.val < 11 := by omega
  have hj : j.val < 11 := by omega
  rw [← factor, lap, modLap, Int.cast_sub, Int.cast_sub,
    weight_eq hw hi hj, weight_eq hw hj hi, apply_ite (Int.cast : ℤ → ZMod 2),
    Int.cast_zero, Int.cast_sum]
  refine congrArg (fun z : ZMod 2 => (if i.val = j.val then z else 0) - edge i.val j.val - edge j.val i.val) ?_
  apply sum_congr rfl
  intro t ht
  rw [Int.cast_add, weight_eq hw hi (mem_range.mp ht), weight_eq hw (mem_range.mp ht) hi]

theorem even_det (hw : result = word) (a b : Fin 7 → Fin 10) :
    (2 : ℤ) ∣ (Matrix.of (fun i j : Fin 7 => lap (a i).val (b j).val)).det := by
  let A := Matrix.of (fun i j : Fin 7 => lap (a i).val (b j).val)
  let f := Int.castRingHom (ZMod 2)
  have he : f.mapMatrix A = (leftM * rightM).submatrix a b := by
    ext i j
    exact lap_cast hw (a i) (b j)
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd A.det 2).mp
  change f A.det = 0
  rw [RingHom.map_det, he]
  by_contra h
  have hh := ((leftM * rightM).rank_submatrix_le a b).trans
    ((Matrix.rank_mul_le_left leftM rightM).trans leftM.rank_le_width)
  rw [Matrix.rank_of_det_ne_zero h, Fintype.card_fin] at hh
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem certified : result = word := by rfl


end SmithSieve

open SmithSieve

theorem Conjectures.Cuts.Refute643d08bd44b5dddaa5b6623e : ¬ (by
  classical
  exact
    ∀ n : ℕ, 262144 ≤ n → Even n →
      let S := (Finset.Ico 3 n).filter (fun p => Nat.Prime p ∧ Nat.Prime (n-p))
      let r := fun p : ℕ => ((Finset.Ico 3 p).filter Nat.Prime).card
      let W := fun i j : ℕ => ((S.filter (fun p => p/22 % 11 = i ∧ r p % 11 = j)).card : ℤ)
      let L := fun i j : ℕ => (if i = j then ∑ t ∈ Finset.range 11, (W i t + W t i) else 0) - W i j - W j i
      ∀ q : ℕ, Nat.Prime q → ∃ a b : Fin 7 → Fin 10,
        ¬ (q:ℤ) ∣ (Matrix.of (fun i j : Fin 7 => L (a i).val (b j).val)).det) := by
  intro h
  obtain ⟨a,b,hab⟩ := h 263800 (by omega) (show Even 263800 from ⟨131900, by omega⟩) 2 Nat.prime_two
  exact hab (even_det certified a b)
