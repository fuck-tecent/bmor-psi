import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Bitwise
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Logic.Equiv.Basic

namespace Jitter

def N : ℕ := 589924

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

def live (v : Bool) (l : ℕ) : ℕ :=
  if v then ((1 <<< (N - l)) - 1) <<< 1
  else ((1 <<< (N - l)) - 1) <<< l

def row (v : Bool) (d : ℕ) : ℕ :=
  ((repMask d (Nat.log 2 (N / d) + 1)) <<< (if v then N % d else 0)) &&& live v (d+1)

def chunk (v : Bool) (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => chunk v b i ||| row v (b+i+2)

def sieve (v : Bool) : ℕ → ℕ
  | 0 => 0
  | i+1 => sieve v i ||| chunk v (32*i) 32

def diff (x y : ℕ) := x ^^^ (x &&& y)

def primes (v : Bool) := diff (live v 3) (sieve v 24)

def look (u : ℕ) (r : Bool) (s : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 =>
    let w := s ||| diff (look u r s i) u
    if r then w >>> 1 else w <<< 1

def dirs (x y : ℕ) : ℕ × ℕ :=
  let e := x &&& y
  let u := x ||| y
  let both := look u true e 10 ||| look u false e 10
  let ends := diff e (look u true u 10)
  let h := look u true ends 10 ||| diff u (look u false e 10)
  let j := look u true (diff u h) 10
  let w := diff h e
  (w ||| (e &&& (both ||| j)), w ||| (e &&& diff j both))

def cover (u d y f : ℕ) :=
  (d &&& look u true (diff y f) 10) ||| diff (look u false (y &&& f) 10) d

def missing (x y : ℕ) :=
  let u := x ||| y
  let df := dirs x y
  diff (x &&& y) (cover u df.1 y df.2 ||| cover u df.2 x df.1)

def pack : List ℕ → ℕ
  | [] => 0
  | x :: xs => (1 <<< x) ||| pack xs

def bad : List ℕ := [7841, 11657, 28463, 34781, 37607, 38501, 86441, 89867, 101063, 103307, 104207, 105071, 112877, 118571, 119591, 123803, 128717, 133277, 135101, 147827, 160841, 171203, 178781, 204047, 209147, 237233, 244493, 252341, 256541, 257003, 261917, 262217, 287801, 289511, 292283, 297641, 300413, 302123, 327707, 328007, 332921, 333383, 337583, 345431, 352691, 380777, 385877, 411143, 418721, 429083, 442097, 454823, 461207, 466121, 470333, 471353, 477047, 484853, 485717, 486617, 488861, 500057, 503483, 551423, 552317, 555143, 561461, 578267, 582083]

theorem checked : missing (primes false) (primes true) = pack bad := by
  rfl

def bit (a i : ℕ) := a.testBit i = true

theorem bor (a b i : ℕ) : bit (a ||| b) i ↔ bit a i ∨ bit b i := by
  simp [bit, Nat.testBit_or]

theorem band (a b i : ℕ) : bit (a &&& b) i ↔ bit a i ∧ bit b i := by
  simp [bit, Nat.testBit_and]

theorem bdiff (a b i : ℕ) : bit (diff a b) i ↔ bit a i ∧ ¬bit b i := by
  unfold bit diff
  rw [Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> simp

theorem bpack (l : List ℕ) (i : ℕ) : bit (pack l) i ↔ i ∈ l := by
  induction l with
  | nil => simp [pack, bit]
  | cons a t ih =>
    rw [pack, bor, ih]
    simp [bit, Nat.shiftLeft_eq, Nat.testBit_two_pow, eq_comm]

def val (v : Bool) (i : ℕ) := if v then N-i else i

theorem blive (v : Bool) (l i : ℕ) (hl : 0 < l) :
    bit (live v l) i ↔ 0 < i ∧ i < N ∧ l ≤ val v i := by
  cases v <;>
    simp only [live, val, bit, Bool.false_eq_true, ite_false, ite_true] <;>
    rw [Nat.testBit_shiftLeft] <;> simp only [
      Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one, Bool.and_eq_true,
      decide_eq_true_eq, ge_iff_le] <;> omega

theorem divMirror (i d : ℕ) (hi : i ≤ N) (hd : 0 < d) :
    (N % d ≤ i ∧ d ∣ i - N % d) ↔ d ∣ N - i := by
  have h : d ∣ N - N % d := ⟨N / d, by have := Nat.mod_add_div N d; omega⟩
  by_cases hle : N % d ≤ i
  · have he : N - i = N - N % d - (i - N % d) := by omega
    rw [he, Nat.dvd_sub_iff_right (by omega) h]
    simp [hle]
  · have ht := Nat.mod_lt N hd
    have hm := Nat.mod_le N d
    simp only [hle, false_and, false_iff]
    intro hdiv
    have ha := Nat.dvd_sub hdiv h
    have := Nat.eq_zero_of_dvd_of_lt ha (by omega)
    omega

theorem brow (v : Bool) (i d : ℕ) (hi : 0 < i) (hi' : i < N) (hd : 2 ≤ d) :
    bit (row v d) i ↔ d ∣ val v i ∧ d < val v i := by
  have hb := (Nat.div_lt_iff_lt_mul (show 0 < d by omega)).mp
    (Nat.lt_pow_succ_log_self (by omega : 1 < 2) (N / d))
  rw [Nat.mul_comm, Nat.succ_eq_add_one] at hb
  rw [row, band, blive v _ _ (by omega)]
  unfold bit
  rw [Nat.testBit_shiftLeft, testBit_repMask d (by omega)]
  have hlt : i - (if v then N % d else 0) < d * 2 ^ (Nat.log 2 (N / d) + 1) := by omega
  simp only [Bool.and_eq_true, decide_eq_true_eq, hlt, and_true, hi, hi', true_and, ge_iff_le]
  cases v
  · simp [val, Nat.succ_le_iff]
  · simp only [ite_true, divMirror i d (by omega) (by omega), val, Nat.succ_le_iff]

theorem bchunk (v : Bool) (b k i : ℕ) :
    bit (chunk v b k) i ↔ ∃ d, b+2 ≤ d ∧ d < b+k+2 ∧ bit (row v d) i := by
  induction k with
  | zero =>
    simp only [chunk, bit, Nat.zero_testBit, Bool.false_eq_true, false_iff]
    rintro ⟨d, h1, h2, _⟩
    omega
  | succ k ih =>
    rw [chunk, bor, ih]
    constructor
    · rintro (⟨d, h1, h2, h3⟩|h)
      · exact ⟨d, h1, by omega, h3⟩
      · exact ⟨_, by omega, by omega, h⟩
    · rintro ⟨d, h1, h2, h3⟩
      by_cases he : d = b+k+2
      · right; rwa [← he]
      · exact Or.inl ⟨d, h1, by omega, h3⟩

theorem bsieve (v : Bool) (k i : ℕ) :
    bit (sieve v k) i ↔ ∃ d, 2 ≤ d ∧ d < 32*k+2 ∧ bit (row v d) i := by
  induction k with
  | zero =>
    simp only [sieve, bit, Nat.zero_testBit, Bool.false_eq_true, false_iff]
    rintro ⟨d, h1, h2, _⟩
    omega
  | succ k ih =>
    rw [sieve, bor, ih, bchunk]
    constructor
    · rintro (⟨d, h1, h2, h3⟩|⟨d, h1, h2, h3⟩) <;> exact ⟨d, by omega, by omega, h3⟩
    · rintro ⟨d, h1, h2, h3⟩
      by_cases h : d < 32*k+2
      · exact Or.inl ⟨d, h1, h, h3⟩
      · exact Or.inr ⟨d, by omega, by omega, h3⟩

def P := (Finset.Ico 3 N).filter Nat.Prime

theorem bp (v : Bool) (i : ℕ) :
    bit (primes v) i ↔ 0 < i ∧ i < N ∧ val v i ∈ P := by
  rw [primes, bdiff, blive v _ _ (by omega), bsieve, P, Finset.mem_filter, Finset.mem_Ico]
  have hv : 0 < i → i < N → val v i < N := by unfold val; split <;> omega
  constructor
  · rintro ⟨⟨hi, hi', hl⟩, hn⟩
    refine ⟨hi, hi', ⟨hl, hv hi hi'⟩, ?_⟩
    by_contra h
    have h2 := (Nat.minFac_prime (show val v i ≠ 1 by omega)).two_le
    have h3 := Nat.minFac_sq_le_self (by omega) h
    have h4 : (val v i).minFac < 32 * 24 + 2 := by
      by_contra! hb
      have ht := Nat.pow_le_pow_left hb 2
      have he := hv hi hi'
      unfold N at he
      omega
    exact hn ⟨_, h2, h4, (brow v i _ hi hi' h2).mpr
      ⟨Nat.minFac_dvd _, (Nat.not_prime_iff_minFac_lt (by omega)).mp h⟩⟩
  · rintro ⟨hi, hi', ⟨hl, _⟩, hp⟩
    refine ⟨⟨hi, hi', hl⟩, ?_⟩
    rintro ⟨d, hd, _, hh⟩
    obtain ⟨hdiv, hlt⟩ := (brow v i d hi hi' hd).mp hh
    exact Nat.not_prime_of_dvd_of_lt hdiv hd hlt hp

def Gap (u i j : ℕ) :=
  i < j ∧ j ≤ i+10 ∧ ∀ z, bit u z → i < z → z < j → False

def Link (u d f i j : ℕ) :=
  (bit d i ∧ ¬bit f j ∧ Gap u i j) ∨ (¬bit d i ∧ bit f j ∧ Gap u j i)

theorem flipLink {u d f i j : ℕ} (h : Link u d f i j) : Link u f d j i := by
  rcases h with ⟨a,b,c⟩|⟨a,b,c⟩
  · exact Or.inr ⟨b,a,c⟩
  · exact Or.inl ⟨b,a,c⟩

theorem uniqueLink {u d f i j k : ℕ} (hj : bit u j) (hk : bit u k)
    (h : Link u d f i j) (g : Link u d f i k) : j = k := by
  rcases h with ⟨a,_,b,_,c⟩|⟨a,_,b,_,c⟩ <;>
    rcases g with ⟨x,_,y,_,z⟩|⟨x,_,y,_,z⟩
  · rcases lt_trichotomy j k with e|e|e
    · exact (z j hj b e).elim
    · exact e
    · exact (c k hk y e).elim
  · exact (x a).elim
  · exact (a x).elim
  · rcases lt_trichotomy j k with e|e|e
    · exact (c k hk e y).elim
    · exact e
    · exact (z j hj e b).elim

theorem rightLook (u s k i : ℕ) (h : bit (look u true s k) i) :
    ∃ j, bit s j ∧ i < j ∧ j ≤ i+k ∧ ∀ z, bit u z → i < z → z < j → False := by
  induction k generalizing i with
  | zero => simp [bit, look] at h
  | succ k ih =>
    rw [look] at h
    change bit ((_ ||| _) >>> 1) i at h
    unfold bit at h
    rw [Nat.testBit_shiftRight] at h
    rcases (bor _ _ _).mp h with a|b
    · exact ⟨1+i, a, by omega, by omega, by intros; omega⟩
    obtain ⟨hb,hn⟩ := (bdiff _ _ _).mp b
    obtain ⟨j,hj,h1,h2,hg⟩ := ih _ hb
    refine ⟨j,hj,by omega,by omega,?_⟩
    intro z hz hl hr
    by_cases he : z = 1+i
    · subst z; exact hn hz
    exact hg z hz (by omega) hr

theorem leftLook (u s k i : ℕ) (h : bit (look u false s k) i) :
    ∃ j, bit s j ∧ j < i ∧ i ≤ j+k ∧ ∀ z, bit u z → j < z → z < i → False := by
  induction k generalizing i with
  | zero => simp [bit, look] at h
  | succ k ih =>
    rw [look] at h
    change bit ((_ ||| _) <<< 1) i at h
    unfold bit at h
    rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hi,hh⟩ := h
    rcases (bor _ _ _).mp hh with a|b
    · exact ⟨i-1, a, by omega, by omega, by intros; omega⟩
    obtain ⟨hb,hn⟩ := (bdiff _ _ _).mp b
    obtain ⟨j,hj,h1,h2,hg⟩ := ih _ hb
    refine ⟨j,hj,by omega,by omega,?_⟩
    intro z hz hl hr
    by_cases he : z = i-1
    · subst z; exact hn hz
    exact hg z hz hl (by omega)

theorem covered {u d y f i : ℕ} (h : bit (cover u d y f) i) :
    ∃ j, bit y j ∧ Link u d f i j := by
  rw [cover, bor, band, bdiff] at h
  rcases h with ⟨hd,h⟩|⟨h,hd⟩
  · obtain ⟨j,hj,hh⟩ := rightLook _ _ _ _ h
    rw [bdiff] at hj
    exact ⟨j,hj.1,Or.inl ⟨hd,hj.2,hh⟩⟩
  · obtain ⟨j,hj,hh⟩ := leftLook _ _ _ _ h
    rw [band] at hj
    exact ⟨j,hj.1,Or.inr ⟨hd,hj.2,hh⟩⟩

def pair (x y i j : ℕ) := Link (x ||| y) (dirs x y).1 (dirs x y).2 i j

theorem survive {x y i : ℕ} (hx : bit x i) (hy : bit y i)
    (h1 : ∀ j, bit y j → pair x y i j → False)
    (h2 : ∀ j, bit x j → pair x y j i → False) :
    bit (missing x y) i := by
  unfold missing
  apply (bdiff _ _ _).mpr
  refine ⟨(band _ _ _).mpr ⟨hx,hy⟩, ?_⟩
  intro h
  rcases (bor _ _ _).mp h with a|a
  · obtain ⟨j,hj,hg⟩ := covered a
    exact h1 j hj hg
  · obtain ⟨j,hj,hg⟩ := covered a
    exact h2 j hj (flipLink hg)

def Good (w : ℕ → ℕ → ℕ) (s t : Finset ℕ) (f : Equiv.Perm ℕ) :=
  (∀ p ∈ s, f p ∈ t) ∧ (∀ q ∈ t, ∃ p ∈ s, f p = q) ∧
  ∀ p ∈ s, ∀ x ∈ s, w p (f p) ≤ w p (f x) ∨ w x (f x) ≤ w p (f x)

theorem greedy (w : ℕ → ℕ → ℕ) (s t : Finset ℕ) (h : s.card = t.card) :
    ∃ f, Good w s t f := by
  induction s using Finset.strongInductionOn generalizing t with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · have ht := Finset.card_pos.mp (h ▸ Finset.card_pos.mpr hs : 0 < t.card)
      obtain ⟨⟨p,q⟩,hpq,hm⟩ := Finset.exists_min_image (s ×ˢ t)
        (fun z => w z.1 z.2) (hs.product ht)
      obtain ⟨hp,hq⟩ := Finset.mem_product.mp hpq
      have least : ∀ a ∈ s, ∀ b ∈ t, w p q ≤ w a b :=
        fun a ha b hb => hm (a,b) (Finset.mem_product.mpr ⟨ha,hb⟩)
      obtain ⟨g,hg,hgi,hgs⟩ := ih (s.erase p) (Finset.erase_ssubset hp) (t.erase q)
        (by rw [Finset.card_erase_of_mem hp, Finset.card_erase_of_mem hq, h])
      let f := g.trans (Equiv.swap (g p) q)
      have fp : f p = q := by simp [f]
      have fe : ∀ a ∈ s.erase p, f a = g a := by
        intro a ha
        exact Equiv.swap_apply_of_ne_of_ne (g.injective.ne (Finset.mem_erase.mp ha).1)
          (Finset.mem_erase.mp (hg a ha)).1
      have ft : ∀ a ∈ s, f a ∈ t := by
        intro a ha
        by_cases he : a = p
        · rwa [he, fp]
        have ha' := Finset.mem_erase.mpr ⟨he,ha⟩
        rw [fe a ha']
        exact (Finset.mem_erase.mp (hg _ ha')).2
      refine ⟨f,ft,?_,?_⟩
      · intro b hb
        by_cases he : b = q
        · exact ⟨p,hp,fp.trans he.symm⟩
        obtain ⟨a,ha,heq⟩ := hgi b (Finset.mem_erase.mpr ⟨he,hb⟩)
        exact ⟨a,(Finset.mem_erase.mp ha).2,(fe _ ha).trans heq⟩
      · intro a ha x hx
        by_cases he : a = p
        · subst a
          left; rw [fp]; exact least _ hp _ (ft _ hx)
        by_cases he' : x = p
        · subst x
          right; rw [fp]; exact least _ ha _ hq
        have ha' := Finset.mem_erase.mpr ⟨he,ha⟩
        have hx' := Finset.mem_erase.mpr ⟨he',hx⟩
        rw [fe _ ha', fe _ hx']
        exact hgs _ ha' _ hx'
    · have se := Finset.not_nonempty_iff_eq_empty.mp hs
      have te := Finset.card_eq_zero.mp (h.symm.trans (by simp [se]))
      exact ⟨Equiv.refl _, by simp [Good,se,te]⟩

def clip (z : ℤ) := if z < -5 then (-5 : ℤ) else if 5 < z then 5 else z

theorem clipBound (z : ℤ) : |clip z| ≤ 5 := by
  rw [Int.abs_eq_natAbs]
  unfold clip
  split_ifs <;> omega

theorem bestCost (a b : ℤ) (h : -10 ≤ a ∧ a ≤ 10)
    (hc : (a ≤ b ∧ 0 ≤ b ∧ 0 ≤ a) ∨ (b ≤ a ∧ a ≤ 0) ∨
          (a ≤ 0 ∧ 0 ≤ b) ∨ (b ≤ 0 ∧ 0 ≤ a)) :
    |a - clip a| ≤ |b - clip a| := by
  rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs]
  unfold clip
  split_ifs <;> omega

theorem bestL {u d f i j z : ℕ} (h : Link u d f i j) (hz : bit u z) :
    |(i:ℤ)-j - clip ((i:ℤ)-j)| ≤ |(i:ℤ)-z - clip ((i:ℤ)-j)| := by
  rcases h with ⟨_,_,a,b,g⟩|⟨_,_,a,b,g⟩
  · have hh : ¬ (i < z ∧ z < j) := fun hh => g z hz hh.1 hh.2
    apply bestCost <;> omega
  · have hh : ¬ (j < z ∧ z < i) := fun hh => g z hz hh.1 hh.2
    apply bestCost <;> omega

theorem bestR {u d f i j z : ℕ} (h : Link u d f i j) (hz : bit u z) :
    |(i:ℤ)-j - clip ((i:ℤ)-j)| ≤ |(z:ℤ)-j - clip ((i:ℤ)-j)| := by
  rcases h with ⟨_,_,a,b,g⟩|⟨_,_,a,b,g⟩
  · have hh : ¬ (i < z ∧ z < j) := fun hh => g z hz hh.1 hh.2
    apply bestCost <;> omega
  · have hh : ¬ (j < z ∧ z < i) := fun hh => g z hz hh.1 hh.2
    apply bestCost <;> omega

def X := primes false
def Y := primes true

theorem bounds {p : ℕ} (hp : p ∈ P) : 0 < p ∧ p < N := by
  obtain ⟨h,_⟩ := Finset.mem_filter.mp hp
  have := Finset.mem_Ico.mp h
  omega

theorem bx {p : ℕ} : bit X p ↔ p ∈ P := by
  rw [X, bp]
  exact ⟨fun h => h.2.2, fun h => ⟨(bounds h).1,(bounds h).2,h⟩⟩

theorem byPos {p : ℕ} : bit Y p ↔ 0 < p ∧ p < N ∧ N-p ∈ P := by
  rw [Y, bp]; rfl

theorem byRev {q : ℕ} (hq : q ∈ P) : bit Y (N-q) := by
  have := bounds hq
  rw [byPos]
  exact ⟨by omega, by omega, by rwa [Nat.sub_sub_self (by omega : q ≤ N)]⟩

theorem ux {p : ℕ} (hp : p ∈ P) : bit (X ||| Y) p :=
  (bor _ _ _).mpr (Or.inl (bx.mpr hp))

theorem uy {q : ℕ} (hq : q ∈ P) : bit (X ||| Y) (N-q) :=
  (bor _ _ _).mpr (Or.inr (byRev hq))

open Classical in
noncomputable def score (p q : ℕ) : ℕ :=
  if pair X Y p (N-q) then 0 else ((p:ℤ) - (N-q:ℕ)).natAbs + 1

open Classical in
noncomputable def shift (p q : ℕ) : ℤ :=
  if pair X Y p (N-q) then clip ((p:ℤ) - (N-q:ℕ)) else 0

theorem boundShift (p q : ℕ) : |shift p q| ≤ 5 := by
  unfold shift
  split
  · exact clipBound _
  · rw [Int.abs_eq_natAbs]; omega

theorem zeroScore {p q : ℕ} : score p q = 0 ↔ pair X Y p (N-q) := by
  classical
  simp [score]

theorem usual {p q r s : ℕ} (h : score p q ≤ score r s)
    (hn : ¬pair X Y p (N-q)) :
    |(p:ℤ) - (N-q:ℕ) - shift p q| ≤ |(r:ℤ) - (N-s:ℕ) - shift p q| := by
  unfold score at h
  unfold shift
  simp only [hn, ite_false] at h ⊢
  rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs]
  split at h <;> omega

theorem forced {f : Equiv.Perm ℕ} (hf : Good score P P f)
    {p q : ℕ} (hp : p ∈ P) (hq : q ∈ P) (he : pair X Y p (N-q)) : f p = q := by
  obtain ⟨x,hx,rfl⟩ := hf.2.1 q hq
  have hz := zeroScore.mpr he
  rcases hf.2.2 p hp x hx with h|h
  · have he' := zeroScore.mp (Nat.eq_zero_of_le_zero (h.trans_eq hz))
    have eq := uniqueLink (uy (hf.1 _ hp)) (uy hq) he' he
    have h1 := bounds (hf.1 _ hp)
    have h2 := bounds hq
    omega
  · have he' := zeroScore.mp (Nat.eq_zero_of_le_zero (h.trans_eq hz))
    have eq := uniqueLink (ux hp) (ux hx) (flipLink he) (flipLink he')
    rw [eq]

theorem noLoop {x y i : ℕ} (he : pair x y i i) : False := by
  rcases he with ⟨_,_,hh,_,_⟩|⟨_,_,hh,_,_⟩ <;> exact (lt_irrefl i) hh

theorem few {f : Equiv.Perm ℕ} (hf : Good score P P f)
    (hc : missing X Y = pack bad) :
    (P.filter (fun p => p+f p = N)).card ≤ 69 := by
  apply le_trans _ (show bad.toFinset.card ≤ 69 from List.toFinset_card_le bad)
  apply Finset.card_le_card
  intro p hp
  obtain ⟨hp,hs⟩ := Finset.mem_filter.mp hp
  have hq := hf.1 _ hp
  have he : N-f p = p := by omega
  have hy := byRev hq
  rw [he] at hy
  rw [List.mem_toFinset, ← bpack, ← hc]
  apply survive (bx.mpr hp) hy
  · intro j hj hg
    obtain ⟨_,hlt,hm⟩ := byPos.mp hj
    have hsub := Nat.sub_sub_self (Nat.le_of_lt hlt)
    have eq := forced hf hp hm (by rw [hsub]; exact hg)
    have hjp : j = p := by omega
    subst j; exact noLoop hg
  · intro j hj hg
    have eq := forced hf (bx.mp hj) hq (by rw [he]; exact hg)
    have hjp := f.injective eq
    subst j; exact noLoop hg

theorem eqdist (p : ℕ) {q : ℕ} (hq : q ∈ P) :
    (p:ℤ)+q-N = (p:ℤ)-(N-q:ℕ) := by
  have := bounds hq
  omega

theorem stable {f : Equiv.Perm ℕ} (hf : Good score P P f)
    {p q : ℕ} (hp : p ∈ P) (hq : q ∈ P) :
    |(p:ℤ)+f p-N-shift p (f p)| ≤ |(p:ℤ)+q-N-shift p (f p)| ∨
    |(f.symm q:ℤ)+q-N-shift (f.symm q) q| ≤ |(p:ℤ)+q-N-shift (f.symm q) q| := by
  obtain ⟨x,hx,rfl⟩ := hf.2.1 _ hq
  rw [f.symm_apply_apply, eqdist _ (hf.1 _ hp), eqdist _ hq, eqdist _ hq]
  rcases hf.2.2 p hp x hx with h|h
  · left
    by_cases he : pair X Y p (N-f p)
    · simp only [shift, he, ite_true]
      exact bestL he (uy hq)
    exact usual h he
  · right
    by_cases he : pair X Y x (N-f x)
    · simp only [shift, he, ite_true]
      exact bestR he (ux hp)
    exact usual h he


theorem sizeN : Nat.log 2 N + 1 = 20 := by
  have h : Nat.log 2 N = 19 := Nat.log_eq_of_pow_le_of_lt_pow
    (by unfold N; omega) (by unfold N; omega)
  omega

end Jitter

open Jitter

theorem Conjectures.Cuts.Refuteec838ac91a2e4d4ef2092153 : ¬ (by
  classical
  exact
    ∀ n : ℕ, 262144 ≤ n → Even n →
      let k := Nat.log 2 n + 1
      let P := (Finset.Ico 3 n).filter Nat.Prime
      ∀ a b : ℕ → ℤ, (∀ x ∈ P, |a x| ≤ (↑(k/4) : ℤ) ∧ |b x| ≤ (↑(k/4) : ℤ)) →
        let L := fun p q : ℕ => |(p:ℤ)+q-n-a p|
        let R := fun p q : ℕ => |(p:ℤ)+q-n-b q|
        let stable := fun f : Equiv.Perm ℕ =>
          (∀ p ∈ P, f p ∈ P) ∧
          ∀ p ∈ P, ∀ q ∈ P, L p (f p) ≤ L p q ∨ R (f.symm q) q ≤ R p q
        (∃ f, stable f) ∧ ∀ f, stable f →
          n ≤ k^3 * (P.filter (fun p => p+f p = n)).card) := by
  classical
  intro h
  obtain ⟨f,hf⟩ := greedy score P P rfl
  let a : ℕ → ℤ := fun p => shift p (f p)
  let b : ℕ → ℤ := fun q => shift (f.symm q) q
  have hb : ∀ x ∈ P, |a x| ≤ (↑((Nat.log 2 N + 1)/4) : ℤ) ∧
      |b x| ≤ (↑((Nat.log 2 N + 1)/4) : ℤ) := by
    rw [sizeN]
    exact fun x _ => ⟨boundShift _ _, boundShift _ _⟩
  have he : Even N := ⟨294962,rfl⟩
  have hc : N ≤ (Nat.log 2 N + 1)^3 * (P.filter (fun p => p+f p = N)).card :=
    (h N (by unfold N; omega) he a b hb).2 f
      ⟨hf.1,fun _ hp _ hq => Jitter.stable hf hp hq⟩
  rw [sizeN] at hc
  have hu := few hf checked
  have hn : 552000 < N := by unfold N; omega
  omega
