import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Bitwise
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Ring.Parity

import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Nat.ModEq
namespace Distance
open Finset

def row (d : ℕ) : ℕ :=
  ((1 <<< (d * (331814 / d + 1))) - 1) / ((1 <<< d) - 1)

def tree (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, a => f a
  | k+1, a => tree f k a ||| tree f k (a + 2^k)

def small : ℕ := tree (fun d =>
  (((1 <<< (d * (8192 / d + 1))) - 1) / ((1 <<< d) - 1)) <<< (2*d)) 7 2

def sieve (s : ℕ → ℕ) (k : ℕ) : ℕ :=
  tree (fun d => if ((small >>> d) &&& 1) = 0 then row d <<< (s d) else 0) k 2

def pmask := (((1 <<< 331777) - 1) ^^^ 31) &&& (sieve (fun d => 2*d) 10 ^^^ ((1 <<< 331777) - 1))
def qmask := sieve (fun d => 25030156 % d) 13 ^^^ ((1 <<< 331815) - 1)

def accum (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => accum x k ^^^ (pmask &&& (x >>> (2*k)))

def collapse (x : ℕ) : ℕ → ℕ
  | 0 => x
  | k+1 => let y := collapse x k; y ^^^ (y >>> (256*2^k))

def ans := collapse (accum qmask 20) 11 &&& ((1 <<< 256) - 1)

def geo (d : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => 2^d * geo d k + 1

theorem geo_mul (d k : ℕ) :
    geo d k * (2^d - 1) = 2^(d*k) - 1 := by
  induction k with
  | zero => simp [geo]
  | succ k ih =>
    rw [geo, Nat.add_mul, one_mul, Nat.mul_assoc, ih, Nat.mul_sub_left_distrib,
      mul_one, Nat.mul_succ, Nat.pow_add, Nat.mul_comm (2^(d*k))]
    have h := Nat.two_pow_pos d
    have hg := Nat.mul_le_mul_left (2^d) (Nat.two_pow_pos (d*k))
    change 2^d * 1 ≤ _ at hg
    rw [mul_one] at hg
    omega

theorem geo_bit (d k x : ℕ) (hd : 0 < d) :
    (geo d k).testBit x = true ↔ d ∣ x ∧ x < d*k := by
  induction k generalizing x with
  | zero => simp [geo]
  | succ k ih =>
    rw [geo, Nat.testBit_two_pow_mul_add _ (Nat.one_lt_two_pow (by omega)), Nat.mul_succ]
    split
    · rw [Nat.testBit_one_eq_true_iff_self_eq_zero]
      constructor
      · rintro rfl
        exact ⟨dvd_zero _, by omega⟩
      · exact fun h => Nat.eq_zero_of_dvd_of_lt h.1 (by omega)
    · rw [ih, Nat.dvd_sub_iff_left (by omega) (dvd_refl d)]
      have : x - d < d*k ↔ x < d*k+d := by omega
      rw [this]

theorem row_bit (b d x : ℕ) (hd : 0 < d) (hx : x ≤ b) :
    (((1 <<< (d * (b / d + 1))) - 1) / ((1 <<< d) - 1) : ℕ).testBit x = true ↔ d ∣ x := by
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, one_mul, one_mul,
    Nat.div_eq_of_eq_mul_left (by have := Nat.one_lt_two_pow (n := d) (by omega); omega)
      (geo_mul d (b / d + 1)).symm, geo_bit d _ _ hd]
  have : x < d * (b / d + 1) := by
    rw [Nat.mul_succ]
    have := Nat.div_add_mod b d
    have := Nat.mod_lt b hd
    omega
  simp [this]

theorem tree_bit (f : ℕ → ℕ) (k a x : ℕ) :
    (tree f k a).testBit x = true ↔
      ∃ d, a ≤ d ∧ d < a + 2^k ∧ (f d).testBit x = true := by
  induction k generalizing a with
  | zero =>
    rw [tree, pow_zero]
    exact ⟨fun h => ⟨a, le_rfl, by omega, h⟩, by
      rintro ⟨d,h1,h2,h⟩
      rwa [show a = d by omega]⟩
  | succ k ih =>
    rw [tree, Nat.testBit_or, Bool.or_eq_true, ih, ih, pow_succ]
    constructor
    · rintro (⟨d,h1,h2,h⟩ | ⟨d,h1,h2,h⟩) <;> exact ⟨d,by omega,by omega,h⟩
    · rintro ⟨d,h1,h2,h⟩
      by_cases hl : d < a + 2^k
      · exact Or.inl ⟨d,h1,hl,h⟩
      · exact Or.inr ⟨d,by omega,by omega,h⟩

theorem skip (d : ℕ) (hd : d.Prime) (hb : d ≤ 8192) :
    ((small >>> d) &&& 1) = 0 := by
  rw [Nat.and_one_is_mod]
  by_contra hn
  have h : (small >>> d).testBit 0 = true :=
    Nat.mod_two_eq_one_iff_testBit_zero.mp (by omega)
  rw [Nat.testBit_shiftRight, Nat.add_zero, small, tree_bit] at h
  obtain ⟨a,ha,_,h⟩ := h
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, row_bit 8192 a _ (by omega) (by omega)] at h
  exact Nat.not_prime_of_dvd_of_lt ((Nat.dvd_sub_iff_left h.1 (dvd_mul_left a 2)).mp h.2)
    ha (by omega) hd

theorem sieve_bit (s : ℕ → ℕ) (k x : ℕ) (hx : x ≤ 331814) :
    (sieve s k).testBit x = true ↔
      ∃ d, 2 ≤ d ∧ d < 2 + 2^k ∧ ((small >>> d) &&& 1) = 0 ∧
        s d ≤ x ∧ d ∣ x - s d := by
  rw [sieve, tree_bit]
  apply exists_congr
  intro d
  apply and_congr_right
  intro hd
  apply and_congr_right
  intro _
  by_cases h : ((small >>> d) &&& 1) = 0
  · rw [ite_eq_left h, row, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
      row_bit 331814 d _ (by omega) (by omega), and_iff_right h]
  · simp only [h, ↓reduceIte, Nat.zero_testBit, Bool.false_eq_true, false_and]

theorem min_bound {x b : ℕ} (hx : 2 ≤ x) (hc : ¬ x.Prime) (hb : x < b*b) :
    x.minFac < b ∧ 2*x.minFac ≤ x := by
  have h := Nat.minFac_sq_le_self (by omega : 0 < x) hc
  rw [sq] at h
  have hd := (Nat.minFac_prime (by omega : x ≠ 1)).two_le
  exact ⟨Nat.mul_self_lt_mul_self_iff.mp (lt_of_le_of_lt h hb),
    le_trans (Nat.mul_le_mul_right _ hd) h⟩

theorem basic_sieve (x : ℕ) (hl : 5 ≤ x) (hu : x ≤ 331776) :
    (sieve (fun d => 2*d) 10).testBit x = true ↔ ¬ x.Prime := by
  rw [sieve_bit _ _ _ (by omega)]
  constructor
  · rintro ⟨d,hd,_,_,h1,h2⟩
    exact Nat.not_prime_of_dvd_of_lt
      ((Nat.dvd_sub_iff_left h1 (dvd_mul_left d 2)).mp h2) hd (by omega)
  · intro hn
    have ⟨hb,hs⟩ := min_bound (by omega) hn (by omega : x < 1024*1024)
    have hp := Nat.minFac_prime (by omega : x ≠ 1)
    exact ⟨x.minFac,hp.two_le,by omega,skip _ hp (by omega),hs,
      (Nat.dvd_sub_iff_left hs (dvd_mul_left x.minFac 2)).mpr (Nat.minFac_dvd x)⟩

theorem shift_dvd (x d : ℕ) (hx : x ≤ 25030156) :
    (25030156 % d ≤ x ∧ d ∣ x - 25030156 % d) ↔ d ∣ 25030156 - x := by
  rw [← Nat.modEq_iff_dvd' hx]
  constructor
  · rintro ⟨h,h'⟩
    have he : 25030156 % d % d = x % d := (Nat.modEq_iff_dvd' h).mpr h'
    rw [Nat.mod_mod] at he
    exact he.symm
  · intro he
    change x % d = 25030156 % d at he
    rw [← he]
    exact ⟨Nat.mod_le _ _, Nat.dvd_sub_mod _⟩

theorem upper_sieve (x : ℕ) (hu : x ≤ 331814) :
    (sieve (fun d => 25030156 % d) 13).testBit x = true ↔ ¬ (25030156-x).Prime := by
  rw [sieve_bit _ _ _ hu]
  constructor
  · rintro ⟨d,hd,hb,_,h⟩
    exact Nat.not_prime_of_dvd_of_lt ((shift_dvd x d (by omega)).mp h) hd (by omega)
  · intro hn
    have ⟨hb,_⟩ := min_bound (by omega) hn (by omega : 25030156-x < 8192*8192)
    have hp := Nat.minFac_prime (by omega : 25030156-x ≠ 1)
    exact ⟨_,hp.two_le,by omega,skip _ hp (by omega),
      (shift_dvd x _ (by omega)).mpr (Nat.minFac_dvd _)⟩

theorem bits (b x : ℕ) :
    (((1 <<< b) - 1) : ℕ).testBit x = decide (x < b) := by
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]

theorem pbit (x : ℕ) :
    pmask.testBit x = true ↔ 5 ≤ x ∧ x ≤ 331776 ∧ x.Prime := by
  rw [pmask, Nat.testBit_and, Bool.and_eq_true, Nat.testBit_xor, bits,
    show 31 = ((1 <<< 5) - 1 : ℕ) by rfl, bits, Nat.testBit_xor, bits]
  by_cases hl : x < 5
  · simp only [hl, show x < 331777 by omega, decide_true, Bool.xor_self,
      Bool.false_eq_true, false_and, show ¬5 ≤ x by omega]
  by_cases hu : x < 331777
  · have hs := basic_sieve x (by omega) (by omega)
    simp only [hl, hu, decide_false, decide_true, show 5 ≤ x by omega, show x ≤ 331776 by omega,
      Bool.xor_false, Bool.xor_true, true_and, Bool.not_eq_true']
    simpa only [Bool.not_eq_true] using (not_congr hs).trans not_not
  · simp only [hl, hu, decide_false, Bool.xor_self, Bool.false_eq_true, false_and,
      show ¬x ≤ 331776 by omega, and_false]

theorem qbit (x : ℕ) (hx : x ≤ 331814) :
    qmask.testBit x = true ↔ (25030156-x).Prime := by
  rw [qmask, Nat.testBit_xor, bits, decide_eq_true (by omega : x < 331815),
    Bool.xor_true, Bool.not_eq_true']
  simpa only [Bool.not_eq_true] using (not_congr (upper_sieve x hx)).trans not_not

def parity (n : ℕ) := decide (n % 2 = 1)

theorem parity_add (a b : ℕ) :
    parity (a + b) = (parity a ^^ parity b) := by
  unfold parity
  by_cases ha : a % 2 = 1 <;> by_cases hb : b % 2 = 1 <;>
    simp only [ha, hb, decide_true, decide_false] <;>
    first | exact decide_eq_true (by omega) | exact decide_eq_false (by omega)

def hit (p j : ℕ) : Bool :=
  pmask.testBit p && qmask.testBit (2*j+p)

theorem accum_bit (p k : ℕ) :
    (accum qmask k).testBit p =
      parity (∑ j ∈ range k, if hit p j then 1 else 0) := by
  induction k with
  | zero => simp [accum, parity]
  | succ k ih =>
    rw [accum, Nat.testBit_xor, ih, Nat.testBit_and, Nat.testBit_shiftRight,
      sum_range_succ, parity_add]
    change (_ ^^ hit p k) = _
    cases hit p k <;> rfl

def total (p : ℕ) := ∑ j ∈ range 20, if hit p j then 1 else 0

theorem collapse_bit (x k : ℕ) :
    (collapse (accum qmask 20) k).testBit x =
      parity (∑ i ∈ range (2^k), total (256*i+x)) := by
  induction k generalizing x with
  | zero =>
    rw [collapse, pow_zero, sum_range_one, Nat.mul_zero, zero_add]
    exact accum_bit _ _
  | succ k ih =>
    rw [collapse, Nat.testBit_xor, Nat.testBit_shiftRight, ih, ih, pow_succ, Nat.mul_two,
      sum_range_add, parity_add]
    simp only [Nat.mul_add, Nat.add_left_comm, Nat.add_comm]

def grid (c : ℕ) := ((range 2048) ×ˢ (range 20)).filter
    (fun u => hit (256*u.1+(2*c+1)) u.2 = true)

theorem ans_bit (c : ℕ) (hc : c < 128) :
    ans.testBit (2*c+1) = true ↔ (grid c).card % 2 = 1 := by
  rw [ans, Nat.testBit_and, bits, decide_eq_true (by omega : 2*c+1 < 256),
    Bool.and_true, collapse_bit, parity, decide_eq_true_eq, grid, card_eq_sum_ones,
    sum_filter, sum_product]
  rfl

theorem grid_mem (c a j : ℕ) :
    (a,j) ∈ grid c ↔
      a < 2048 ∧ j < 20 ∧
      5 ≤ 256*a+(2*c+1) ∧ 256*a+(2*c+1) ≤ 331776 ∧
      Nat.Prime (256*a+(2*c+1)) ∧ Nat.Prime (25030156-(2*j+(256*a+(2*c+1)))) := by
  simp only [grid, mem_filter, mem_product, mem_range, hit, Bool.and_eq_true, pbit]
  constructor
  · rintro ⟨⟨ha,hj⟩,⟨hl,hu,hp⟩,hq⟩
    exact ⟨ha,hj,hl,hu,hp,(qbit _ (by omega)).mp hq⟩
  · rintro ⟨ha,hj,hl,hu,hp,hq⟩
    exact ⟨⟨ha,hj⟩,⟨hl,hu,hp⟩,(qbit _ (by omega)).mpr hq⟩

def offers (c b : ℕ) :=
  ((((Icc 5 331776).filter Nat.Prime).product
    ((Icc 3 25030166).filter Nat.Prime)).filter
      (fun e => e.1/2 % 128 = c ∧ e.1+e.2 ≤ b))

theorem prod_mem (S T : Finset ℕ) (p q : ℕ) : (p,q) ∈ S.product T ↔ p ∈ S ∧ q ∈ T := mem_product

theorem offers_mem (c b p q : ℕ) :
    (p,q) ∈ offers c b ↔
    ((5 ≤ p ∧ p ≤ 331776) ∧ p.Prime) ∧ ((3 ≤ q ∧ q ≤ 25030166) ∧ q.Prime) ∧
      p/2 % 128 = c ∧ p+q ≤ b := by
  simp only [offers, mem_filter, prod_mem, mem_Icc, and_assoc]

def delta (c : ℕ) := offers c 25030156 \ offers c 25030116

theorem delta_mem (c p q : ℕ) :
    (p,q) ∈ delta c ↔
    (5 ≤ p ∧ p ≤ 331776) ∧ p.Prime ∧ (3 ≤ q ∧ q ≤ 25030166) ∧ q.Prime ∧
    p/2 % 128 = c ∧ p+q ≤ 25030156 ∧ 25030116 < p+q := by
  rw [delta, mem_sdiff, offers_mem, offers_mem]
  constructor
  · rintro ⟨⟨⟨hp,h1⟩,⟨hq,h2⟩,h3,h4⟩,hn⟩
    exact ⟨hp,h1,hq,h2,h3,h4,lt_of_not_ge (fun h => hn ⟨⟨hp,h1⟩,⟨hq,h2⟩,h3,h⟩)⟩
  · rintro ⟨hp,h1,hq,h2,h3,h4,h5⟩
    exact ⟨⟨⟨hp,h1⟩,⟨hq,h2⟩,h3,h4⟩,fun h => (not_le.mpr h5) h.2.2.2⟩

theorem count (c : ℕ) (hc : c < 128) :
    (grid c).card = (delta c).card := by
  have gm := grid_mem c
  have dm := delta_mem c
  generalize grid c = G at gm ⊢
  generalize delta c = D at dm ⊢
  apply card_bij (fun u _ => (256*u.1+(2*c+1), 25030156-(2*u.2+(256*u.1+(2*c+1)))))
  · rintro ⟨a,j⟩ hu
    obtain ⟨ha,hj,hl,hh,hp,hq⟩ := (gm a j).mp hu
    dsimp only
    rw [dm]
    exact ⟨⟨hl,hh⟩,hp,⟨by omega,by omega⟩,hq,by omega,by omega,by omega⟩
  · rintro ⟨a,j⟩ hu ⟨b,l⟩ hv he
    rw [gm] at hu hv
    simp only [Prod.mk.injEq] at he ⊢
    constructor <;> omega
  · rintro ⟨p,q⟩ hv
    obtain ⟨h1,hp,h2,hq,hc',hs,hl⟩ := (dm p q).mp hv
    have op := hp.eq_two_or_odd
    have oq := hq.eq_two_or_odd
    have e1 : 256*(p/256)+(2*c+1) = p := by omega
    have e2 : 25030156-(2*((25030156-(p+q))/2)+p) = q := by omega
    refine ⟨(p/256,(25030156-(p+q))/2),?_,?_⟩
    · rw [gm, e1, e2]
      exact ⟨by omega,by omega,h1.1,h1.2,hp,hq⟩
    · simp only [e1,e2]

theorem changed (c : ℕ) (hc : c < 128) :
    (offers c 25030116).card % 2 ≠ (offers c 25030156).card % 2 ↔
      ans.testBit (2*c+1) = true := by
  rw [ans_bit c hc, count c hc]
  have h : offers c 25030116 ⊆ offers c 25030156 := by
    have l := offers_mem c 25030116
    have r := offers_mem c 25030156
    generalize offers c 25030116 = A at l ⊢
    generalize offers c 25030156 = B at r ⊢
    rintro ⟨p,q⟩ he
    rw [l] at he
    rw [r]
    exact ⟨he.1, he.2.1, he.2.2.1, by omega⟩
  have hd : (delta c).card + (offers c 25030116).card = (offers c 25030156).card :=
    card_sdiff_add_card_eq_card h
  omega

def score (x : ℕ) : ℕ → ℕ → ℕ
  | 0, a => if x.testBit (2*a+1) then 1 else 0
  | k+1, a => score x k a + score x k (a + 2^k)

theorem score_sum (x k a : ℕ) :
    (∑ i ∈ range (2^k), if x.testBit (2*(a+i)+1) then 1 else 0) = score x k a := by
  induction k generalizing a with
  | zero => simp only [pow_zero, sum_range_one, Nat.add_zero, score]
  | succ k ih =>
    rw [score, pow_succ, Nat.mul_two, sum_range_add, ih, ← ih (a + 2^k)]
    simp only [Nat.add_assoc]

theorem score_eq (x : ℕ) :
    ((range 128).filter fun c => x.testBit (2*c+1) = true).card = score x 7 0 := by
  rw [card_eq_sum_ones, sum_filter]
  simpa only [Nat.zero_add, show (2:ℕ)^7 = 128 by rfl] using score_sum x 7 0

theorem compute : ans = 58122201909104660727598264945378484872108094308974028814779035875101993074696 := by rfl

theorem distance :
    ((range 128).filter fun c =>
      (offers c 25030116).card % 2 ≠ (offers c 25030156).card % 2).card = 30 := by
  have he := filter_congr (s := range 128)
    (p := fun c => (offers c 25030116).card % 2 ≠ (offers c 25030156).card % 2)
    (q := fun c => ans.testBit (2*c+1) = true)
    (fun c hc => changed c (mem_range.mp hc))
  rw [he, score_eq, compute]
  rfl

def diff (P Q : Finset ℕ) (m b d : ℕ) :=
  ((range m).filter (fun c =>
    ((P.product Q).filter (fun e => e.1/2 % m = c ∧ e.1+e.2 ≤ b)).card % 2 ≠
    ((P.product Q).filter (fun e => e.1/2 % m = c ∧ e.1+e.2 ≤ d)).card % 2)).card

theorem spec (P Q : Finset ℕ) (m b d : ℕ)
    (hp : P = (Icc 5 331776).filter Nat.Prime)
    (hq : Q = (Icc 3 25030166).filter Nat.Prime)
    (hm : m = 128) (hb : b = 25030116) (hd : d = 25030156) :
    ¬ m ≤ 4 * diff P Q m b d := by
  have he : diff P Q m b d = 30 := by
    rw [hp, hq, hm, hb, hd]
    exact distance
  rw [he, hm]
  omega

end Distance

open Distance

theorem Conjectures.Cuts.Refute6f1e7eb6952eab94012bf92f : ¬ (by
  classical
  exact
    ∀ k : ℕ, 20 ≤ k →
      let N : ℕ := 2 ^ k
      ∀ n : ℕ, N ≤ n → n < 2*N → Even n →
        let P := (Finset.Icc 5 (k^4)).filter Nat.Prime
        let Q := (Finset.Icc 3 (n+2*k)).filter Nat.Prime
        let m := 8*2^(Nat.log 2 k)
        let code := fun t j : ℕ => (((P.product Q).filter (fun e =>
          e.1/2 % m = j ∧ e.1+e.2 ≤ n-2+2*t)).card % 2)
        ∀ i < k, ∀ j ∈ Finset.Icc (i+1) k,
          m ≤ 4*((Finset.range m).filter (fun c => code i c ≠ code j c)).card) := by
  intro h
  suffices ∀ k n : ℕ, 20 ≤ k → 2^k ≤ n → n < 2*2^k → Even n →
      k^4 = 331776 → n+2*k = 25030166 → 8*2^(Nat.log 2 k) = 128 →
      n-2+2*0 = 25030116 → n-2+2*20 = 25030156 → False by
    exact this 24 25030118 (by omega) (by change 16777216 ≤ _; omega)
      (by change _ < 33554432; omega) ⟨12515059,rfl⟩ rfl rfl rfl rfl rfl
  intro k n hk hn hn' he hp hq hm hb hd
  have ht := h k hk n hn hn' he 0 (by omega) 20
    (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)
  exact spec ((Finset.Icc 5 (k^4)).filter Nat.Prime)
    ((Finset.Icc 3 (n+2*k)).filter Nat.Prime)
    (8*2^(Nat.log 2 k)) (n-2+2*0) (n-2+2*20)
    (congrArg (fun x => (Finset.Icc 5 x).filter Nat.Prime) hp)
    (congrArg (fun x => (Finset.Icc 3 x).filter Nat.Prime) hq)
    hm hb hd ht
