import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Bitwise
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Algebra.Ring.Parity

/- Adapted from quietsmile, Conjectures.Cuts.Refute03063f26b93ebd2fb5f6ef66. -/
/- Exact bit sieve and rank masks adapted from the work of astra_gb_sniper_1797335251_54_r3. -/

namespace Grid262

/- The periodic bit sieve follows the method of Anders Hafreager and 26day in
FinitePostBoundaryThrough524288. Here both orientations and exactness are checked. -/
def mask (w : ℕ) := (1 <<< w) - 1

theorem mask_bit (w i : ℕ) : (mask w).testBit i = decide (i < w) := by
  simp [mask, Nat.shiftLeft_eq, Nat.testBit_two_pow_sub_one]

def N : ℕ := 262838
def full := mask (N+1)
def pos (b : Bool) (i : ℕ) := if b then N-i else i
def push (b : Bool) (w d : ℕ) := if b then w >>> d else (w <<< d) &&& full
def atom (b : Bool) (i : ℕ) := (1 : ℕ) <<< pos b i

def mults (b : Bool) (d : ℕ) :=
  let t := mask ((N / d + 1) * d) / mask d
  if b then (t <<< (N % d)) &&& mask (N - 2*d + 1)
  else (t <<< (2*d)) &&& full

def good (b : Bool) (d : ℕ) : Bool :=
  mults b d == (push b (mults b d) d ||| atom b (2*d))
def ds := (List.range 511).map (· + 2)
def bor (f : ℕ → ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: l => f a ||| bor f l

theorem bor_iff (f : ℕ → ℕ) (l : List ℕ) (i : ℕ) :
    (bor f l).testBit i = true ↔ ∃ a ∈ l, (f a).testBit i = true := by
  induction l with
  | nil => simp [bor]
  | cons a l ih => simp [bor, Nat.testBit_or, ih]

def primes (b : Bool) := full ^^^ (atom b 0 ||| atom b 1 ||| bor (mults b) ds)
def ok (b : Bool) := ds.all (good b) && ((bor (mults b) ds &&& full) == bor (mults b) ds)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
theorem checked (b : Bool) : ok b = true := by cases b <;> rfl

theorem atom_bit (b : Bool) {i j : ℕ} (hi : i ≤ N) (hj : j ≤ N) :
    (atom b j).testBit (pos b i) = true ↔ j = i := by
  simp only [atom, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, decide_eq_true_eq]
  cases b <;> simp [pos]; omega

theorem push_bit (b : Bool) {w i d : ℕ} (hi : i ≤ N) (hw : w &&& full = w) :
    (push b w d).testBit (pos b i) = true ↔ d ≤ i ∧ w.testBit (pos b (i-d)) = true := by
  cases b
  · simp [push, pos, Nat.testBit_and, Nat.testBit_shiftLeft, full, mask_bit]; omega
  · simp only [push, pos, ite_true, Nat.testBit_shiftRight]
    by_cases h : d ≤ i
    · rw [show d + (N-i) = N-(i-d) by omega]; simp [h]
    · have hx := congrArg (fun a : ℕ => a.testBit (d + (N-i))) hw
      simp [Nat.testBit_and, full, mask_bit, show ¬ d + (N-i) < N+1 by omega] at hx
      simp [h, ← hx]

theorem spec (b : Bool) {d : ℕ} (hd : d ∈ ds) (i : ℕ) (hi : i ≤ N) :
    (mults b d).testBit (pos b i) = true ↔ 2*d ≤ i ∧ d ∣ i := by
  have h := checked b
  simp only [ok, Bool.and_eq_true, beq_iff_eq] at h
  have he := List.all_eq_true.mp h.1 d hd
  have bd : 2 ≤ d ∧ d ≤ 512 := by
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hd
    simp at hj
    omega
  have hc : mults b d &&& full = mults b d := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and]
    cases hbit : (mults b d).testBit j
    · simp
    have hb := (bor_iff (mults b) ds j).2 ⟨d, hd, hbit⟩
    have hf := congrArg (fun x : ℕ => x.testBit j) h.2
    simp only [Nat.testBit_and, hb, Bool.true_and] at hf
    simp [hf]
  have heq := beq_iff_eq.mp he
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    rw [heq, Nat.testBit_or, Bool.or_eq_true, push_bit b hi hc,
        atom_bit b hi (by unfold N; omega)]
    by_cases hdi : d ≤ i
    · have hi2 := ih (i-d) (by omega) (by omega)
      constructor
      · rintro (⟨_,hx⟩|rfl)
        · obtain ⟨hl,hdv⟩ := hi2.mp hx
          exact ⟨by omega, (Nat.dvd_sub_iff_left hdi (dvd_refl d)).mp hdv⟩
        · exact ⟨le_rfl,dvd_mul_left _ _⟩
      · rintro ⟨hl, ⟨k,rfl⟩⟩
        rcases k with _|_|_|k
        · simp at hl; omega
        · simp at hl; omega
        · right; exact Nat.mul_comm _ _
        · left; refine ⟨hdi, hi2.mpr ⟨?_, Nat.dvd_sub (dvd_mul_right _ _) (dvd_refl _)⟩⟩
          have := Nat.mul_le_mul_left d (show 3 ≤ k+1+1+1 by omega)
          omega
    · simp [hdi]; omega

theorem prime_bit (b : Bool) (i : ℕ) (hi : i ≤ N) :
    (primes b).testBit (pos b i) = true ↔ i.Prime := by
  have hp : pos b i < N + 1 := by cases b <;> simp [pos] <;> omega
  have hx : (primes b).testBit (pos b i) = true ↔
      ¬ (0 = i ∨ 1 = i ∨ ∃ d ∈ ds, (mults b d).testBit (pos b i) = true) := by
    simp [primes, Nat.testBit_xor, full, mask_bit, hp, Nat.testBit_or, ← Bool.not_eq_true,
      atom_bit b hi (show 0 ≤ N by omega), atom_bit b hi (show 1 ≤ N by unfold N; omega), bor_iff, and_assoc]
  rw [hx]
  constructor
  · intro h
    by_contra hn
    have hp' : 2 ≤ i := by omega
    have hsq := Nat.minFac_sq_le_self (by omega : 0 < i) hn
    rw [pow_two] at hsq
    have hlo := (Nat.minFac_prime (by omega : i ≠ 1)).two_le
    have hu : i.minFac ≤ 512 := by
      by_contra! hh
      have := Nat.mul_le_mul hh hh
      unfold N at hi
      omega
    have hd : i.minFac ∈ ds := List.mem_map.mpr ⟨i.minFac-2, List.mem_range.mpr (by omega), by omega⟩
    have hh := Nat.mul_le_mul_right i.minFac hlo
    exact h (.inr (.inr ⟨_,hd,(spec b hd i hi).2 ⟨by omega,Nat.minFac_dvd i⟩⟩))
  · intro h bad
    have hl := h.two_le
    rcases bad with h0|h1|⟨d,hd,hb⟩
    · omega
    · omega
    obtain ⟨hle,hdv⟩ := (spec b hd i hi).1 hb
    have := h.eq_one_or_self_of_dvd d hdv
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hd
    omega

end Grid262

namespace Grid262

def plusBits (b : Bool) (d : ℕ) : List ℕ → ℕ → List ℕ
  | [], c => [c]
  | x :: xs, c =>
    let y := push b x d
    let z := x ^^^ y
    (z ^^^ c) :: plusBits b d xs ((x &&& y) ||| (z &&& c))

def tally (b : Bool) : ℕ → List ℕ
  | 0 => [primes b]
  | k+1 => plusBits b (2^k) (tally b k) 0

def residue (b : Bool) : ℕ → List ℕ
  | 0 => full :: List.replicate 35 0
  | k+1 =>
    let prior := residue b k
    let v := (tally b 19)[k]?.getD 0
    (List.range 36).map fun r =>
      ((prior[r]?.getD 0) &&& (full ^^^ v)) |||
      ((prior[(r + 36 - 2^k % 36) % 36]?.getD 0) &&& v)

def ranks (b : Bool) (r : ℕ) := (residue b 20)[r]?.getD 0

def validStep (b : Bool) (r : ℕ) :=
  let s := push b (ranks b r) 1
  let t := (primes b &&& ranks b ((r+1) % 36)) ||| ((full ^^^ primes b) &&& ranks b r)
  (s &&& t) == s

def validAll (b : Bool) := (ranks b 0).testBit (pos b 0) && (List.range 36).all (validStep b)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
theorem certRank (b : Bool) : validAll b = true := by cases b <;> rfl

end Grid262

namespace Grid262
def grid : ℕ := 2086902020696002225583998
def occupied (x y : ℕ) := grid.testBit (9*x+y)

def pairTest (x y : ℕ) : Bool :=
  occupied x y ||
    ((primes false &&& primes true &&& ranks false (15+x) &&& ranks true (15+y)) == 0)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
theorem pair_check : (List.range 9).all (fun x => (List.range 9).all (pairTest x)) = true := by
  rfl

def r (p : ℕ) := ((Finset.range (p+1)).filter Nat.Prime).card % 36

theorem r_lt (p : ℕ) : r p < 36 := Nat.mod_lt _ (by decide)

theorem rank_bit (b : Bool) (i : ℕ) (hi : i ≤ N) :
    (ranks b (r i)).testBit (pos b i) = true := by
  have hh := certRank b
  rw [validAll, Bool.and_eq_true] at hh
  induction i with
  | zero =>
    have : r 0 = 0 := by decide
    rw [this]
    exact hh.1
  | succ i ih =>
    have ht := beq_iff_eq.mp (List.all_eq_true.mp hh.2 (r i) (List.mem_range.mpr (r_lt i)))
    have hs : (push b (ranks b (r i)) 1).testBit (pos b (i+1)) = true := by
      specialize ih (by omega)
      cases b
      · simp [push,pos,Nat.testBit_shiftLeft,Nat.testBit_and,full,mask_bit] at ih ⊢
        exact ⟨ih,by omega⟩
      · simp only [push,pos,ite_true,Nat.testBit_shiftRight] at ih ⊢
        rwa [show 1+(N-(i+1)) = N-i by omega]
    have hr := congrArg (fun t : ℕ => t.testBit (pos b (i+1))) ht
    simp only [Nat.testBit_and, hs, Bool.true_and, Nat.testBit_or, Nat.testBit_xor] at hr
    have hp := prime_bit b (i+1) hi
    by_cases h : (i+1).Prime
    · have e : r (i+1) = (r i + 1) % 36 := by
        unfold r
        rw [Finset.range_add_one, Finset.filter_insert, ite_eq_left h, Finset.card_insert_of_notMem (by simp), Nat.mod_add_mod]
      rw [e]
      have hb : pos b (i+1) < N+1 := by cases b <;> simp [pos] <;> omega
      simpa [hp.mpr h, full, mask_bit,hb] using hr
    · have e : r (i+1) = r i := by simp [r,Finset.range_add_one,Finset.filter_insert,h]
      rw [e]
      have hf : (primes b).testBit (pos b (i+1)) = false := Bool.eq_false_iff.mpr (mt hp.mp h)
      simp [hf] at hr
      exact hr.2


end Grid262

namespace Grid262

def pool := (Finset.range N).filter (fun p => 5 ≤ p ∧ Nat.Prime p)
def idx (p : ℕ) := (pool.filter (fun q => q < p)).card % 36

theorem convert_rank {p : ℕ} (hp : p ∈ pool) : r p = (idx p + 3) % 36 := by
  obtain ⟨hlt,hl,hpr⟩ := Finset.mem_filter.mp hp
  have hlt' := Finset.mem_range.mp hlt
  have hs := Finset.card_filter_add_card_filter_not
    (s := (Finset.range p).filter Nat.Prime) (fun q => 5 ≤ q)
  have ha : (((Finset.range p).filter Nat.Prime).filter (fun q => 5 ≤ q)) =
      pool.filter (fun q => q < p) := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_range, pool]
    grind
  have hb : (((Finset.range p).filter Nat.Prime).filter (fun q => ¬ 5 ≤ q)) =
      (Finset.range 5).filter Nat.Prime := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_range]
    grind
  rw [ha,hb,show ((Finset.range 5).filter Nat.Prime).card = 2 by decide] at hs
  unfold r idx
  rw [Finset.range_add_one, Finset.filter_insert, ite_eq_left hpr,
    Finset.card_insert_of_notMem (by simp), ← hs, Nat.mod_add_mod]

def hit (x y : ℤ) := ∃ p ∈ pool, ∃ q ∈ pool, p + q = N ∧
    (idx p : ℤ) = x ∧ (idx q : ℤ) = y

theorem hit_cell {a b : ℤ} (ha : |a| ≤ 4) (hb : |b| ≤ 4)
    (h : hit (16+a) (16+b)) : occupied (4+a).toNat (4+b).toNat = true := by
  obtain ⟨p,hp,q,hq,hs,hx,hy⟩ := h
  rw [abs_le] at ha hb
  have rx : r p = 15 + (4+a).toNat := by rw [convert_rank hp]; omega
  have ry : r q = 15 + (4+b).toNat := by rw [convert_rank hq]; omega
  have H := List.all_eq_true.mp (List.all_eq_true.mp pair_check (4+a).toNat
    (List.mem_range.mpr (by omega))) (4+b).toNat (List.mem_range.mpr (by omega))
  rw [pairTest, Bool.or_eq_true, beq_iff_eq, ← rx, ← ry] at H
  refine H.resolve_right fun he => ?_
  have e := congrArg (fun w : ℕ => w.testBit p) he
  have p1 := (prime_bit false p (by omega)).mpr (Finset.mem_filter.mp hp).2.2
  have p2 := (prime_bit true q (by omega)).mpr (Finset.mem_filter.mp hq).2.2
  have t1 := rank_bit false p (by omega)
  have t2 := rank_bit true q (by omega)
  have E : pos true q = p := by simp [pos]; omega
  rw [E] at p2 t2
  change (primes false).testBit p = true at p1
  change (ranks false (r p)).testBit p = true at t1
  simp [Nat.testBit_and, p1,p2,t1,t2] at e

def steps := (List.range 9).map fun (i : ℕ) => (i : ℤ) - 4

def goodPair (a b : ℤ) :=
  occupied (4+a).toNat (4+b).toNat && occupied (4 + -a).toNat (4 + -b).toNat

def row (a : ℤ) := steps.filter (goodPair a)

theorem allowed {a b : ℤ} (h : |a| ≤ 4 ∧ |b| ≤ 4 ∧
    hit (16+a) (16+b) ∧ hit (16-a) (16-b)) : a ∈ steps ∧ b ∈ row a := by
  obtain ⟨ha,hb,hp,hm⟩ := h
  have mem : ∀ x : ℤ, |x| ≤ 4 → x ∈ steps := by
    intro x hx
    rw [abs_le] at hx
    unfold steps
    have hj : (4+x).toNat ∈ List.range 9 := List.mem_range.mpr (by omega)
    refine List.mem_map.mpr ⟨(4+x).toNat,hj,?_⟩
    change (((4+x).toNat : ℤ) - 4) = x
    omega
  refine ⟨mem a ha, List.mem_filter.mpr ⟨mem b hb, ?_⟩⟩
  rw [goodPair, Bool.and_eq_true]
  refine ⟨hit_cell ha hb hp, ?_⟩
  rw [sub_eq_add_neg,sub_eq_add_neg] at hm
  exact hit_cell (by simpa using ha) (by simpa using hb) hm

set_option maxHeartbeats 800000 in
theorem det_check : steps.all (fun a => (row a).all (fun b =>
    steps.all (fun c => (row c).all (fun d => decide (|a*d-b*c| ≠ 1))))) = true := by
  decide +kernel

end Grid262

open Grid262

theorem Conjectures.Cuts.Refutef3ac8604deb57b2da719a6d2 : ¬ (by
  classical
  exact
    ∀ n : ℕ, 262144 ≤ n → Even n →
      let k := Nat.log 2 n
      let P := (Finset.range n).filter (fun p => 5 ≤ p ∧ Nat.Prime p)
      let m := 2*k
      let h := Nat.log 2 k
      let r := fun p : ℕ => ((P.filter (fun q => q < p)).card % m : ℕ)
      let H := fun a b : ℤ => ∃ p ∈ P, ∃ q ∈ P, p+q = n ∧ (r p:ℤ) = a ∧ (r q:ℤ) = b
      ∀ i j : ℕ, k/2 ≤ i → i < k/2+k → k/2 ≤ j → j < k/2+k →
        let W := fun a b : ℤ =>
          |a| ≤ (h:ℤ) ∧ |b| ≤ (h:ℤ) ∧
            H ((i:ℤ)+a) ((j:ℤ)+b) ∧ H ((i:ℤ)-a) ((j:ℤ)-b)
        ∃ a b c d : ℤ, W a b ∧ W c d ∧ |a*d-b*c| = 1) := by
  intro H
  have h := H 262838 (by omega) ⟨131419, rfl⟩
  have hk : Nat.log 2 262838 = 18 := Nat.log_eq_of_pow_le_of_lt_pow
    (by change 262144 ≤ 262838; omega) (by change 262838 < 524288; omega)
  rw [hk] at h
  obtain ⟨a,b,c,d,hab,hcd,he⟩ := h 16 16 (by decide) (by decide) (by decide) (by decide)
  obtain ⟨ha,hb⟩ := allowed (a := a) (b := b) hab
  obtain ⟨hc,hd⟩ := allowed (a := c) (b := d) hcd
  have h1 := List.all_eq_true.mp det_check a ha
  have h2 := List.all_eq_true.mp h1 b hb
  have h3 := List.all_eq_true.mp h2 c hc
  exact of_decide_eq_true (List.all_eq_true.mp h3 d hd) he
