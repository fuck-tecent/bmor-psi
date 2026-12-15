import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Ring.Parity

-- Sieve and rank recurrences adapted from Conjectures.Cuts.Refute03063f26b93ebd2fb5f6ef66
-- Stripe masks adapted from Conjectures.Cuts.Refute83062a31c3b065d72fc71556
/- Exact bit sieve and rank masks adapted from the work of astra_gb_sniper_1797335251_54_r3. -/

namespace LatinFibres

/- The periodic bit sieve follows the method of Anders Hafreager and 26day in
FinitePostBoundaryThrough524288. Here both orientations and exactness are checked. -/
def mask (w : ℕ) := (1 <<< w) - 1

theorem mask_bit (w i : ℕ) : (mask w).testBit i = decide (i < w) := by
  simp [mask, Nat.shiftLeft_eq, Nat.testBit_two_pow_sub_one]

def N : ℕ := 1075708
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
def ds := ((List.range 1036).map (· + 2)).filter fun d =>
  decide (d ≤ 7 ∨ (¬ 2 ∣ d ∧ ¬ 3 ∣ d ∧ ¬ 5 ∣ d ∧ ¬ 7 ∣ d))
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
  | 0 => full :: List.replicate 6 0
  | k+1 =>
    let prior := residue b k
    let v := (tally b 21)[k]?.getD 0
    (List.range 7).map fun r =>
      ((prior[r]?.getD 0) &&& (full ^^^ v)) |||
      ((prior[(r + 7 - 2^k % 7) % 7]?.getD 0) &&& v)

def ranks (b : Bool) (r : ℕ) := (residue b 22)[r]?.getD 0

def validStep (b : Bool) (r : ℕ) :=
  let s := push b (ranks b r) 1
  let t := (primes b &&& ranks b ((r+1) % 7)) ||| ((full ^^^ primes b) &&& ranks b r)
  (s &&& t) == s

def validAll (b : Bool) := (ranks b 0).testBit (pos b 0) && (List.range 7).all (validStep b)

def stripe : ℕ → ℕ
  | 0 => mask 14
  | k+1 =>
    let a := stripe k
    a ||| (a <<< (98 * 2^k))


def bin (k : ℕ) := mask ((N*k + 6)/7) ^^^ mask ((N*(k+1) + 6)/7)
def candidates : List (ℕ × ℕ) := [(1, 5), (1, 6), (4, 6), (6, 4), (6, 5)]
def missing (a b : ℕ) : ℕ × ℕ :=
  ([(0, 2), (3, 1), (0, 3), (1, 5), (0, 2), (1, 4), (4, 4), (1, 0), (0, 6), (4, 5), (3, 4), (3, 4), (0, 0), (0, 0), (1, 0), (0, 1), (3, 4), (1, 5), (2, 1), (0, 0), (6, 0), (1, 2), (2, 1), (2, 0), (0, 4), (2, 3), (4, 4), (1, 6), (2, 6), (4, 3), (5, 4), (1, 6), (1, 1), (1, 1), (0, 0), (1, 1), (1, 6), (0, 4), (0, 3), (1, 2), (1, 2), (3, 2), (5, 2), (4, 4), (0, 2), (2, 3), (0, 0), (0, 0), (0, 6)] : List (ℕ × ℕ))[7*a+b]?.getD (0,0)

def checkCell (a b : ℕ) : Bool :=
  let i := (missing a b).1
  let j := (missing a b).2
  candidates.contains (a,b) ||
    (decide (i < 7 ∧ j < 7) &&
     ((primes false &&& primes true &&& ranks false ((i+3) % 7) &&& ranks true ((j+3) % 7)
       &&& bin ((i+j+a) % 7) &&& (stripe 14 <<< (14*((i+2*j+b) % 7)))) == 0))

def cells := (List.range 7).all fun a => (List.range 7).all (checkCell a)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem certificate :
    (ok false && ok true && validAll false && validAll true && cells) = true := by rfl

theorem checked (b : Bool) : ok b = true := by
  have h := certificate
  simp only [Bool.and_eq_true] at h
  cases b
  · exact h.1.1.1.1
  · exact h.1.1.1.2

theorem certRank (b : Bool) : validAll b = true := by
  have h := certificate
  simp only [Bool.and_eq_true] at h
  cases b
  · exact h.1.1.2
  · exact h.1.2

theorem atom_bit (b : Bool) {i j : ℕ} (hi : i ≤ N) (hj : j ≤ N) :
    (atom b j).testBit (pos b i) = true ↔ j = i := by
  simp only [atom, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, decide_eq_true_eq]
  cases b <;> simp [pos]; omega

theorem push_bit (b : Bool) {w i d : ℕ} (hi : i ≤ N) (hw : w &&& full = w) :
    (push b w d).testBit (pos b i) = true ↔ d ≤ i ∧ w.testBit (pos b (i-d)) = true := by
  cases b
  · simp [push, pos, Nat.testBit_and, Nat.testBit_shiftLeft, full, mask_bit, show i < N+1 by omega]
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
  have bd : 2 ≤ d ∧ d ≤ 1037 := by
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hd).1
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
      atom_bit b hi (show 0 ≤ N by decide), atom_bit b hi (show 1 ≤ N by decide), bor_iff, and_assoc]
  rw [hx]
  constructor
  · intro h
    by_contra hn
    have hp' : 2 ≤ i := by omega
    have hsq := Nat.minFac_sq_le_self (by omega : 0 < i) hn
    rw [pow_two] at hsq
    have hlo := (Nat.minFac_prime (by omega : i ≠ 1)).two_le
    have hu : i.minFac ≤ 1037 := by
      by_contra! hh
      have := Nat.mul_le_mul hh hh
      unfold N at hi
      omega
    have hd : i.minFac ∈ ds := by
      apply List.mem_filter.mpr
      refine ⟨List.mem_map.mpr ⟨i.minFac-2, List.mem_range.mpr (by omega), by omega⟩, ?_⟩
      apply decide_eq_true
      by_cases hb : i.minFac ≤ 7
      · exact Or.inl hb
      have hn : ∀ d, 2 ≤ d → d ≤ 7 → ¬ d ∣ i.minFac := by
        intro d h1 h2 h3
        have := (Nat.minFac_prime (by omega : i ≠ 1)).eq_one_or_self_of_dvd d h3
        omega
      exact Or.inr ⟨hn 2 (by omega) (by omega), hn 3 (by omega) (by omega),
        hn 5 (by omega) (by omega), hn 7 (by omega) (by omega)⟩
    have hh := Nat.mul_le_mul_right i.minFac hlo
    exact h (.inr (.inr ⟨_,hd,(spec b hd i hi).2 ⟨by omega,Nat.minFac_dvd i⟩⟩))
  · intro h bad
    have hl := h.two_le
    rcases bad with h0|h1|⟨d,hd,hb⟩
    · omega
    · omega
    obtain ⟨hle,hdv⟩ := (spec b hd i hi).1 hb
    have := h.eq_one_or_self_of_dvd d hdv
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hd).1
    omega

def r (p : ℕ) := ((Finset.range (p+1)).filter Nat.Prime).card % 7

theorem r_lt (p : ℕ) : r p < 7 := Nat.mod_lt _ (by decide)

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
      · simp [push,pos,Nat.testBit_shiftLeft,Nat.testBit_and,full,mask_bit,show i < N by omega] at ih ⊢
        exact ih
      · simp only [push,pos,ite_true,Nat.testBit_shiftRight] at ih ⊢
        rwa [show 1+(N-(i+1)) = N-i by omega]
    have hr := congrArg (fun t : ℕ => t.testBit (pos b (i+1))) ht
    simp only [Nat.testBit_and, hs, Bool.true_and, Nat.testBit_or, Nat.testBit_xor] at hr
    have hp := prime_bit b (i+1) hi
    by_cases h : (i+1).Prime
    · have e : r (i+1) = (r i + 1) % 7 := by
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

theorem stripe_bit (k x : ℕ) :
    (stripe k).testBit x = true ↔ x % 98 < 14 ∧ x < 98 * 2^k := by
  induction k generalizing x with
  | zero =>
    simp only [stripe, mask_bit, decide_eq_true_eq, pow_zero,mul_one]
    omega
  | succ k ih =>
    have ha : 98 * 2^(k+1) = 98 * 2^k + 98 * 2^k := by
      rw [pow_succ, mul_two, mul_add]
    simp only [stripe, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq, ih, ha]
    by_cases hx : 98 * 2^k ≤ x
    · have he : (x - 98 * 2^k) % 98 = x % 98 := by
        have h := Nat.sub_add_cancel hx
        calc
          _ = (x - 98 * 2^k + 98 * 2^k) % 98 := by rw [Nat.add_mul_mod_self_left]
          _ = _ := congrArg (· % 98) h
      rw [he]; omega
    · omega

theorem stripe_row {i x : ℕ} (hi : i < 7) (hx : x < N) :
    (stripe 14 <<< (14*i)).testBit x = true ↔ x/14 % 7 = i := by
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, stripe_bit]
  unfold N at hx
  rw [show 98 * 2^14 = 1605632 by rfl]
  omega

theorem bin_bit {k p : ℕ} (he : p*7/N = k) : (bin k).testBit p = true := by
  have lo := Nat.div_mul_le_self (p*7) N
  have hi := Nat.lt_mul_div_succ (p*7) (show 0 < N by unfold N; omega)
  rw [he, Nat.mul_comm k] at lo
  rw [he] at hi
  simp only [bin, Nat.testBit_xor, mask_bit]
  have h1 : ¬ p < (N*k+6)/7 := by omega
  have h2 : p < (N*(k+1)+6)/7 := by omega
  simp [h1,h2]

def pool := (Finset.range N).filter (fun p => 5 ≤ p ∧ Nat.Prime p)
def idx (p : ℕ) := (pool.filter (fun q => q < p)).card

theorem idx_eq {p : ℕ} (hp : p ∈ pool) : r p = (idx p % 7 + 3) % 7 := by
  obtain ⟨h,hl,hp⟩ := Finset.mem_filter.mp hp
  have hu := Finset.mem_range.mp h
  let T := pool.filter (fun q => q < p)
  have he : ((Finset.range (p+1)).filter Nat.Prime) = insert p (insert 3 (insert 2 T)) := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, T, pool]
    constructor
    · rintro ⟨hq,hpr⟩
      have hh := hpr.two_le
      have h4 : q ≠ 4 := by intro eq; subst q; exact (by decide : ¬ Nat.Prime 4) hpr
      rcases (show q = p ∨ q = 3 ∨ q = 2 ∨ 5 ≤ q ∧ q < p by omega) with h|h|h|h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr ⟨⟨by omega,h.1,hpr⟩,h.2⟩))
    · rintro (rfl|rfl|rfl|⟨⟨_,_,hpr⟩,hlt⟩)
      · exact ⟨by omega,hp⟩
      · exact ⟨by omega,by decide⟩
      · exact ⟨by omega,by decide⟩
      · exact ⟨by omega,hpr⟩
  have h2 : 2 ∉ T := by simp [T,pool]
  have h3 : 3 ∉ insert 2 T := by simp [T,pool]
  have h4 : p ∉ insert 3 (insert 2 T) := by
    simp only [T,Finset.mem_insert,Finset.mem_filter]
    omega
  rw [r, he, Finset.card_insert_of_notMem h4, Finset.card_insert_of_notMem h3,
    Finset.card_insert_of_notMem h2, Nat.mod_add_mod]
  rfl

theorem allowable (a b : ℕ) (ha : a < 7) (hb : b < 7)
    (cover : ∀ i < 7, ∀ j < 7, ∃ p ∈ pool, ∃ q ∈ pool, p+q = N ∧
      idx p % 7 = i ∧ idx q % 7 = j ∧
      p*7/N = (i+j+a) % 7 ∧ p/14 % 7 = (i+2*j+b) % 7) :
    (a,b) ∈ candidates := by
  have h := certificate
  simp only [Bool.and_eq_true] at h
  have hc := List.all_eq_true.mp (List.all_eq_true.mp h.2 a (List.mem_range.mpr ha))
    b (List.mem_range.mpr hb)
  simp only [checkCell, Bool.or_eq_true, List.contains_iff_mem, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq] at hc
  rcases hc with hmem | ⟨⟨hi,hj⟩,he⟩
  · exact hmem
  obtain ⟨p,hp,q,hq,hs,hr,ht,hbin,hstripe⟩ :=
    cover (missing a b).1 hi (missing a b).2 hj
  have ep := idx_eq hp
  have eq := idx_eq hq
  rw [hr] at ep
  rw [ht] at eq
  obtain ⟨hu,_,pp⟩ := Finset.mem_filter.mp hp
  have hu' := Finset.mem_range.mp hu
  have hq' : q ≤ N := by omega
  have pq := (Finset.mem_filter.mp hq).2.2
  have u := (prime_bit false p hu'.le).mpr pp
  have v := (prime_bit true q hq').mpr pq
  have w := rank_bit false p hu'.le
  have x := rank_bit true q hq'
  have e : pos true q = p := by simp only [pos,ite_true]; omega
  rw [e] at v x
  rw [ep] at w
  rw [eq] at x
  change (primes false).testBit p = true at u
  change (ranks false _).testBit p = true at w
  have y := bin_bit hbin
  have z := (stripe_row (Nat.mod_lt _ (by decide : 0 < 7)) hu').mpr hstripe
  have hz := congrArg (fun t : ℕ => t.testBit p) he
  simp only [Nat.testBit_and,u,v,w,x,y,z,Bool.true_and,Nat.zero_testBit] at hz
  exact absurd hz (by decide : true ≠ false)

end LatinFibres

open LatinFibres in
theorem Conjectures.Cuts.Refutefffb6e7ab5958351006d6619 : ¬ (by
  classical
  exact
    ∀ n : ℕ, 262144 ≤ n → Even n →
      let P := (Finset.range n).filter (fun p => 5 ≤ p ∧ Nat.Prime p)
      let r := fun p : ℕ => (P.filter (fun q => q < p)).card
      ∀ m : ℕ, Nat.Prime m → 5 ≤ m → 64*m^5 ≤ n →
        ∃ S : Finset (ℕ × ℕ), m ≤ S.card ∧ ∀ z ∈ S, z.1 < m ∧ z.2 < m ∧
          ∀ i < m, ∀ j < m, ∃ p ∈ P, ∃ q ∈ P, p+q = n ∧
            r p % m = i ∧ r q % m = j ∧
            p*m/n = (i+j+z.1) % m ∧ p/(2*m) % m = (i+2*j+z.2) % m) := by
  intro claim
  obtain ⟨S,hs,hS⟩ := claim N (by unfold N; omega) ⟨537854, rfl⟩
    7 (by decide) (by omega) (by rw [show 7^5 = 16807 by rfl]; unfold N; omega)
  have sub : S ⊆ candidates.toFinset := by
    rintro ⟨a,b⟩ hz
    obtain ⟨ha,hb,hc⟩ := hS (a,b) hz
    exact List.mem_toFinset.mpr (allowable a b ha hb hc)
  have le := Finset.card_le_card sub
  have size : candidates.toFinset.card ≤ 5 := List.toFinset_card_le candidates
  omega
