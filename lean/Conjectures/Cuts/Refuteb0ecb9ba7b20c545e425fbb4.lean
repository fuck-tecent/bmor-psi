import Mathlib
-- Adapted from the team sieve proofs in Conjectures.Cuts.Refute8b7edc00e67127a0d5a8800f
-- and Conjectures.Cuts.Refute4ae7622803d6c1be10448cb3 (Band geometric masks).
namespace Winding
open Finset

theorem maskBits (p m i : ℕ) (hp : 0 < p) (hi : i < p * m) :
    ((2 ^ (p * m) - 1) / (2 ^ p - 1)).testBit i = true ↔ p ∣ i := by
  have hp' : 1 < 2 ^ p := Nat.one_lt_two_pow hp.ne'
  induction m generalizing i with
  | zero => simp at hi
  | succ m ih =>
    have step : (2 ^ (p * (m + 1)) - 1) / (2 ^ p - 1) =
        2 ^ p * ((2 ^ (p * m) - 1) / (2 ^ p - 1)) + 1 := by
      obtain ⟨q,hq⟩ := Nat.pow_sub_one_dvd_pow_sub_one 2 (dvd_mul_right p m)
      have hk : 2 ^ (p * m) = (2 ^ p - 1) * q + 1 := by
        rw [← hq, Nat.sub_add_cancel (Nat.two_pow_pos _)]
      have he : 2 ^ (p * (m + 1)) - 1 = (2 ^ p - 1) * (2 ^ p * q + 1) := by
        rw [Nat.mul_succ, pow_add, hk, add_mul, one_mul, Nat.add_sub_assoc hp'.le]
        ring
      have hpos : 0 < 2 ^ p - 1 := by omega
      rw [he,hq,Nat.mul_div_cancel_left _ hpos,Nat.mul_div_cancel_left _ hpos]
    rw [step,Nat.testBit_two_pow_mul_add _ hp']
    split
    · rename_i h
      rw [Nat.testBit_one_eq_true_iff_self_eq_zero, Nat.dvd_iff_mod_eq_zero,Nat.mod_eq_of_lt h]
    · rw [Nat.mul_succ] at hi
      exact (ih (i-p) (by omega)).trans (Nat.dvd_sub_iff_left (by omega) (dvd_refl p))


def pat (d : ℕ) := ((1 <<< (d * (344768/d+1))) - 1) / ((1 <<< d)-1)

lemma pattern (d i : ℕ) (hd : 0 < d) (hi : i < 344768) :
    (pat d).testBit i = true ↔ d ∣ i := by
  simp only [pat,Nat.shiftLeft_eq,one_mul]
  exact maskBits _ _ _ hd (lt_trans hi (Nat.lt_mul_div_succ _ hd))

def sieve : ℕ → ℕ
  | 0 => 3
  | j+1 => let d := j+2
           sieve j ||| (pat d <<< (2*d))
def primes := (2^344768 - 1) ^^^ (sieve 587 &&& (2^344768-1))
lemma sieve_hit (p j : ℕ) (hp : p < 344768) :
    (sieve j).testBit p = true ↔ p < 2 ∨
      ∃ d, 2 ≤ d ∧ d ≤ j+1 ∧ 2*d ≤ p ∧ d ∣ p := by
  induction j with
  | zero =>
    rw [sieve, show (3:ℕ) = 2^2 - 1 by rfl, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
    exact ⟨Or.inl, by rintro (h|⟨d,h,h',-⟩) <;> omega⟩
  | succ j ih =>
    simp only [sieve, Nat.testBit_lor, Bool.or_eq_true, ih, Nat.testBit_shiftLeft,
      Bool.and_eq_true, decide_eq_true_eq, pattern (j+2) (p-2*(j+2)) (by omega) (by omega)]
    constructor
    · rintro ((h|⟨d,h,h',he⟩)|⟨h,he⟩)
      · exact .inl h
      · exact .inr ⟨d,h,by omega,he⟩
      · exact .inr ⟨j+2,by omega,by omega,h,(Nat.dvd_sub_iff_left h (dvd_mul_left _ _)).mp he⟩
    · rintro (h|⟨d,h,h',he,hv⟩)
      · exact .inl (.inl h)
      by_cases e : d = j+2
      · subst d
        exact .inr ⟨he,(Nat.dvd_sub_iff_left he (dvd_mul_left _ _)).mpr hv⟩
      · exact .inl (.inr ⟨d,h,by omega,he,hv⟩)

lemma correct (p : ℕ) : primes.testBit p = true ↔ p < 344768 ∧ p.Prime := by
  simp only [primes, Nat.testBit_xor, Nat.testBit_land, Nat.testBit_two_pow_sub_one]
  by_cases hp : p < 344768
  · simp [hp, ← Bool.not_eq_true, sieve_hit p 587 hp]
    constructor
    · rintro ⟨h, he⟩
      refine Nat.prime_def_le_sqrt.mpr ⟨by omega, fun d hd hl hv => ?_⟩
      have hu := Nat.le_sqrt.mp hl
      have h2 := Nat.mul_le_mul_right d hd
      have h3 := Nat.sqrt_le_sqrt hp.le
      have h4 : Nat.sqrt 344768 ≤ 588 := by rw [← Nat.lt_succ_iff, ← not_le, Nat.le_sqrt];decide
      exact he d hd (by omega) (by omega) hv
    · intro a
      refine ⟨a.two_le, fun d hd _ h hv => ?_⟩
      have := a.eq_one_or_self_of_dvd _ hv;omega
  · simp [hp]

def row (d : ℕ) := (pat d <<< (344768 % d)) &&& (2^(344769-2*d)-1)
def rev : ℕ → ℕ
  | 0 => 2^344767
  | j+1 => rev j ||| row (j+2)
lemma reflected (p j : ℕ) (hp : p < 344768) :
    (rev j).testBit p = (sieve j).testBit (344768-p) := by
  induction j with
  | zero =>
    rw [rev,sieve,show (3:ℕ) = 2^2 - 1 by rfl,Nat.testBit_two_pow_sub_one,
        Nat.testBit_two_pow]
    simp only [decide_eq_decide]
    omega
  | succ j ih =>
    simp only [rev,sieve,Nat.testBit_lor,ih]
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp only [row,Nat.testBit_land,Nat.testBit_two_pow_sub_one,Nat.testBit_shiftLeft,
      Bool.and_eq_true, decide_eq_true_eq,pattern (j+2) (p-344768 % (j+2)) (by omega) (by omega),
      pattern (j+2) (344768-p-2*(j+2)) (by omega) (by omega)]
    by_cases hu : 2*(j+2) ≤ 344768-p
    · rw [Nat.dvd_sub_iff_left hu (dvd_mul_left _ _), ← Nat.modEq_iff_dvd' hp.le]
      constructor
      · rintro ⟨⟨h,he⟩,-⟩
        exact ⟨hu,((Nat.modEq_iff_dvd' h).mpr he).symm.trans (Nat.mod_modEq _ _)⟩
      · rintro ⟨-,h⟩
        have e : p % (j+2) = 344768 % (j+2) := h
        have he : 344768 % (j+2) ≤ p := e ▸ Nat.mod_le p _
        exact ⟨⟨he,(Nat.modEq_iff_dvd' he).mp ((Nat.mod_modEq _ _).trans h.symm)⟩,by omega⟩
    · omega


def back := (2^344768-1) ^^^ (rev 587 &&& (2^344768-1))
lemma back_spec (p : ℕ) (hp : p < 344768) (h : 0 < p) :
    back.testBit p = true ↔ Nat.Prime (344768-p) := by
  have ht : 344768-p < 344768 := by omega
  have e := correct (344768-p)
  simp only [primes,back,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_two_pow_sub_one,
    hp,ht,decide_true,true_and,reflected p 587 hp] at e ⊢
  exact e

def grid : ℕ := 132017984781899638782981893154034581209152707739436169107060364652548579919486378747299721993658144349869785954255108767844484013929396555280146426853767891902117912069404153949300838826544822917298745522284683366143718341163724429274886741808780962470234377770501311582983027028651622139124783020702436947423

-- The five coordinates store the binary digits of the inclusive rank.
structure Planes where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  e : ℕ

def digits (a b c d e : Bool) : ℕ :=
  a.toNat + 2*b.toNat + 4*c.toNat + 8*d.toNat + 16*e.toNat

def value (v : Planes) (p : ℕ) :=
  digits (v.a.testBit p) (v.b.testBit p) (v.c.testBit p) (v.d.testBit p) (v.e.testBit p)

def move (f : ℕ → ℕ) (v : Planes) : Planes :=
  ⟨f v.a, f v.b, f v.c, f v.d, f v.e⟩

def full : ℕ := 2^344768 - 1

-- Parallel parity scans produce candidate planes. The certificate checks
-- their defining increment equations at every position.
def scan (f : ℕ → ℕ → ℕ) (x : ℕ) : ℕ → ℕ
  | 0 => x
  | k+1 => let y := scan f x k
           (y ^^^ f y (2^k)) &&& full

def ranks (f : ℕ → ℕ → ℕ) (x : ℕ) : Planes :=
  let a := scan f x 19
  let t := x &&& f a 1
  let b := scan f t 19
  let u := t &&& f b 1
  let c := scan f u 19
  let v := u &&& f c 1
  let d := scan f v 19
  let e := scan f (v &&& f d 1) 19
  ⟨a,b,c,d,e⟩

def frontR := ranks (fun x k => x <<< k) primes
def backR := ranks (fun x k => x >>> k) back

def valid (u v : Planes) (x : ℕ) : Bool :=
  ((v.a ^^^ u.a) &&& full == x) &&
  ((v.b ^^^ u.b) &&& full == x &&& u.a) &&
  ((v.c ^^^ u.c) &&& full == x &&& u.a &&& u.b) &&
  ((v.d ^^^ u.d) &&& full == x &&& u.a &&& u.b &&& u.c) &&
  ((v.e ^^^ u.e) &&& full == x &&& u.a &&& u.b &&& u.c &&& u.d)

def pick (x i k : ℕ) := if i.testBit k then x else full ^^^ x

def selectRank (v : Planes) (i : ℕ) :=
  pick v.a i 0 &&& pick v.b i 1 &&& pick v.c i 2 &&& pick v.d i 3 &&& pick v.e i 4

def cell (i j : ℕ) : Bool :=
  grid.testBit (32*i+j) ||
    ((2^172384-1) &&& primes &&& back &&& selectRank frontR i &&& selectRank backR j == 0)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem cert :
    valid (move (fun x => x <<< 1) frontR) frontR primes = true ∧
    valid (move (fun x => x >>> 1) backR) backR back = true ∧
    value frontR 0 = 0 ∧ value backR 344768 = 0 ∧
    (List.range 32).all (fun i => (List.range 32).all (cell i)) = true := by
  decide +kernel

lemma digit_add : ∀ a b c d e x : Bool,
    digits (x ^^ a) ((x && a) ^^ b) ((x && a && b) ^^ c)
      ((x && a && b && c) ^^ d) ((x && a && b && c && d) ^^ e) =
    (digits a b c d e + x.toNat) % 32 := by decide +kernel

lemma from_xor {x y z : ℕ} (i : ℕ) (hi : i < 344768)
    (h : (x ^^^ y) &&& full = z) :
    x.testBit i = (z.testBit i ^^ y.testBit i) := by
  rw [← h,full,Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,
    decide_eq_true hi,Bool.and_true]
  cases x.testBit i <;> cases y.testBit i <;> rfl

lemma valid_step {u v : Planes} {x : ℕ} (h : valid u v x = true)
    (i : ℕ) (hi : i < 344768) :
    value v i = (value u i + (x.testBit i).toNat) % 32 := by
  simp only [valid,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨ha,hb⟩,hc⟩,hd⟩,he⟩ := h
  unfold value
  rw [from_xor i hi ha,from_xor i hi hb,from_xor i hi hc,
      from_xor i hi hd,from_xor i hi he]
  simp only [Nat.testBit_and]
  exact digit_add _ _ _ _ _ _

def idx (i : ℕ) := ((range (i+1)).filter Nat.Prime).card % 32

lemma idx_succ (i x p : ℕ) (h : x.testBit p = true ↔ Nat.Prime (i+1)) :
    idx (i+1) = (idx i + (x.testBit p).toNat) % 32 := by
  unfold idx
  rw [range_add_one,filter_insert, Nat.mod_add_mod]
  by_cases hp : Nat.Prime (i+1)
  · rw [if_pos hp,card_insert_of_notMem (by simp),h.mpr hp]; rfl
  · rw [if_neg hp, Bool.eq_false_iff.mpr (mt h.mp hp)]; rfl

lemma ranks_ok (i : ℕ) (hi : i < 344768) :
    value frontR i = idx i ∧ value backR (344768-i) = idx i := by
  induction i with
  | zero =>
    have e : idx 0 = 0 := by decide
    rw [e]
    exact ⟨cert.2.2.1,cert.2.2.2.1⟩
  | succ i ih =>
    obtain ⟨hf,hb⟩ := ih (by omega)
    constructor
    · have step := valid_step cert.1 (i+1) hi
      have prev (v : Planes) : value (move (fun x => x <<< 1) v) (i+1) = value v i := by
        simp [value,move,Nat.testBit_shiftLeft]
      rw [prev,hf] at step
      exact step.trans (idx_succ i primes (i+1) (by rw [correct, and_iff_right hi])).symm
    · have step := valid_step cert.2.1 (344768-(i+1)) (by omega)
      have prev (v : Planes) : value (move (fun x => x >>> 1) v) (344768-(i+1)) =
          value v (344768-i) := by
        simp only [value,move,Nat.testBit_shiftRight,show 1+(344768-(i+1)) = 344768-i by omega]
      rw [prev,hb] at step
      exact step.trans (idx_succ i back (344768-(i+1)) (by
        rw [back_spec _ (by omega) (by omega),show 344768-(344768-(i+1)) = i+1 by omega])).symm

lemma repr_bits : ∀ a b c d e : Bool,
    (digits a b c d e).testBit 0 = a ∧ (digits a b c d e).testBit 1 = b ∧
    (digits a b c d e).testBit 2 = c ∧ (digits a b c d e).testBit 3 = d ∧
    (digits a b c d e).testBit 4 = e := by decide +kernel

lemma pick_ok (x i k p : ℕ) (hp : p < 344768) (h : i.testBit k = x.testBit p) :
    (pick x i k).testBit p = true := by
  unfold pick
  rw [h]
  cases he : x.testBit p <;> simp [full,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,hp,he]

lemma select_ok (v : Planes) (i p : ℕ) (hp : p < 344768) (h : value v p = i) :
    (selectRank v i).testBit p = true := by
  subst i
  unfold value
  obtain ⟨a,b,c,d,e⟩ := repr_bits (v.a.testBit p) (v.b.testBit p) (v.c.testBit p)
    (v.d.testBit p) (v.e.testBit p)
  simp only [selectRank,Nat.testBit_and,Bool.and_eq_true]
  exact ⟨⟨⟨⟨pick_ok _ _ _ _ hp a,pick_ok _ _ _ _ hp b⟩,pick_ok _ _ _ _ hp c⟩,
    pick_ok _ _ _ _ hp d⟩,pick_ok _ _ _ _ hp e⟩

lemma covered (p : ℕ) (hlo : p < 172384) (hp : p < 344768) (pos : 0 < p) (h : p.Prime)
    (hq : (344768-p).Prime) : grid.testBit (32*idx p + idx (344768-p)) = true := by
  have hi (x : ℕ) : idx x < 32 := Nat.mod_lt _ (by decide)
  have hc := List.all_eq_true.mp (List.all_eq_true.mp cert.2.2.2.2
    (idx p) (List.mem_range.mpr (hi p))) (idx (344768-p)) (List.mem_range.mpr (hi _))
  rw [cell,Bool.or_eq_true,beq_iff_eq] at hc
  refine hc.resolve_right fun he => ?_
  have hb := (ranks_ok (344768-p) (by omega)).2
  rw [show 344768-(344768-p) = p by omega] at hb
  have hh := congrArg (fun x : ℕ => x.testBit p) he
  simp only [Nat.testBit_and,Nat.testBit_two_pow_sub_one,decide_eq_true hlo,(correct p).mpr ⟨hp,h⟩,(back_spec p hp pos).mpr hq,
    select_ok _ _ p hp (ranks_ok p hp).1,select_ok _ _ p hp hb,
    Nat.zero_testBit,Bool.and_self] at hh
  contradiction

def col (i : ℕ) := (grid >>> (32*(i % 32))) &&& (2^32-1)
def liftCol (i : ℕ) := col i ||| (col i <<< 32) ||| (col i <<< 64)
def reach : ℕ → ℕ
  | 0 => 2^32-1
  | i+1 => let z := reach i &&& liftCol i
           z ||| (z <<< 1)

lemma col_ok (i y : ℕ) (hy : y < 96) (h : grid.testBit (32*(i % 32)+y % 32) = true) :
    (liftCol i).testBit y = true := by
  have hh : (col i).testBit (y % 32) = true := by
    rw [col,Nat.testBit_and,Nat.testBit_shiftRight,h,Nat.testBit_two_pow_sub_one,
      decide_eq_true (Nat.mod_lt _ (by decide : 0 < 32))]
    rfl
  simp only [liftCol,Nat.testBit_or,Nat.testBit_shiftLeft,Bool.or_eq_true,
    Bool.and_eq_true,decide_eq_true_eq]
  by_cases h₁ : y < 32
  · left; left; rwa [Nat.mod_eq_of_lt h₁] at hh
  by_cases h₂ : y < 64
  · left; right; refine ⟨by omega,?_⟩; rwa [show y % 32 = y-32 by omega] at hh
  right; refine ⟨by omega,?_⟩; rwa [show y % 32 = y-64 by omega] at hh

lemma impossible (y : ℕ → ℕ) (h0 : y 0 < 32) (h64 : y 64 = y 0 + 32)
    (h : ∀ i : ℕ, i < 64 → grid.testBit (32*(i % 32)+y i % 32) = true ∧
      (y (i+1) = y i ∨ y (i+1) = y i+1)) : False := by
  have path (i : ℕ) (hi : i ≤ 64) : y i < 32+i ∧ (reach i).testBit (y i) = true := by
    induction i with
    | zero => exact ⟨h0,by rw [reach,Nat.testBit_two_pow_sub_one,decide_eq_true h0]⟩
    | succ i ih =>
      obtain ⟨hyi,hr⟩ := ih (by omega)
      obtain ⟨hc,hs⟩ := h i hi
      have hz : (reach i &&& liftCol i).testBit (y i) = true := by
        rw [Nat.testBit_and,hr,col_ok i _ (by omega) hc];rfl
      refine ⟨by omega,?_⟩
      rw [reach,Nat.testBit_or,Bool.or_eq_true]
      rcases hs with hs|hs
      · left; rwa [hs]
      · right; simp [hs,Nat.testBit_shiftLeft,hz]
  have small : reach 64 < 2^32 := by decide +kernel
  have low : reach 64 < 2^(y 64) := small.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  exact Bool.noConfusion ((path 64 le_rfl).2.symm.trans (Nat.testBit_lt_two_pow low))

end Winding
open Winding


theorem Conjectures.Cuts.Refuteb0ecb9ba7b20c545e425fbb4 : ¬ (by
  classical
  exact
    ∀ n : ℕ, 262144 ≤ n → Even n →
      let k := Nat.log 2 n
      let m := 2*(Nat.sqrt n/(2*k))
      let r := fun p : ℕ => ((Finset.range (p+1)).filter Nat.Prime).card % m
      let P := (Finset.range (n/2)).filter (fun p => 5 ≤ p ∧ Nat.Prime p ∧ Nat.Prime (n-p))
      let G := P.image (fun p => (r p,r (n-p)))
      ∃ y : ℕ → ℕ, y 0 < m ∧ y (2*m) = y 0 + m ∧
        ∀ i : ℕ, i < 2*m → (i % m,y i % m) ∈ G ∧
          (y (i+1) = y i ∨ y (i+1) = y i+1)) := by
  intro h
  have hw := h 344768 (by decide) ⟨172384,rfl⟩
  have hm : 2*(Nat.sqrt 344768/(2*Nat.log 2 344768)) = 32 := by decide +kernel
  dsimp only at hw
  rw [hm] at hw
  obtain ⟨y,h0,h64,hs⟩ := hw
  apply impossible y h0 h64
  intro i hi
  obtain ⟨hg,hy⟩ := hs i hi
  refine ⟨?_,hy⟩
  obtain ⟨p,hp,he⟩ := Finset.mem_image.mp hg
  obtain ⟨hr,h5,hp,hq⟩ := Finset.mem_filter.mp hp
  have hu : p < 172384 := Finset.mem_range.mp hr
  change (idx p,idx (344768-p)) = (i % 32,y i % 32) at he
  obtain ⟨ha,hb⟩ := Prod.mk.inj he
  rw [← ha,← hb]
  exact covered p hu (by omega) (by omega) hp hq
