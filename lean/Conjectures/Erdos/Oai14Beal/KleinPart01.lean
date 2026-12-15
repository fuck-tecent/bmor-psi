import Conjectures.Erdos.Oai14Beal.Projection
import Mathlib.Algebra.BigOperators.Ring.Multiset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Multiset
import Mathlib.Algebra.Order.Round
import Mathlib.Algebra.Ring.Defs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.Interval
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Order.Northcott
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, expand tactics and check certificates.
-/

/- OAI/NumberTheory/Beal/Klein/Definitions.lean -/
section
section

namespace OAI.NumberTheory.Beal.Klein

structure Solution where
  u : ℤ
  v : ℤ
  z : ℤ
  eqn : u ^ 4 + v ^ 3 = z ^ 7
  u0 : u ≠ 0
  v0 : v ≠ 0
  z0 : z ≠ 0
  gcd : Int.gcd u v = 1
  ub : (u ^ 4).natAbs ≤ 2 ^ 240
  vb : (v ^ 3).natAbs ≤ 2 ^ 240
  zb : (z ^ 7).natAbs ≤ 2 ^ 240

structure Vec (R : Type) where
  x : R
  y : R
  z : R

theorem Vec.ext {R : Type} {first second : Vec R}
    (e0 : first.x = second.x)
    (e1 : first.y = second.y)
    (e2 : first.z = second.z) : first = second := by
  cases first; cases second; simp_all

structure Mat (R : Type) where
  a : Vec R
  b : Vec R
  c : Vec R

theorem Mat.ext {R : Type} {first second : Mat R}
    (e0 : first.a = second.a)
    (e1 : first.b = second.b)
    (e2 : first.c = second.c) : first = second := by
  cases first; cases second; simp_all

structure Form (R : Type) where
  xxxx : R
  xxxy : R
  xxxz : R
  xxyy : R
  xxyz : R
  xxzz : R
  xyyy : R
  xyyz : R
  xyzz : R
  xzzz : R
  yyyy : R
  yyyz : R
  yyzz : R
  yzzz : R
  zzzz : R

theorem Form.ext {R : Type} {first second : Form R}
    (e0 : first.xxxx = second.xxxx)
    (e1 : first.xxxy = second.xxxy)
    (e2 : first.xxxz = second.xxxz)
    (e3 : first.xxyy = second.xxyy)
    (e4 : first.xxyz = second.xxyz)
    (e5 : first.xxzz = second.xxzz)
    (e6 : first.xyyy = second.xyyy)
    (e7 : first.xyyz = second.xyyz)
    (e8 : first.xyzz = second.xyzz)
    (e9 : first.xzzz = second.xzzz)
    (e10 : first.yyyy = second.yyyy)
    (e11 : first.yyyz = second.yyyz)
    (e12 : first.yyzz = second.yyzz)
    (e13 : first.yzzz = second.yzzz)
    (e14 : first.zzzz = second.zzzz) : first = second := by
  cases first; cases second; simp_all

structure InvData (R : Type) where
  q : R
  h : R
  t : R
  j : R
  deriving DecidableEq

theorem InvData.ext {R : Type} {first second : InvData R}
    (e0 : first.q = second.q)
    (e1 : first.h = second.h)
    (e2 : first.t = second.t)
    (e3 : first.j = second.j) : first = second := by
  cases first; cases second; simp_all

variable {R S : Type}

namespace Vec

def map (f : R → S) (v : Vec R) : Vec S := ⟨f v.x, f v.y, f v.z⟩

def cast [IntCast R] : Vec ℤ → Vec R := map (↑)

instance [Zero R] : Zero (Vec R) := ⟨⟨0,0,0⟩⟩

instance [Neg R] : Neg (Vec R) := ⟨map (-·)⟩

instance [Add R] : Add (Vec R) := ⟨fun u v => ⟨u.x+v.x, u.y+v.y, u.z+v.z⟩⟩

instance [Sub R] : Sub (Vec R) := ⟨fun u v => ⟨u.x-v.x, u.y-v.y, u.z-v.z⟩⟩

def scale [Mul R] (s : R) : Vec R → Vec R := map (s * ·)

def e1 [Zero R] [One R] : Vec R := ⟨1,0,0⟩
def e2 [Zero R] [One R] : Vec R := ⟨0,1,0⟩
def e3 [Zero R] [One R] : Vec R := ⟨0,0,1⟩

def dot [Add R] [Mul R] (u v : Vec R) := u.x*v.x + u.y*v.y + u.z*v.z

def cross [Sub R] [Mul R] (u v : Vec R) : Vec R :=
  ⟨u.y*v.z - u.z*v.y, u.z*v.x - u.x*v.z, u.x*v.y - u.y*v.x⟩

def sq [Add R] [Mul R] (v : Vec R) := v.dot v

end Vec

namespace Mat

def map (f : R → S) (m : Mat R) : Mat S :=
  ⟨m.a.map f, m.b.map f, m.c.map f⟩

def cast [IntCast R] : Mat ℤ → Mat R := map (↑)

def ofSymm (xx xy xz yy yz zz : R) : Mat R :=
  ⟨⟨xx,xy,xz⟩, ⟨xy,yy,yz⟩, ⟨xz,yz,zz⟩⟩

instance [Zero R] [One R] : One (Mat R) := ⟨⟨.e1, .e2, .e3⟩⟩

instance [Add R] : Add (Mat R) :=
  ⟨fun u v => ⟨u.a+v.a, u.b+v.b, u.c+v.c⟩⟩

def transpose (m : Mat R) : Mat R :=
  ⟨⟨m.a.x,m.b.x,m.c.x⟩, ⟨m.a.y,m.b.y,m.c.y⟩, ⟨m.a.z,m.b.z,m.c.z⟩⟩

variable [Mul R]

def scale (s : R) : Mat R → Mat R := map (s * ·)

def adj [Sub R] (m : Mat R) : Mat R :=
  transpose ⟨m.b.cross m.c, m.c.cross m.a, m.a.cross m.b⟩

variable [Add R]

def det [Sub R] (m : Mat R) := m.a.dot (m.b.cross m.c)

def dot (u v : Mat R) := u.a.dot v.a + u.b.dot v.b + u.c.dot v.c

def mulVec (m : Mat R) (x : Vec R) :=
  m.a.scale x.x + m.b.scale x.y + m.c.scale x.z

instance : Mul (Mat R) :=
  ⟨fun m n => ⟨m.mulVec n.a, m.mulVec n.b, m.mulVec n.c⟩⟩

end Mat

namespace Form

def map (f : R → S) (A : Form R) : Form S :=
  ⟨f A.xxxx, f A.xxxy, f A.xxxz, f A.xxyy, f A.xxyz, f A.xxzz,
    f A.xyyy, f A.xyyz, f A.xyzz, f A.xzzz,
    f A.yyyy, f A.yyyz, f A.yyzz, f A.yzzz, f A.zzzz⟩

def cast [IntCast R] : Form ℤ → Form R := map (↑)

variable [Mul R]

def scale (s : R) : Form R → Form R := map (s * ·)

variable [Add R] [NatCast R]

def q (A : Form R) (v : Vec R) : R :=
  let x := v.x; let y := v.y; let z := v.z
  let b := 2 * (A.xxxy * y + A.xxxz * z)
  let c := 3 * ((A.xxyy * y + 2 * A.xxyz * z) * y + A.xxzz * z * z)
  let d := 2 * (((A.xyyy * y + 3 * A.xyyz * z) * y + 3 * A.xyzz * z * z)
    * y + A.xzzz * z * z * z)
  let e := (((A.yyyy * y + 2 * A.yyyz * z) * y + 3 * A.yyzz * z * z)
    * y + 2 * A.yzzz * z * z * z) * y + A.zzzz * z * z * z * z
  (((A.xxxx * x + b) * x + c) * x + d) * x + e

def partials (A : Form R) (v : Vec R) : Vec (Mat R) :=
  let lin := fun a b c => v.dot ⟨a,b,c⟩
  let xxx := lin (2 * A.xxxx) A.xxxy A.xxxz
  let xxy := lin A.xxxy A.xxyy A.xxyz
  let xxz := lin A.xxxz A.xxyz A.xxzz
  let xyy := lin A.xxyy A.xyyy A.xyyz
  let xyz := lin A.xxyz A.xyyz A.xyzz
  let xzz := lin A.xxzz A.xyzz A.xzzz

  let yyy := lin A.xyyy (2 * A.yyyy) A.yyyz
  let yyz := lin A.xyyz A.yyyz A.yyzz
  let yzz := lin A.xyzz A.yyzz A.yzzz
  let zzz := lin A.xzzz A.yzzz (2 * A.zzzz)
  ⟨.ofSymm xxx xxy xxz xyy xyz xzz,
   .ofSymm xxy xyy xyz yyy yyz yzz,
   .ofSymm xxz xyz xzz yyz yzz zzz⟩

def pair (A : Form R) (v w : Vec R) : Mat R :=
  let d := A.partials v
  d.x.scale w.x + d.y.scale w.y + d.z.scale w.z

def eval (A : Form R) (u v w x : Vec R) : R :=
  ((A.pair u v).mulVec w).dot x

def pull (A : Form R) (m : Mat R) : Form R :=
  let e := A.eval
  let x := m.a; let y := m.b; let z := m.c
  ⟨A.q x, e x x x y, e x x x z, e x x y y, e x x y z, e x x z z,
    e x y y y, e x y y z, e x y z z, e x z z z,
    A.q y, e y y y z, e y y z z, e y z z z, A.q z⟩

def M (A : Form R) (v : Vec R) : Mat R := A.pair v v

variable [Neg R] [Sub R]

def h (A : Form R) (v : Vec R) : R := -(A.M v).det

def g3 (A : Form R) (v : Vec R) : Vec R :=
  let s := (A.M v).adj.transpose
  (A.partials v).map (fun m => -(s.dot m))

def t9 (A : Form R) (v : Vec R) : R :=
  (A.g3 v).dot ((A.M v).adj.mulVec (A.g3 v))

end Form

namespace InvData

def map (f : R → S) (d : InvData R) : InvData S := ⟨f d.q, f d.h, f d.t, f d.j⟩
def cast [IntCast R] : InvData ℤ → InvData R := map (↑)

variable [NatCast R] [Add R] [Sub R] [Neg R] [Mul R] [Pow R ℕ]

def m (d : InvData R) := d.h^3 + 2*d.q*d.t

def n (d : InvData R) := -(52*d.h^2*d.q^2 + d.h*d.t + 216*d.q^5)

def rhs (q h t : R) : R :=
  let a := h^7 + 938*h^5*q^3 + 9288*h^3*q^6 + 23328*h*q^9
  let b := 21*h^4*q - (612*h^2*q^4 + 3888*q^7)
  let c := 66*h*q^2
  a + (b - (c + t)*t)*t

end InvData

end OAI.NumberTheory.Beal.Klein

end
end

/- OAI/NumberTheory/Beal/Klein/PhysicalPackPositive.lean -/
section
noncomputable section

namespace OAI.NumberTheory.Beal.Klein.Pack

open Multiset

private def digit (B x k : ℕ) := x / B ^ k % B

private lemma digit_sum {B : ℕ} (k : ℕ) (s : Multiset ℕ) (hb : s.card < B) :
    digit B ((s.map (B ^ ·)).sum) k = s.count k := by
  have split (t : Multiset ℕ) : ∃ n u, t = replicate n 0 + map Nat.succ u := by
    induction t using Multiset.induction with
    | empty => exact ⟨0, 0, by simp⟩
    | cons i _ ih =>
      obtain ⟨n,u,rfl⟩ := ih
      cases i with
      | zero => exact ⟨n+1,u,by simp [replicate_succ]⟩
      | succ i => exact ⟨n,i ::ₘ u,by simp⟩
  unfold digit
  induction k generalizing s <;> obtain ⟨n,u,rfl⟩ := split s <;>
    simp only [card_add, card_replicate, card_map, map_add, map_replicate, pow_zero, map_map,
      Function.comp_def, pow_succ', sum_add, sum_replicate, nsmul_eq_mul, Nat.cast_id, mul_one,
      sum_map_mul_left, count_add] at *
  case zero =>
    simp [Nat.mod_eq_of_lt (show n < B by omega)]
  case succ k ih =>
    rw [← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by omega),
      Nat.div_eq_of_lt (show n < B by omega),
      zero_add, ih u (by omega), count_map_eq_count' _ _ Nat.succ_injective]
    simp [mem_replicate]

private lemma digit_below {B x k : ℕ} (h : x < B ^ k) : digit B x k = 0 := by
  simp [digit, Nat.div_eq_of_lt h]

private lemma digit_region {B x k l u : ℕ} (hB : 0 < B)
    (hl : x % (B ^ l) = 0) (hu : x < B ^ u) (h : digit B x k ≠ 0) :
    l ≤ k ∧ k < u := by
  constructor
  · by_contra! hkl
    apply h
    have : x % (B ^ (k+1)) = 0 :=
      Nat.mod_eq_zero_of_dvd ((pow_dvd_pow B hkl).trans (Nat.dvd_of_mod_eq_zero hl))
    unfold digit
    rw [← Nat.mod_mul_right_div_self, ← pow_succ, this, Nat.zero_div]
  · by_contra! hku
    exact h (digit_below (hu.trans_le (Nat.pow_le_pow_right hB hku)))

section

def digitLE (B : ℕ) : ℕ → ℕ → ℕ → Bool :=
  Nat.rec (fun x y => x ≤ y && y < B) (fun n recFn x y =>
    x == y || x == 0 ||
    let D := B ^ (2 ^ n)
    recFn (x % D) (y % D) && recFn (x / D) (y / D))

end

private lemma digitLE_ok {B n x y : ℕ}
    (h : digitLE B n x y = true) (k : ℕ) : digit B x k ≤ digit B y k := by
  unfold digitLE at h
  induction n generalizing x y k with
  | zero =>
    simp at h
    obtain ⟨hxy,hy⟩ := h
    cases k with
    | zero => simpa [digit, Nat.mod_eq_of_lt hy, Nat.mod_eq_of_lt (hxy.trans_lt hy)] using hxy
    | succ k =>
      have hx : x < B ^ k.succ :=
        (hxy.trans_lt hy).trans_le (Nat.le_self_pow (by omega) _)
      rw [digit_below hx]
      exact Nat.zero_le _
  | succ n ih =>
    simp at h
    rcases h with (rfl|rfl)|⟨ha,hb⟩
    · exact le_rfl
    · simp [digit]
    · rcases lt_or_ge k (2 ^ n) with hk|hk
      · have aux (t : ℕ) : digit B (t % B ^ (2 ^ n)) k = digit B t k := by
          unfold digit
          rw [← Nat.mod_mul_right_div_self, ← pow_succ,
            Nat.mod_mod_of_dvd _ (pow_dvd_pow B hk), pow_succ, Nat.mod_mul_right_div_self]
        simpa only [aux] using ih ha k
      · simpa only [digit, Nat.div_div_eq_div_mul, ← pow_add, Nat.add_sub_of_le hk]
          using ih hb (k - 2 ^ n)

section

inductive P
| zero
| var (i : ℕ)
| num (k : ℕ)
| add (p q : P)
| mul (p q : P)

def P.eval {R : Type} [CommSemiring R] (f : ℕ → R) : P → R :=
  P.rec 0 f Nat.cast (fun _ _ a b => a + b) (fun _ _ a b => a * b)

def P.val (f : ℕ → ℕ) : P → ℕ :=
  P.rec 0 f id (fun _ _ => Nat.add) (fun _ _ => Nat.mul)

def P.pack (p : P) (B : ℕ) (w : ℕ → ℕ) : ℕ := p.val (fun i => B ^ w i)

end

private theorem P.val_eq (p : P) (f : ℕ → ℕ) : p.val f = p.eval f := by rfl

private abbrev Mono := Multiset ℕ

private def P.terms : P → Multiset Mono
  | .zero => 0
  | .var i => {{i}}
  | .num k => replicate k 0
  | .add p q => p.terms + q.terms
  | .mul p q => p.terms.bind fun m => q.terms.map (m + ·)

private lemma P.expand {R : Type} [CommSemiring R] (p : P) (f : ℕ → R) :
    p.eval f = (p.terms.map (fun m => (m.map f).prod)).sum := by
  unfold eval
  induction p <;> simp [terms, *, map_bind, sum_bind, sum_map_mul_left, sum_map_mul_right]

private lemma P.mass (p : P) : p.val (fun _ => 1) = p.terms.card := by
  simp [val_eq, expand]

private def wt (w : ℕ → ℕ) (m : Mono) := (m.map w).sum

private lemma P.digit_pack {B : ℕ} (p : P) (h : p.terms.card < B) (w : ℕ → ℕ) (k : ℕ) :
    digit B (p.pack B w) k = (p.terms.map (wt w)).count k := by
  have prod (m : Mono) : (m.map (fun i => B ^ w i)).prod = B ^ wt w m := by
    induction m using Multiset.induction <;> simp_all [wt, pow_add]
  rw [← digit_sum (B := B) _ _ (by simpa)]
  simp [pack, val_eq, expand, prod]

section

inductive Step
| place (n : ℕ) (c : ℕ) (taps : List ℕ)
| slot (n : ℕ)

def Step.len : Step → ℕ
  | .place .. => 1
  | .slot n => n

def Step.base : Step → ℕ
  | .place n .. | .slot n => n+1

def Step.code (s : Step) (k i : ℕ) : ℕ :=
  match s with
  | .place n .. => if k = i then (if n = 0 then 0 else 1) else 0
  | .slot n => if k ≤ i ∧ i < k+n then i-k+1 else 0

def encoding : List Step → ℕ → ℕ → ℕ
  | [], _, _ => 0
  | s :: ss, k, i => s.code k i + s.base * encoding ss (k+s.len) i

structure Band where
  w : ℕ → ℕ
  width : ℕ
  floating : Bool

def Band.lower (b : Band) (ℓ : ℕ) := if b.floating then ℓ else 0

def Band.guess (b : Band) (p : P) (B : ℕ) :=
  (p.pack B b.w).log2 / B.log2 + 1 - b.width

def Band.check (p : P) (B : ℕ) (b : Band) : Bool :=
  let x := p.pack B b.w
  let ℓ := b.lower (b.guess p B)
  x % B ^ ℓ == 0 && x < B ^ (ℓ+b.width)

def last (k : ℕ) : Band := ⟨fun i => if k ≤ i then 1 else 0, 1, false⟩

def Step.band (s : Step) (k : ℕ) : Band :=
  match s with
  | .place n c taps =>
    ⟨fun i => (if i < k then taps.getD i 0 else 0) + (if k = i then c else 0), c*(n+1), true⟩
  | .slot n =>
    ⟨fun i => if k ≤ i ∧ i < k+n then 1 else 0, 2, false⟩

def verify (p : P) (B : ℕ) : List Step → ℕ → Bool
  | [], k => (last k).check p B
  | s :: ss, k => (s.band k).check p B && verify p B ss (k+s.len)

end

private def Band.fits (b : Band) (ℓ : ℕ) (m : Mono) : Prop :=
  b.lower ℓ ≤ wt b.w m ∧ wt b.w m < b.lower ℓ + b.width

private theorem Band.ok {b : Band} {p : P} {B : ℕ} (hb : p.terms.card < B)
    (h : b.check p B = true) {m : Mono} (hm : m ∈ p.terms) : b.fits (b.guess p B) m := by
  simp [check] at h
  apply digit_region (by omega) h.1 h.2
  rw [p.digit_pack hb]
  exact count_pos.mpr (mem_map_of_mem _ hm) |>.ne'

private def Agree (k : ℕ) (x y : Mono) : Prop := ∀ i < k, x.count i = y.count i

private lemma wt_if (p : ℕ → Prop) [DecidablePred p] (f : ℕ → ℕ) (m : Mono) :
    wt (fun i => if p i then f i else 0) m = wt f (m.filter p) := by
  induction m using Multiset.induction with
  | empty => simp [wt]
  | cons i _ ih =>
    by_cases h : p i <;> simp_all [wt]

private lemma last_tail {ℓ k : ℕ} {x : Mono} (h : (last k).fits ℓ x)
    (i : ℕ) (hi : k ≤ i) : x.count i = 0 := by
  simp only [Band.fits, Band.lower, last, wt_if] at h
  simp [wt] at h
  exact count_eq_zero.mpr fun hx => (h i hx).not_ge hi

private lemma slot_info {ℓ n k : ℕ} {x : Mono} (h : ((Step.slot n).band k).fits ℓ x) :
    let r := wt ((Step.slot n).code k) x
    r ≤ n ∧ ∀ i, k ≤ i → i < k+n → (x.count i = 1 ∧ r = i-k+1 ∨ x.count i = 0 ∧ r ≠ i-k+1) := by
  simp only [Band.fits, Band.lower, Step.band, wt_if] at h
  simp [wt] at h
  unfold Step.code
  simp only [wt_if]
  generalize hs : x.filter (fun i => k ≤ i ∧ i < k+n) = s at *
  have aux (i : ℕ) (h₁ : k ≤ i) (h₂ : i < k+n) : x.count i = s.count i := by
    simp [← hs, h₁, h₂]
  rcases Nat.eq_zero_or_pos s.card with hz|hp
  · obtain rfl := card_eq_zero.mp hz
    simpa [wt] using aux
  · obtain ⟨j,rfl⟩ := card_eq_one.mp (show s.card = 1 by omega)
    have hj : k ≤ j ∧ j < k+n := (mem_filter.mp (show j ∈ _ by rw [hs]; simp)).2
    simp only [wt, map_singleton, sum_singleton]
    refine ⟨by omega, fun i h₁ h₂ => ?_⟩
    rw [aux i h₁ h₂, count_singleton]
    split <;> omega

private lemma place_width {n c ℓ k : ℕ} {taps : List ℕ} {x y : Mono}
    (prev : Agree k x y)
    (hx : ((Step.place n c taps).band k).fits ℓ x)
    (hy : ((Step.place n c taps).band k).fits ℓ y) :
    x.count k ≤ y.count k + n := by
  have add (f g : ℕ → ℕ) (m : Mono) :
      wt (fun i => f i + g i) m = wt f m + wt g m := by simp [wt]
  have same : x.filter (· < k) = y.filter (· < k) := by
    ext i; rw [count_filter,count_filter]
    split
    · exact prev _ ‹_›
    · rfl
  simp only [Step.band, Band.fits, add, wt_if, filter_eq, same] at hx hy
  simp only [wt, map_replicate, sum_replicate, smul_eq_mul] at hx hy
  by_contra! bad
  have := Nat.mul_le_mul_right c (show y.count k + (n+1) ≤ x.count k by omega)
  rw [add_mul, mul_comm (n+1)] at this
  omega

private lemma radix_inj {a b r t n : ℕ}
    (h : a + (n+1)*r = b + (n+1)*t)
    (h₁ : a ≤ b+n) (h₂ : b ≤ a+n) : a = b ∧ r = t := by
  have : r = t := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hrt | hrt <;>
      have := Nat.mul_le_mul_left (n+1) hrt <;>
      rw [Nat.mul_succ] at this <;> omega
  subst r; omega

private lemma Step.recover {s : Step} {ℓ k r t : ℕ} {x y : Mono} (prev : Agree k x y)
    (hx : (s.band k).fits ℓ x) (hy : (s.band k).fits ℓ y)
    (h : wt (s.code k) x + s.base*r = wt (s.code k) y + s.base*t) :
    Agree (k+s.len) x y ∧ r = t := by
  cases s with
  | place n c taps =>
    have wx := place_width prev hx hy
    have wy := place_width (fun i hi => (prev i hi).symm) hy hx
    unfold code at h
    simp only [wt_if, filter_eq] at h
    have hp : x.count k = y.count k ∧ r = t := by
      by_cases hn : n = 0
      · subst n
        simp [wt, base] at h
        omega
      · simp [wt, base, hn] at h
        exact radix_inj h wx wy
    refine ⟨fun i hi => ?_, hp.2⟩
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with lt|rfl
    · exact prev i lt
    · exact hp.1
  | slot n =>
    obtain ⟨bx, fx⟩ := slot_info hx
    obtain ⟨by', fy⟩ := slot_info hy
    simp only [base] at h
    obtain ⟨hw,hrt⟩ := radix_inj h (by omega) (by omega)
    refine ⟨fun i hi => ?_, hrt⟩
    rcases lt_or_ge i k with lt|ge
    · exact prev i lt
    · specialize fx i ge hi
      specialize fy i ge hi
      omega

private lemma encoding_inj {p : P} {B : ℕ} (hb : p.terms.card < B)
    {ss : List Step} {k : ℕ} (hv : verify p B ss k = true)
    {x y : Mono} (hx : x ∈ p.terms) (hy : y ∈ p.terms) (prev : Agree k x y)
    (h : wt (encoding ss k) x = wt (encoding ss k) y) : x = y := by
  induction ss generalizing k with
  | nil =>
    simp [verify] at hv
    ext i
    rcases lt_or_ge i k with lt|ge
    · exact prev i lt
    · rw [last_tail (Band.ok hb hv hx) i ge, last_tail (Band.ok hb hv hy) i ge]
  | cons s ss ih =>
    simp only [verify, Bool.and_eq_true] at hv
    have form (m : Mono) :
        wt (encoding (s :: ss) k) m = wt (s.code k) m +
          s.base * wt (encoding ss (k+s.len)) m := by
      rw [show encoding (s :: ss) k =
        (fun i => s.code k i + s.base * encoding ss (k+s.len) i)
          from funext fun i => by rw [encoding]]
      simp [wt, sum_map_mul_left]
    rw [form, form] at h
    obtain ⟨prev', h'⟩ := Step.recover prev (Band.ok hb hv.1 hx) (Band.ok hb hv.1 hy) h
    exact ih hv.2 prev' h'

section

structure Plan where
  steps : List Step
  base : ℕ := 2 ^ 32

def P.check (plan : Plan) (mode : Option ℕ) (p q : P) : Bool :=
  let s := P.add p q
  let B := plan.base
  s.val (fun _ => 1) < B && verify s B plan.steps 0 &&
    let x := p.pack B (encoding plan.steps 0)
    let y := q.pack B (encoding plan.steps 0)
    mode.elim (x == y) (fun fuel => digitLE B fuel x y)

end

private lemma check_ok {plan : Plan} {mode : Option ℕ} {p q : P}
    (h : P.check plan mode p q = true) :
    p.terms ≤ q.terms ∧ (mode = none → p.terms = q.terms) := by
  simp only [P.check, Bool.and_eq_true, decide_eq_true_eq, P.mass] at h
  obtain ⟨⟨hb,hv⟩,hc⟩ := h
  let B := plan.base
  let w := encoding plan.steps 0
  let S := {m | m ∈ (P.add p q).terms}
  let g := Function.invFunOn (wt w) S
  have inj : Set.InjOn (wt w) S := fun _ hx _ hy =>
    encoding_inj hb hv hx hy (fun _ lt => (Nat.not_lt_zero _ lt).elim)

  have undo (r : P) (hr : ∀ m ∈ r.terms, m ∈ S) :
      (r.terms.map (wt w)).map g = r.terms := by
    rw [map_map]
    exact (map_congr rfl (g := id)
      (fun m hm => inj.leftInvOn_invFunOn (hr m hm))).trans (map_id _)
  rw [← undo p (fun m hm => by simp [S, P.terms, hm]),
    ← undo q (fun m hm => by simp [S, P.terms, hm])]
  rw [P.terms, card_add] at hb
  have hp : p.terms.card < B := by unfold B; omega
  have hq : q.terms.card < B := by unfold B; omega
  cases mode with
  | none =>
    have eqv : p.pack B w = q.pack B w := eq_of_beq hc
    have eqm : p.terms.map (wt w) = q.terms.map (wt w) := by
      ext
      rw [← p.digit_pack hp, ← q.digit_pack hq, eqv]
    rw [eqm]
    exact ⟨le_rfl, fun _ => rfl⟩
  | some fuel =>
    refine ⟨map_le_map (le_iff_count.mpr (fun k => ?_)), by simp⟩
    rw [← p.digit_pack hp, ← q.digit_pack hq]
    exact digitLE_ok (n := fuel) hc _

theorem P.equal (f : ℕ → ℝ) {plan : Plan} {p q : P}
    (h : P.check plan none p q = true) : p.eval f = q.eval f := by
  rw [p.expand, q.expand, (check_ok h).2 rfl]

theorem P.le {f : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i)
    {plan : Plan} {fuel : ℕ} {p q : P}
    (h : P.check plan (some fuel) p q = true) : p.eval f ≤ q.eval f := by
  obtain ⟨t, ht⟩ := exists_add_of_le (check_ok h).1
  rw [p.expand, q.expand, ht, map_add, sum_add]
  apply le_add_of_nonneg_right
  apply sum_nonneg
  simp only [mem_map, forall_exists_index, and_imp]
  rintro _ m _ rfl
  apply prod_nonneg
  simp [hf]

end OAI.NumberTheory.Beal.Klein.Pack

end
end

/- OAI/NumberTheory/Beal/Klein/Frame.lean -/
section
section

namespace OAI.NumberTheory.Beal.Klein.InvData

variable {R : Type} [Zero R] [NatCast R] [Add R] [Neg R] [Sub R] [Mul R] [Pow R ℕ]

def f0000 (d : InvData R) : R :=
  d.q

def f0001 (d : InvData R) : R :=
  -d.h^2

def f0003 (d : InvData R) : R :=
  -126*d.h*d.q^2 - d.t

def f0011 (d : InvData R) : R :=
  -d.h*d.t

def f0013 (d : InvData R) : R :=
  37*d.h^3*d.q - 108*d.h*d.q^4

def f0022 (d : InvData R) : R :=
  d.h^3 + 2*d.q*d.t

def f0023 (d : InvData R) : R :=
  d.j

def f0033 (d : InvData R) : R :=
  d.h^4 + 7524*d.h^2*d.q^3 + 93*d.h*d.q*d.t - 1944*d.q^6

def f0111 (d : InvData R) : R :=
  43*d.h^4*d.q + 216*d.h^2*d.q^4 - 18*d.h*d.q^2*d.t - 3*d.t^2

def f0112 (d : InvData R) : R :=
  -2*d.h*d.j

def f0113 (d : InvData R) : R :=
  -2*d.h^5 + 360*d.h^3*d.q^3 + 42*d.h^2*d.q*d.t + 1944*d.h*d.q^6 - 324*d.q^4*d.t

def f0122 (d : InvData R) : R :=
  86*d.h^3*d.q^2 + 2*d.h^2*d.t + 432*d.h*d.q^5 - 36*d.q^3*d.t

def f0123 (d : InvData R) : R :=
  -18*d.j*d.q^2

def f0133 (d : InvData R) : R :=
  -1491*d.h^4*d.q^2 - 2*d.h^3*d.t + 9396*d.h^2*d.q^5 + 486*d.h*d.q^3*d.t + 9*d.q*d.t^2

def f0222 (d : InvData R) : R :=
  -4*d.j*d.q

def f0223 (d : InvData R) : R :=
  -41*d.h^4*d.q + 828*d.h^2*d.q^4 - 12*d.h*d.q^2*d.t + 3888*d.q^7 + d.t^2

def f0233 (d : InvData R) : R :=
  -78*d.h*d.j*d.q

def f0333 (d : InvData R) : R :=
  -115*d.h^5*d.q - 428976*d.h^3*d.q^4 - 6570*d.h^2*d.q^2*d.t + 326592*d.h*d.q^7 - 3*d.h*d.t^2
    + 1944*d.q^5*d.t

def f1111 (d : InvData R) : R :=
  -16*d.h^6 + 99*d.h^4*d.q^3 - 27*d.h^3*d.q*d.t + 972*d.h^2*d.q^6 - 324*d.h*d.q^4*d.t +
    27*d.q^2*d.t^2

def f1112 (d : InvData R) : R :=
  -18*d.h*d.j*d.q^2 + 3*d.j*d.t

def f1113 (d : InvData R) : R :=
  -3273*d.h^5*d.q^2 - 29*d.h^4*d.t - 16848*d.h^3*d.q^5 + 1620*d.h^2*d.q^3*d.t +
    135*d.h*d.q*d.t^2

def f1122 (d : InvData R) : R :=
  73*d.h^5*d.q + 1152*d.h^3*d.q^4 - 96*d.h^2*d.q^2*d.t + 3888*d.h*d.q^7 - 5*d.h*d.t^2 -
    648*d.q^5*d.t

def f1123 (d : InvData R) : R :=
  147*d.h^2*d.j*d.q

def f1133 (d : InvData R) : R :=
  221*d.h^6*d.q - 45846*d.h^4*d.q^4 - 3438*d.h^3*d.q^2*d.t - 250776*d.h^2*d.q^7 -
    27*d.h^2*d.t^2 + 34020*d.h*d.q^5*d.t + 162*d.q^3*d.t^2

def f1222 (d : InvData R) : R :=
  -7*d.h^2*d.j - 36*d.j*d.q^3

def f1223 (d : InvData R) : R :=
  -7*d.h^6 - 5988*d.h^4*d.q^3 - 134*d.h^3*d.q*d.t - 29808*d.h^2*d.q^6 + 2376*d.h*d.q^4*d.t +
    36*d.q^2*d.t^2

def f1233 (d : InvData R) : R :=
  -7*d.h^3*d.j + 2322*d.h*d.j*d.q^3 + 27*d.j*d.q*d.t

def f1333 (d : InvData R) : R :=
  -7*d.h^7 + 62415*d.h^5*d.q^3 + 189*d.h^4*d.q*d.t - 731916*d.h^3*d.q^6 -
    101412*d.h^2*d.q^4*d.t - 524880*d.h*d.q^9 - 2781*d.h*d.q^2*d.t^2 - 34992*d.q^7*d.t -
    18*d.t^3

def f2222 (d : InvData R) : R :=
  237*d.h^4*d.q^2 + 3*d.h^3*d.t + 1908*d.h^2*d.q^5 + 24*d.h*d.q^3*d.t + 3888*d.q^8 -
    3*d.q*d.t^2

def f2223 (d : InvData R) : R :=
  258*d.h*d.j*d.q^2 - d.j*d.t

def f2233 (d : InvData R) : R :=
  1411*d.h^5*d.q^2 - 8*d.h^4*d.t - 105948*d.h^3*d.q^5 - 5688*d.h^2*d.q^3*d.t -
    501552*d.h*d.q^8 - 135*d.h*d.q*d.t^2 + 3888*d.q^6*d.t

def f2333 (d : InvData R) : R :=
  3933*d.h^2*d.j*d.q^2 - 15*d.h*d.j*d.t + 4860*d.j*d.q^5

def f3333 (d : InvData R) : R :=
  3912*d.h^6*d.q^2 - 11*d.h^5*d.t + 11398887*d.h^4*d.q^5 + 191349*d.h^3*d.q^3*d.t -
    20951460*d.h^2*d.q^8 + 72*d.h^2*d.q*d.t^2 - 367416*d.h*d.q^6*d.t - 6613488*d.q^11 -
    2673*d.q^4*d.t^2

def mainForm (d : InvData R) (r s : R) : Form R :=
  ⟨d.f0000,
   d.f0001,
   s*d.f0003,
   d.f0011,
   s*d.f0013,
   r^2*d.f0022+2*r*s*d.f0023+s^2*d.f0033,
   d.f0111,
   r*d.f0112+s*d.f0113,
   r^2*d.f0122+2*r*s*d.f0123+s^2*d.f0133,
   r^3*d.f0222+3*r^2*s*d.f0223+3*r*s^2*d.f0233+s^3*d.f0333,
   d.f1111,
   r*d.f1112+s*d.f1113,
   r^2*d.f1122+2*r*s*d.f1123+s^2*d.f1133,
   r^3*d.f1222+3*r^2*s*d.f1223+3*r*s^2*d.f1233+s^3*d.f1333,
   r^4*d.f2222+2*r^3*s*d.f2223+3*r^2*s^2*d.f2233+2*r*s^3*d.f2333+s^4*d.f3333⟩

def sideForm (d : InvData R) : Form R :=
  ⟨d.f0000,
   0,
   d.f0003,
   d.f0022,
   d.f0023,
   d.f0033,
   d.f0222,
   d.f0223,
   d.f0233,
   d.f0333,
   d.f2222,
   d.f2223,
   d.f2233,
   d.f2333,
   d.f3333⟩

end OAI.NumberTheory.Beal.Klein.InvData

end
end

/- OAI/NumberTheory/Beal/Klein/Linear.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Klein
open scoped Classical

variable {R S : Type}

namespace Vec

@[simp] lemma map_x (f : R → S) (v : Vec R) : (v.map f).x = f v.x := rfl
@[simp] lemma map_y (f : R → S) (v : Vec R) : (v.map f).y = f v.y := rfl
@[simp] lemma map_z (f : R → S) (v : Vec R) : (v.map f).z = f v.z := rfl

@[simp] lemma cast_x [IntCast R] (v : Vec ℤ) : (v.cast : Vec R).x = (v.x : R) := rfl
@[simp] lemma cast_y [IntCast R] (v : Vec ℤ) : (v.cast : Vec R).y = (v.y : R) := rfl
@[simp] lemma cast_z [IntCast R] (v : Vec ℤ) : (v.cast : Vec R).z = (v.z : R) := rfl

@[simp] lemma zero_x [Zero R] : (0 : Vec R).x = 0 := rfl
@[simp] lemma zero_y [Zero R] : (0 : Vec R).y = 0 := rfl
@[simp] lemma zero_z [Zero R] : (0 : Vec R).z = 0 := rfl

@[simp] lemma neg_x [Neg R] (v : Vec R) : (-v).x = -v.x := rfl
@[simp] lemma neg_y [Neg R] (v : Vec R) : (-v).y = -v.y := rfl
@[simp] lemma neg_z [Neg R] (v : Vec R) : (-v).z = -v.z := rfl

@[simp] lemma add_x [Add R] (u v : Vec R) : (u + v).x = u.x + v.x := rfl
@[simp] lemma add_y [Add R] (u v : Vec R) : (u + v).y = u.y + v.y := rfl
@[simp] lemma add_z [Add R] (u v : Vec R) : (u + v).z = u.z + v.z := rfl

@[simp] lemma sub_x [Sub R] (u v : Vec R) : (u - v).x = u.x - v.x := rfl
@[simp] lemma sub_y [Sub R] (u v : Vec R) : (u - v).y = u.y - v.y := rfl
@[simp] lemma sub_z [Sub R] (u v : Vec R) : (u - v).z = u.z - v.z := rfl

@[simp] lemma scale_x [Mul R] (r : R) (v : Vec R) : (v.scale r).x = r * v.x := rfl
@[simp] lemma scale_y [Mul R] (r : R) (v : Vec R) : (v.scale r).y = r * v.y := rfl
@[simp] lemma scale_z [Mul R] (r : R) (v : Vec R) : (v.scale r).z = r * v.z := rfl

@[simp] lemma e1_x [Zero R] [One R] : (e1 : Vec R).x = 1 := rfl
@[simp] lemma e1_y [Zero R] [One R] : (e1 : Vec R).y = 0 := rfl
@[simp] lemma e1_z [Zero R] [One R] : (e1 : Vec R).z = 0 := rfl

@[simp] lemma e2_x [Zero R] [One R] : (e2 : Vec R).x = 0 := rfl
@[simp] lemma e2_y [Zero R] [One R] : (e2 : Vec R).y = 1 := rfl
@[simp] lemma e2_z [Zero R] [One R] : (e2 : Vec R).z = 0 := rfl

@[simp] lemma e3_x [Zero R] [One R] : (e3 : Vec R).x = 0 := rfl
@[simp] lemma e3_y [Zero R] [One R] : (e3 : Vec R).y = 0 := rfl
@[simp] lemma e3_z [Zero R] [One R] : (e3 : Vec R).z = 1 := rfl

instance [AddCommGroup R] : AddCommGroup (Vec R) :=
 { add_assoc _ _ _ := by (first | apply Vec.ext | apply Mat.ext <;> apply Vec.ext) <;> simp [add_assoc]
 , zero_add _ := by (first | apply Vec.ext | apply Mat.ext <;> apply Vec.ext) <;> simp
  , add_zero _ := by (first | apply Vec.ext | apply Mat.ext <;> apply Vec.ext) <;> simp
 , neg_add_cancel _ := by (first | apply Vec.ext | apply Mat.ext <;> apply Vec.ext) <;> simp
  , add_comm _ _ := by (first | apply Vec.ext | apply Mat.ext <;> apply Vec.ext) <;> simp [add_comm]
 , sub_eq_add_neg _ _ := by (first | apply Vec.ext | apply Mat.ext <;> apply Vec.ext) <;> simp [sub_eq_add_neg]
 , nsmul := nsmulRec
 , zsmul := zsmulRec
}

variable [CommRing R]

lemma scale_scale (r s : R) (v : Vec R) : (v.scale s).scale r = v.scale (r * s) := by
  (first | apply Vec.ext | apply Mat.ext <;> apply Vec.ext) <;> simp [mul_assoc]

@[simp] lemma one_scale (v : Vec R) : v.scale 1 = v := by (first | apply Vec.ext | apply Mat.ext <;> apply Vec.ext) <;> simp
@[simp] lemma zero_scale (v : Vec R) : v.scale 0 = 0 := by (first | apply Vec.ext | apply Mat.ext <;> apply Vec.ext) <;> simp
@[simp] lemma scale_zero (r : R) : scale r 0 = 0 := by (first | apply Vec.ext | apply Mat.ext <;> apply Vec.ext) <;> simp

lemma add_scale (r s : R) (v : Vec R) : v.scale (r + s) = v.scale r + v.scale s := by
  (first | apply Vec.ext | apply Mat.ext <;> apply Vec.ext) <;> simp [add_mul]

lemma scale_add (r : R) (u v : Vec R) : (u + v).scale r = u.scale r + v.scale r := by
  (first | apply Vec.ext | apply Mat.ext <;> apply Vec.ext) <;> simp [mul_add]

lemma neg_scale (r : R) (v : Vec R) : v.scale (-r) = -(v.scale r) := by (first | apply Vec.ext | apply Mat.ext <;> apply Vec.ext) <;> simp

lemma dot_comm (u v : Vec R) : u.dot v = v.dot u := by unfold dot; ring

@[simp] lemma zero_dot (w : Vec R) : (0 : Vec R).dot w = 0 := by
  simp [dot]

lemma add_dot (u v w : Vec R) : (u + v).dot w = u.dot w + v.dot w := by
  simp [dot]
  ring

lemma scale_dot (r : R) (u w : Vec R) : (u.scale r).dot w = r * (u.dot w) := by
  simp [dot]
  ring

lemma neg_dot (u w : Vec R) : (-u).dot w = -(u.dot w) := by
  simp [dot]
  ring

@[simp] lemma dot_zero (w : Vec R) : w.dot 0 = 0 := by
  simp [dot]

lemma dot_add (u v w : Vec R) : w.dot (u + v) = w.dot u + w.dot v := by
  simp [dot]
  ring

lemma dot_scale (r : R) (u w : Vec R) : w.dot (u.scale r) = r * (w.dot u) := by
  simp [dot]
  ring

lemma dot_neg (u w : Vec R) : w.dot (-u) = -(w.dot u) := by
  simp [dot]
  ring

@[simp] lemma zero_cross (w : Vec R) : (0 : Vec R).cross w = 0 := by
  (first | apply Vec.ext | apply Mat.ext <;> apply Vec.ext) <;> simp [cross]

lemma add_cross (u v w : Vec R) : (u + v).cross w = u.cross w + v.cross w := by
  (first | apply Vec.ext | apply Mat.ext <;> apply Vec.ext) <;> simp [cross] <;> ring

lemma scale_cross (r : R) (u w : Vec R) : (u.scale r).cross w = (u.cross w).scale r := by
  (first | apply Vec.ext | apply Mat.ext <;> apply Vec.ext) <;> simp [cross] <;> ring

lemma neg_cross (u w : Vec R) : (-u).cross w = -(u.cross w) := by
  (first | apply Vec.ext | apply Mat.ext <;> apply Vec.ext) <;> simp [cross] <;> ring

@[simp] lemma cross_zero (w : Vec R) : w.cross 0 = 0 := by
  (first | apply Vec.ext | apply Mat.ext <;> apply Vec.ext) <;> simp [cross]

lemma cross_add (u v w : Vec R) : w.cross (u + v) = w.cross u + w.cross v := by
  (first | apply Vec.ext | apply Mat.ext <;> apply Vec.ext) <;> simp [cross] <;> ring

lemma cross_scale (r : R) (u w : Vec R) : w.cross (u.scale r) = (w.cross u).scale r := by
  (first | apply Vec.ext | apply Mat.ext <;> apply Vec.ext) <;> simp [cross] <;> ring

lemma cross_neg (u w : Vec R) : w.cross (-u) = -(w.cross u) := by
  (first | apply Vec.ext | apply Mat.ext <;> apply Vec.ext) <;> simp [cross] <;> ring

lemma cross_anticomm (u v : Vec R) : -(u.cross v) = v.cross u := by
  (first | apply Vec.ext | apply Mat.ext <;> apply Vec.ext) <;> simp [cross] <;> ring

@[simp] lemma cross_self (v : Vec R) : v.cross v = 0 := by
  (first | apply Vec.ext | apply Mat.ext <;> apply Vec.ext) <;> simp [cross, mul_comm]

lemma dot_cross_rotate (u v w : Vec R) : u.dot (v.cross w) = v.dot (w.cross u) := by
  simp only [dot, cross]
  ring

@[simp] lemma dot_self_cross (u v : Vec R) : u.dot (u.cross v) = 0 := by
  rw [dot_cross_rotate, dot_cross_rotate, cross_self, dot_zero]

@[simp] lemma dot_cross_self (u v : Vec R) : v.dot (u.cross v) = 0 := by
  rw [dot_cross_rotate, cross_self, dot_zero]

lemma cross_cross (u v w : Vec R) :
    u.cross (v.cross w) = v.scale (u.dot w) - w.scale (u.dot v) := by
  (first | apply Vec.ext | apply Mat.ext <;> apply Vec.ext) <;> simp [dot, cross] <;> ring

lemma sq_scale (r : R) (v : Vec R) : (v.scale r).sq = r^2 * v.sq := by
  unfold sq
  rw [scale_dot, dot_scale]
  ring

lemma sq_cross (u v : Vec R) : (u.cross v).sq = u.sq * v.sq - (u.dot v)^2 := by
  simp only [sq, dot, cross]
  ring

end Vec

namespace Mat

@[simp] lemma map_a (f : R → S) (A : Mat R) : (A.map f).a = A.a.map f := rfl
@[simp] lemma map_b (f : R → S) (A : Mat R) : (A.map f).b = A.b.map f := rfl
@[simp] lemma map_c (f : R → S) (A : Mat R) : (A.map f).c = A.c.map f := rfl

@[simp] lemma cast_a [IntCast R] (A : Mat ℤ) : (A.cast : Mat R).a = A.a.cast := rfl
@[simp] lemma cast_b [IntCast R] (A : Mat ℤ) : (A.cast : Mat R).b = A.b.cast := rfl
@[simp] lemma cast_c [IntCast R] (A : Mat ℤ) : (A.cast : Mat R).c = A.c.cast := rfl

@[simp] lemma one_a [Zero R] [One R] : (1 : Mat R).a = .e1 := rfl
@[simp] lemma one_b [Zero R] [One R] : (1 : Mat R).b = .e2 := rfl
@[simp] lemma one_c [Zero R] [One R] : (1 : Mat R).c = .e3 := rfl

@[simp] lemma add_a [Add R] (A B : Mat R) : (A + B).a = A.a + B.a := rfl
@[simp] lemma add_b [Add R] (A B : Mat R) : (A + B).b = A.b + B.b := rfl
@[simp] lemma add_c [Add R] (A B : Mat R) : (A + B).c = A.c + B.c := rfl

@[simp] lemma mul_a [Add R] [Mul R] (A B : Mat R) : (A * B).a = A.mulVec B.a := rfl
@[simp] lemma mul_b [Add R] [Mul R] (A B : Mat R) : (A * B).b = A.mulVec B.b := rfl
@[simp] lemma mul_c [Add R] [Mul R] (A B : Mat R) : (A * B).c = A.mulVec B.c := rfl

@[simp] lemma scale_a [Mul R] (r : R) (A : Mat R) : (A.scale r).a = A.a.scale r := rfl
@[simp] lemma scale_b [Mul R] (r : R) (A : Mat R) : (A.scale r).b = A.b.scale r := rfl
@[simp] lemma scale_c [Mul R] (r : R) (A : Mat R) : (A.scale r).c = A.c.scale r := rfl

@[simp] lemma transpose_transpose (A : Mat R) : A.transpose.transpose = A := rfl
lemma transpose_scale [Mul R] (r : R) (A : Mat R) :
    (A.scale r).transpose = A.transpose.scale r := rfl
@[simp] lemma transpose_one [Zero R] [One R] : (1 : Mat R).transpose = 1 := rfl
lemma adj_transpose [CommRing R] (A : Mat R) :
    A.transpose.adj = A.adj.transpose := by
  (first | apply Vec.ext | apply Mat.ext <;> apply Vec.ext) <;> simp [adj, transpose, Vec.cross, mul_comm]

variable [CommRing R]

@[simp] lemma one_mulVec (v : Vec R) : (1 : Mat R).mulVec v = v := by
  (first | apply Vec.ext | apply Mat.ext <;> apply Vec.ext) <;> simp [mulVec]

@[simp] lemma mulVec_zero (A : Mat R) : A.mulVec 0 = 0 := by simp [mulVec]

@[simp] lemma mulVec_e1 (A : Mat R) : A.mulVec .e1 = A.a := by simp [mulVec]
@[simp] lemma mulVec_e2 (A : Mat R) : A.mulVec .e2 = A.b := by simp [mulVec]
@[simp] lemma mulVec_e3 (A : Mat R) : A.mulVec .e3 = A.c := by simp [mulVec]

lemma mulVec_add (A : Mat R) (u v : Vec R) : A.mulVec (u + v) = A.mulVec u + A.mulVec v := by
  (first | apply Vec.ext | apply Mat.ext <;> apply Vec.ext) <;> simp [mulVec] <;> ring

lemma add_mulVec (A B : Mat R) (v : Vec R) : (A + B).mulVec v = A.mulVec v + B.mulVec v := by
  (first | apply Vec.ext | apply Mat.ext <;> apply Vec.ext) <;> simp [mulVec] <;> ring

lemma mulVec_neg (A : Mat R) (v : Vec R) : A.mulVec (-v) = -A.mulVec v := by
  (first | apply Vec.ext | apply Mat.ext <;> apply Vec.ext) <;> simp [mulVec] <;> ring

lemma mulVec_sub (A : Mat R) (u v : Vec R) : A.mulVec (u - v) = A.mulVec u - A.mulVec v := by
  simp only [sub_eq_add_neg, mulVec_add, mulVec_neg]

lemma mulVec_scale (A : Mat R) (r : R) (v : Vec R) :
    A.mulVec (v.scale r) = (A.mulVec v).scale r := by
  (first | apply Vec.ext | apply Mat.ext <;> apply Vec.ext) <;> simp [mulVec] <;> ring

lemma scale_mulVec (A : Mat R) (r : R) (v : Vec R) :
    (A.scale r).mulVec v = (A.mulVec v).scale r := by
  (first | apply Vec.ext | apply Mat.ext <;> apply Vec.ext) <;> simp [mulVec] <;> ring

lemma mulVec_mulVec (A B : Mat R) (v : Vec R) : A.mulVec (B.mulVec v) = (A * B).mulVec v := by
  conv => lhs; rhs; rw [mulVec]
  conv => rhs; rw [mulVec]
  simp only [mulVec_add, mulVec_scale, mul_a, mul_b, mul_c]

instance : Monoid (Mat R) where
  one_mul _ := by apply Mat.ext <;> simp
  mul_one _ := by apply Mat.ext <;> simp
  mul_assoc _ _ _ := by apply Mat.ext <;> simp [mulVec_mulVec]

lemma scale_mul (A B : Mat R) (r : R) : A.scale r * B = (A * B).scale r := by
  apply Mat.ext <;> simp [scale_mulVec]

lemma mul_scale (A B : Mat R) (r : R) : A * B.scale r = (A * B).scale r := by
  apply Mat.ext <;> simp [mulVec_scale]

@[simp] lemma one_scale (A : Mat R) : A.scale 1 = A := by apply Mat.ext <;> simp

lemma scale_scale (r s : R) (A : Mat R) : (A.scale s).scale r = A.scale (r * s) := by
  apply Mat.ext <;> simp [Vec.scale_scale]

lemma dot_mulVec (A : Mat R) (u v : Vec R) :
    u.dot (A.mulVec v) = (A.transpose.mulVec u).dot v := by
  simp [Vec.dot, mulVec, transpose]
  ring

lemma transpose_mulVec (A : Mat R) (v : Vec R) :
    A.transpose.mulVec v = ⟨A.a.dot v, A.b.dot v, A.c.dot v⟩ := by
  (first | apply Vec.ext | apply Mat.ext <;> apply Vec.ext) <;> simp [Vec.dot, mulVec, transpose, mul_comm]

lemma transpose_mul (A B : Mat R) :
    (A * B).transpose = B.transpose * A.transpose := by
  (first | apply Vec.ext | apply Mat.ext <;> apply Vec.ext) <;> simp [mulVec, transpose, mul_comm]

@[simp] lemma det_one : det (1 : Mat R) = 1 := by simp [det, Vec.dot, Vec.cross]

@[simp] lemma det_transpose (A : Mat R) : A.transpose.det = A.det := by
  simp only [transpose, det, Vec.dot, Vec.cross]
  ring

lemma det_scale (A : Mat R) (r : R) : (A.scale r).det = r^3 * A.det := by
  simp [det, Vec.scale_dot, Vec.dot_scale, Vec.scale_cross, Vec.cross_scale]
  ring

lemma adj_scale (A : Mat R) (r : R) : (A.scale r).adj = A.adj.scale (r^2) := by
  simp [adj, Vec.scale_cross, Vec.cross_scale, Vec.scale_scale, pow_two, ← transpose_scale]
  rfl

lemma adj_mul_self (A : Mat R) : A.adj * A = scale A.det 1 := by
  have h₁ := Vec.dot_cross_rotate A.a A.b A.c
  have h₂ := Vec.dot_cross_rotate A.c A.a A.b
  (first | apply Vec.ext | apply Mat.ext <;> apply Vec.ext) <;> simp [adj, det, transpose_mulVec, Vec.dot_comm (Vec.cross _ _), ← h₁, h₂]

lemma mul_adj_self (A : Mat R) : A * A.adj = scale A.det 1 := by
  simpa only [adj_transpose, transpose_mul, transpose_transpose, det_transpose,
    transpose_scale, transpose_one] using congrArg transpose (adj_mul_self A.transpose)

set_option maxHeartbeats 600000 in
lemma mulVec_cross (A : Mat R) (u v : Vec R) :
    (A.mulVec u).cross (A.mulVec v) = A.adj.transpose.mulVec (u.cross v) := by
  (first | apply Vec.ext | apply Mat.ext <;> apply Vec.ext) <;> simp [adj, mulVec, Vec.cross] <;> ring

lemma adj_mul (A B : Mat R) : (A * B).adj = B.adj * A.adj := by
  apply Function.LeftInverse.injective transpose_transpose
  rw [transpose_mul, adj, transpose_transpose]
  conv => rhs; rhs; rw [adj, transpose_transpose]
  apply Mat.ext <;> simp [mulVec_cross]

lemma det_mul (A B : Mat R) : (A * B).det = A.det * B.det := by
  rw [det, mul_a, mul_b, mul_c, mulVec_cross, dot_mulVec, transpose_transpose, mulVec_mulVec,
    adj_mul_self, scale_mulVec, one_mulVec, Vec.scale_dot]
  rfl

end Mat

end OAI.NumberTheory.Beal.Klein

end
end
end

/- OAI/NumberTheory/Beal/Klein/PhysicalPackSurd.lean -/
section
noncomputable section

namespace OAI.NumberTheory.Beal.Klein.Pack

section

inductive Signed
| z
| pos (p : P)
| neg (p : P)
| diff (p q : P)

namespace Signed

def left : Signed → P := Signed.rec .zero id (fun _ => .zero) (fun a _ => a)

def right : Signed → P := Signed.rec .zero (fun _ => .zero) id (fun _ a => a)

def eval (x : ℕ → ℝ) (a : Signed) := a.left.eval x - a.right.eval x

def opposite : Signed → Signed := Signed.rec z neg pos (fun a b => diff b a)

def add : Signed → Signed → Signed :=
  Signed.rec id
    (fun a => Signed.rec
      (pos a)
      (fun c => pos (a.add c))
      (fun d => diff a d)
      (fun c d => diff (a.add c) d))
    (fun b => Signed.rec
      (neg b)
      (fun c => diff c b)
      (fun d => neg (b.add d))
      (fun c d => diff c (b.add d)))
    (fun a b => Signed.rec
      (diff a b)
      (fun c => diff (a.add c) b)
      (fun d => diff a (b.add d))
      (fun c d => diff (a.add c) (b.add d)))

def mul : Signed → Signed → Signed :=
  Signed.rec (fun _ => z)
    (fun a => Signed.rec z
      (fun c => pos (a.mul c))
      (fun d => neg (a.mul d))
      (fun c d => diff (a.mul c) (a.mul d)))
    (fun b => Signed.rec z
      (fun c => neg (b.mul c))
      (fun d => pos (b.mul d))
      (fun c d => diff (b.mul d) (b.mul c)))
    (fun a b => Signed.rec z
      (fun c => diff (a.mul c) (b.mul c))
      (fun d => diff (b.mul d) (a.mul d))
      (fun c d => diff ((a.mul c).add (b.mul d)) ((a.mul d).add (b.mul c))))

def num (n : ℕ) : Signed := if n = 0 then .z else .pos (.num n)

end Signed
end

namespace Signed
variable (x : ℕ → ℝ)

private theorem eval_z : z.eval x = 0 := by
  simp [eval, left, right]

private theorem eval_num (n : ℕ) : (num n).eval x = n := by
  by_cases h : n = 0
  · simp [num, h, eval_z]
  · simp [num, h, eval, left, right, P.eval]

private theorem eval_opposite (a : Signed) :
    a.opposite.eval x = - a.eval x := by
  cases a <;> simp [eval, left, right, opposite]

private theorem eval_add (a b : Signed) :
    (a.add b).eval x = a.eval x + b.eval x := by
  cases a <;> cases b <;> simp [eval, left, right, add, P.eval] <;> ring

private theorem eval_mul (a b : Signed) :
    (a.mul b).eval x = a.eval x * b.eval x := by
  cases a <;> cases b <;> simp [eval, left, right, mul, P.eval] <;> ring
end Signed

section

def root : ℝ := Real.sqrt 108

structure Frac where
  d : ℕ
  a : Signed
  b : Signed

namespace Frac

def eval (x : ℕ → ℝ) (u : Frac) :=
  (u.a.eval x + u.b.eval x * root) / ((u.d+1 : ℕ) : ℝ)

def num (n : ℕ) : Frac := ⟨0, .num n, .z⟩

def neg (u : Frac) : Frac := ⟨u.d, u.a.opposite, u.b.opposite⟩

def add (u v : Frac) : Frac :=
  bif u.d == v.d then ⟨u.d, u.a.add v.a, u.b.add v.b⟩
  else
    let d := Nat.lcm (u.d+1) (v.d+1)
    let m := Signed.num (d/(u.d+1))
    let n := Signed.num (d/(v.d+1))
    ⟨d-1, (m.mul u.a).add (n.mul v.a), (m.mul u.b).add (n.mul v.b)⟩

def mul (u v : Frac) : Frac :=
  ⟨(u.d+1)*(v.d+1)-1, (u.a.mul v.a).add ((u.b.mul v.b).mul (.num 108)),
    (u.b.mul v.a).add (u.a.mul v.b)⟩

def pow (u : Frac) : ℕ → Frac :=
  Nat.rec (.num 1) (fun _ v => v.mul u)

end Frac
end

private theorem root_sq : root ^ 2 = 108 := Real.sq_sqrt (by norm_num)

@[local simp] theorem simpNumberTheoryBealKleinPhysicalPackSurdSignedeval_z : OAI.fieldType (@Signed.eval_z) := @Signed.eval_z
@[local simp] theorem simpNumberTheoryBealKleinPhysicalPackSurdSignedeval_num : OAI.fieldType (@Signed.eval_num) := @Signed.eval_num
@[local simp] theorem simpNumberTheoryBealKleinPhysicalPackSurdSignedeval_opposite : OAI.fieldType (@Signed.eval_opposite) := @Signed.eval_opposite
@[local simp] theorem simpNumberTheoryBealKleinPhysicalPackSurdSignedeval_add : OAI.fieldType (@Signed.eval_add) := @Signed.eval_add
@[local simp] theorem simpNumberTheoryBealKleinPhysicalPackSurdSignedeval_mul : OAI.fieldType (@Signed.eval_mul) := @Signed.eval_mul

namespace Frac

variable (x : ℕ → ℝ) (u v : Frac)

private theorem eval_num (n : ℕ) : (num n).eval x = n := by simp [num, eval]

private theorem eval_neg : u.neg.eval x = -u.eval x := by
  simp [neg, eval]
  ring

private theorem eval_add : (u.add v).eval x = u.eval x + v.eval x := by
  unfold add
  cases h : (u.d == v.d)
  case true =>
    simp [eval, eq_of_beq h]
    ring
  have hp : 0 < Nat.lcm (u.d+1) (v.d+1) := Nat.lcm_pos (by omega) (by omega)
  simp only [Bool.cond_false, eval, Signed.eval_add, Signed.eval_mul, Signed.eval_num,
    Nat.sub_add_cancel hp]
  rw [Nat.cast_div_charZero (Nat.dvd_lcm_left ..), Nat.cast_div_charZero (Nat.dvd_lcm_right ..)]
  field_simp
  ring

private theorem eval_mul : (u.mul v).eval x = u.eval x * v.eval x := by
  have hp : 0 < (u.d+1)*(v.d+1) := by positivity
  simp only [eval, mul, Signed.eval_add, Signed.eval_mul, Signed.eval_num, Nat.sub_add_cancel hp,
    Nat.cast_mul, div_mul_div_comm]
  congr 1
  push_cast
  linear_combination -(u.b.eval x) * v.b.eval x * root_sq

private theorem eval_pow (n : ℕ) : (u.pow n).eval x = u.eval x ^ n := by
  unfold pow
  induction n <;> simp [eval_num, eval_mul, pow_succ, *]

end Frac

section

inductive E
| var (i : ℕ)
| num (n : ℕ)
| radical
| neg (u : E)
| add (u v : E)
| sub (u v : E)
| mul (u v : E)
| pow (u : E) (n : ℕ)
| divN (u : E) (d : ℕ) 
| divR (u : E)

namespace E

def lit (n : ℕ) : ℝ := if n = 0 then 0 else if n = 1 then 1 else n

def eval (x : ℕ → ℝ) : E → ℝ :=
  E.rec x lit root
    (fun _ a => -a)
    (fun _ _ a b => a + b)
    (fun _ _ a b => a - b)
    (fun _ _ a b => a * b)
    (fun _ n a => a ^ n)
    (fun _ d a => a / lit (d+1))
    (fun _ a => a / root)

def frac : E → Frac :=
  E.rec
    (fun i => ⟨0, .pos (.var i), .z⟩)
    Frac.num
    ⟨0, .z, .num 1⟩
    (fun _ => Frac.neg)
    (fun _ _ => Frac.add)
    (fun _ _ a b => a.add b.neg)
    (fun _ _ => Frac.mul)
    (fun _ n a => a.pow n)
    (fun _ d a => a.mul ⟨d, .num 1, .z⟩)
    (fun _ a => a.mul ⟨107, .z, .num 1⟩)

def check (plan : Plan) (mode : Option ℕ) (u v : E) : Bool :=
  let f := (u.sub v).frac
  P.check plan mode f.a.left f.a.right &&
    P.check plan mode f.b.left f.b.right

end E
end

namespace E

private lemma lit_eq (n : ℕ) : lit n = n := by unfold lit; split_ifs <;> simp_all

private theorem frac_ok (x : ℕ → ℝ) (u : E) :
    u.frac.eval x = u.eval x := by
  unfold frac eval
  induction u <;> simp only [Frac.eval_add, Frac.eval_neg, Frac.eval_num, lit_eq,
    Frac.eval_mul, Frac.eval_pow, sub_eq_add_neg, *]
  case var => simp [Frac.eval, Signed.eval, Signed.left, Signed.right, P.eval]
  case radical => simp [Frac.eval]
  case divN => simp [Frac.eval, div_eq_mul_inv]
  case divR =>
    have hr : root / 108 = root⁻¹ := by
      have hp : 0 < root := by unfold root; positivity
      field_simp
      linear_combination root_sq
    simp only [Frac.eval, Signed.eval_num, Signed.eval_z]
    push_cast
    rw [one_mul, zero_add, hr, ← div_eq_mul_inv]

theorem equal (plan : Plan) (x : ℕ → ℝ) (u v : E)
    (h : check plan none u v = true) : u.eval x = v.eval x := by
  simp only [check, Bool.and_eq_true] at h
  apply sub_eq_zero.mp
  change (u.sub v).eval x = 0
  rw [← frac_ok, Frac.eval]
  simp only [Signed.eval, P.equal x h.1, P.equal x h.2]
  simp

theorem le (plan : Plan) (fuel : ℕ) (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i) (u v : E)
    (h : check plan (some fuel) u v = true) : u.eval x ≤ v.eval x := by
  simp only [check, Bool.and_eq_true] at h
  apply sub_nonpos.mp
  change (u.sub v).eval x ≤ 0
  rw [← frac_ok, Frac.eval]
  apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
  exact add_nonpos (sub_nonpos.mpr (P.le hx h.1))
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (P.le hx h.2)) (Real.sqrt_nonneg _))

end E
end OAI.NumberTheory.Beal.Klein.Pack

end
end

/- OAI/NumberTheory/Beal/Klein/RealGeometry.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Klein
open scoped Classical

open Vec Mat

lemma Vec.sq_nonneg' (v : Vec ℝ) : 0 ≤ v.sq := by
  unfold sq dot
  nlinarith

lemma Vec.dot_bound (u v : Vec ℝ) : (u.dot v)^2 ≤ u.sq * v.sq := by
  have := (u.cross v).sq_nonneg'
  rwa [sq_cross, sub_nonneg] at this

lemma Mat.det_bound (A : Mat ℝ) :
    A.det^2 ≤ A.a.sq * (A.b.sq * A.c.sq) := by
  apply (Vec.dot_bound _ _).trans
  rw [Vec.sq_cross]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) A.a.sq_nonneg'

lemma Mat.coord_bound (A : Mat ℝ) (u : Vec ℝ) :
    let s := (A.mulVec u).sq
    A.det^2 * u.x^2 ≤ s * (A.b.sq * A.c.sq) ∧
    A.det^2 * u.y^2 ≤ s * (A.c.sq * A.a.sq) ∧
    A.det^2 * u.z^2 ≤ s * (A.a.sq * A.b.sq) := by
  have h (v w : Vec ℝ) : ((v.cross w).dot (A.mulVec u))^2 ≤
      (A.mulVec u).sq * (v.sq * w.sq) := by
    rw [Vec.dot_comm]
    exact det_bound ⟨_,v,w⟩
  have e : u.scale A.det = A.adj.mulVec (A.mulVec u) := by
    rw [mulVec_mulVec, adj_mul_self, scale_mulVec, one_mulVec]
  rw [adj, transpose_mulVec] at e
  dsimp only
  simp only [← mul_pow, ← scale_x, ← scale_y, ← scale_z, e]
  exact ⟨h .., h .., h ..⟩

private def phys (A : Mat ℝ) (v : Vec ℤ) : Vec ℝ := A.mulVec v.cast

private lemma finiteHeight (A : Mat ℝ) (hA : A.det ^ 2 = 108) :
    Northcott (fun v => (phys A v).sq) := by
  constructor
  intro B
  let S (u v : Vec ℝ) := {n : ℤ | (108:ℝ) * (n:ℝ)^2 ≤ B * (u.sq * v.sq)}
  have fin (u v : Vec ℝ) : (S u v).Finite := by
    obtain ⟨N, hN⟩ := exists_nat_gt (B * (u.sq * v.sq) + 1)
    apply (Set.finite_Icc (-(N:ℤ)) N).subset
    intro n hn
    change 108 * (n:ℝ)^2 ≤ _ at hn
    have : -(N:ℝ) ≤ (n:ℝ) ∧ (n:ℝ) ≤ (N:ℝ) := by
      constructor <;> linarith [sq_nonneg ((n:ℝ) + 1), sq_nonneg ((n:ℝ) - 1), sq_nonneg (n:ℝ)]
    change -(N:ℤ) ≤ n ∧ n ≤ (N:ℤ)
    exact_mod_cast this
  apply (((fin A.b A.c).prod ((fin A.c A.a).prod (fin A.a A.b))).image
    (fun p => (⟨p.1, p.2.1, p.2.2⟩ : Vec ℤ))).subset
  intro v hv
  have h := coord_bound A v.cast
  dsimp only at h
  rw [hA] at h
  refine ⟨(v.x, v.y, v.z), ⟨h.1.trans ?_, h.2.1.trans ?_, h.2.2.trans ?_⟩, rfl⟩
  all_goals exact mul_le_mul_of_nonneg_right hv (mul_nonneg (sq_nonneg' _) (sq_nonneg' _))

private lemma shortest (A : Mat ℝ) (hA : A.det ^ 2 = 108) :
    ∃ B : Mat ℤ, B.det = 1 ∧ (phys A B.a).sq ≤ (phys A B.b).sq ∧
      ∀ v w, det ⟨B.a, v, w⟩ = 1 → (phys A B.b).sq ≤ (phys A v).sq := by
  have := finiteHeight A hA
  obtain ⟨u, ⟨v, w, h⟩, hu⟩ := Northcott.exists_min_image (fun v => (phys A v).sq)
    {u | ∃ v w, det ⟨u, v, w⟩ = 1}
    ⟨.e1, .e2, .e3, (det_one (R := ℤ))⟩
  obtain ⟨v', ⟨w', h'⟩, hv⟩ := Northcott.exists_min_image (fun v => (phys A v).sq)
    {v | ∃ w, det ⟨u, v, w⟩ = 1} ⟨v, w, h⟩
  exact ⟨⟨u,v',w'⟩, h', hu _ ⟨w', u, (dot_cross_rotate u v' w').symm.trans h'⟩,
    fun v w e => hv _ ⟨w, e⟩⟩

private lemma phys_add_scale (A : Mat ℝ) (v u : Vec ℤ) (n : ℤ) :
    phys A (v + u.scale n) = phys A v + (phys A u).scale (n:ℝ) := by
  unfold phys
  rw [← mulVec_scale, ← mulVec_add]
  congr 1
  apply Vec.ext <;> simp

private lemma phys_vol (A : Mat ℝ) {u v w : Vec ℤ} (h : det ⟨u,v,w⟩ = 1) :
    (phys A u).dot ((phys A v).cross (phys A w)) = A.det := by
  have hc := congrArg (fun z : ℤ => (z : ℝ)) h
  have hc' : det (⟨u.cast,v.cast,w.cast⟩ : Mat ℝ) = 1 := by
    simpa [det, Vec.dot, cross] using hc
  exact (det_mul A ⟨u.cast,v.cast,w.cast⟩).trans (by rw [hc', mul_one])

private lemma shift (u v : Vec ℝ) (hu : 0 < u.sq) :
    ∃ n : ℤ, (u.dot (v + u.scale (n:ℝ)))^2 ≤ u.sq^2 / 4 := by
  refine ⟨-round (u.dot v / u.sq), ?_⟩
  have hb := mul_le_mul_of_nonneg_right (abs_sub_round (u.dot v / u.sq)) hu.le
  have he (x : ℝ) : |x| * u.sq = |x * u.sq| := by rw [abs_mul, abs_of_pos hu]
  rw [he, sub_mul, div_mul_cancel₀ _ hu.ne'] at hb
  rw [dot_add, dot_scale, ← Vec.sq, Int.cast_neg, neg_mul, ← sub_eq_add_neg]
  exact (sq_le_sq.mpr (hb.trans (le_abs_self _))).trans_eq (by ring)

private lemma areaLower (A : Mat ℝ) (u : Vec ℤ) (hu : 0 < (phys A u).sq) (b : ℝ)
    (hmin : ∀ v w, det ⟨u,v,w⟩ = 1 → b ≤ (phys A v).sq)
    (v w : Vec ℤ) (h : det ⟨u,v,w⟩ = 1) :
    (phys A u).sq * (b - (phys A u).sq/4) ≤ ((phys A u).cross (phys A v)).sq := by
  obtain ⟨n, hn⟩ := shift _ (phys A v) hu
  have hv := hmin (v + u.scale n) w (by simpa [det, add_cross, scale_cross, dot_add, dot_scale] using h)
  rw [phys_add_scale] at hv
  have hs := sq_cross (phys A u) (phys A v + (phys A u).scale (n:ℝ))
  rw [cross_add, cross_scale, Vec.cross_self, scale_zero, add_zero] at hs
  rw [hs]
  linarith only [mul_le_mul_of_nonneg_left hv hu.le, hn]

private lemma areaArea (u v w : Vec ℝ) :
    (u.cross v).sq * (u.cross w).sq - ((u.cross v).dot (u.cross w))^2 =
      (u.dot (v.cross w))^2 * u.sq := by
  rw [← sq_cross, Vec.cross_cross, Vec.dot_comm _ u, Vec.dot_self_cross, zero_scale, sub_zero,
    sq_scale, Vec.dot_comm _ w, Vec.dot_cross_rotate]

private lemma areaCalc {a b c e f : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hc : a * (b-a/4) ≤ c) (hc' : c ≤ a*b)
    (he : a * (b-a/4) ≤ e) (hf : f ≤ c^2 / 4)
    (hvol : c*e - f = 108*a) :
    a * (b-a/4)^2 ≤ 144 := by
  have hcp : 0 < c := (mul_pos ha (by linarith : 0 < b-a/4)).trans_le hc
  have hc3 : c ≤ 3 * (a * (b-a/4)) := by
    linarith [mul_le_mul_of_nonneg_left hab ha.le, sq_nonneg a]
  apply le_of_mul_le_mul_left _ ha
  linarith only [hf, hvol, mul_le_mul_of_nonneg_left he hcp.le,
    mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr hc3)]

private lemma sizeCalc {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (h : a * (b-a/4)^2 ≤ 144) :
    a ≤ 7.72 ∧ (1 ≤ 0.114 * a ^ 2 → b ≤ 7.72) := by
  have ha7 : a ≤ 7.72 := by
    by_contra! hn
    have : (7.72 : ℝ) * 5^2 ≤ a * (b-a/4)^2 :=
      mul_le_mul hn.le (pow_le_pow_left₀ (by norm_num) (by linarith) _) (by norm_num) ha.le
    linarith
  refine ⟨ha7, fun hlo => ?_⟩
  by_contra! hn
  have ha2 : 2.96 ≤ a := by
    apply (sq_le_sq₀ (by norm_num) ha.le).mp
    linarith
  have h' : a * (7.72 - a/4)^2 ≤ 144 :=
    le_trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by linarith) (by linarith) _) ha.le) h
  have hp : 0 ≤ 7.72^2 - 7.72/2*(a+2.96) + (a^2 + a*2.96 + 2.96^2)/16 := by
    linarith [sq_nonneg a]
  linarith only [h', mul_nonneg (sub_nonneg.mpr ha2) hp]

theorem hermite (A : Mat ℝ) (hA : A.det ^ 2 = 108) :
    ∃ B : Mat ℤ, B.det = 1 ∧ (A.mulVec B.a.cast).sq ≤ 7.72 ∧
      (1 ≤ 0.114 * (A.mulVec B.a.cast).sq ^ 2 → (A.mulVec B.b.cast).sq ≤ 7.72) := by
  obtain ⟨B, hB, hab, hmin⟩ := shortest A hA
  refine ⟨B, hB, ?_⟩
  have ha : 0 < (phys A B.a).sq := by
    have hx := det_bound ⟨phys A B.a, phys A B.b, phys A B.c⟩
    dsimp only [det] at hx
    rw [phys_vol A (show det ⟨B.a, B.b, B.c⟩ = 1 from hB), hA] at hx
    exact pos_of_mul_pos_left ((by norm_num : (0:ℝ) < 108).trans_le hx)
      (mul_nonneg (sq_nonneg' _) (sq_nonneg' _))
  apply sizeCalc ha hab
  have hc := areaLower A B.a ha _ hmin B.b B.c hB
  have hcp := (mul_pos ha (by linarith)).trans_le hc
  obtain ⟨n, hn⟩ := shift _ ((phys A B.a).cross (phys A B.c)) hcp
  let w := B.c + B.b.scale n
  have hw : det ⟨B.a, B.b, w⟩ = 1 := by
    simpa [det, w, cross_add, cross_scale] using hB
  have hw' : det ⟨B.a, w, -B.b⟩ = 1 := by
    dsimp only [det]
    rw [cross_neg, Vec.cross_anticomm]
    exact hw
  have hvol := areaArea (phys A B.a) (phys A B.b) (phys A w)
  rw [phys_vol A hw, hA] at hvol
  refine areaCalc ha hab hc ?_ (areaLower A B.a ha _ hmin _ _ hw') ?_ hvol
  · rw [sq_cross]
    exact sub_le_self _ (sq_nonneg _)
  · rwa [phys_add_scale, cross_add, cross_scale]

end OAI.NumberTheory.Beal.Klein

end
end
end
