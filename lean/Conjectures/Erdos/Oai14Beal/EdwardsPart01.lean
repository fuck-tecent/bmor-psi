import Mathlib

/-
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, expand tactics and check certificates.
-/

/- OAI/NumberTheory/Beal/Edwards/Form.lean -/
section
section

namespace OAI.NumberTheory.Beal.Edwards

structure Form (R : Type) where
  (a0 : R) (a1 : R) (a2 : R) (a3 : R) (a4 : R) (a5 : R) (a6 : R)
  (a7 : R) (a8 : R) (a9 : R) (a10 : R) (a11 : R) (a12 : R)

inductive Slot where
  | i0 | i1 | i2 | i3 | i4 | i5 | i6 | i7 | i8 | i9 | i10 | i11 | i12

def Slot.deg : Slot → ℕ
  | .i0 => 0
  | .i1 => 1
  | .i2 => 2
  | .i3 => 3
  | .i4 => 4
  | .i5 => 5
  | .i6 => 6
  | .i7 => 7
  | .i8 => 8
  | .i9 => 9
  | .i10 => 10
  | .i11 => 11
  | .i12 => 12

variable {R S : Type}

namespace Form

def get (v : Form R) : Slot → R
  | .i0 => v.a0
  | .i1 => v.a1
  | .i2 => v.a2
  | .i3 => v.a3
  | .i4 => v.a4
  | .i5 => v.a5
  | .i6 => v.a6
  | .i7 => v.a7
  | .i8 => v.a8
  | .i9 => v.a9
  | .i10 => v.a10
  | .i11 => v.a11
  | .i12 => v.a12

def ofFn (f : Slot → R) : Form R :=
  ⟨f .i0, f .i1, f .i2, f .i3, f .i4, f .i5, f .i6, f .i7, f .i8, f .i9, f .i10, f .i11, f .i12⟩

lemma get_ofFn (f : Slot → R) (i : Slot) : (ofFn f).get i = f i := by
  cases i <;> rfl

lemma ext {v w : Form R} (h : ∀ i, v.get i = w.get i) : v = w :=
  congrArg ofFn (funext h)

def map (f : R → S) (v : Form R) : Form S :=
  ⟨f v.a0, f v.a1, f v.a2, f v.a3, f v.a4, f v.a5, f v.a6, f v.a7, f v.a8, f v.a9, f v.a10,
   f v.a11, f v.a12⟩

lemma get_map (f : R → S) (v : Form R) (i : Slot) :
    (v.map f).get i = f (v.get i) := by
  cases i <;> rfl

def swap (v : Form R) : Form R :=
  ⟨v.a12, v.a11, v.a10, v.a9, v.a8, v.a7, v.a6, v.a5, v.a4, v.a3, v.a2, v.a1, v.a0⟩

lemma map_swap (f : R → S) (v : Form R) :
    v.swap.map f = (v.map f).swap := rfl

def scale [Mul R] [Pow R ℕ] (v : Form R) (a : R) : Form R :=
  ⟨a^0 * v.a0, a^1 * v.a1, a^2 * v.a2, a^3 * v.a3, a^4 * v.a4, a^5 * v.a5, a^6 * v.a6, a^7 * v.a7,
   a^8 * v.a8, a^9 * v.a9, a^10 * v.a10, a^11 * v.a11, a^12 * v.a12⟩

lemma get_scale [Mul R] [Pow R ℕ] (v : Form R) (a : R) (i : Slot) :
    (v.scale a).get i = a^i.deg * v.get i := by
  cases i <;> rfl

def shear [Add R] [Mul R] [SMul ℕ R] (v : Form R) (a : R) : Form R :=
  ⟨v.a0,
   v.a1 + a * v.a0,
   v.a2 + a * ((2 : ℕ) • v.a1 + a * v.a0),
   v.a3 + a * ((3 : ℕ) • v.a2 + a * ((3 : ℕ) • v.a1 + a * v.a0)),
   v.a4 + a * ((4 : ℕ) • v.a3 + a * ((6 : ℕ) • v.a2 + a * ((4 : ℕ) • v.a1 + a * v.a0))),
   v.a5 + a * ((5 : ℕ) • v.a4 + a * ((10 : ℕ) • v.a3 + a * ((10 : ℕ) • v.a2 + a * ((5 : ℕ) • v.a1 + a * v.a0)))),
   v.a6 + a * ((42 : ℕ) • v.a5 + a * ((105 : ℕ) • v.a4 + a * ((140 : ℕ) • v.a3 + a * ((105 : ℕ) • v.a2 + a * ((42 : ℕ) • v.a1 +
     a * ((7 : ℕ) • v.a0)))))),
   v.a7 + a * (v.a6 + a * ((21 : ℕ) • v.a5 + a * ((35 : ℕ) • v.a4 + a * ((35 : ℕ) • v.a3 + a * ((21 : ℕ) • v.a2 + a * ((7 : ℕ) •
     v.a1 + a * v.a0)))))),
   v.a8 + a * ((8 : ℕ) • v.a7 + a * ((4 : ℕ) • v.a6 + a * ((56 : ℕ) • v.a5 + a * ((70 : ℕ) • v.a4 + a * ((56 : ℕ) • v.a3 + a *
     ((28 : ℕ) • v.a2 + a * ((8 : ℕ) • v.a1 + a * v.a0))))))),
   v.a9 + a * ((9 : ℕ) • v.a8 + a * ((36 : ℕ) • v.a7 + a * ((12 : ℕ) • v.a6 + a * ((126 : ℕ) • v.a5 + a * ((126 : ℕ) • v.a4 + a
     * ((84 : ℕ) • v.a3 + a * ((36 : ℕ) • v.a2 + a * ((9 : ℕ) • v.a1 + a * v.a0)))))))),
   v.a10 + a * ((10 : ℕ) • v.a9 + a * ((45 : ℕ) • v.a8 + a * ((120 : ℕ) • v.a7 + a * ((30 : ℕ) • v.a6 + a * ((252 : ℕ) • v.a5 +
     a * ((210 : ℕ) • v.a4 + a * ((120 : ℕ) • v.a3 + a * ((45 : ℕ) • v.a2 + a * ((10 : ℕ) • v.a1 + a * v.a0))))))))),
   v.a11 + a * ((11 : ℕ) • v.a10 + a * ((55 : ℕ) • v.a9 + a * ((165 : ℕ) • v.a8 + a * ((330 : ℕ) • v.a7 + a * ((66 : ℕ) • v.a6 +
     a * ((462 : ℕ) • v.a5 + a * ((330 : ℕ) • v.a4 + a * ((165 : ℕ) • v.a3 + a * ((55 : ℕ) • v.a2 + a * ((11 : ℕ) • v.a1 + a *
     v.a0)))))))))),
   v.a12 + a * ((12 : ℕ) • v.a11 + a * ((66 : ℕ) • v.a10 + a * ((220 : ℕ) • v.a9 + a * ((495 : ℕ) • v.a8 + a * ((792 : ℕ) • v.a7
     + a * ((132 : ℕ) • v.a6 + a * ((792 : ℕ) • v.a5 + a * ((495 : ℕ) • v.a4 + a * ((220 : ℕ) • v.a3 + a * ((66 : ℕ) • v.a2 + a
     * ((12 : ℕ) • v.a1 + a * v.a0)))))))))))⟩

def hor10 [Add R] [Mul R] [Pow R ℕ] [SMul ℕ R] (m : R) (n : ℕ)
    (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 : R) : R :=
  m^10 * c0 + n • (m^9 * c1 + n • (m^8 * c2 + n • (m^7 * c3 + n • (m^6 * c4 + n • (m^5 * c5 + n •
    (m^4 * c6 + n • (m^3 * c7 + n • (m^2 * c8 + n • (m^1 * c9 + n • c10)))))))))

def eval [Add R] [Sub R] [Mul R] [Pow R ℕ] [SMul ℕ R]
    (v : Form R) (m : R) (n : ℕ) : R × R :=
  let a := hor10 m n v.a0 ((10 : ℕ) • v.a1) ((45 : ℕ) • v.a2) ((120 : ℕ) • v.a3) ((210 : ℕ) • v.a4) ((252 : ℕ) • v.a5) ((30 : ℕ) •
    v.a6) ((120 : ℕ) • v.a7) ((45 : ℕ) • v.a8) ((10 : ℕ) • v.a9) v.a10
  let b := hor10 m n v.a1 ((10 : ℕ) • v.a2) ((45 : ℕ) • v.a3) ((120 : ℕ) • v.a4) ((210 : ℕ) • v.a5) ((36 : ℕ) • v.a6) ((210 : ℕ) •
    v.a7) ((120 : ℕ) • v.a8) ((45 : ℕ) • v.a9) ((10 : ℕ) • v.a10) v.a11
  let c := hor10 m n v.a2 ((10 : ℕ) • v.a3) ((45 : ℕ) • v.a4) ((120 : ℕ) • v.a5) ((30 : ℕ) • v.a6) ((252 : ℕ) • v.a7) ((210 : ℕ) •
    v.a8) ((120 : ℕ) • v.a9) ((45 : ℕ) • v.a10) ((10 : ℕ) • v.a11) v.a12
  (m^2 * a + n • ((2 : ℕ) • (m * b)) + n • (n • c), a * c - b^2)

end Form

variable [Zero R] [Add R] [Sub R] [Neg R] [Mul R] [Pow R ℕ] [SMul ℕ R]

def chartZ (x y z : R) : Form R :=
  ⟨z,
   0,
   y * z,
   (2 : ℕ) • (x * z),
   -((3 : ℕ) • (y^2 * z)),
   -((4 : ℕ) • (x * y * z)),
   (35 : ℕ) • (y^3 * z) + (80 : ℕ) • z^6,
   (6 : ℕ) • (x * y^2 * z),
   -((7 : ℕ) • (y^4 * z)) + (128 : ℕ) • (y * z^6),
   -((8 : ℕ) • (x * y^3 * z)) + (640 : ℕ) • (x * z^6),
   (9 : ℕ) • (y^5 * z) - (2016 : ℕ) • (y^2 * z^6),
   (10 : ℕ) • (x * y^4 * z) - (5120 : ℕ) • (x * y * z^6),
   -((11 : ℕ) • (y^6 * z)) + (11264 : ℕ) • (y^3 * z^6) + (102400 : ℕ) • z^11⟩

def chartY (x y z : R) : Form R :=
  ⟨z,
   -x,
   -(z^4),
   x * z^3,
   (4 : ℕ) • (y^3 * z^2) + z^7,
   -((12 : ℕ) • (x * y^3 * z)) - x * z^6,
   -((144 : ℕ) • y^6) - (196 : ℕ) • (y^3 * z^5) - (7 : ℕ) • z^10,
   (52 : ℕ) • (x * y^3 * z^4) + x * z^9,
   -((48 : ℕ) • (y^6 * z^3)) + (88 : ℕ) • (y^3 * z^8) + z^13,
   (432 : ℕ) • (x * y^6 * z^2) - (136 : ℕ) • (x * y^3 * z^7) - x * z^12,
   (3456 : ℕ) • (y^9 * z) + (1232 : ℕ) • (y^6 * z^6) - (200 : ℕ) • (y^3 * z^11) - z^16,
   -((20736 : ℕ) • (x * y^9)) - (3312 : ℕ) • (x * y^6 * z^5) + (280 : ℕ) • (x * y^3 * z^10) + x * z^15,
   -((98496 : ℕ) • (y^9 * z^4)) - (6992 : ℕ) • (y^6 * z^9) + (380 : ℕ) • (y^3 * z^14) + z^19⟩

variable [Zero S] [Add S] [Sub S] [Neg S] [Mul S] [Pow S ℕ] [SMul ℕ S]

structure Preserves (f : R → S) : Prop where
  zero : f 0 = 0
  add (x y : R) : f (x+y) = f x + f y
  neg (x : R) : f (-x) = -f x
  sub (x y : R) : f (x-y) = f x - f y
  mul (x y : R) : f (x*y) = f x * f y
  pow (x : R) (k : ℕ) : f (x^k) = f x ^ k
  smul (k : ℕ) (x : R) : f (k • x) = k • f x

namespace Preserves

variable {f : R → S} (h : Preserves f)
include h

lemma scale (v : Form R) (a : R) :
    (v.scale a).map f = (v.map f).scale (f a) := by
  refine Form.ext fun i => ?_
  rw [Form.get_map, Form.get_scale, h.mul, h.pow, Form.get_scale, Form.get_map]

lemma shear (v : Form R) (a : R) :
    (v.shear a).map f = (v.map f).shear (f a) := by
  simp only [Form.map, Form.shear, h.add, h.mul, h.smul]

lemma eval (v : Form R) (m : R) (n : ℕ) :
    (f (v.eval m n).1, f (v.eval m n).2) = (v.map f).eval (f m) n := by
  simp only [Form.map, Form.eval, Form.hor10, h.add, h.mul, h.sub, h.pow, h.smul]

lemma map_chartZ (x y z : R) :
    (chartZ x y z).map f = chartZ (f x) (f y) (f z) := by
  simp only [Form.map, chartZ, h.zero, h.add, h.neg, h.sub, h.mul, h.pow, h.smul]

lemma map_chartY (x y z : R) :
    (chartY x y z).map f = chartY (f x) (f y) (f z) := by
  simp only [Form.map, chartY, h.add, h.neg, h.sub, h.mul, h.pow, h.smul]

end Preserves

lemma intCast_preserves (A : Type) [CommRing A] : Preserves (Int.cast : ℤ → A) := by
  constructor <;> simp [nsmul_eq_mul]

end OAI.NumberTheory.Beal.Edwards

end
end

/- OAI/NumberTheory/Beal/IntegerDifference.lean -/
section
section

namespace OAI.NumberTheory.Beal

structure Diff where
  p : ℕ
  n : ℕ

namespace Diff

def nat (n : ℕ) : Diff := ⟨n,0⟩

instance : Zero Diff := ⟨nat 0⟩
instance : Neg Diff := ⟨fun a => ⟨a.n, a.p⟩⟩
instance : Add Diff := ⟨fun a b => ⟨a.p+b.p, a.n+b.n⟩⟩
instance : Sub Diff := ⟨fun a b => a + -b⟩
instance : SMul ℕ Diff := ⟨fun k a => ⟨k*a.p, k*a.n⟩⟩
instance : Mul Diff := ⟨fun a b =>
  ⟨a.p*b.p+a.n*b.n, a.p*b.n+a.n*b.p⟩⟩

def pos (a : Diff) : ℕ := a.p - a.n
def neg (a : Diff) : ℕ := a.n - a.p
def mag (a : Diff) : ℕ := a.pos + a.neg

instance : Pow Diff ℕ := ⟨fun a k => ⟨a.mag ^ k, 2*(k % 2) * a.neg^k⟩⟩

def quot (a b : Diff) : Diff :=
  let t := a*b
  let d := b.mag^2
  ⟨t.pos / d, t.neg / d⟩

instance : NatCast Diff := ⟨nat⟩
instance : One Diff := ⟨nat 1⟩
instance : IntCast Diff := ⟨fun x => ⟨x.toNat, (-x).toNat⟩⟩

def equal (a b : Diff) : Bool := a.p + b.n == a.n + b.p

def val (a : Diff) : ℤ := a.p - (a.n : ℤ)

lemma val_mk (p n : ℕ) : val ⟨p,n⟩ = (p:ℤ) - n := rfl

lemma val_nat (n : ℕ) : (nat n).val = n := by simp [nat, val]

lemma pos_eq (a : Diff) : a.pos = a.val.toNat := by unfold pos val; omega

lemma neg_eq (a : Diff) : a.neg = (-a.val).toNat := by unfold neg val; omega

lemma mag_eq (a : Diff) : a.mag = a.val.natAbs := by rw [mag,pos_eq,neg_eq]; omega

lemma val_pow (a : Diff) (k : ℕ) : (a^k).val = a.val ^ k := by
  change ((a.mag^k : ℕ):ℤ) - ((2*(k % 2) * a.neg^k : ℕ):ℤ) = _
  rw [mag_eq, neg_eq, Nat.cast_pow, Int.natCast_natAbs]
  rcases Nat.even_or_odd k with h | h
  · simp [Nat.even_iff.mp h, h.pow_abs]
  · rw [Nat.odd_iff.mp h, mul_one, Nat.cast_mul, Nat.cast_pow]
    rcases le_total 0 a.val with ha | ha
    · simp [abs_of_nonneg ha, Int.toNat_of_nonpos (neg_nonpos.mpr ha), show k ≠ 0 by have := Nat.odd_iff.mp h; omega]
    · rw [abs_of_nonpos ha, Int.toNat_of_nonneg (neg_nonneg.mpr ha), h.neg_pow]
      push_cast
      ring

lemma val_zero : val 0 = 0 := rfl
lemma val_one : val 1 = 1 := rfl
lemma val_natCast (n : ℕ) : val n = n := val_nat n

lemma val_intCast (x : ℤ) : val x = x := by
  change (x.toNat : ℤ) - (-x).toNat = x
  omega

lemma val_neg (x : Diff) : (-x).val = -x.val := by
  change val ⟨x.n,x.p⟩ = _
  simp [val]

lemma val_add (x y : Diff) : (x+y).val = x.val + y.val := by
  change val ⟨x.p+y.p,x.n+y.n⟩ = _
  simp only [val,Nat.cast_add]
  omega

lemma val_sub (x y : Diff) : (x-y).val = x.val - y.val := by
  change (x + -y).val = _
  rw [val_add,val_neg,sub_eq_add_neg]

lemma val_mul (x y : Diff) : (x*y).val = x.val * y.val := by
  change val ⟨x.p*y.p+x.n*y.n,x.p*y.n+x.n*y.p⟩ = _
  simp only [val,Nat.cast_add,Nat.cast_mul]
  ring

lemma val_smul (k : ℕ) (x : Diff) : (k • x).val = k • x.val := by
  change val ⟨k*x.p,k*x.n⟩ = _
  simp [val,mul_sub]

lemma equal_iff (a b : Diff) : a.equal b = true ↔ a.val = b.val := by
  rw [equal, beq_iff_eq, val, val]
  omega

lemma part_div (x : ℤ) {d : ℕ} (hd : 0 < d) :
    (x*d).toNat / d = x.toNat := by
  have dn : 0 ≤ (d:ℤ) := by omega
  rcases le_total 0 x with hx | hx
  · rw [Int.toNat_mul hx dn, Int.toNat_natCast, Nat.mul_div_cancel _ hd]
  · rw [Int.toNat_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hx dn),
      Nat.zero_div, Int.toNat_of_nonpos hx]

lemma val_quot {a b : Diff} {x : ℤ} (hb : b.val ≠ 0) (h : a.val = b.val * x) :
    (a.quot b).val = x := by
  have he : (a*b).val = x * ((b.mag^2 : ℕ):ℤ) := by
    rw [val_mul,h,mag_eq,Nat.cast_pow,Int.natAbs_sq]
    ring
  have hd : 0 < b.mag^2 := pow_pos (by rwa [mag_eq, Int.natAbs_pos]) _
  simp only [quot, val_mk, pos_eq, neg_eq, he, ← neg_mul, part_div _ hd]
  omega

end Diff

end OAI.NumberTheory.Beal

end
end

/- OAI/NumberTheory/Beal/Pair/Sieve.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Pair

def unionBits (n : Nat) (f : Nat → Nat) : Nat :=
  Nat.rec 0 (fun a s => Nat.lor (f a) s) n

def low (n : Nat) : Nat :=
  (Nat.shiftLeft 1 n).sub 1

def copies (q n word : Nat) : Nat :=
  ((low (q*n)).div (low q)).mul word

def dots (i q : Nat) : Nat :=
  let d := unionBits q fun a =>
    let r := (a.pow i).mod q
    let s := (q.sub r).mod q
    Nat.lor (Nat.shiftLeft 1 (r.mul q)) (Nat.shiftLeft 1 (s.mul q))
  d ||| (d <<< (q*q))

def table (i j q step bias : Nat) : Nat :=
  unionBits q fun t =>
    let y := (step.mul t).add (q.sub (bias.mod q))
    let r := (y.pow j).mod q
    let shift := ((q.sub r).mul q).sub t
    (dots i q).shiftRight shift

def row (i j q step bias z : Nat) : Nat :=
  ((table i j q step bias).shiftRight (z.mul q)).land (low q)

def basic (i j q step bias count Z : Nat) : Nat :=
  copies q (count/q + 1) (row i j q step bias (Z.mod q))

def sift {α : Type} (f : α → Nat) : List α → Nat → Nat :=
  List.rec
    (fun m => m)
    (fun q _ next m =>
      Bool.rec (next (m.land (f q))) 0 (m.beq 0))

def bisect (i d : Nat) : Nat → Nat → Nat :=
  Nat.rec
    (fun a => a)
    (fun b next a =>
      let m := a.add (Nat.shiftLeft 1 b)
      next (Bool.rec a m ((m.pow i).ble d)))

def reject (i j Z : Nat) (y : Int) : Bool :=
  let d := ((Z : Int) - y^j).natAbs
  (y.natAbs == 0) || (d == 0) || (Nat.gcd Z y.natAbs != 1) ||
  let a := bisect i d 48 0
  (a^i < d && d < (a+1)^i)

def allBits (p : Nat → Bool) : Nat → Nat → Nat → Bool :=
  Nat.rec
    (fun start m => m.beq 0 || (m.beq 1 && p start))
    (fun b next start m =>
      let width := Nat.shiftLeft 1 b
      m.beq 0 ||
        (next start (m.land (low width)) &&
          next (start.add width) (m.shiftRight width)))

def finish (i j Z : Nat) (read : Nat → Int) : Nat → Bool :=
  allBits (fun t => reject i j Z (read t)) 20 0

def initial (bias count z : Nat) : Nat :=
  let m := low count
  let rm := (1 <<< bias) ||| (1 <<< (bias+z))
  m &&& (m ^^^ rm)

def direct (i j k : Nat) (mods : List Nat) (bias count z : Nat) : Bool :=
  let Z := z^k
  let m := sift (fun q => basic i j (max 1 q) 1 bias count Z) mods (initial bias count z)
  finish i j Z (fun t => (t : Int) - bias) m

end OAI.NumberTheory.Beal.Pair

end
end
end

/- OAI/NumberTheory/Beal/Edwards/Spec.lean -/
section
section

namespace OAI.NumberTheory.Beal.Edwards

def height (zy : ℤ × ℤ) : ℕ := max (zy.1.natAbs ^ 5) (zy.2.natAbs ^ 3)

structure Bad (z y : ℤ) : Prop where
  nonzeroZ : z ≠ 0
  nonzeroY : y ≠ 0
  primitive : z.gcd y = 1
  height_le : height (z, y) ≤ 2^270
  equation : ∃ u : ℕ, 0 < u ∧ z^5 + y^3 + (u:ℤ)^4 = 0

structure Last (v : Form ℤ) : Prop where
  small1 : height (v.eval 1 0) ≤ 16 * height (v.eval 0 1)
  small2 : height (v.eval 0 1) ≤ 16 * height (v.eval 1 1)
  small3 : height (v.eval 0 1) ≤ 16 * height (v.eval (-1) 1)
  represents : ∃ m : ℤ, ∃ n : ℕ, m.natAbs ≤ 25 ∧ n ≤ 15 ∧ m.gcd n = 1 ∧
    Bad (v.eval m n).1 (v.eval m n).2

structure Obstruction (v : Form ℤ) (x y z : ℤ) : Prop where
  nonzero : z ≠ 0 ∨ y ≠ 0
  syzygy : z^5 + y^3 + x^2 = 0
  nonneg : 0 ≤ x
  boundZ : z.natAbs ≤ 768
  boundY : y.natAbs ≤ 90000
  boundB : 2 * v.a1.natAbs ≤ 600 + z.natAbs
  boundC : v.a2.natAbs ≤ v.a1.natAbs + 2 * z.natAbs
  hessian : y = z * v.a2 - v.a1^2
  jacobian : 2*x = z * (z * v.a3 - v.a1 * v.a2) - 2 * v.a1 * y
  transvectant : z * v.a4 - 4 * v.a1 * v.a3 + 3 * v.a2^2 = 0
  recoverZ : v.scale z = (chartZ x y z).shear v.a1
  recoverY : v.scale (2*y) =
    ((chartY x y z).scale 2).shear (z * v.a3 - v.a1 * v.a2)
  last : Last v

end OAI.NumberTheory.Beal.Edwards

end
end

/- OAI/NumberTheory/Beal/Edwards/Search.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Edwards.Search

def loop (n : ℕ) (p : ℕ → Bool) : Bool :=
  Nat.rec true (fun k prev => Bool.rec false prev (p k)) n

def both (k : ℕ) (p : Diff → Bool) : Bool :=
  p (.nat k) && (k == 0 || p (-Diff.nat k))

def root : ℕ → ℕ :=
  (fun n =>
    let bit (w x : ℕ) := x + w * (1 - (16 ^ (x+w) - n))
    let log := 0 |> bit 128 |> bit 64 |> bit 32 |> bit 16 |> bit 8 |> bit 4 |> bit 2 |> bit 1
    let step (x : ℕ) := x - (x+3 - n / x^3) / 4
    2^(log+1) |> step |> step |> step |> step |> step |> step |> step |> step |> step |> step)

def eval : Form Diff → Diff → ℕ → Diff × Diff := Form.eval

lemma eval_eq : eval = Form.eval := by rfl

def slots : List Slot :=
  [.i0, .i1, .i2, .i3, .i4, .i5, .i6, .i7, .i8, .i9, .i10, .i11, .i12]

def content (v : Form Diff) : ℕ :=
  slots.foldr (fun i => Nat.gcd (v.get i).mag) 0

def ht (zy : Diff × Diff) : ℕ := max (zy.1.mag ^ 5) (zy.2.mag ^ 3)

def rejectBody (zy : Diff × Diff) : Bool :=
  let z := zy.1
  let y := zy.2
  let d := (-(z^5 + y^3)).pos
  let r := root d
  z.mag.gcd y.mag != 1 || z.mag == 0 || y.mag == 0 || d == 0 ||
    (!(d.ble (r^4)) && !(((r+1)^4 : ℕ).ble d))

def reject : Diff × Diff → Bool := rejectBody
lemma reject_eq : reject = rejectBody := by rfl

def finish (v : Form Diff) : Bool :=
  let q := ht (eval v 0 1)
  content v != 1 ||
    16*q < ht (eval v (.nat 1) 0) ||
    16*ht (eval v (.nat 1) 1) < q ||
    16*ht (eval v (-Diff.nat 1) 1) < q ||
  loop 51 fun k =>
    let m : Diff := ⟨k,25⟩
    loop 16 fun n =>
      m.mag.gcd n != 1 || reject (eval v m n)

def shear : Form Diff → Diff → Form Diff := Form.shear
lemma shear_eq : shear = Form.shear := by rfl

def unscale (v : Form Diff) (d : Diff) : Form Diff :=
  Form.ofFn fun i => (v.get i).quot (d^i.deg)

def recover (v : Form Diff) (d k : Diff) : Bool :=
  let w := shear v k
  w.a11.mag % d.mag^11 != 0 ||
  w.a12.mag % d.mag^12 != 0 ||
  finish (unscale w d)

def frameYBody (b : ℕ) : Form Diff :=
  (chartY (.nat (b^3)) (-Diff.nat (b^2)) 0).scale (.nat 2)

def frameY : ℕ → Form Diff := frameYBody
lemma frameY_eq : frameY = frameYBody := by rfl

def zeroCase (b : ℕ) : Bool :=
  let v := frameY b
  let d := -Diff.nat (2*b^2)
  loop (b+1) fun c =>
    (3*c^2) % (4*b) != 0 ||
    both c fun k => recover v d (-(b • k))

def frameZ : Diff → Diff → Diff → Form Diff := chartZ
lemma frameZ_eq : frameZ = chartZ := by rfl

def candidatesBody (x : ℕ) (y z : Diff) : Bool :=
  let v := frameZ (.nat x) y z
  let d := z.mag
  loop ((600+d)/2+1) fun b =>
    let t := (y + Diff.nat (b^2)).mag
    t % d != 0 || !(t.ble (d * (b+2*d))) ||
      both b (recover v z)

def candidates : ℕ → Diff → Diff → Bool :=
  candidatesBody
lemma candidates_eq : candidates = candidatesBody := by rfl

def test (y z : Diff) : Bool :=
  let a := -(z^5 + y^3)
  let d := a.pos
  let x := root (d^2)
  a.neg != 0 ||
    (x^2 < d && d < (x+1)^2) ||
    (x^2 == d && candidates x y z)

def mods : List ℕ :=
  [32,25,13,17,29,37,41,53,61,73,89,97,101,109,113,137,149,157,173,181,193,197]

def mask (z : ℕ) : ℕ :=
  Pair.sift (fun q => Pair.basic 2 3 (max 1 q) 1 90000 180001 (z^5))
    mods (Pair.low 180001)

def bothTests (z t : ℕ) : Bool :=
  let y : Diff := ⟨t,90000⟩
  test y (-Diff.nat z) && test (-y) (.nat z)

def nonzeroCase (z : ℕ) : Bool :=
  Pair.allBits (bothTests z) 18 0 (mask z)

end OAI.NumberTheory.Beal.Edwards.Search

end
end
end

/- OAI/NumberTheory/Beal/Pair/SieveProof.lean -/
section
section

namespace OAI.NumberTheory.Beal.Pair

structure Point (i j Z : ℕ) (y : ℤ) : Prop where
  ne : y ≠ 0
  cop : Z.Coprime y.natAbs
  pow : ∃ x : ℕ, 0 < x ∧ ((Z : ℤ) - y^j).natAbs = x^i

theorem unionBit {n k a : ℕ} {f : ℕ → ℕ} (ha : a < n)
    (h : (f a).testBit k) : (unionBits n f).testBit k := by
  induction n with
  | zero => omega
  | succ n ih =>
    change ((f n) ||| unionBits n f).testBit k = true
    rw [Nat.testBit_or, Bool.or_eq_true]
    rcases lt_or_eq_of_le (show a ≤ n by omega) with hlt | heq
    · exact .inr (ih hlt)
    · exact .inl (heq ▸ h)

theorem low_eq (n : ℕ) : low n = 2^n - 1 := by
  unfold low
  change (1 <<< n) - 1 = _
  rw [Nat.one_shiftLeft]

theorem testBit_low {n k : ℕ} (hk : k < n) : (low n).testBit k := by
  rw [low_eq, Nat.testBit_two_pow_sub_one]
  exact decide_eq_true hk

theorem shift_test {m k s : ℕ} (h : m.testBit k) :
    (m <<< s).testBit (s+k) := by
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true]
  exact ⟨decide_eq_true (by omega), by simpa using h⟩

private theorem copies_succ {q n w : ℕ} (hq : 0 < q) :
    copies q (n+1) w = 2^q * copies q n w + w := by
  have hp : 2 ≤ 2^q := Nat.one_lt_two_pow (by omega)
  have hf (b : ℕ) : copies q b w =
      (∑ i ∈ Finset.range b, (2^q)^i) * w := by
    rw [Nat.geomSum_eq hp, copies, low_eq, low_eq, pow_mul]
    rfl
  rw [hf, hf, geom_sum_succ, add_mul, mul_assoc, one_mul]

theorem copies_bit {q n w k : ℕ} (hq : 0 < q) (hw : w < 2^q)
    (hk : k < q*n) : (copies q n w).testBit k = w.testBit (k % q) := by
  induction n generalizing k with
  | zero => simp at hk
  | succ n ih =>
    rw [Nat.mul_succ] at hk
    rw [copies_succ hq, Nat.testBit_two_pow_mul_add _ hw]
    split
    next h => rw [Nat.mod_eq_of_lt h]
    next h =>
      have he : (k-q) % q = k % q := by
        rw [← Nat.add_mod_right (k-q) q, Nat.sub_add_cancel (by omega)]
      rw [ih (by omega), he]

private theorem duplicate_column {q d v : ℕ} (hv : v < q+q)
    (h : d.testBit (v % q * q)) :
    (d ||| (d <<< (q*q))).testBit (v*q) := by
  rw [Nat.testBit_or, Bool.or_eq_true]
  by_cases hv' : v < q
  · rw [Nat.mod_eq_of_lt hv'] at h
    exact .inl h
  · obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hv')
    rw [Nat.add_mod_left, Nat.mod_eq_of_lt (show u < q by omega)] at h
    right
    rw [add_mul]
    exact shift_test h

variable {i j Z : ℕ} {y : ℤ}

def HasPower (i j Z : ℕ) (y : ℤ) : Prop :=
  ∃ x : ℕ, ((Z : ℤ) - y^j).natAbs = x^i

theorem Point.power (pt : Point i j Z y) : HasPower i j Z y := by
  obtain ⟨x, _, hx⟩ := pt.pow
  exact ⟨x, hx⟩

private theorem dots_bit (pt : HasPower i j Z y) {q v : ℕ} (hq : 0 < q)
    (hv : v < q+q) (hvEq : (v : ZMod q) = Z - (y : ZMod q)^j) :
    (dots i q).testBit (v*q) := by
  obtain ⟨x, hx⟩ := pt
  let a := x % q
  let r := a^i % q
  let s := (q-r) % q
  have hr : (r : ZMod q) = x^i := by simp [r, a]
  have hs : (s : ZMod q) = -(x^i) := by
    rw [show s = (q-r) % q from rfl, ZMod.natCast_mod,
      Nat.cast_sub (show r ≤ q from (Nat.mod_lt _ hq).le), ZMod.natCast_self, hr, zero_sub]
  unfold dots
  apply duplicate_column hv
  apply unionBit (show a < q from Nat.mod_lt _ hq)
  change ((1 <<< (r*q)) ||| (1 <<< (s*q))).testBit _ = true
  rw [Nat.testBit_or, Bool.or_eq_true, Nat.one_shiftLeft, Nat.one_shiftLeft]
  have single {t : ℕ} (ht : t < q) (he : (v : ZMod q) = t) :
      (2^(t*q) : ℕ).testBit (v % q * q) := by
    rw [← ZMod.val_natCast, he, ZMod.val_natCast, Nat.mod_eq_of_lt ht]
    exact Nat.testBit_two_pow_self
  rcases Int.natAbs_eq_iff.mp hx with hx | hx
  · left
    apply single (Nat.mod_lt _ hq)
    rw [hvEq, hr]
    simpa using congrArg (fun u : ℤ => (u : ZMod q)) hx
  · right
    apply single (Nat.mod_lt _ hq)
    rw [hvEq, hs]
    simpa using congrArg (fun u : ℤ => (u : ZMod q)) hx

theorem row_bit' (pt : HasPower i j Z y) {q t step bias : ℕ}
    (hq : 0 < q) (ht : t < q)
    (hy : (y : ZMod q) = step * t - bias) :
    (row i j q step bias (Z % q)).testBit t := by
  let u := step*t + (q - bias % q)
  let r := u^j % q
  have hr : r < q := Nat.mod_lt _ hq
  have hu : (u : ZMod q) = y := by
    dsimp only [u]
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (Nat.mod_lt _ hq).le,
      ZMod.natCast_mod, ZMod.natCast_self, hy, zero_sub, sub_eq_add_neg]
  let z := Z % q
  have hz : z < q := Nat.mod_lt _ hq
  change (((table i j q step bias) >>> (z*q)) &&& low q).testBit t = true
  rw [Nat.testBit_and, Bool.and_eq_true, Nat.testBit_shiftRight]
  refine ⟨?_, testBit_low ht⟩
  unfold table
  apply unionBit ht
  change ((dots i q) >>> ((q-r)*q - t)).testBit (z*q + t) = true
  have hle : t ≤ (q-r)*q := by
    calc t ≤ q := ht.le
         _ = 1*q := (one_mul _).symm
         _ ≤ _ := Nat.mul_le_mul_right q (by omega)
  rw [Nat.testBit_shiftRight,
    show (q-r)*q - t + (z*q+t) = (z+(q-r))*q by rw [add_mul]; omega]
  apply dots_bit pt hq (by omega)
  rw [Nat.cast_add, Nat.cast_sub hr.le]
  simp [z, r, hu, sub_eq_add_neg]

theorem row_bit (pt : Point i j Z y) {q t step bias : ℕ}
    (hq : 0 < q) (ht : t < q)
    (hy : (y : ZMod q) = step * t - bias) :
    (row i j q step bias (Z % q)).testBit t :=
  row_bit' pt.power hq ht hy

private theorem row_bound (i j q step bias z : ℕ) :
    row i j q step bias z < 2^q := by
  have h : row i j q step bias z ≤ low q := Nat.and_le_right
  rw [low_eq] at h
  exact lt_of_le_of_lt h (by have := Nat.two_pow_pos q; omega)

theorem basic_bit' (pt : HasPower i j Z y) {q step bias count t : ℕ}
    (hq : 0 < q) (ht : t < count)
    (hy : (y : ZMod q) = step * t - bias) :
    (basic i j q step bias count Z).testBit t := by
  have h : t < q * (count/q + 1) := by
    rw [mul_add, mul_one]
    have := Nat.mod_add_div count q
    have := Nat.mod_lt count hq
    omega
  rw [basic, copies_bit hq (row_bound ..) h]
  apply row_bit' pt hq (Nat.mod_lt _ hq)
  rw [hy, ZMod.natCast_mod]

theorem basic_bit (pt : Point i j Z y) {q step bias count t : ℕ}
    (hq : 0 < q) (ht : t < count)
    (hy : (y : ZMod q) = step * t - bias) :
    (basic i j q step bias count Z).testBit t :=
  basic_bit' pt.power hq ht hy

private theorem not_empty {m k : ℕ} (h : m.testBit k) : m.beq 0 = false := by
  have hm : m ≠ 0 := by
    rintro rfl
    simp at h
  rw [← Bool.not_eq_true, Nat.beq_eq]
  exact hm

theorem sift_bit {α : Type} {f : α → ℕ} {l : List α} {m k : ℕ}
    (hf : ∀ q ∈ l, (f q).testBit k) (hm : m.testBit k) :
    (sift f l m).testBit k := by
  induction l generalizing m with
  | nil => exact hm
  | cons q l ih =>
    have he : sift f (q :: l) m = sift f l (m &&& f q) := by
      change Bool.rec (motive := fun _ => ℕ)
        (sift f l (m &&& f q)) 0 (m.beq 0) = _
      rw [not_empty hm]
    rw [he]
    apply ih
    · exact fun q' h => hf q' (.tail _ h)
    · rw [Nat.testBit_and, Bool.and_eq_true]
      exact ⟨hm, hf q (.head ..)⟩

theorem allBits_ok {p : ℕ → Bool} {fuel start m k : ℕ}
    (h : allBits p fuel start m) (hm : m.testBit k) : p (start+k) := by
  induction fuel generalizing start m k with
  | zero =>
    change (m.beq 0 || ((m.beq 1) && p start)) = true at h
    rw [not_empty hm, Bool.false_or, Bool.and_eq_true] at h
    have he : m = 1 := Nat.eq_of_beq_eq_true h.1
    rw [he, Nat.testBit_one_eq_true_iff_self_eq_zero] at hm
    simpa [hm] using h.2
  | succ fuel ih =>
    let w := 1 <<< fuel
    change (m.beq 0 || (allBits p fuel start (m &&& low w) &&
      allBits p fuel (start+w) (m >>> w))) = true at h
    rw [not_empty hm, Bool.false_or, Bool.and_eq_true] at h
    by_cases hk : k < w
    · apply ih h.1
      rw [Nat.testBit_and, Bool.and_eq_true]
      exact ⟨hm, testBit_low hk⟩
    · have he : w+(k-w) = k := by omega
      have hm' : (m >>> w).testBit (k-w) := by rw [Nat.testBit_shiftRight, he, hm]
      simpa only [add_assoc, he] using ih h.2 hm'

private theorem reject_ok (h : reject i j Z y) (pt : Point i j Z y) : False := by
  obtain ⟨x,hx,hpow⟩ := pt.pow

  unfold reject at h
  dsimp only at h
  generalize bisect i _ 48 0 = a at h
  simp [pt.ne, hpow, hx.ne', pt.cop.gcd_eq_one] at h
  rcases le_or_gt x a with hxa | hxa
  · exact Nat.not_lt_of_ge (Nat.pow_le_pow_left hxa _) h.1
  · exact Nat.not_lt_of_ge (Nat.pow_le_pow_left hxa _) h.2

theorem finish_ok {read : ℕ → ℤ} {m t : ℕ}
    (h : finish i j Z read m)
    (pt : Point i j Z y) (he : read t = y) (hm : m.testBit t) : False := by
  apply reject_ok _ pt
  subst y
  unfold finish at h
  simpa using allBits_ok h hm

private theorem initial_bit {k z t bias count : ℕ} (hk : k ≠ 0)
    (pt : Point i j (z^k) y) (he : (t : ℤ) - bias = y) (ht : t < count) :
    (initial bias count z).testBit t := by
  have h1 : bias ≠ t := by
    intro h
    exact pt.ne (by omega)
  have h2 : bias+z ≠ t := by
    intro h
    have hz : y = z := by omega
    have hc : (z^k).Coprime z := by simpa only [hz, Int.natAbs_natCast] using pt.cop
    have hone : z = 1 := by
      have hd : z ∣ z^k := dvd_pow_self z hk
      simpa [hc.gcd_eq_one] using Nat.dvd_gcd hd (dvd_refl z)
    obtain ⟨x,hx,hpow⟩ := pt.pow
    have hne : x^i ≠ 0 := (Nat.pow_pos hx).ne'
    exact hne (by rw [← hpow, hz, hone]; simp)
  simp only [initial, Nat.testBit_and, testBit_low ht, Nat.testBit_xor,
    Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow, h1, h2]
  rfl

theorem direct_ok {k z t bias count : ℕ} {mods : List ℕ}
    (h : direct i j k mods bias count z) (hk : k ≠ 0)
    (pt : Point i j (z^k) y) (he : (t : ℤ) - bias = y) (ht : t < count) : False := by
  unfold direct at h
  apply finish_ok (t := t) h pt he
  apply sift_bit _ (initial_bit hk pt he ht)
  intro q _
  apply basic_bit pt (by omega) ht
  rw [← he]
  simp

end OAI.NumberTheory.Beal.Pair

end
end

/- OAI/NumberTheory/Beal/Pair/Wheel.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Pair.Wheel

def M := 7*9*13*19
def bias := M*4479
def width := 8235

def choicesAux (p z : Nat) : Nat → List Nat :=
  Nat.rec [] fun t ds =>
    let w := M / p
    let d := w * t
    let r := row 3 5 p w 0 z
    bif r.testBit t && Nat.gcd (Nat.gcd p z) d == 1 then d :: ds else ds

def choices (p Z : Nat) : List Nat :=

  Nat.rec [] (fun z _ => choicesAux p z p) ((Z.mod p).add 1)

def sieves := [31,37,43,61,67,73,79,97,103,109,127,139,151,157,163,181]

def negInv (q : Nat) : Nat := q - ((M^(q-2)) % q)

def shift (q d : Nat) : Nat := ((negInv q).mul d).mod q

structure Block where
  span : Nat
  read : Nat → Int
  mask : Nat → Nat

def first (Z : Nat) : Block where
  span := width
  read t := (M : Int)*t - bias
  mask q := basic 3 5 q M bias width Z

def combine (span q bits : Nat) : List Nat → Nat :=
  List.rec 0 fun d ds acc =>
    let s := (span.mul ds.length).add (shift q d)
    Nat.lor (bits.shiftLeft s) acc

def Block.extend (b : Block) (ds : List Nat) : Block where
  span := b.span * ds.length
  read idx :=
    b.read (idx % b.span) + ds.reverse[idx / b.span]?.getD 0
  mask q := combine b.span q (b.mask q) ds

def packed (Z : Nat) : Block :=
  first Z
    |>.extend (choices 13 Z)
    |>.extend (choices 9 Z)
    |>.extend (choices 7 Z)

def last (Z : Nat) (b : Block) (d : Nat) : Bool :=
  let m := sift (fun q => (b.mask q).shiftLeft (shift q d)) sieves (low b.span)
  finish 3 5 Z (fun t => b.read t + d) m

def check (Z : Nat) : Bool :=
  (choices 19 Z).all (last Z (packed Z))

end OAI.NumberTheory.Beal.Pair.Wheel

end
end
end

/- OAI/NumberTheory/Beal/Pair/Ranges.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Pair.Ranges

def Split (test : Nat → Bool) : Nat → Nat → Prop :=
  Nat.rec
    (fun start => test start = true)
    (fun b next start => next start ∧ next (start + 2^b))

def scan (runRow : Nat → Bool) (k limit stride : Nat) : Nat → Nat → Bool :=
  Nat.rec
    (fun z => limit.ble (z.pow k) || runRow z)
    (fun b next z =>
      limit.ble (z.pow k) ||
        (next z && next (z.add (stride * 2^b))))

def Batches (runRow : Nat → Nat → Bool) (ks : List Nat) (limit depth : Nat) : Prop :=
  Split
    (fun r => ks.all fun k =>

      limit.ble ((2^15)^k) && scan (runRow k) k limit (2^depth) 15 (r+1))
    depth 0

def Each (l : List Nat) (f : Nat → Prop) : Prop :=
  List.rec True (fun n _ rest => f n ∧ rest) l

def mods : Nat → List Nat
  | 3 => [63,13,19,31,37,43,61,67,73,79,97,103,109,127]
  | 4 => [80,17,41,73,89,97,113,137,193,233,241,257,281]
  | 5 => [11,25,31,41,61,71,101,131,151,181,191,211]
  | 7 => [29,43,49,71,113,127,197,211]
  | 11 => [23,67,89,199]
  | 13 => [53,79,131]
  | 17 => [103,137]
  | 19 => [191]
  | 23 => [47]
  | _ => []

def depth (i j : Nat) : Nat :=
  if j == 4 then 5
  else if j == 5 || (i == 3 && j == 7) then 4
  else 0

def Job (i j : Nat) (ks : List Nat) (yLimit zLimit : Nat) : Prop :=
  let radius := bisect j yLimit 20 0
  let bias := if j == 4 then 0 else radius
  yLimit.ble ((radius+1)^j) = true ∧
  Batches (fun k => direct i j k (mods i) bias (bias+radius+1))
    ks zLimit (depth i j)

def exps (lo hi : Nat) : List Nat :=
  (List.range (hi+1)).filter fun e =>
    lo ≤ e && (e == 4 || e == 5 || e == 7 ||
      (e % 2 != 0 && e % 3 != 0 && e % 5 != 0 && e % 7 != 0))

def Run : Prop :=

  (Each (exps 4 73) fun i =>
    Each (exps i 73) fun j =>
      Job i j (exps (max j 5) 73) (2^74) (2^74)) ∧

  (Each (exps 7 103) fun j =>
    Job 3 j (exps j 103) (2^102) (2^102)) ∧

  Job 3 5 (exps 7 103) (2^75) (2^102) ∧
  Batches (fun k z => Wheel.check (z^k)) (exps 7 103) (2^99) 8

end OAI.NumberTheory.Beal.Pair.Ranges

end
end
end
