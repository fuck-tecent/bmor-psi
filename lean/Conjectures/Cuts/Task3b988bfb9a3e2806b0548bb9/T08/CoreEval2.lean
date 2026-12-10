import Mathlib
import Conjectures.Cuts.Task3b988bfb9a3e2806b0548bb9.T08.CoreEval1


section
namespace O08DFourier
open Finset

section ExtraStages
variable (S : Type) [CommRing S]

abbrev Qi (S : Type) [CommRing S] := QuadraticAlgebra S (-1) 0
abbrev Qw (S : Type) [CommRing S] := QuadraticAlgebra S (-1) (-1)
structure Cyc8 (S : Type) where
  c0 : S
  c1 : S
  c2 : S
  c3 : S

namespace Cyc8
theorem ext {S : Type} {a b : Cyc8 S} (h0 : a.c0 = b.c0) (h1 : a.c1 = b.c1) (h2 : a.c2 = b.c2) (h3 : a.c3 = b.c3) : a = b := by
  cases a; cases b; cases h0; cases h1; cases h2; cases h3; rfl
variable {S : Type} [CommRing S]
def smul (r : S) (a : Cyc8 S) : Cyc8 S := ⟨r*a.c0, r*a.c1, r*a.c2, r*a.c3⟩
def mulX (a : Cyc8 S) : Cyc8 S := ⟨-a.c3, a.c0, a.c1, a.c2⟩
instance : Zero (Cyc8 S) := ⟨⟨0, 0, 0, 0⟩⟩
instance : One (Cyc8 S) := ⟨⟨1, 0, 0, 0⟩⟩
instance : Add (Cyc8 S) := ⟨fun a b => ⟨a.c0+b.c0, a.c1+b.c1, a.c2+b.c2, a.c3+b.c3⟩⟩
instance : Neg (Cyc8 S) := ⟨fun a => ⟨-a.c0, -a.c1, -a.c2, -a.c3⟩⟩
instance : Sub (Cyc8 S) := ⟨fun a b => ⟨a.c0-b.c0, a.c1-b.c1, a.c2-b.c2, a.c3-b.c3⟩⟩
def mul (a b : Cyc8 S) : Cyc8 S :=
  let b1 := mulX b; let b2 := mulX b1; let b3 := mulX b2
  (smul a.c0 b + smul a.c1 b1) + (smul a.c2 b2 + smul a.c3 b3)
instance : Mul (Cyc8 S) := ⟨mul⟩
@[simp] theorem zero_c0 : (0 : Cyc8 S).c0 = 0 := rfl
@[simp] theorem zero_c1 : (0 : Cyc8 S).c1 = 0 := rfl
@[simp] theorem zero_c2 : (0 : Cyc8 S).c2 = 0 := rfl
@[simp] theorem zero_c3 : (0 : Cyc8 S).c3 = 0 := rfl
@[simp] theorem one_c0 : (1 : Cyc8 S).c0 = 1 := rfl
@[simp] theorem one_c1 : (1 : Cyc8 S).c1 = 0 := rfl
@[simp] theorem one_c2 : (1 : Cyc8 S).c2 = 0 := rfl
@[simp] theorem one_c3 : (1 : Cyc8 S).c3 = 0 := rfl
@[simp] theorem add_c0 (a b : Cyc8 S) : (a + b).c0 = a.c0 + b.c0 := rfl
@[simp] theorem add_c1 (a b : Cyc8 S) : (a + b).c1 = a.c1 + b.c1 := rfl
@[simp] theorem add_c2 (a b : Cyc8 S) : (a + b).c2 = a.c2 + b.c2 := rfl
@[simp] theorem add_c3 (a b : Cyc8 S) : (a + b).c3 = a.c3 + b.c3 := rfl
@[simp] theorem neg_c0 (a : Cyc8 S) : (-a).c0 = -a.c0 := rfl
@[simp] theorem neg_c1 (a : Cyc8 S) : (-a).c1 = -a.c1 := rfl
@[simp] theorem neg_c2 (a : Cyc8 S) : (-a).c2 = -a.c2 := rfl
@[simp] theorem neg_c3 (a : Cyc8 S) : (-a).c3 = -a.c3 := rfl
@[simp] theorem sub_c0 (a b : Cyc8 S) : (a - b).c0 = a.c0 - b.c0 := rfl
@[simp] theorem sub_c1 (a b : Cyc8 S) : (a - b).c1 = a.c1 - b.c1 := rfl
@[simp] theorem sub_c2 (a b : Cyc8 S) : (a - b).c2 = a.c2 - b.c2 := rfl
@[simp] theorem sub_c3 (a b : Cyc8 S) : (a - b).c3 = a.c3 - b.c3 := rfl
theorem mul_eq (a b : Cyc8 S) : a * b = mul a b := rfl
private theorem mulX_mul_l (a b : Cyc8 S) : mul (mulX a) b = mulX (mul a b) := by
  apply Cyc8.ext <;> simp [mul, mulX, smul] <;> ring
private theorem add_mul_l (a b c : Cyc8 S) : mul (a + b) c = mul a c + mul b c := by
  apply Cyc8.ext <;> simp [mul, mulX, smul] <;> ring
private theorem smul_mul_l (r : S) (a b : Cyc8 S) : mul (smul r a) b = smul r (mul a b) := by
  apply Cyc8.ext <;> simp [mul, mulX, smul] <;> ring
private theorem mul_assoc_fast (a b c : Cyc8 S) : mul (mul a b) c = mul a (mul b c) := by
  conv_lhs => arg 1; unfold mul
  simp only [add_mul_l, smul_mul_l, mulX_mul_l]; rfl
instance : CommRing (Cyc8 S) where
  nsmul := nsmulRec; zsmul := zsmulRec; add_assoc a b c := by apply Cyc8.ext <;> simp <;> ring
  zero_add a := by apply Cyc8.ext <;> simp
  neg_add_cancel a := by apply Cyc8.ext <;> simp
  sub_eq_add_neg a b := by apply Cyc8.ext <;> simp [sub_eq_add_neg]
  mul_assoc := mul_assoc_fast; add_zero a := by apply Cyc8.ext <;> simp
  one_mul a := by rw [mul_eq]; apply Cyc8.ext <;> simp [mul, mulX, smul]
  mul_one a := by rw [mul_eq]; apply Cyc8.ext <;> simp [mul, mulX, smul]
  left_distrib a b c := by simp only [mul_eq]; apply Cyc8.ext <;> simp [mul, mulX, smul] <;> ring
  right_distrib a b c := by simp only [mul_eq]; apply Cyc8.ext <;> simp [mul, mulX, smul] <;> ring
  zero_mul a := by rw [mul_eq]; apply Cyc8.ext <;> simp [mul, mulX, smul]
  mul_zero a := by rw [mul_eq]; apply Cyc8.ext <;> simp [mul, mulX, smul]
  mul_comm a b := (by simp only [mul_eq]; apply Cyc8.ext <;> simp [mul, mulX, smul] <;> ring); add_comm a b := by apply Cyc8.ext <;> simp <;> ring
theorem natCast_mul (m : ℕ) (z : Cyc8 S) :
    (m : Cyc8 S) * z = ⟨m*z.c0, m*z.c1, m*z.c2, m*z.c3⟩ := by
  induction m with
  | zero => rw [Nat.cast_zero, zero_mul]; apply Cyc8.ext <;> simp
  | succ m ih => rw [Nat.cast_succ, add_mul, one_mul, ih, Nat.cast_succ]; apply Cyc8.ext <;> simp <;> ring
end Cyc8

structure Cyc16 (S : Type) where
  c0 : S
  c1 : S
  c2 : S
  c3 : S
  c4 : S
  c5 : S
  c6 : S
  c7 : S

namespace Cyc16
theorem ext {S : Type} {a b : Cyc16 S}
    (h0 : a.c0 = b.c0) (h1 : a.c1 = b.c1) (h2 : a.c2 = b.c2) (h3 : a.c3 = b.c3)
    (h4 : a.c4 = b.c4) (h5 : a.c5 = b.c5) (h6 : a.c6 = b.c6) (h7 : a.c7 = b.c7) : a = b := by
  cases a; cases b; cases h0; cases h1; cases h2; cases h3; cases h4; cases h5; cases h6; cases h7; rfl
variable {S : Type} [CommRing S]
def smul (r : S) (a : Cyc16 S) : Cyc16 S :=
  ⟨r*a.c0, r*a.c1, r*a.c2, r*a.c3, r*a.c4, r*a.c5, r*a.c6, r*a.c7⟩
def mulX (a : Cyc16 S) : Cyc16 S :=
  ⟨-a.c7, a.c0, a.c1, a.c2, a.c3, a.c4, a.c5, a.c6⟩
instance : Zero (Cyc16 S) := ⟨⟨0, 0, 0, 0, 0, 0, 0, 0⟩⟩
instance : One (Cyc16 S) := ⟨⟨1, 0, 0, 0, 0, 0, 0, 0⟩⟩
instance : Add (Cyc16 S) := ⟨fun a b => ⟨a.c0+b.c0, a.c1+b.c1, a.c2+b.c2, a.c3+b.c3, a.c4+b.c4, a.c5+b.c5, a.c6+b.c6, a.c7+b.c7⟩⟩
instance : Neg (Cyc16 S) := ⟨fun a => ⟨-a.c0, -a.c1, -a.c2, -a.c3, -a.c4, -a.c5, -a.c6, -a.c7⟩⟩
instance : Sub (Cyc16 S) := ⟨fun a b => ⟨a.c0-b.c0, a.c1-b.c1, a.c2-b.c2, a.c3-b.c3, a.c4-b.c4, a.c5-b.c5, a.c6-b.c6, a.c7-b.c7⟩⟩
def mul (a b : Cyc16 S) : Cyc16 S :=
  let b1 := mulX b; let b2 := mulX b1; let b3 := mulX b2
  let b4 := mulX b3; let b5 := mulX b4; let b6 := mulX b5; let b7 := mulX b6
  ((smul a.c0 b + smul a.c1 b1) + (smul a.c2 b2 + smul a.c3 b3)) +
  ((smul a.c4 b4 + smul a.c5 b5) + (smul a.c6 b6 + smul a.c7 b7))
instance : Mul (Cyc16 S) := ⟨mul⟩
@[simp] theorem zero_c0 : (0 : Cyc16 S).c0 = 0 := rfl
@[simp] theorem zero_c1 : (0 : Cyc16 S).c1 = 0 := rfl
@[simp] theorem zero_c2 : (0 : Cyc16 S).c2 = 0 := rfl
@[simp] theorem zero_c3 : (0 : Cyc16 S).c3 = 0 := rfl
@[simp] theorem zero_c4 : (0 : Cyc16 S).c4 = 0 := rfl
@[simp] theorem zero_c5 : (0 : Cyc16 S).c5 = 0 := rfl
@[simp] theorem zero_c6 : (0 : Cyc16 S).c6 = 0 := rfl
@[simp] theorem zero_c7 : (0 : Cyc16 S).c7 = 0 := rfl
@[simp] theorem one_c0 : (1 : Cyc16 S).c0 = 1 := rfl
@[simp] theorem one_c1 : (1 : Cyc16 S).c1 = 0 := rfl
@[simp] theorem one_c2 : (1 : Cyc16 S).c2 = 0 := rfl
@[simp] theorem one_c3 : (1 : Cyc16 S).c3 = 0 := rfl
@[simp] theorem one_c4 : (1 : Cyc16 S).c4 = 0 := rfl
@[simp] theorem one_c5 : (1 : Cyc16 S).c5 = 0 := rfl
@[simp] theorem one_c6 : (1 : Cyc16 S).c6 = 0 := rfl
@[simp] theorem one_c7 : (1 : Cyc16 S).c7 = 0 := rfl
@[simp] theorem add_c0 (a b : Cyc16 S) : (a + b).c0 = a.c0 + b.c0 := rfl
@[simp] theorem add_c1 (a b : Cyc16 S) : (a + b).c1 = a.c1 + b.c1 := rfl
@[simp] theorem add_c2 (a b : Cyc16 S) : (a + b).c2 = a.c2 + b.c2 := rfl
@[simp] theorem add_c3 (a b : Cyc16 S) : (a + b).c3 = a.c3 + b.c3 := rfl
@[simp] theorem add_c4 (a b : Cyc16 S) : (a + b).c4 = a.c4 + b.c4 := rfl
@[simp] theorem add_c5 (a b : Cyc16 S) : (a + b).c5 = a.c5 + b.c5 := rfl
@[simp] theorem add_c6 (a b : Cyc16 S) : (a + b).c6 = a.c6 + b.c6 := rfl
@[simp] theorem add_c7 (a b : Cyc16 S) : (a + b).c7 = a.c7 + b.c7 := rfl
@[simp] theorem neg_c0 (a : Cyc16 S) : (-a).c0 = -a.c0 := rfl
@[simp] theorem neg_c1 (a : Cyc16 S) : (-a).c1 = -a.c1 := rfl
@[simp] theorem neg_c2 (a : Cyc16 S) : (-a).c2 = -a.c2 := rfl
@[simp] theorem neg_c3 (a : Cyc16 S) : (-a).c3 = -a.c3 := rfl
@[simp] theorem neg_c4 (a : Cyc16 S) : (-a).c4 = -a.c4 := rfl
@[simp] theorem neg_c5 (a : Cyc16 S) : (-a).c5 = -a.c5 := rfl
@[simp] theorem neg_c6 (a : Cyc16 S) : (-a).c6 = -a.c6 := rfl
@[simp] theorem neg_c7 (a : Cyc16 S) : (-a).c7 = -a.c7 := rfl
@[simp] theorem sub_c0 (a b : Cyc16 S) : (a - b).c0 = a.c0 - b.c0 := rfl
@[simp] theorem sub_c1 (a b : Cyc16 S) : (a - b).c1 = a.c1 - b.c1 := rfl
@[simp] theorem sub_c2 (a b : Cyc16 S) : (a - b).c2 = a.c2 - b.c2 := rfl
@[simp] theorem sub_c3 (a b : Cyc16 S) : (a - b).c3 = a.c3 - b.c3 := rfl
@[simp] theorem sub_c4 (a b : Cyc16 S) : (a - b).c4 = a.c4 - b.c4 := rfl
@[simp] theorem sub_c5 (a b : Cyc16 S) : (a - b).c5 = a.c5 - b.c5 := rfl
@[simp] theorem sub_c6 (a b : Cyc16 S) : (a - b).c6 = a.c6 - b.c6 := rfl
@[simp] theorem sub_c7 (a b : Cyc16 S) : (a - b).c7 = a.c7 - b.c7 := rfl
theorem mul_eq (a b : Cyc16 S) : a * b = mul a b := rfl
private theorem mulX_mul_l (a b : Cyc16 S) : mul (mulX a) b = mulX (mul a b) := by
  apply Cyc16.ext <;> simp [mul, mulX, smul] <;> ring
private theorem add_mul_l (a b c : Cyc16 S) : mul (a + b) c = mul a c + mul b c := by
  apply Cyc16.ext <;> simp [mul, mulX, smul] <;> ring
private theorem smul_mul_l (r : S) (a b : Cyc16 S) : mul (smul r a) b = smul r (mul a b) := by
  apply Cyc16.ext <;> simp [mul, mulX, smul] <;> ring
private theorem mul_assoc_fast (a b c : Cyc16 S) : mul (mul a b) c = mul a (mul b c) := by
  conv_lhs => arg 1; unfold mul
  simp only [add_mul_l, smul_mul_l, mulX_mul_l]; rfl
instance : CommRing (Cyc16 S) where
  nsmul := nsmulRec; zsmul := zsmulRec; add_assoc a b c := by apply Cyc16.ext <;> simp <;> ring
  zero_add a := by apply Cyc16.ext <;> simp
  neg_add_cancel a := by apply Cyc16.ext <;> simp
  sub_eq_add_neg a b := by apply Cyc16.ext <;> simp [sub_eq_add_neg]
  mul_assoc := mul_assoc_fast; add_zero a := by apply Cyc16.ext <;> simp
  one_mul a := by rw [mul_eq]; apply Cyc16.ext <;> simp [mul, mulX, smul]
  mul_one a := by rw [mul_eq]; apply Cyc16.ext <;> simp [mul, mulX, smul]
  left_distrib a b c := by simp only [mul_eq]; apply Cyc16.ext <;> simp [mul, mulX, smul] <;> ring
  right_distrib a b c := by simp only [mul_eq]; apply Cyc16.ext <;> simp [mul, mulX, smul] <;> ring
  zero_mul a := by rw [mul_eq]; apply Cyc16.ext <;> simp [mul, mulX, smul]
  mul_zero a := by rw [mul_eq]; apply Cyc16.ext <;> simp [mul, mulX, smul]
  mul_comm a b := (by simp only [mul_eq]; apply Cyc16.ext <;> simp [mul, mulX, smul] <;> ring); add_comm a b := by apply Cyc16.ext <;> simp <;> ring
theorem natCast_mul (m : ℕ) (z : Cyc16 S) :
    (m : Cyc16 S) * z = ⟨m*z.c0, m*z.c1, m*z.c2, m*z.c3, m*z.c4, m*z.c5, m*z.c6, m*z.c7⟩ := by
  induction m with
  | zero => rw [Nat.cast_zero, zero_mul]; apply Cyc16.ext <;> simp
  | succ m ih => rw [Nat.cast_succ, add_mul, one_mul, ih, Nat.cast_succ]; apply Cyc16.ext <;> simp <;> ring
end Cyc16

/-- `R[t]/(t^3 - d)` for `Cyc9 S = CubicAlgebra (Qw S) ⟨0, 1⟩`. -/
structure CubicAlgebra (R : Type) (d : R) where
  c0 : R
  c1 : R
  c2 : R

theorem CubicAlgebra.ext {R : Type} {d : R} {a b : CubicAlgebra R d}
    (h0 : a.c0 = b.c0) (h1 : a.c1 = b.c1) (h2 : a.c2 = b.c2) : a = b := by
  cases a; cases b; cases h0; cases h1; cases h2; rfl

/-- `S[x]/(x^4 + x^3 + x^2 + x + 1)` -/
structure Cyc5 (S : Type) where
  c0 : S
  c1 : S
  c2 : S
  c3 : S

theorem Cyc5.ext {S : Type} {a b : Cyc5 S}
    (h0 : a.c0 = b.c0) (h1 : a.c1 = b.c1) (h2 : a.c2 = b.c2) (h3 : a.c3 = b.c3) : a = b := by
  cases a; cases b; cases h0; cases h1; cases h2; cases h3; rfl

/-- `S[x]/(x^6 + x^5 + x^4 + x^3 + x^2 + x + 1)` -/
structure Cyc7 (S : Type) where
  c0 : S
  c1 : S
  c2 : S
  c3 : S
  c4 : S
  c5 : S

theorem Cyc7.ext {S : Type} {a b : Cyc7 S}
    (h0 : a.c0 = b.c0) (h1 : a.c1 = b.c1) (h2 : a.c2 = b.c2)
    (h3 : a.c3 = b.c3) (h4 : a.c4 = b.c4) (h5 : a.c5 = b.c5) : a = b := by
  cases a; cases b; cases h0; cases h1; cases h2; cases h3; cases h4; cases h5; rfl

variable {S}

section CubicRing
variable {R : Type} [CommRing R] {d : R}

abbrev CubicAlgebra.zero : CubicAlgebra R d := ⟨0, 0, 0⟩
abbrev CubicAlgebra.one : CubicAlgebra R d := ⟨1, 0, 0⟩
abbrev CubicAlgebra.add (a b : CubicAlgebra R d) : CubicAlgebra R d := ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2⟩
abbrev CubicAlgebra.neg (a : CubicAlgebra R d) : CubicAlgebra R d := ⟨-a.c0, -a.c1, -a.c2⟩
abbrev CubicAlgebra.sub (a b : CubicAlgebra R d) : CubicAlgebra R d := ⟨a.c0 - b.c0, a.c1 - b.c1, a.c2 - b.c2⟩
abbrev CubicAlgebra.mul (a b : CubicAlgebra R d) : CubicAlgebra R d :=
  ⟨a.c0 * b.c0 + d * (a.c1 * b.c2 + a.c2 * b.c1),
   a.c0 * b.c1 + a.c1 * b.c0 + d * (a.c2 * b.c2),
   a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0⟩

instance : Zero (CubicAlgebra R d) := ⟨CubicAlgebra.zero⟩
instance : One (CubicAlgebra R d) := ⟨CubicAlgebra.one⟩
instance : Add (CubicAlgebra R d) := ⟨CubicAlgebra.add⟩
instance : Neg (CubicAlgebra R d) := ⟨CubicAlgebra.neg⟩
instance : Sub (CubicAlgebra R d) := ⟨CubicAlgebra.sub⟩
instance : Mul (CubicAlgebra R d) := ⟨CubicAlgebra.mul⟩

@[simp] theorem CubicAlgebra.zero_c0 : (0 : CubicAlgebra R d).c0 = 0 := rfl
@[simp] theorem CubicAlgebra.zero_c1 : (0 : CubicAlgebra R d).c1 = 0 := rfl
@[simp] theorem CubicAlgebra.zero_c2 : (0 : CubicAlgebra R d).c2 = 0 := rfl
@[simp] theorem CubicAlgebra.one_c0 : (1 : CubicAlgebra R d).c0 = 1 := rfl
@[simp] theorem CubicAlgebra.one_c1 : (1 : CubicAlgebra R d).c1 = 0 := rfl
@[simp] theorem CubicAlgebra.one_c2 : (1 : CubicAlgebra R d).c2 = 0 := rfl
@[simp] theorem CubicAlgebra.add_c0 (a b : CubicAlgebra R d) : (a + b).c0 = a.c0 + b.c0 := rfl
@[simp] theorem CubicAlgebra.add_c1 (a b : CubicAlgebra R d) : (a + b).c1 = a.c1 + b.c1 := rfl
@[simp] theorem CubicAlgebra.add_c2 (a b : CubicAlgebra R d) : (a + b).c2 = a.c2 + b.c2 := rfl
@[simp] theorem CubicAlgebra.neg_c0 (a : CubicAlgebra R d) : (-a).c0 = -a.c0 := rfl
@[simp] theorem CubicAlgebra.neg_c1 (a : CubicAlgebra R d) : (-a).c1 = -a.c1 := rfl
@[simp] theorem CubicAlgebra.neg_c2 (a : CubicAlgebra R d) : (-a).c2 = -a.c2 := rfl
@[simp] theorem CubicAlgebra.sub_c0 (a b : CubicAlgebra R d) : (a - b).c0 = a.c0 - b.c0 := rfl
@[simp] theorem CubicAlgebra.sub_c1 (a b : CubicAlgebra R d) : (a - b).c1 = a.c1 - b.c1 := rfl
@[simp] theorem CubicAlgebra.sub_c2 (a b : CubicAlgebra R d) : (a - b).c2 = a.c2 - b.c2 := rfl
@[simp] theorem CubicAlgebra.mul_c0 (a b : CubicAlgebra R d) : (a * b).c0 = a.c0 * b.c0 + d * (a.c1 * b.c2 + a.c2 * b.c1) := rfl
@[simp] theorem CubicAlgebra.mul_c1 (a b : CubicAlgebra R d) : (a * b).c1 = a.c0 * b.c1 + a.c1 * b.c0 + d * (a.c2 * b.c2) := rfl
@[simp] theorem CubicAlgebra.mul_c2 (a b : CubicAlgebra R d) : (a * b).c2 = a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0 := rfl

instance : CommRing (CubicAlgebra R d) where
  nsmul := nsmulRec; add_assoc := by intros; apply CubicAlgebra.ext <;> simp [add_assoc]
  zero_add := by intros; apply CubicAlgebra.ext <;> simp
  zsmul := zsmulRec; add_zero := by intros; apply CubicAlgebra.ext <;> simp
  neg_add_cancel := by intros; apply CubicAlgebra.ext <;> simp
  sub_eq_add_neg := by intros; apply CubicAlgebra.ext <;> simp [sub_eq_add_neg]
  mul_assoc := by intros; apply CubicAlgebra.ext <;> simp <;> ring
  zero_mul := by intros; apply CubicAlgebra.ext <;> simp
  mul_zero := by intros; apply CubicAlgebra.ext <;> simp
  one_mul := by intros; apply CubicAlgebra.ext <;> simp
  mul_one := by intros; apply CubicAlgebra.ext <;> simp
  left_distrib := by intros; apply CubicAlgebra.ext <;> simp <;> ring
  right_distrib := by intros; apply CubicAlgebra.ext <;> simp <;> ring
  mul_comm := (by intros; apply CubicAlgebra.ext <;> simp <;> ring); add_comm := by intros; apply CubicAlgebra.ext <;> simp [add_comm]

private theorem natCast_cubic (k : ℕ) : (k : CubicAlgebra R d) = ⟨(k : R), 0, 0⟩ := by
  induction k with
  | zero => apply CubicAlgebra.ext <;> simp
  | succ k ih => apply CubicAlgebra.ext <;> simp [ih]

end CubicRing

abbrev Cyc9 (S : Type) [CommRing S] := CubicAlgebra (Qw S) ⟨0, 1⟩

abbrev Cyc5.zero : Cyc5 S := ⟨0, 0, 0, 0⟩
abbrev Cyc5.one : Cyc5 S := ⟨1, 0, 0, 0⟩
abbrev Cyc5.add (a b : Cyc5 S) : Cyc5 S := ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2, a.c3 + b.c3⟩
abbrev Cyc5.neg (a : Cyc5 S) : Cyc5 S := ⟨-a.c0, -a.c1, -a.c2, -a.c3⟩
abbrev Cyc5.sub (a b : Cyc5 S) : Cyc5 S := ⟨a.c0 - b.c0, a.c1 - b.c1, a.c2 - b.c2, a.c3 - b.c3⟩
abbrev Cyc5.mul (a b : Cyc5 S) : Cyc5 S :=
  let p0 := a.c0 * b.c0
  let p1 := a.c0 * b.c1 + a.c1 * b.c0
  let p2 := a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0
  let p3 := a.c0 * b.c3 + a.c1 * b.c2 + a.c2 * b.c1 + a.c3 * b.c0
  let p4 := a.c1 * b.c3 + a.c2 * b.c2 + a.c3 * b.c1
  let p5 := a.c2 * b.c3 + a.c3 * b.c2
  let p6 := a.c3 * b.c3
  ⟨p0 + p5 - p4, p1 + p6 - p4, p2 - p4, p3 - p4⟩

instance : Zero (Cyc5 S) := ⟨Cyc5.zero⟩
instance : One (Cyc5 S) := ⟨Cyc5.one⟩
instance : Add (Cyc5 S) := ⟨Cyc5.add⟩
instance : Neg (Cyc5 S) := ⟨Cyc5.neg⟩
instance : Sub (Cyc5 S) := ⟨Cyc5.sub⟩
instance : Mul (Cyc5 S) := ⟨Cyc5.mul⟩

@[simp] theorem Cyc5.zero_c0 : (0 : Cyc5 S).c0 = 0 := rfl
@[simp] theorem Cyc5.zero_c1 : (0 : Cyc5 S).c1 = 0 := rfl
@[simp] theorem Cyc5.zero_c2 : (0 : Cyc5 S).c2 = 0 := rfl
@[simp] theorem Cyc5.zero_c3 : (0 : Cyc5 S).c3 = 0 := rfl
@[simp] theorem Cyc5.one_c0 : (1 : Cyc5 S).c0 = 1 := rfl
@[simp] theorem Cyc5.one_c1 : (1 : Cyc5 S).c1 = 0 := rfl
@[simp] theorem Cyc5.one_c2 : (1 : Cyc5 S).c2 = 0 := rfl
@[simp] theorem Cyc5.one_c3 : (1 : Cyc5 S).c3 = 0 := rfl
@[simp] theorem Cyc5.add_c0 (a b : Cyc5 S) : (a + b).c0 = a.c0 + b.c0 := rfl
@[simp] theorem Cyc5.add_c1 (a b : Cyc5 S) : (a + b).c1 = a.c1 + b.c1 := rfl
@[simp] theorem Cyc5.add_c2 (a b : Cyc5 S) : (a + b).c2 = a.c2 + b.c2 := rfl
@[simp] theorem Cyc5.add_c3 (a b : Cyc5 S) : (a + b).c3 = a.c3 + b.c3 := rfl
@[simp] theorem Cyc5.neg_c0 (a : Cyc5 S) : (-a).c0 = -a.c0 := rfl
@[simp] theorem Cyc5.neg_c1 (a : Cyc5 S) : (-a).c1 = -a.c1 := rfl
@[simp] theorem Cyc5.neg_c2 (a : Cyc5 S) : (-a).c2 = -a.c2 := rfl
@[simp] theorem Cyc5.neg_c3 (a : Cyc5 S) : (-a).c3 = -a.c3 := rfl
@[simp] theorem Cyc5.sub_c0 (a b : Cyc5 S) : (a - b).c0 = a.c0 - b.c0 := rfl
@[simp] theorem Cyc5.sub_c1 (a b : Cyc5 S) : (a - b).c1 = a.c1 - b.c1 := rfl
@[simp] theorem Cyc5.sub_c2 (a b : Cyc5 S) : (a - b).c2 = a.c2 - b.c2 := rfl
@[simp] theorem Cyc5.sub_c3 (a b : Cyc5 S) : (a - b).c3 = a.c3 - b.c3 := rfl
@[simp] theorem Cyc5.mul_c0 (a b : Cyc5 S) : (a * b).c0 = a.c0 * b.c0 + (a.c2 * b.c3 + a.c3 * b.c2) - (a.c1 * b.c3 + a.c2 * b.c2 + a.c3 * b.c1) := rfl
@[simp] theorem Cyc5.mul_c1 (a b : Cyc5 S) : (a * b).c1 = (a.c0 * b.c1 + a.c1 * b.c0) + a.c3 * b.c3 - (a.c1 * b.c3 + a.c2 * b.c2 + a.c3 * b.c1) := rfl
@[simp] theorem Cyc5.mul_c2 (a b : Cyc5 S) : (a * b).c2 = (a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0) - (a.c1 * b.c3 + a.c2 * b.c2 + a.c3 * b.c1) := rfl
@[simp] theorem Cyc5.mul_c3 (a b : Cyc5 S) : (a * b).c3 = (a.c0 * b.c3 + a.c1 * b.c2 + a.c2 * b.c1 + a.c3 * b.c0) - (a.c1 * b.c3 + a.c2 * b.c2 + a.c3 * b.c1) := rfl

instance : CommRing (Cyc5 S) where
  nsmul := nsmulRec; add_assoc := by intros; apply Cyc5.ext <;> simp [add_assoc]
  zero_add := by intros; apply Cyc5.ext <;> simp
  zsmul := zsmulRec; add_zero := by intros; apply Cyc5.ext <;> simp
  neg_add_cancel := by intros; apply Cyc5.ext <;> simp
  sub_eq_add_neg := by intros; apply Cyc5.ext <;> simp [sub_eq_add_neg]
  mul_assoc := by intros; apply Cyc5.ext <;> simp <;> ring
  zero_mul := by intros; apply Cyc5.ext <;> simp
  mul_zero := by intros; apply Cyc5.ext <;> simp
  one_mul := by intros; apply Cyc5.ext <;> simp
  mul_one := by intros; apply Cyc5.ext <;> simp
  left_distrib := by intros; apply Cyc5.ext <;> simp <;> ring
  right_distrib := by intros; apply Cyc5.ext <;> simp <;> ring
  mul_comm := (by intros; apply Cyc5.ext <;> simp <;> ring); add_comm := by intros; apply Cyc5.ext <;> simp [add_comm]

abbrev Cyc7.zero : Cyc7 S := ⟨0, 0, 0, 0, 0, 0⟩
abbrev Cyc7.one : Cyc7 S := ⟨1, 0, 0, 0, 0, 0⟩
abbrev Cyc7.add (a b : Cyc7 S) : Cyc7 S := ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2, a.c3 + b.c3, a.c4 + b.c4, a.c5 + b.c5⟩
abbrev Cyc7.neg (a : Cyc7 S) : Cyc7 S := ⟨-a.c0, -a.c1, -a.c2, -a.c3, -a.c4, -a.c5⟩
abbrev Cyc7.sub (a b : Cyc7 S) : Cyc7 S := ⟨a.c0 - b.c0, a.c1 - b.c1, a.c2 - b.c2, a.c3 - b.c3, a.c4 - b.c4, a.c5 - b.c5⟩
abbrev Cyc7.smul (s : S) (a : Cyc7 S) : Cyc7 S := ⟨s * a.c0, s * a.c1, s * a.c2, s * a.c3, s * a.c4, s * a.c5⟩
abbrev Cyc7.mulX (a : Cyc7 S) : Cyc7 S := ⟨-a.c5, a.c0 - a.c5, a.c1 - a.c5, a.c2 - a.c5, a.c3 - a.c5, a.c4 - a.c5⟩
abbrev Cyc7.mul (a b : Cyc7 S) : Cyc7 S :=
  let p0 := a.c0*b.c0
  let p1 := a.c0*b.c1 + a.c1*b.c0
  let p2 := a.c0*b.c2 + a.c1*b.c1 + a.c2*b.c0
  let p3 := a.c0*b.c3 + a.c1*b.c2 + a.c2*b.c1 + a.c3*b.c0
  let p4 := a.c0*b.c4 + a.c1*b.c3 + a.c2*b.c2 + a.c3*b.c1 + a.c4*b.c0
  let p5 := a.c0*b.c5 + a.c1*b.c4 + a.c2*b.c3 + a.c3*b.c2 + a.c4*b.c1 + a.c5*b.c0
  let p6 := a.c1*b.c5 + a.c2*b.c4 + a.c3*b.c3 + a.c4*b.c2 + a.c5*b.c1
  let p7 := a.c2*b.c5 + a.c3*b.c4 + a.c4*b.c3 + a.c5*b.c2
  let p8 := a.c3*b.c5 + a.c4*b.c4 + a.c5*b.c3
  let p9 := a.c4*b.c5 + a.c5*b.c4
  let p10 := a.c5*b.c5
  ⟨p0+p7-p6, p1+p8-p6, p2+p9-p6, p3+p10-p6, p4-p6, p5-p6⟩

instance : Zero (Cyc7 S) := ⟨Cyc7.zero⟩
instance : One (Cyc7 S) := ⟨Cyc7.one⟩
instance : Add (Cyc7 S) := ⟨Cyc7.add⟩
instance : Neg (Cyc7 S) := ⟨Cyc7.neg⟩
instance : Sub (Cyc7 S) := ⟨Cyc7.sub⟩
instance : Mul (Cyc7 S) := ⟨Cyc7.mul⟩

@[simp] theorem Cyc7.zero_c0 : (0 : Cyc7 S).c0 = 0 := rfl
@[simp] theorem Cyc7.zero_c1 : (0 : Cyc7 S).c1 = 0 := rfl
@[simp] theorem Cyc7.zero_c2 : (0 : Cyc7 S).c2 = 0 := rfl
@[simp] theorem Cyc7.zero_c3 : (0 : Cyc7 S).c3 = 0 := rfl
@[simp] theorem Cyc7.zero_c4 : (0 : Cyc7 S).c4 = 0 := rfl
@[simp] theorem Cyc7.zero_c5 : (0 : Cyc7 S).c5 = 0 := rfl
@[simp] theorem Cyc7.one_c0 : (1 : Cyc7 S).c0 = 1 := rfl
@[simp] theorem Cyc7.one_c1 : (1 : Cyc7 S).c1 = 0 := rfl
@[simp] theorem Cyc7.one_c2 : (1 : Cyc7 S).c2 = 0 := rfl
@[simp] theorem Cyc7.one_c3 : (1 : Cyc7 S).c3 = 0 := rfl
@[simp] theorem Cyc7.one_c4 : (1 : Cyc7 S).c4 = 0 := rfl
@[simp] theorem Cyc7.one_c5 : (1 : Cyc7 S).c5 = 0 := rfl
@[simp] theorem Cyc7.add_c0 (a b : Cyc7 S) : (a + b).c0 = a.c0 + b.c0 := rfl
@[simp] theorem Cyc7.add_c1 (a b : Cyc7 S) : (a + b).c1 = a.c1 + b.c1 := rfl
@[simp] theorem Cyc7.add_c2 (a b : Cyc7 S) : (a + b).c2 = a.c2 + b.c2 := rfl
@[simp] theorem Cyc7.add_c3 (a b : Cyc7 S) : (a + b).c3 = a.c3 + b.c3 := rfl
@[simp] theorem Cyc7.add_c4 (a b : Cyc7 S) : (a + b).c4 = a.c4 + b.c4 := rfl
@[simp] theorem Cyc7.add_c5 (a b : Cyc7 S) : (a + b).c5 = a.c5 + b.c5 := rfl
@[simp] theorem Cyc7.neg_c0 (a : Cyc7 S) : (-a).c0 = -a.c0 := rfl
@[simp] theorem Cyc7.neg_c1 (a : Cyc7 S) : (-a).c1 = -a.c1 := rfl
@[simp] theorem Cyc7.neg_c2 (a : Cyc7 S) : (-a).c2 = -a.c2 := rfl
@[simp] theorem Cyc7.neg_c3 (a : Cyc7 S) : (-a).c3 = -a.c3 := rfl
@[simp] theorem Cyc7.neg_c4 (a : Cyc7 S) : (-a).c4 = -a.c4 := rfl
@[simp] theorem Cyc7.neg_c5 (a : Cyc7 S) : (-a).c5 = -a.c5 := rfl
@[simp] theorem Cyc7.sub_c0 (a b : Cyc7 S) : (a - b).c0 = a.c0 - b.c0 := rfl
@[simp] theorem Cyc7.sub_c1 (a b : Cyc7 S) : (a - b).c1 = a.c1 - b.c1 := rfl
@[simp] theorem Cyc7.sub_c2 (a b : Cyc7 S) : (a - b).c2 = a.c2 - b.c2 := rfl
@[simp] theorem Cyc7.sub_c3 (a b : Cyc7 S) : (a - b).c3 = a.c3 - b.c3 := rfl
@[simp] theorem Cyc7.sub_c4 (a b : Cyc7 S) : (a - b).c4 = a.c4 - b.c4 := rfl
@[simp] theorem Cyc7.sub_c5 (a b : Cyc7 S) : (a - b).c5 = a.c5 - b.c5 := rfl
@[simp] theorem Cyc7.mul_c0 (a b : Cyc7 S) : (a * b).c0 = a.c0*b.c0 + (a.c2*b.c5 + a.c3*b.c4 + a.c4*b.c3 + a.c5*b.c2) - (a.c1*b.c5 + a.c2*b.c4 + a.c3*b.c3 + a.c4*b.c2 + a.c5*b.c1) := rfl
@[simp] theorem Cyc7.mul_c1 (a b : Cyc7 S) : (a * b).c1 = (a.c0*b.c1 + a.c1*b.c0) + (a.c3*b.c5 + a.c4*b.c4 + a.c5*b.c3) - (a.c1*b.c5 + a.c2*b.c4 + a.c3*b.c3 + a.c4*b.c2 + a.c5*b.c1) := rfl
@[simp] theorem Cyc7.mul_c2 (a b : Cyc7 S) : (a * b).c2 = (a.c0*b.c2 + a.c1*b.c1 + a.c2*b.c0) + (a.c4*b.c5 + a.c5*b.c4) - (a.c1*b.c5 + a.c2*b.c4 + a.c3*b.c3 + a.c4*b.c2 + a.c5*b.c1) := rfl
@[simp] theorem Cyc7.mul_c3 (a b : Cyc7 S) : (a * b).c3 = (a.c0*b.c3 + a.c1*b.c2 + a.c2*b.c1 + a.c3*b.c0) + a.c5*b.c5 - (a.c1*b.c5 + a.c2*b.c4 + a.c3*b.c3 + a.c4*b.c2 + a.c5*b.c1) := rfl
@[simp] theorem Cyc7.mul_c4 (a b : Cyc7 S) : (a * b).c4 = (a.c0*b.c4 + a.c1*b.c3 + a.c2*b.c2 + a.c3*b.c1 + a.c4*b.c0) - (a.c1*b.c5 + a.c2*b.c4 + a.c3*b.c3 + a.c4*b.c2 + a.c5*b.c1) := rfl
@[simp] theorem Cyc7.mul_c5 (a b : Cyc7 S) : (a * b).c5 = (a.c0*b.c5 + a.c1*b.c4 + a.c2*b.c3 + a.c3*b.c2 + a.c4*b.c1 + a.c5*b.c0) - (a.c1*b.c5 + a.c2*b.c4 + a.c3*b.c3 + a.c4*b.c2 + a.c5*b.c1) := rfl

private theorem Cyc7.mul_add_right (a b c : Cyc7 S) : Cyc7.mul (Cyc7.add a b) c = Cyc7.add (Cyc7.mul a c) (Cyc7.mul b c) := by
  apply Cyc7.ext <;> dsimp only [Cyc7.mul, Cyc7.add] <;> ring

private theorem Cyc7.smul_mul (s : S) (a b : Cyc7 S) : Cyc7.mul (Cyc7.smul s a) b = Cyc7.smul s (Cyc7.mul a b) := by
  apply Cyc7.ext <;> dsimp only [Cyc7.mul, Cyc7.smul] <;> ring

private theorem Cyc7.mulX_mul (a b : Cyc7 S) : Cyc7.mul (Cyc7.mulX a) b = Cyc7.mulX (Cyc7.mul a b) := by
  apply Cyc7.ext <;> dsimp only [Cyc7.mul, Cyc7.mulX] <;> ring

private theorem Cyc7.mul_expand (a b : Cyc7 S) :
    Cyc7.mul a b =
      Cyc7.add (Cyc7.add (Cyc7.add (Cyc7.add (Cyc7.add
        (Cyc7.smul a.c0 b)
        (Cyc7.smul a.c1 (Cyc7.mulX b)))
        (Cyc7.smul a.c2 (Cyc7.mulX (Cyc7.mulX b))))
        (Cyc7.smul a.c3 (Cyc7.mulX (Cyc7.mulX (Cyc7.mulX b)))))
        (Cyc7.smul a.c4 (Cyc7.mulX (Cyc7.mulX (Cyc7.mulX (Cyc7.mulX b))))))
        (Cyc7.smul a.c5 (Cyc7.mulX (Cyc7.mulX (Cyc7.mulX (Cyc7.mulX (Cyc7.mulX b)))))) := by
  apply Cyc7.ext <;> dsimp only [Cyc7.mul, Cyc7.add, Cyc7.smul, Cyc7.mulX] <;> ring

private theorem Cyc7.mul_assoc_fast (a b c : Cyc7 S) : Cyc7.mul (Cyc7.mul a b) c = Cyc7.mul a (Cyc7.mul b c) := by
  rw [Cyc7.mul_expand a b, Cyc7.mul_expand a (Cyc7.mul b c)]
  simp only [Cyc7.mul_add_right, Cyc7.smul_mul, Cyc7.mulX_mul]

instance : CommRing (Cyc7 S) where
  nsmul := nsmulRec; add_assoc := by intros; apply Cyc7.ext <;> simp [add_assoc]
  zero_add := by intros; apply Cyc7.ext <;> simp
  zsmul := zsmulRec; add_zero := by intros; apply Cyc7.ext <;> simp
  neg_add_cancel := by intros; apply Cyc7.ext <;> simp
  sub_eq_add_neg := by intros; apply Cyc7.ext <;> simp [sub_eq_add_neg]
  mul_assoc := Cyc7.mul_assoc_fast
  zero_mul := by intros; apply Cyc7.ext <;> simp
  mul_zero := by intros; apply Cyc7.ext <;> simp
  one_mul := by intros; apply Cyc7.ext <;> simp
  mul_one := by intros; apply Cyc7.ext <;> simp
  left_distrib := by intros; apply Cyc7.ext <;> simp <;> ring
  right_distrib := by intros; apply Cyc7.ext <;> simp <;> ring
  mul_comm := (by intros; apply Cyc7.ext <;> simp <;> ring); add_comm := by intros; apply Cyc7.ext <;> simp [add_comm]

variable (S)

abbrev T5 := S × Cyc5 S
abbrev T7 := S × Cyc7 S
abbrev T9 := S × Qw S × Cyc9 S
abbrev T16 := S × S × Qi S × Cyc8 S × Cyc16 S

private theorem natCast_cyc5 (k : ℕ) : (k : Cyc5 S) = ⟨(k : S), 0, 0, 0⟩ := by
  induction k with
  | zero => apply Cyc5.ext <;> simp
  | succ k ih => apply Cyc5.ext <;> simp [ih]

private theorem natCast_cyc7 (k : ℕ) : (k : Cyc7 S) = ⟨(k : S), 0, 0, 0, 0, 0⟩ := by
  induction k with
  | zero => apply Cyc7.ext <;> simp
  | succ k ih => apply Cyc7.ext <;> simp [ih]

private theorem eval_cconv {R : Type} [CommRing R] (n : ℕ) (hn : 0 < n) (ζ : R) (hζ : ζ ^ n = 1) (u v : ℕ → R) :
    (∑ j ∈ range n, cconv n u v j * ζ ^ j) = (∑ i ∈ range n, u i * ζ ^ i) * (∑ k ∈ range n, v k * ζ ^ k) := by
  rw [Finset.sum_mul_sum]
  simp only [cconv, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := mem_range.mp hi
  apply Finset.sum_bij (fun j _ => (j + n - i) % n)
  · intro j _; exact mem_range.mpr (Nat.mod_lt _ hn)
  · intro j1 hj1 j2 hj2 h
    have h1 := mem_range.mp hj1; have h2 := mem_range.mp hj2
    have hmod : j1 + n - i ≡ j2 + n - i [MOD n] := h
    have hadd := hmod.add_right i
    rw [Nat.sub_add_cancel (by omega), Nat.sub_add_cancel (by omega)] at hadd
    have : j1 ≡ j2 [MOD n] := by simpa [Nat.ModEq, Nat.add_mod_right] using hadd
    rwa [Nat.ModEq, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at this
  · intro k hk
    have hk' := mem_range.mp hk
    refine ⟨(k + i) % n, mem_range.mpr (Nat.mod_lt _ hn), ?_⟩
    have hmod : (k + i) % n + n - i ≡ k [MOD n] := by
      apply Nat.ModEq.add_right_cancel' i
      rw [Nat.sub_add_cancel (by omega), Nat.ModEq, Nat.add_mod_right, Nat.mod_mod]
    rwa [Nat.ModEq, Nat.mod_eq_of_lt hk'] at hmod
  · intro j hj
    have hj' := mem_range.mp hj
    have hpow : ζ ^ j = ζ ^ i * ζ ^ ((j + n - i) % n) := by
      rw [← pow_add]
      have hmod : i + (j + n - i) % n ≡ j [MOD n] := by
        calc i + (j + n - i) % n ≡ i + (j + n - i) [MOD n] := Nat.ModEq.add_left i (Nat.mod_modEq _ _)
          _ = j + n := by omega
          _ ≡ j [MOD n] := by simp [Nat.ModEq]
      have heq : ∀ a b, a ≡ b [MOD n] → ζ ^ a = ζ ^ b := fun a b hab => by
        rw [← Nat.div_add_mod a n, ← Nat.div_add_mod b n, pow_add, pow_add, pow_mul, pow_mul, hζ,
          one_pow, one_pow, one_mul, one_mul, hab]
      exact (heq _ _ hmod).symm
    rw [hpow]; ring

def stage5 : Stage S (T5 S) where
  n := 5
  npos := by norm_num
  fwd u := (u 0 + u 1 + u 2 + u 3 + u 4, ⟨u 0 - u 4, u 1 - u 4, u 2 - u 4, u 3 - u 4⟩)
  inv x j :=
    let A := x.2.c0 + x.2.c1 + x.2.c2 + x.2.c3
    if j = 0 then x.1 + 5 * x.2.c0 - A
    else if j = 1 then x.1 + 5 * x.2.c1 - A
    else if j = 2 then x.1 + 5 * x.2.c2 - A
    else if j = 3 then x.1 + 5 * x.2.c3 - A
    else x.1 - A
  congr u v h := by rw [h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide)]
  add u v := by refine Prod.ext ?_ (Cyc5.ext ?_ ?_ ?_ ?_) <;> simp <;> ring
  zero := by refine Prod.ext ?_ (Cyc5.ext ?_ ?_ ?_ ?_) <;> simp
  conv u v := by
    simp only [cconv, sum_range_succ, sum_range_zero]
    refine Prod.ext ?_ (Cyc5.ext ?_ ?_ ?_ ?_) <;> simp <;> ring
  inv_fwd u j hj := by interval_cases j <;> simp <;> ring
  inv_nat k x j := by
    have hc : ((k : T5 S) * x) = ((k : S) * x.1, (k : Cyc5 S) * x.2) := rfl
    rw [hc, natCast_cyc5]
    split_ifs <;> simp <;> ring

def stage7 : Stage S (T7 S) where
  n := 7
  npos := by norm_num
  fwd u := (u 0 + u 1 + u 2 + u 3 + u 4 + u 5 + u 6,
    ⟨u 0 - u 6, u 1 - u 6, u 2 - u 6, u 3 - u 6, u 4 - u 6, u 5 - u 6⟩)
  inv x j :=
    let A := x.2.c0 + x.2.c1 + x.2.c2 + x.2.c3 + x.2.c4 + x.2.c5
    if j = 0 then x.1 + 7 * x.2.c0 - A
    else if j = 1 then x.1 + 7 * x.2.c1 - A
    else if j = 2 then x.1 + 7 * x.2.c2 - A
    else if j = 3 then x.1 + 7 * x.2.c3 - A
    else if j = 4 then x.1 + 7 * x.2.c4 - A
    else if j = 5 then x.1 + 7 * x.2.c5 - A
    else x.1 - A
  congr u v h := by
    rw [h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide),
      h 4 (by decide), h 5 (by decide), h 6 (by decide)]
  add u v := by refine Prod.ext ?_ (Cyc7.ext ?_ ?_ ?_ ?_ ?_ ?_) <;> simp <;> ring
  zero := by refine Prod.ext ?_ (Cyc7.ext ?_ ?_ ?_ ?_ ?_ ?_) <;> simp
  conv u v := by
    simp only [cconv, sum_range_succ, sum_range_zero]
    refine Prod.ext ?_ (Cyc7.ext ?_ ?_ ?_ ?_ ?_ ?_) <;> simp <;> ring
  inv_fwd u j hj := by interval_cases j <;> simp <;> ring
  inv_nat k x j := by
    have hc : ((k : T7 S) * x) = ((k : S) * x.1, (k : Cyc7 S) * x.2) := rfl
    rw [hc, natCast_cyc7]
    split_ifs <;> simp <;> ring

def stage9 : Stage S (T9 S) where
  n := 9
  npos := by norm_num
  fwd u :=
    let v0 := u 0 + u 3 + u 6
    let v1 := u 1 + u 4 + u 7
    let v2 := u 2 + u 5 + u 8
    (v0 + v1 + v2, ⟨v0 - v2, v1 - v2⟩,
      ⟨⟨u 0 - u 6, u 3 - u 6⟩, ⟨u 1 - u 7, u 4 - u 7⟩, ⟨u 2 - u 8, u 5 - u 8⟩⟩)
  inv x j :=
    let r := j % 3
    let v3 := if r = 0 then x.1 + 2 * x.2.1.re - x.2.1.im
              else if r = 1 then x.1 - x.2.1.re + 2 * x.2.1.im
              else x.1 - x.2.1.re - x.2.1.im
    let ar := if r = 0 then x.2.2.c0.re else if r = 1 then x.2.2.c1.re else x.2.2.c2.re
    let br := if r = 0 then x.2.2.c0.im else if r = 1 then x.2.2.c1.im else x.2.2.c2.im
    if j < 3 then v3 + 6 * ar - 3 * br
    else if j < 6 then v3 - 3 * ar + 6 * br
    else v3 - 3 * ar - 3 * br
  congr u v h := by
    rw [h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide),
      h 5 (by decide), h 6 (by decide), h 7 (by decide), h 8 (by decide)]
  add u v := by
    refine Prod.ext ?_ (Prod.ext (QuadraticAlgebra.ext ?_ ?_)
      (CubicAlgebra.ext (QuadraticAlgebra.ext ?_ ?_) (QuadraticAlgebra.ext ?_ ?_) (QuadraticAlgebra.ext ?_ ?_))) <;> simp <;> ring
  zero := by
    refine Prod.ext ?_ (Prod.ext (QuadraticAlgebra.ext ?_ ?_)
      (CubicAlgebra.ext (QuadraticAlgebra.ext ?_ ?_) (QuadraticAlgebra.ext ?_ ?_) (QuadraticAlgebra.ext ?_ ?_))) <;> simp
  conv u v := by
    simp only [cconv, sum_range_succ, sum_range_zero]
    refine Prod.ext ?_ (Prod.ext (QuadraticAlgebra.ext ?_ ?_)
      (CubicAlgebra.ext (QuadraticAlgebra.ext ?_ ?_) (QuadraticAlgebra.ext ?_ ?_) (QuadraticAlgebra.ext ?_ ?_))) <;> simp <;> ring
  inv_fwd u j hj := by interval_cases j <;> simp <;> ring
  inv_nat k x j := by
    have hc : ((k : T9 S) * x) = ((k : S) * x.1, (k : Qw S) * x.2.1, (k : Cyc9 S) * x.2.2) := rfl
    rw [hc, natCast_cubic]
    dsimp only
    have hmod : j % 3 < 3 := Nat.mod_lt j (by decide)
    interval_cases (j % 3) <;> split_ifs <;> simp <;> ring

section Stage16Aux
variable {S}

private def embedQi : S →+* Qi S where
  toFun s := ⟨s, 0⟩
  map_one' := rfl
  map_mul' a b := by ext <;> simp
  map_zero' := rfl
  map_add' a b := by ext <;> simp

private def embedCyc8 : S →+* Cyc8 S where
  toFun s := ⟨s, 0, 0, 0⟩
  map_one' := rfl
  map_mul' a b := by rw [Cyc8.mul_eq]; apply Cyc8.ext <;> simp [Cyc8.mul, Cyc8.mulX, Cyc8.smul]
  map_zero' := rfl
  map_add' a b := by apply Cyc8.ext <;> simp

private def embedCyc16 : S →+* Cyc16 S where
  toFun s := ⟨s, 0, 0, 0, 0, 0, 0, 0⟩
  map_one' := rfl
  map_mul' a b := by rw [Cyc16.mul_eq]; apply Cyc16.ext <;> simp [Cyc16.mul, Cyc16.mulX, Cyc16.smul]
  map_zero' := rfl
  map_add' a b := by apply Cyc16.ext <;> simp

private def zQi : Qi S := ⟨0, 1⟩
private def zCyc8 : Cyc8 S := ⟨0, 1, 0, 0⟩
private def zCyc16 : Cyc16 S := ⟨0, 1, 0, 0, 0, 0, 0, 0⟩

private theorem map_cconv {R : Type} [CommRing R] (n : ℕ) (f : S →+* R)
    (u v : ℕ → S) (j : ℕ) : f (cconv n u v j) = cconv n (f ∘ u) (f ∘ v) j := by
  unfold cconv
  rw [map_sum]
  exact sum_congr rfl fun i _ => map_mul f _ _

private theorem eval_cconv_hom {R : Type} [CommRing R] (n : ℕ) (hn : 0 < n) (f : S →+* R) (z : R) (hz : z ^ n = 1)
    (u v : ℕ → S) :
    ∑ j ∈ range n, f (cconv n u v j) * z ^ j = (∑ i ∈ range n, f (u i) * z ^ i) * ∑ k ∈ range n, f (v k) * z ^ k :=
  (Finset.sum_congr rfl fun j _ => congrArg (· * z ^ j) (map_cconv n f u v j)).trans (eval_cconv n hn z hz (f ∘ u) (f ∘ v))

private theorem qi_nat (m : ℕ) (z : Qi S) : (m : Qi S) * z = ⟨(m : S) * z.re, (m : S) * z.im⟩ := by
  induction m with
  | zero => ext <;> simp
  | succ m ih => rw [Nat.cast_succ, add_mul, one_mul, ih, Nat.cast_succ, add_mul, add_mul, one_mul, one_mul]; rfl

end Stage16Aux

set_option maxHeartbeats 800000 in
def stage16 : Stage S (T16 S) where
  n := 16
  npos := by norm_num
  fwd u :=
    let v0 := u 0 + u 8; let v1 := u 1 + u 9; let v2 := u 2 + u 10; let v3 := u 3 + u 11
    let v4 := u 4 + u 12; let v5 := u 5 + u 13; let v6 := u 6 + u 14; let v7 := u 7 + u 15
    let q0 := v0 + v4; let q1 := v1 + v5; let q2 := v2 + v6; let q3 := v3 + v7
    (q0 + q1 + q2 + q3,
     q0 - q1 + q2 - q3,
     ⟨q0 - q2, q1 - q3⟩,
     ⟨v0 - v4, v1 - v5, v2 - v6, v3 - v7⟩,
     ⟨u 0 - u 8, u 1 - u 9, u 2 - u 10, u 3 - u 11, u 4 - u 12, u 5 - u 13, u 6 - u 14, u 7 - u 15⟩)
  inv x j :=
    let r8 := j % 8
    let r4 := r8 % 4
    let t4 := if r4 = 0 then x.1 + x.2.1 + 2 * x.2.2.1.re
              else if r4 = 1 then x.1 - x.2.1 + 2 * x.2.2.1.im
              else if r4 = 2 then x.1 + x.2.1 - 2 * x.2.2.1.re
              else x.1 - x.2.1 - 2 * x.2.2.1.im
    let a4 := if r4 = 0 then x.2.2.2.1.c0 else if r4 = 1 then x.2.2.2.1.c1
              else if r4 = 2 then x.2.2.2.1.c2 else x.2.2.2.1.c3
    let t8 := if r8 < 4 then t4 + 4 * a4 else t4 - 4 * a4
    let a8 := if r8 = 0 then x.2.2.2.2.c0 else if r8 = 1 then x.2.2.2.2.c1
              else if r8 = 2 then x.2.2.2.2.c2 else if r8 = 3 then x.2.2.2.2.c3
              else if r8 = 4 then x.2.2.2.2.c4 else if r8 = 5 then x.2.2.2.2.c5
              else if r8 = 6 then x.2.2.2.2.c6 else x.2.2.2.2.c7
    if j < 8 then t8 + 8 * a8 else t8 - 8 * a8
  congr u v h := by
    rw [h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide),
      h 4 (by decide), h 5 (by decide), h 6 (by decide), h 7 (by decide),
      h 8 (by decide), h 9 (by decide), h 10 (by decide), h 11 (by decide),
      h 12 (by decide), h 13 (by decide), h 14 (by decide), h 15 (by decide)]
  add u v := by
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext (QuadraticAlgebra.ext ?_ ?_)
      (Prod.ext (Cyc8.ext ?_ ?_ ?_ ?_) (Cyc16.ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)))) <;> simp <;> ring
  zero := by
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext (QuadraticAlgebra.ext ?_ ?_)
      (Prod.ext (Cyc8.ext ?_ ?_ ?_ ?_) (Cyc16.ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)))) <;> simp
  conv u v := by
    have hz1 : (1 : S) ^ 16 = 1 := one_pow 16
    have hz2 : (-1 : S) ^ 16 = 1 := by ring
    have step4 : ∀ a b : S, (⟨a, b⟩ : Qi S) * zQi = ⟨-b, a⟩ := fun a b => by ext <;> simp [zQi]
    have step8 : ∀ a b c d : S, (⟨a, b, c, d⟩ : Cyc8 S) * zCyc8 = ⟨-d, a, b, c⟩ := fun a b c d => by
      rw [Cyc8.mul_eq]; apply Cyc8.ext <;> simp [zCyc8, Cyc8.mul, Cyc8.mulX, Cyc8.smul]
    have step16 : ∀ a b c d e f g h : S,
        (⟨a, b, c, d, e, f, g, h⟩ : Cyc16 S) * zCyc16 = ⟨-h, a, b, c, d, e, f, g⟩ := fun a b c d e f g h => by
      rw [Cyc16.mul_eq]; apply Cyc16.ext <;> simp [zCyc16, Cyc16.mul, Cyc16.mulX, Cyc16.smul]
    have p4_0 : (zQi (S := S)) ^ 0 = ⟨1, 0⟩ := rfl
    have p4_1 : (zQi (S := S)) ^ 1 = ⟨0, 1⟩ := by rw [pow_one]; rfl
    have p4_2 : (zQi (S := S)) ^ 2 = ⟨-1, 0⟩ := by rw [pow_succ, p4_1, step4]
    have p4_3 : (zQi (S := S)) ^ 3 = ⟨0, -1⟩ := by rw [pow_succ, p4_2, step4]; simp
    have p4_4 : (zQi (S := S)) ^ 4 = ⟨1, 0⟩ := by rw [pow_succ, p4_3, step4]; simp
    have p4_5 : (zQi (S := S)) ^ 5 = ⟨0, 1⟩ := by rw [pow_succ, p4_4, step4]; simp
    have p4_6 : (zQi (S := S)) ^ 6 = ⟨-1, 0⟩ := by rw [pow_succ, p4_5, step4]
    have p4_7 : (zQi (S := S)) ^ 7 = ⟨0, -1⟩ := by rw [pow_succ, p4_6, step4]; simp
    have p4_8 : (zQi (S := S)) ^ 8 = ⟨1, 0⟩ := by rw [pow_succ, p4_7, step4]; simp
    have p4_9 : (zQi (S := S)) ^ 9 = ⟨0, 1⟩ := by rw [pow_succ, p4_8, step4]; simp
    have p4_10 : (zQi (S := S)) ^ 10 = ⟨-1, 0⟩ := by rw [pow_succ, p4_9, step4]
    have p4_11 : (zQi (S := S)) ^ 11 = ⟨0, -1⟩ := by rw [pow_succ, p4_10, step4]; simp
    have p4_12 : (zQi (S := S)) ^ 12 = ⟨1, 0⟩ := by rw [pow_succ, p4_11, step4]; simp
    have p4_13 : (zQi (S := S)) ^ 13 = ⟨0, 1⟩ := by rw [pow_succ, p4_12, step4]; simp
    have p4_14 : (zQi (S := S)) ^ 14 = ⟨-1, 0⟩ := by rw [pow_succ, p4_13, step4]
    have p4_15 : (zQi (S := S)) ^ 15 = ⟨0, -1⟩ := by rw [pow_succ, p4_14, step4]; simp
    have hz4 : (zQi (S := S)) ^ 16 = 1 := by rw [pow_succ, p4_15, step4]; change (⟨- -1, 0⟩ : Qi S) = ⟨1, 0⟩; simp
    have p8_0 : (zCyc8 (S := S)) ^ 0 = ⟨1, 0, 0, 0⟩ := rfl
    have p8_1 : (zCyc8 (S := S)) ^ 1 = ⟨0, 1, 0, 0⟩ := by rw [pow_one]; rfl
    have p8_2 : (zCyc8 (S := S)) ^ 2 = ⟨0, 0, 1, 0⟩ := by rw [pow_succ, p8_1, step8]; simp
    have p8_3 : (zCyc8 (S := S)) ^ 3 = ⟨0, 0, 0, 1⟩ := by rw [pow_succ, p8_2, step8]; simp
    have p8_4 : (zCyc8 (S := S)) ^ 4 = ⟨-1, 0, 0, 0⟩ := by rw [pow_succ, p8_3, step8]
    have p8_5 : (zCyc8 (S := S)) ^ 5 = ⟨0, -1, 0, 0⟩ := by rw [pow_succ, p8_4, step8]; simp
    have p8_6 : (zCyc8 (S := S)) ^ 6 = ⟨0, 0, -1, 0⟩ := by rw [pow_succ, p8_5, step8]; simp
    have p8_7 : (zCyc8 (S := S)) ^ 7 = ⟨0, 0, 0, -1⟩ := by rw [pow_succ, p8_6, step8]; simp
    have p8_8 : (zCyc8 (S := S)) ^ 8 = ⟨1, 0, 0, 0⟩ := by rw [pow_succ, p8_7, step8]; simp
    have p8_9 : (zCyc8 (S := S)) ^ 9 = ⟨0, 1, 0, 0⟩ := by rw [pow_succ, p8_8, step8]; simp
    have p8_10 : (zCyc8 (S := S)) ^ 10 = ⟨0, 0, 1, 0⟩ := by rw [pow_succ, p8_9, step8]; simp
    have p8_11 : (zCyc8 (S := S)) ^ 11 = ⟨0, 0, 0, 1⟩ := by rw [pow_succ, p8_10, step8]; simp
    have p8_12 : (zCyc8 (S := S)) ^ 12 = ⟨-1, 0, 0, 0⟩ := by rw [pow_succ, p8_11, step8]
    have p8_13 : (zCyc8 (S := S)) ^ 13 = ⟨0, -1, 0, 0⟩ := by rw [pow_succ, p8_12, step8]; simp
    have p8_14 : (zCyc8 (S := S)) ^ 14 = ⟨0, 0, -1, 0⟩ := by rw [pow_succ, p8_13, step8]; simp
    have p8_15 : (zCyc8 (S := S)) ^ 15 = ⟨0, 0, 0, -1⟩ := by rw [pow_succ, p8_14, step8]; simp
    have hz8 : (zCyc8 (S := S)) ^ 16 = 1 := by rw [pow_succ, p8_15, step8]; apply Cyc8.ext <;> simp
    have p16_0 : (zCyc16 (S := S)) ^ 0 = ⟨1, 0, 0, 0, 0, 0, 0, 0⟩ := rfl
    have p16_1 : (zCyc16 (S := S)) ^ 1 = ⟨0, 1, 0, 0, 0, 0, 0, 0⟩ := by rw [pow_one]; rfl
    have p16_2 : (zCyc16 (S := S)) ^ 2 = ⟨0, 0, 1, 0, 0, 0, 0, 0⟩ := by rw [pow_succ, p16_1, step16]; simp
    have p16_3 : (zCyc16 (S := S)) ^ 3 = ⟨0, 0, 0, 1, 0, 0, 0, 0⟩ := by rw [pow_succ, p16_2, step16]; simp
    have p16_4 : (zCyc16 (S := S)) ^ 4 = ⟨0, 0, 0, 0, 1, 0, 0, 0⟩ := by rw [pow_succ, p16_3, step16]; simp
    have p16_5 : (zCyc16 (S := S)) ^ 5 = ⟨0, 0, 0, 0, 0, 1, 0, 0⟩ := by rw [pow_succ, p16_4, step16]; simp
    have p16_6 : (zCyc16 (S := S)) ^ 6 = ⟨0, 0, 0, 0, 0, 0, 1, 0⟩ := by rw [pow_succ, p16_5, step16]; simp
    have p16_7 : (zCyc16 (S := S)) ^ 7 = ⟨0, 0, 0, 0, 0, 0, 0, 1⟩ := by rw [pow_succ, p16_6, step16]; simp
    have p16_8 : (zCyc16 (S := S)) ^ 8 = ⟨-1, 0, 0, 0, 0, 0, 0, 0⟩ := by rw [pow_succ, p16_7, step16]
    have p16_9 : (zCyc16 (S := S)) ^ 9 = ⟨0, -1, 0, 0, 0, 0, 0, 0⟩ := by rw [pow_succ, p16_8, step16]; simp
    have p16_10 : (zCyc16 (S := S)) ^ 10 = ⟨0, 0, -1, 0, 0, 0, 0, 0⟩ := by rw [pow_succ, p16_9, step16]; simp
    have p16_11 : (zCyc16 (S := S)) ^ 11 = ⟨0, 0, 0, -1, 0, 0, 0, 0⟩ := by rw [pow_succ, p16_10, step16]; simp
    have p16_12 : (zCyc16 (S := S)) ^ 12 = ⟨0, 0, 0, 0, -1, 0, 0, 0⟩ := by rw [pow_succ, p16_11, step16]; simp
    have p16_13 : (zCyc16 (S := S)) ^ 13 = ⟨0, 0, 0, 0, 0, -1, 0, 0⟩ := by rw [pow_succ, p16_12, step16]; simp
    have p16_14 : (zCyc16 (S := S)) ^ 14 = ⟨0, 0, 0, 0, 0, 0, -1, 0⟩ := by rw [pow_succ, p16_13, step16]; simp
    have p16_15 : (zCyc16 (S := S)) ^ 15 = ⟨0, 0, 0, 0, 0, 0, 0, -1⟩ := by rw [pow_succ, p16_14, step16]; simp
    have hz16 : (zCyc16 (S := S)) ^ 16 = 1 := by rw [pow_succ, p16_15, step16]; apply Cyc16.ext <;> simp
    have hf1 (w : ℕ → S) :
        (w 0 + w 8 + (w 4 + w 12)) + (w 1 + w 9 + (w 5 + w 13)) +
        (w 2 + w 10 + (w 6 + w 14)) + (w 3 + w 11 + (w 7 + w 15)) = ∑ j ∈ range 16, w j * (1 : S) ^ j := by
      simp only [sum_range_succ, sum_range_zero, one_pow, mul_one]; ring
    have hf2 (w : ℕ → S) :
        (w 0 + w 8 + (w 4 + w 12)) - (w 1 + w 9 + (w 5 + w 13)) +
        (w 2 + w 10 + (w 6 + w 14)) - (w 3 + w 11 + (w 7 + w 15)) = ∑ j ∈ range 16, w j * (-1 : S) ^ j := by
      simp only [sum_range_succ, sum_range_zero]; ring
    have hf4 (w : ℕ → S) :
        (⟨(w 0 + w 8 + (w 4 + w 12)) - (w 2 + w 10 + (w 6 + w 14)),
          (w 1 + w 9 + (w 5 + w 13)) - (w 3 + w 11 + (w 7 + w 15))⟩ : Qi S) =
        ∑ j ∈ range 16, embedQi (w j) * (zQi (S := S)) ^ j := by
      simp only [sum_range_succ, sum_range_zero, p4_0, p4_1, p4_2, p4_3, p4_4, p4_5, p4_6, p4_7,
        p4_8, p4_9, p4_10, p4_11, p4_12, p4_13, p4_14, p4_15]
      ext <;> simp [embedQi] <;> ring
    have mul_emb8 (r : S) (z : Cyc8 S) : embedCyc8 r * z = ⟨r * z.c0, r * z.c1, r * z.c2, r * z.c3⟩ := by
      rw [Cyc8.mul_eq]; apply Cyc8.ext <;> simp [embedCyc8, Cyc8.mul, Cyc8.mulX, Cyc8.smul]
    have mul_emb16 (r : S) (z : Cyc16 S) :
        embedCyc16 r * z = ⟨r * z.c0, r * z.c1, r * z.c2, r * z.c3, r * z.c4, r * z.c5, r * z.c6, r * z.c7⟩ := by
      rw [Cyc16.mul_eq]; apply Cyc16.ext <;> simp [embedCyc16, Cyc16.mul, Cyc16.mulX, Cyc16.smul]
    have hf8 (w : ℕ → S) :
        (⟨(w 0 + w 8) - (w 4 + w 12), (w 1 + w 9) - (w 5 + w 13),
          (w 2 + w 10) - (w 6 + w 14), (w 3 + w 11) - (w 7 + w 15)⟩ : Cyc8 S) =
        ∑ j ∈ range 16, embedCyc8 (w j) * (zCyc8 (S := S)) ^ j := by
      simp only [sum_range_succ, sum_range_zero, p8_0, p8_1, p8_2, p8_3, p8_4, p8_5, p8_6, p8_7,
        p8_8, p8_9, p8_10, p8_11, p8_12, p8_13, p8_14, p8_15, mul_emb8]
      apply Cyc8.ext <;> simp <;> ring
    have hf16 (w : ℕ → S) :
        (⟨w 0 - w 8, w 1 - w 9, w 2 - w 10, w 3 - w 11, w 4 - w 12, w 5 - w 13, w 6 - w 14, w 7 - w 15⟩ : Cyc16 S) =
        ∑ j ∈ range 16, embedCyc16 (w j) * (zCyc16 (S := S)) ^ j := by
      simp only [sum_range_succ, sum_range_zero, p16_0, p16_1, p16_2, p16_3, p16_4, p16_5, p16_6, p16_7,
        p16_8, p16_9, p16_10, p16_11, p16_12, p16_13, p16_14, p16_15, mul_emb16]
      apply Cyc16.ext <;> simp <;> ring
    dsimp only
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
    · change _ = _ * _; rw [hf1, hf1, hf1]; exact eval_cconv 16 (by decide) 1 hz1 u v
    · change _ = _ * _; rw [hf2, hf2, hf2]; exact eval_cconv 16 (by decide) (-1) hz2 u v
    · change _ = _ * _; rw [hf4, hf4, hf4]; exact eval_cconv_hom 16 (by decide) embedQi zQi hz4 u v
    · change _ = _ * _; rw [hf8, hf8, hf8]; exact eval_cconv_hom 16 (by decide) embedCyc8 zCyc8 hz8 u v
    · change _ = _ * _; rw [hf16, hf16, hf16]; exact eval_cconv_hom 16 (by decide) embedCyc16 zCyc16 hz16 u v
  inv_fwd u j hj := by interval_cases j <;> simp <;> ring
  inv_nat k x j := by
    have hcast : ∀ n : ℕ, (n : T16 S) = ((n : S), (n : S), (n : Qi S), (n : Cyc8 S), (n : Cyc16 S)) := fun n => by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [Nat.cast_succ, ih]
        simp only [Nat.cast_succ]; rfl
    have hc : ((k : T16 S) * x) = ((k : S) * x.1, (k : S) * x.2.1, (k : Qi S) * x.2.2.1,
        (k : Cyc8 S) * x.2.2.2.1, (k : Cyc16 S) * x.2.2.2.2) := by
      rw [hcast]; rfl
    rw [hc, qi_nat, Cyc8.natCast_mul, Cyc16.natCast_mul]
    dsimp only
    have hmod : j % 8 < 8 := Nat.mod_lt j (by decide)
    by_cases hj8 : j < 8 <;> (interval_cases j % 8 <;> simp [hj8] <;> ring)

@[simp] theorem stage5_n : (stage5 S).n = 5 := rfl
@[simp] theorem stage7_n : (stage7 S).n = 7 := rfl
@[simp] theorem stage9_n : (stage9 S).n = 9 := rfl
@[simp] theorem stage16_n : (stage16 S).n = 16 := rfl

abbrev T8 := S × S × Qi S × Cyc8 S

set_option maxHeartbeats 400000 in
def stage8 : Stage S (T8 S) where
  n := 8
  npos := by norm_num
  fwd u :=
    let q0 := u 0 + u 4; let q1 := u 1 + u 5; let q2 := u 2 + u 6; let q3 := u 3 + u 7
    (q0 + q1 + q2 + q3,
     q0 - q1 + q2 - q3,
     ⟨q0 - q2, q1 - q3⟩,
     ⟨u 0 - u 4, u 1 - u 5, u 2 - u 6, u 3 - u 7⟩)
  inv x j :=
    let r4 := j % 4
    let t4 := if r4 = 0 then x.1 + x.2.1 + 2 * x.2.2.1.re
              else if r4 = 1 then x.1 - x.2.1 + 2 * x.2.2.1.im
              else if r4 = 2 then x.1 + x.2.1 - 2 * x.2.2.1.re
              else x.1 - x.2.1 - 2 * x.2.2.1.im
    let a4 := if r4 = 0 then x.2.2.2.c0 else if r4 = 1 then x.2.2.2.c1
              else if r4 = 2 then x.2.2.2.c2 else x.2.2.2.c3
    if j < 4 then t4 + 4 * a4 else t4 - 4 * a4
  congr u v h := by
    rw [h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide),
      h 4 (by decide), h 5 (by decide), h 6 (by decide), h 7 (by decide)]
  add u v := by
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext (QuadraticAlgebra.ext ?_ ?_) (Cyc8.ext ?_ ?_ ?_ ?_))) <;> simp <;> ring
  zero := by
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext (QuadraticAlgebra.ext ?_ ?_) (Cyc8.ext ?_ ?_ ?_ ?_))) <;> simp
  conv u v := by
    have hz1 : (1 : S) ^ 8 = 1 := one_pow 8
    have hz2 : (-1 : S) ^ 8 = 1 := by ring
    have step4 : ∀ a b : S, (⟨a, b⟩ : Qi S) * zQi = ⟨-b, a⟩ := fun a b => by ext <;> simp [zQi]
    have step8 : ∀ a b c d : S, (⟨a, b, c, d⟩ : Cyc8 S) * zCyc8 = ⟨-d, a, b, c⟩ := fun a b c d => by
      rw [Cyc8.mul_eq]; apply Cyc8.ext <;> simp [zCyc8, Cyc8.mul, Cyc8.mulX, Cyc8.smul]
    have p4_0 : (zQi (S := S)) ^ 0 = ⟨1, 0⟩ := rfl
    have p4_1 : (zQi (S := S)) ^ 1 = ⟨0, 1⟩ := by rw [pow_one]; rfl
    have p4_2 : (zQi (S := S)) ^ 2 = ⟨-1, 0⟩ := by rw [pow_succ, p4_1, step4]
    have p4_3 : (zQi (S := S)) ^ 3 = ⟨0, -1⟩ := by rw [pow_succ, p4_2, step4]; simp
    have p4_4 : (zQi (S := S)) ^ 4 = ⟨1, 0⟩ := by rw [pow_succ, p4_3, step4]; simp
    have p4_5 : (zQi (S := S)) ^ 5 = ⟨0, 1⟩ := by rw [pow_succ, p4_4, step4]; simp
    have p4_6 : (zQi (S := S)) ^ 6 = ⟨-1, 0⟩ := by rw [pow_succ, p4_5, step4]
    have p4_7 : (zQi (S := S)) ^ 7 = ⟨0, -1⟩ := by rw [pow_succ, p4_6, step4]; simp
    have hz4 : (zQi (S := S)) ^ 8 = 1 := by rw [pow_succ, p4_7, step4]; change (⟨- -1, 0⟩ : Qi S) = ⟨1, 0⟩; simp
    have p8_0 : (zCyc8 (S := S)) ^ 0 = ⟨1, 0, 0, 0⟩ := rfl
    have p8_1 : (zCyc8 (S := S)) ^ 1 = ⟨0, 1, 0, 0⟩ := by rw [pow_one]; rfl
    have p8_2 : (zCyc8 (S := S)) ^ 2 = ⟨0, 0, 1, 0⟩ := by rw [pow_succ, p8_1, step8]; simp
    have p8_3 : (zCyc8 (S := S)) ^ 3 = ⟨0, 0, 0, 1⟩ := by rw [pow_succ, p8_2, step8]; simp
    have p8_4 : (zCyc8 (S := S)) ^ 4 = ⟨-1, 0, 0, 0⟩ := by rw [pow_succ, p8_3, step8]
    have p8_5 : (zCyc8 (S := S)) ^ 5 = ⟨0, -1, 0, 0⟩ := by rw [pow_succ, p8_4, step8]; simp
    have p8_6 : (zCyc8 (S := S)) ^ 6 = ⟨0, 0, -1, 0⟩ := by rw [pow_succ, p8_5, step8]; simp
    have p8_7 : (zCyc8 (S := S)) ^ 7 = ⟨0, 0, 0, -1⟩ := by rw [pow_succ, p8_6, step8]; simp
    have hz8 : (zCyc8 (S := S)) ^ 8 = 1 := by rw [pow_succ, p8_7, step8]; apply Cyc8.ext <;> simp
    have mul_emb8 (r : S) (z : Cyc8 S) : embedCyc8 r * z = ⟨r * z.c0, r * z.c1, r * z.c2, r * z.c3⟩ := by
      rw [Cyc8.mul_eq]; apply Cyc8.ext <;> simp [embedCyc8, Cyc8.mul, Cyc8.mulX, Cyc8.smul]
    have hf1 (w : ℕ → S) :
        (w 0 + w 4) + (w 1 + w 5) + (w 2 + w 6) + (w 3 + w 7) = ∑ j ∈ range 8, w j * (1 : S) ^ j := by
      simp only [sum_range_succ, sum_range_zero, one_pow, mul_one]; ring
    have hf2 (w : ℕ → S) :
        (w 0 + w 4) - (w 1 + w 5) + (w 2 + w 6) - (w 3 + w 7) = ∑ j ∈ range 8, w j * (-1 : S) ^ j := by
      simp only [sum_range_succ, sum_range_zero]; ring
    have hf4 (w : ℕ → S) :
        (⟨(w 0 + w 4) - (w 2 + w 6), (w 1 + w 5) - (w 3 + w 7)⟩ : Qi S) =
        ∑ j ∈ range 8, embedQi (w j) * (zQi (S := S)) ^ j := by
      simp only [sum_range_succ, sum_range_zero, p4_0, p4_1, p4_2, p4_3, p4_4, p4_5, p4_6, p4_7]
      ext <;> simp [embedQi] <;> ring
    have hf8 (w : ℕ → S) :
        (⟨w 0 - w 4, w 1 - w 5, w 2 - w 6, w 3 - w 7⟩ : Cyc8 S) =
        ∑ j ∈ range 8, embedCyc8 (w j) * (zCyc8 (S := S)) ^ j := by
      simp only [sum_range_succ, sum_range_zero, p8_0, p8_1, p8_2, p8_3, p8_4, p8_5, p8_6, p8_7, mul_emb8]
      apply Cyc8.ext <;> simp <;> ring
    dsimp only
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
    · change _ = _ * _; rw [hf1, hf1, hf1]; exact eval_cconv 8 (by decide) 1 hz1 u v
    · change _ = _ * _; rw [hf2, hf2, hf2]; exact eval_cconv 8 (by decide) (-1) hz2 u v
    · change _ = _ * _; rw [hf4, hf4, hf4]; exact eval_cconv_hom 8 (by decide) embedQi zQi hz4 u v
    · change _ = _ * _; rw [hf8, hf8, hf8]; exact eval_cconv_hom 8 (by decide) embedCyc8 zCyc8 hz8 u v
  inv_fwd u j hj := by interval_cases j <;> simp <;> ring
  inv_nat k x j := by
    have hcast : ∀ n : ℕ, (n : T8 S) = ((n : S), (n : S), (n : Qi S), (n : Cyc8 S)) := fun n => by
      induction n with
      | zero => rfl
      | succ n ih => rw [Nat.cast_succ, ih]; simp only [Nat.cast_succ]; rfl
    have hc : ((k : T8 S) * x) = ((k : S) * x.1, (k : S) * x.2.1, (k : Qi S) * x.2.2.1, (k : Cyc8 S) * x.2.2.2) := by
      rw [hcast]; rfl
    rw [hc, qi_nat, Cyc8.natCast_mul]
    dsimp only
    have hmod : j % 4 < 4 := Nat.mod_lt j (by decide)
    by_cases hj4 : j < 4 <;> (interval_cases j % 4 <;> simp [hj4] <;> ring)

@[simp] theorem stage8_n : (stage8 S).n = 8 := rfl

/-! ### Generic prime cyclotomic ring `CycP d S = S[X] / (1 + X + ... + X^d)` for `p = 11, 23` -/

structure CycP (d : ℕ) (S : Type) where
  val : Fin d → S

theorem CycP.ext {d : ℕ} {S : Type} {a b : CycP d S} (h : ∀ i : Fin d, a.val i = b.val i) : a = b := by
  cases a; cases b; congr; funext i; exact h i

section CycPRing
variable {d : ℕ} {R : Type} [CommRing R]

def CycP.coeffAt (a : CycP d R) (k : ℕ) : R := if h : k < d then a.val ⟨k, h⟩ else 0

def CycP.polyMul (a b : CycP d R) (k : ℕ) : R :=
  ∑ i ∈ range d, a.coeffAt i * (if i ≤ k then b.coeffAt (k - i) else 0)

def CycP.zero : CycP d R := ⟨fun _ => 0⟩
def CycP.one : CycP d R := ⟨fun i => if i.val = 0 then 1 else 0⟩
def CycP.add (a b : CycP d R) : CycP d R := ⟨fun i => a.val i + b.val i⟩
def CycP.neg (a : CycP d R) : CycP d R := ⟨fun i => -a.val i⟩
def CycP.sub (a b : CycP d R) : CycP d R := ⟨fun i => a.val i - b.val i⟩
def CycP.mul (a b : CycP d R) : CycP d R :=
  ⟨fun i => CycP.polyMul a b i.val + CycP.polyMul a b (i.val + d + 1) - CycP.polyMul a b d⟩

instance : Zero (CycP d R) := ⟨CycP.zero⟩
instance : One (CycP d R) := ⟨CycP.one⟩
instance : Add (CycP d R) := ⟨CycP.add⟩
instance : Neg (CycP d R) := ⟨CycP.neg⟩
instance : Sub (CycP d R) := ⟨CycP.sub⟩
instance : Mul (CycP d R) := ⟨CycP.mul⟩

@[simp] theorem CycP.zero_val (i : Fin d) : (0 : CycP d R).val i = 0 := rfl
@[simp] theorem CycP.one_val (i : Fin d) : (1 : CycP d R).val i = if i.val = 0 then 1 else 0 := rfl
@[simp] theorem CycP.add_val (a b : CycP d R) (i : Fin d) : (a + b).val i = a.val i + b.val i := rfl
@[simp] theorem CycP.neg_val (a : CycP d R) (i : Fin d) : (-a).val i = -a.val i := rfl
@[simp] theorem CycP.sub_val (a b : CycP d R) (i : Fin d) : (a - b).val i = a.val i - b.val i := rfl
theorem CycP.mul_val (a b : CycP d R) (i : Fin d) :
    (a * b).val i = CycP.polyMul a b i.val + CycP.polyMul a b (i.val + d + 1) - CycP.polyMul a b d := rfl

noncomputable def CycP.toPoly (a : CycP d R) : Polynomial R :=
  ∑ i ∈ range d, Polynomial.C (a.coeffAt i) * Polynomial.X ^ i

theorem CycP.toPoly_coeff (a : CycP d R) (k : ℕ) : a.toPoly.coeff k = a.coeffAt k := by
  unfold toPoly
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases hk : k < d
  · rw [Finset.sum_eq_single k]
    · simp
    · intro i _ hne; simp [Ne.symm hne]
    · intro h; exact absurd (mem_range.mpr hk) h
  · rw [Finset.sum_eq_zero]
    · simp [coeffAt, hk]
    · intro i hi; have := mem_range.mp hi; simp [show k ≠ i by omega]

theorem CycP.polyMul_eq_coeff (a b : CycP d R) (k : ℕ) :
    CycP.polyMul a b k = (a.toPoly * b.toPoly).coeff k := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => a.toPoly.coeff i * b.toPoly.coeff j)]
  simp only [toPoly_coeff]
  unfold polyMul
  have h1 : ∑ i ∈ range (k + 1), a.coeffAt i * b.coeffAt (k - i) =
      ∑ i ∈ range (max d (k + 1)), if i ≤ k then a.coeffAt i * b.coeffAt (k - i) else 0 := by
    rw [← Finset.sum_filter]
    have hset : (range (max d (k + 1))).filter (fun i => i ≤ k) = range (k + 1) := by
      ext i; simp only [mem_filter, mem_range]; omega
    rw [hset]
  have h2 : ∑ i ∈ range d, (if i ≤ k then a.coeffAt i * b.coeffAt (k - i) else 0) =
      ∑ i ∈ range (max d (k + 1)), if i ≤ k then a.coeffAt i * b.coeffAt (k - i) else 0 := by
    apply Finset.sum_subset (range_mono (le_max_left d (k + 1)))
    intro i _ hnot
    have hge : ¬ i < d := fun h => hnot (mem_range.mpr h)
    simp [coeffAt, hge]
  rw [h1, ← h2]
  apply sum_congr rfl; intro i _; split_ifs <;> simp

private theorem CycP.polyMul_zero_ge (a b : CycP d R) {k : ℕ} (hk : 2 * d ≤ k) :
    CycP.polyMul a b k = 0 := by
  unfold polyMul
  apply Finset.sum_eq_zero
  intro i hi
  have hi' := mem_range.mp hi
  split_ifs with hle
  · have : ¬ k - i < d := by omega
    simp [coeffAt, this]
  · simp

private theorem CycP.polyMul_comm (a b : CycP d R) (k : ℕ) : CycP.polyMul a b k = CycP.polyMul b a k := by
  rw [polyMul_eq_coeff, polyMul_eq_coeff, mul_comm]

private theorem CycP.polyMul_add_left (a b c : CycP d R) (k : ℕ) :
    CycP.polyMul (a + b) c k = CycP.polyMul a c k + CycP.polyMul b c k := by
  unfold polyMul
  rw [← Finset.sum_add_distrib]
  apply sum_congr rfl; intro i hi
  have hi' := mem_range.mp hi
  simp only [coeffAt, hi', dite_true, add_val]
  ring

private theorem CycP.polyMul_zero_left (a : CycP d R) (k : ℕ) : CycP.polyMul 0 a k = 0 := by
  unfold polyMul; apply Finset.sum_eq_zero; intro i hi; simp [coeffAt, mem_range.mp hi]

private theorem CycP.polyMul_one_left (a : CycP d R) (k : ℕ) :
    CycP.polyMul 1 a k = a.coeffAt k := by
  unfold polyMul
  by_cases hd0 : d = 0
  · subst hd0; simp [coeffAt]
  · rw [Finset.sum_eq_single 0]
    · simp [coeffAt, show 0 < d by omega]
    · intro i hi hne; simp [coeffAt, mem_range.mp hi, hne]
    · intro h; exact absurd (mem_range.mpr (by omega)) h

private theorem CycP.polyMul_one_mul (a : CycP d R) : (1 : CycP d R) * a = a := by
  apply CycP.ext; intro i
  rw [CycP.mul_val, polyMul_one_left, polyMul_one_left, polyMul_one_left]
  simp [coeffAt, i.isLt, show ¬ (i.val + d + 1 < d) by omega]

private noncomputable def CycP.remPoly (q : Polynomial R) : CycP d R :=
  ⟨fun i => (∑ m ∈ range 3, q.coeff (i.val + m * (d + 1))) -
    ∑ m ∈ range 3, q.coeff (d + m * (d + 1))⟩

private theorem CycP.mul_eq_remPoly (a b : CycP d R) : a * b = CycP.remPoly (a.toPoly * b.toPoly) := by
  apply CycP.ext; intro i
  rw [CycP.mul_val, CycP.remPoly]
  dsimp only
  simp only [sum_range_succ, sum_range_zero, zero_mul, one_mul, Nat.add_zero, ← polyMul_eq_coeff]
  have h1 : CycP.polyMul a b (i.val + 2 * (d + 1)) = 0 := polyMul_zero_ge a b (by omega)
  have h2 : CycP.polyMul a b (d + (d + 1)) = 0 := polyMul_zero_ge a b (by omega)
  have h3 : CycP.polyMul a b (d + 2 * (d + 1)) = 0 := polyMul_zero_ge a b (by omega)
  rw [h1, h2, h3]
  have heq : i.val + (d + 1) = i.val + d + 1 := by omega
  rw [heq]; ring

private theorem CycP.toPoly_rem_sub (q : Polynomial R) (hq : ∀ k ≥ 2 * d, q.coeff k = 0) :
    ∃ r : Polynomial R, (CycP.remPoly (d := d) q).toPoly - q =
      (∑ j ∈ range (d + 1), Polynomial.X ^ j) * r := by
  -- Remainder mod Φ_{d+1}(X): explicit quotient `r = -(∑_{j=0}^{d-2} q_{j+d+1} X^j) * (1 - X)?`
  -- Even simpler: direct identity `X^{d+1} - 1 = (X - 1) * Φ_{d+1}(X)` and `X^d = Φ_{d+1}(X) - ∑_{j<d} X^j`!
  let Φ : Polynomial R := ∑ j ∈ range (d + 1), Polynomial.X ^ j
  have hPhi : (Polynomial.X - 1 : Polynomial R) * Φ = Polynomial.X ^ (d + 1) - 1 := by
    have := geom_sum_mul (Polynomial.X : Polynomial R) (d + 1)
    rw [mul_comm]; exact this
  -- `remPoly q` has coeff `i < d`: `q.coeff i + q.coeff (i + d + 1) - q.coeff d`
  -- So `toPoly (remPoly q) - q = - q.coeff d * Φ + ∑_{i < d} q.coeff (i + d + 1) * X^i * (1 - X^{d+1})`!
  let r1 : Polynomial R := - Polynomial.C (q.coeff d)
  let r2 : Polynomial R := - (Polynomial.X - 1) * ∑ i ∈ range d, Polynomial.C (q.coeff (i + d + 1)) * Polynomial.X ^ i
  refine ⟨r1 + r2, ?_⟩
  ext k
  rw [Polynomial.coeff_sub, CycP.toPoly_coeff]
  have hrem (i : ℕ) (hi : i < d) : (CycP.remPoly (d := d) q).coeffAt i =
      q.coeff i + q.coeff (i + d + 1) - q.coeff d := by
    simp only [coeffAt, hi, dite_true, remPoly, sum_range_succ, sum_range_zero, zero_mul, one_mul, Nat.add_zero]
    rw [hq (i + 2 * (d + 1)) (by omega), hq (d + (d + 1)) (by omega), hq (d + 2 * (d + 1)) (by omega),
      show i + (d + 1) = i + d + 1 by omega]
    ring
  have hrhs : Φ * (r1 + r2) = - (Polynomial.C (q.coeff d) * Φ) -
      (Polynomial.X ^ (d + 1) - 1) * ∑ i ∈ range d, Polynomial.C (q.coeff (i + d + 1)) * Polynomial.X ^ i := by
    dsimp only [r1, r2]
    rw [mul_add, mul_comm Φ (- Polynomial.C (q.coeff d)), neg_mul]
    rw [show Φ * (-(Polynomial.X - 1) * ∑ i ∈ range d, Polynomial.C (q.coeff (i + d + 1)) * Polynomial.X ^ i) =
      -((Polynomial.X - 1) * Φ) * ∑ i ∈ range d, Polynomial.C (q.coeff (i + d + 1)) * Polynomial.X ^ i by ring, hPhi]
    ring
  rw [hrhs, Polynomial.coeff_sub, Polynomial.coeff_neg, Polynomial.coeff_C_mul]
  have hPhi_c (m : ℕ) : Φ.coeff m = if m ≤ d then 1 else 0 := by
    simp only [Φ, Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow]
    by_cases hm : m ≤ d
    · rw [ite_eq_left hm, Finset.sum_eq_single m]
      · simp
      · intro j _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (mem_range.mpr (by omega)) h
    · rw [ite_eq_right hm, Finset.sum_eq_zero]
      intro j hj; have := mem_range.mp hj; simp [show m ≠ j by omega]
  let S2 : Polynomial R := ∑ i ∈ range d, Polynomial.C (q.coeff (i + d + 1)) * Polynomial.X ^ i
  have hS2_c (m : ℕ) : S2.coeff m = if m < d then q.coeff (m + d + 1) else 0 := by
    simp only [S2, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    by_cases hm : m < d
    · rw [ite_eq_left hm, Finset.sum_eq_single m]
      · simp
      · intro j _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (mem_range.mpr hm) h
    · rw [ite_eq_right hm, Finset.sum_eq_zero]
      intro j hj; have := mem_range.mp hj; simp [show m ≠ j by omega]
  have hXsub : ((Polynomial.X ^ (d + 1) - 1) * S2).coeff k =
      (if d + 1 ≤ k then S2.coeff (k - (d + 1)) else 0) - S2.coeff k := by
    rw [sub_mul, one_mul, Polynomial.coeff_sub, Polynomial.coeff_X_pow_mul']
  change _ = -(q.coeff d * Φ.coeff k) - ((Polynomial.X ^ (d + 1) - 1) * S2).coeff k
  rw [hPhi_c, hXsub, hS2_c, hS2_c]
  by_cases h1 : k < d
  · rw [hrem k h1]
    simp [h1, show k ≤ d by omega, show ¬ d + 1 ≤ k by omega]; ring
  · simp only [coeffAt, h1, dite_false]
    by_cases h2 : k = d
    · rw [h2]; simp [show ¬ d + 1 ≤ d by omega]
    · by_cases h3 : k < 2 * d
      · have hk_ge : d + 1 ≤ k := by omega
        have hk_sub : k - (d + 1) < d := by omega
        have hk_eq : k - (d + 1) + d + 1 = k := by omega
        simp [show ¬ k ≤ d by omega, hk_ge, hk_sub, hk_eq]
      · have hq0 : q.coeff k = 0 := hq k (by omega)
        by_cases h4 : k - (d + 1) < d
        · have hk_eq : k - (d + 1) + d + 1 = k := by omega
          simp [show ¬ k ≤ d by omega, hq0, show d + 1 ≤ k by omega, h4, hk_eq]
        · simp [show ¬ k ≤ d by omega, hq0, h4]

private theorem CycP.remPoly_mul_Phi (r : Polynomial R) (_hr : ∀ k ≥ 2 * d, ((∑ j ∈ range (d + 1), Polynomial.X ^ j) * r).coeff k = 0)
    (hrdeg : ∀ k ≥ 2 * d + 1, r.coeff k = 0) :
    CycP.remPoly (d := d) ((∑ j ∈ range (d + 1), Polynomial.X ^ j) * r) = 0 := by
  let Φ : Polynomial R := ∑ j ∈ range (d + 1), Polynomial.X ^ j
  have hcoeff (m : ℕ) : (Φ * r).coeff m = ∑ j ∈ range (d + 1), if j ≤ m then r.coeff (m - j) else 0 := by
    simp only [Φ, Finset.sum_mul, Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow_mul']
  -- Actually: `∑_{m=0}^2 (Φ * r).coeff (i + m*(d+1)) = ∑_{t < 3*(d+1)} r.coeff t` whenever `r.coeff k = 0` for `k ≥ 2*d + 1`!
  -- Because for any `i ≤ d`, the shifts `i - j + m*(d+1)` (`0 ≤ j ≤ d`, `0 ≤ m ≤ 2`) cover EVERY `t ∈ [0, 2d+1]` ONCE!
  have hsum_indep (i : ℕ) (hi : i ≤ d) :
      ∑ m ∈ range 3, (Φ * r).coeff (i + m * (d + 1)) = ∑ t ∈ range (2 * d + 1), r.coeff t := by
    simp_rw [hcoeff]
    -- Reindex `(m, j) ↦ i + m*(d+1) - j` (bijection onto `[0, 2d+1)` + zero terms at `≥ 2d+1`)
    let f : ℕ → ℕ → R := fun m j => if j ≤ i + m * (d + 1) then r.coeff (i + m * (d + 1) - j) else 0
    change ∑ m ∈ range 3, ∑ j ∈ range (d + 1), f m j = _
    rw [← Finset.sum_product']
    have hsplit : ∑ p ∈ range 3 ×ˢ range (d + 1), f p.1 p.2 =
        ∑ p ∈ (range 3 ×ˢ range (d + 1)).filter (fun p => p.2 ≤ i + p.1 * (d + 1) ∧ i + p.1 * (d + 1) - p.2 < 2 * d + 1),
          r.coeff (i + p.1 * (d + 1) - p.2) := by
      rw [Finset.sum_filter]
      apply sum_congr rfl; rintro ⟨m, j⟩ _
      dsimp only [f]
      split_ifs with h1 h2
      · rfl
      · exact hrdeg _ (by omega)
      · omega
      · rfl
    rw [hsplit]
    apply Finset.sum_bij (fun p _ => i + p.1 * (d + 1) - p.2)
    · rintro ⟨m, j⟩ hp; exact mem_range.mpr (mem_filter.mp hp).2.2
    · rintro ⟨m1, j1⟩ hp1 ⟨m2, j2⟩ hp2 heq
      have h1 := mem_filter.mp hp1; have h2 := mem_filter.mp hp2
      have hj1 := mem_range.mp (mem_product.mp h1.1).2
      have hj2 := mem_range.mp (mem_product.mp h2.1).2
      have hm1 := mem_range.mp (mem_product.mp h1.1).1
      have hm2 := mem_range.mp (mem_product.mp h2.1).1
      have h1le : j1 ≤ i + m1 * (d + 1) := h1.2.1
      have h2le : j2 ≤ i + m2 * (d + 1) := h2.2.1
      dsimp only at heq
      have hm_eq : m1 = m2 := by
        have hdiff : i + m1 * (d + 1) + j2 = i + m2 * (d + 1) + j1 := by omega
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : (m1 + 1) * (d + 1) ≤ m2 * (d + 1) := Nat.mul_le_mul_right _ hlt
          rw [Nat.add_mul, one_mul] at this; omega
        · have : (m2 + 1) * (d + 1) ≤ m1 * (d + 1) := Nat.mul_le_mul_right _ hgt
          rw [Nat.add_mul, one_mul] at this; omega
      subst hm_eq
      exact Prod.ext rfl (by omega)
    · intro t ht
      have ht' := mem_range.mp ht
      -- Solve `i + m*(d+1) - j = t` with `0 ≤ j ≤ d` and `m ∈ {0, 1, 2}`:
      -- `m*(d+1) - j = t - i` → if `t ≤ i`: `m = 0, j = i - t`;
      -- elif `t ≤ i + d + 1`: `m = 1, j = i + d + 1 - t`;
      -- else: `m = 2, j = i + 2*(d + 1) - t`!
      by_cases c1 : t ≤ i
      · refine ⟨(0, i - t), mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (by omega), mem_range.mpr (by omega)⟩, by omega, by omega⟩, by omega⟩
      · by_cases c2 : t ≤ i + (d + 1)
        · refine ⟨(1, i + (d + 1) - t), mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (by omega), mem_range.mpr (by omega)⟩, by omega, by omega⟩, by omega⟩
        · refine ⟨(2, i + 2 * (d + 1) - t), mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (by omega), mem_range.mpr (by omega)⟩, by omega, by omega⟩, by omega⟩
    · intro _ _; rfl
  apply CycP.ext; intro i
  rw [CycP.remPoly, CycP.zero_val]
  dsimp only
  rw [hsum_indep i.val (by omega), hsum_indep d le_rfl, sub_self]

private theorem CycP.mul_assoc_aux (a b c : CycP d R) : (a * b) * c = a * (b * c) := by
  by_cases h10 : (1 : R) = 0
  · apply CycP.ext; intro i
    have hz : ∀ x : R, x = 0 := fun x => by rw [← mul_one x, h10, mul_zero]
    exact (hz _).trans (hz _).symm
  have h1 := CycP.toPoly_rem_sub (d := d) (a.toPoly * b.toPoly) (fun k hk => by rw [← polyMul_eq_coeff]; exact polyMul_zero_ge a b hk)
  have h2 := CycP.toPoly_rem_sub (d := d) (b.toPoly * c.toPoly) (fun k hk => by rw [← polyMul_eq_coeff]; exact polyMul_zero_ge b c hk)
  obtain ⟨r1, hr1⟩ := h1
  obtain ⟨r2, hr2⟩ := h2
  rw [← mul_eq_remPoly] at hr1 hr2
  have hdeg_ab : ∀ k ≥ 2 * d, ((a * b).toPoly * c.toPoly).coeff k = 0 := fun k hk => by
    rw [← polyMul_eq_coeff]; exact polyMul_zero_ge (a * b) c hk
  have hdeg_bc : ∀ k ≥ 2 * d, (a.toPoly * (b * c).toPoly).coeff k = 0 := fun k hk => by
    rw [← polyMul_eq_coeff]; exact polyMul_zero_ge a (b * c) hk
  have hdiff : (a * b).toPoly * c.toPoly - a.toPoly * (b * c).toPoly =
      (∑ j ∈ range (d + 1), Polynomial.X ^ j) * (r1 * c.toPoly - a.toPoly * r2) := by
    have ha : (a * b).toPoly = a.toPoly * b.toPoly + (∑ j ∈ range (d + 1), Polynomial.X ^ j) * r1 := eq_add_of_sub_eq' hr1
    have hb : (b * c).toPoly = b.toPoly * c.toPoly + (∑ j ∈ range (d + 1), Polynomial.X ^ j) * r2 := eq_add_of_sub_eq' hr2
    rw [ha, hb]; ring
  have hPhi_cd : (∑ j ∈ range (d + 1), (Polynomial.X : Polynomial R) ^ j).coeff d = 1 := by
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow]
    rw [Finset.sum_eq_single d]
    · simp
    · intro j _ hne; simp [Ne.symm hne]
    · intro h; exact absurd (mem_range.mpr (Nat.lt_succ_self d)) h
  have hnatdeg : (∑ j ∈ range (d + 1), (Polynomial.X : Polynomial R) ^ j).natDegree = d := by
    apply le_antisymm
    · exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj =>
        (Polynomial.natDegree_X_pow_le j).trans (by have := mem_range.mp hj; omega)
    · apply Polynomial.le_natDegree_of_ne_zero
      rw [hPhi_cd]; exact h10
  have hmonic : (∑ j ∈ range (d + 1), (Polynomial.X : Polynomial R) ^ j).Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hnatdeg, hPhi_cd]
  set s := r1 * c.toPoly - a.toPoly * r2
  have hPhi_s0 : ∀ k ≥ 2 * d, ((∑ j ∈ range (d + 1), Polynomial.X ^ j) * s).coeff k = 0 := fun k hk => by
    rw [← hdiff, Polynomial.coeff_sub, hdeg_ab k hk, hdeg_bc k hk, sub_self]
  have hs0 : ∀ k ≥ 2 * d + 1, s.coeff k = 0 := by
    by_cases hs_zero : s = 0
    · intro k _; simp [hs_zero]
    · intro k hk
      have hdeg_le : ((∑ j ∈ range (d + 1), Polynomial.X ^ j) * s).natDegree < 2 * d := by
        by_cases hprod0 : (∑ j ∈ range (d + 1), Polynomial.X ^ j) * s = 0
        · rw [hprod0, Polynomial.natDegree_zero]
          by_cases hd0 : d = 0
          · subst hd0
            have h1 : (∑ j ∈ range 1, (Polynomial.X : Polynomial R) ^ j) = 1 := by simp
            rw [h1, one_mul] at hprod0; exact absurd hprod0 hs_zero
          · omega
        · by_contra hge
          have hne := Polynomial.leadingCoeff_ne_zero.mpr hprod0
          exact hne (hPhi_s0 _ (Nat.le_of_not_lt hge))
      have hmul_deg := hmonic.natDegree_mul' hs_zero
      rw [hnatdeg] at hmul_deg
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hrem0 := CycP.remPoly_mul_Phi s hPhi_s0 hs0
  rw [← hdiff] at hrem0
  have hrem_sub : ∀ p q : Polynomial R, CycP.remPoly (d := d) (p - q) = CycP.remPoly p - CycP.remPoly q := fun p q => by
    apply CycP.ext; intro i; simp only [remPoly, sub_val, Polynomial.coeff_sub, Finset.sum_sub_distrib]; ring
  rw [hrem_sub, ← mul_eq_remPoly, ← mul_eq_remPoly] at hrem0
  apply CycP.ext; intro i
  have hi := congrArg (fun x => x.val i) hrem0
  simp only [sub_val, zero_val] at hi
  exact sub_eq_zero.mp hi

instance : CommRing (CycP d R) where
  nsmul := nsmulRec
  zsmul := zsmulRec; add_assoc a b c := CycP.ext fun i => add_assoc _ _ _
  zero_add a := CycP.ext fun i => zero_add _; add_zero a := CycP.ext fun i => add_zero _
  neg_add_cancel a := CycP.ext fun i => neg_add_cancel _
  sub_eq_add_neg a b := CycP.ext fun i => sub_eq_add_neg _ _; add_comm a b := CycP.ext fun i => add_comm _ _
  mul_assoc := CycP.mul_assoc_aux
  zero_mul a := CycP.ext fun i => by simp [CycP.mul_val, CycP.polyMul_zero_left]
  mul_zero a := CycP.ext fun i => by simp [CycP.mul_val, CycP.polyMul_comm _ 0, CycP.polyMul_zero_left]
  one_mul := CycP.polyMul_one_mul
  mul_one a := by rw [show a * 1 = 1 * a from CycP.ext fun i => by simp [CycP.mul_val, CycP.polyMul_comm]]; exact CycP.polyMul_one_mul a
  left_distrib a b c := CycP.ext fun i => by
    simp only [CycP.mul_val, CycP.add_val, CycP.polyMul_comm a, CycP.polyMul_add_left]; ring
  right_distrib a b c := CycP.ext fun i => by
    simp only [CycP.mul_val, CycP.add_val, CycP.polyMul_add_left]; ring
  mul_comm a b := CycP.ext fun i => by simp only [CycP.mul_val, CycP.polyMul_comm]

private theorem CycP.natCast_val (k : ℕ) (i : Fin d) :
    ((k : CycP d R)).val i = if i.val = 0 then (k : R) else 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, Nat.cast_succ, CycP.add_val, ih, CycP.one_val]
    split_ifs <;> simp

private def CycP.embed : R →+* CycP d R where
  toFun s := ⟨fun i => if i.val = 0 then s else 0⟩
  map_one' := rfl
  map_zero' := CycP.ext fun i => by simp
  map_add' a b := CycP.ext fun i => by simp; split_ifs <;> simp
  map_mul' a b := CycP.ext fun i => by
    have hpm (k : ℕ) : CycP.polyMul (⟨fun j => if j.val = 0 then a else 0⟩ : CycP d R)
        ⟨fun j => if j.val = 0 then b else 0⟩ k = if k = 0 ∧ 0 < d then a * b else 0 := by
      unfold CycP.polyMul
      by_cases hd0 : d = 0
      · subst hd0; simp
      · rw [Finset.sum_eq_single 0]
        · simp only [CycP.coeffAt, show 0 < d by omega, dite_true, ite_true, Nat.zero_le, Nat.sub_zero]
          by_cases hk : k = 0 <;> simp [hk, show 0 < d by omega]
        · intro j hj hne; simp [CycP.coeffAt, mem_range.mp hj, hne]
        · intro h; exact absurd (mem_range.mpr (by omega)) h
    rw [CycP.mul_val, hpm, hpm, hpm]
    have hdpos : 0 < d := Fin.pos i
    simp [hdpos, show d ≠ 0 by omega]

private def CycP.zeta (_hd : 2 ≤ d) : CycP d R := ⟨fun i => if i.val = 1 then 1 else 0⟩

private theorem CycP.mul_zeta (hd : 2 ≤ d) (a : CycP d R) :
    a * CycP.zeta hd = ⟨fun i => (if h : 0 < i.val then a.val ⟨i.val - 1, by omega⟩ else 0) - a.val ⟨d - 1, by omega⟩⟩ := by
  have hpm (k : ℕ) : CycP.polyMul a (CycP.zeta hd) k = if 0 < k then a.coeffAt (k - 1) else 0 := by
    rw [CycP.polyMul_comm]
    unfold CycP.polyMul
    rw [Finset.sum_eq_single 1]
    · simp only [CycP.coeffAt, CycP.zeta, show 1 < d by omega, dite_true, ite_true, one_mul]
      by_cases hk : 0 < k <;> simp [hk, show (1 ≤ k ↔ 0 < k) by omega]
    · intro j hj hne; simp [CycP.coeffAt, CycP.zeta, mem_range.mp hj, hne]
    · intro h; exact absurd (mem_range.mpr (by omega)) h
  apply CycP.ext; intro i
  rw [CycP.mul_val, hpm, hpm, hpm]
  simp only [show 0 < i.val + d + 1 by omega, show 0 < d by omega, ite_true]
  have hhi : a.coeffAt (i.val + d + 1 - 1) = 0 := by simp [CycP.coeffAt]
  have hlast : a.coeffAt (d - 1) = a.val ⟨d - 1, by omega⟩ := by simp [CycP.coeffAt, show d - 1 < d by omega]
  rw [hhi, hlast, add_zero]
  congr 1
  by_cases hi0 : 0 < i.val
  · simp [CycP.coeffAt, hi0, show i.val - 1 < d by omega]
  · simp [hi0]

private theorem CycP.zeta_pow_lt (hd : 2 ≤ d) : ∀ k < d,
    (CycP.zeta (R := R) hd) ^ k = ⟨fun i => if i.val = k then 1 else 0⟩
  | 0, _ => CycP.ext fun i => by simp
  | k + 1, hk => by
    rw [pow_succ, CycP.zeta_pow_lt hd k (by omega), CycP.mul_zeta hd]
    apply CycP.ext; intro i
    dsimp only
    have hne : d - 1 ≠ k := by omega
    rw [ite_eq_right hne, sub_zero]
    by_cases hi0 : 0 < i.val
    · simp [hi0, show (i.val - 1 = k ↔ i.val = k + 1) by omega]
    · simp [hi0, show i.val ≠ k + 1 by omega]

private theorem CycP.zeta_pow_d (hd : 2 ≤ d) :
    (CycP.zeta (R := R) hd) ^ d = ⟨fun _ => -1⟩ := by
  have hpow : (CycP.zeta (R := R) hd) ^ d = (CycP.zeta (R := R) hd) ^ (d - 1) * CycP.zeta hd := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  rw [hpow, CycP.zeta_pow_lt hd (d - 1) (by omega), CycP.mul_zeta hd]
  apply CycP.ext; intro i
  dsimp only
  have hlt : i.val - 1 ≠ d - 1 := by omega
  simp [hlt]

private theorem CycP.zeta_pow_succ (hd : 2 ≤ d) :
    (CycP.zeta (R := R) hd) ^ (d + 1) = 1 := by
  rw [pow_succ, CycP.zeta_pow_d hd, CycP.mul_zeta hd]
  apply CycP.ext; intro i
  by_cases hi0 : i.val = 0
  · simp [hi0]
  · simp [hi0, show 0 < i.val by omega]

private theorem CycP.embed_mul (r : R) (a : CycP d R) :
    (CycP.embed r * a) = ⟨fun i => r * a.val i⟩ := by
  have hemb : ∀ i : Fin d, (CycP.embed r).val i = if i.val = 0 then r else 0 := fun _ => rfl
  have hpm (k : ℕ) : CycP.polyMul (CycP.embed r) a k = r * a.coeffAt k := by
    unfold CycP.polyMul
    by_cases hd0 : d = 0
    · subst hd0; simp [CycP.coeffAt]
    · rw [Finset.sum_eq_single 0]
      · simp only [CycP.coeffAt, show 0 < d by omega, dite_true, hemb, ite_true, Nat.zero_le, Nat.sub_zero]
      · intro j hj hne
        simp only [CycP.coeffAt, mem_range.mp hj, dite_true, hemb, ite_eq_right hne, zero_mul]
      · intro h; exact absurd (mem_range.mpr (by omega)) h
  apply CycP.ext; intro i
  rw [CycP.mul_val, hpm, hpm, hpm]
  simp [CycP.coeffAt, i.isLt, show ¬ (i.val + d + 1 < d) by omega]

private theorem CycP.natCast_mul (k : ℕ) (a : CycP d R) :
    ((k : CycP d R) * a) = ⟨fun i => (k : R) * a.val i⟩ := by
  have heq : (k : CycP d R) = CycP.embed (k : R) := CycP.ext fun i => CycP.natCast_val k i
  rw [heq, CycP.embed_mul]

end CycPRing

def stagePrime (p : ℕ) (hp : 3 ≤ p) : Stage S (S × CycP (p - 1) S) where
  n := p
  npos := by omega
  fwd u := (∑ j ∈ range p, u j, ⟨fun i => u i.val - u (p - 1)⟩)
  inv x j :=
    let A := ∑ i : Fin (p - 1), x.2.val i
    if h : j < p - 1 then x.1 + (p : S) * x.2.val ⟨j, h⟩ - A else x.1 - A
  congr u v h := by
    refine Prod.ext (sum_congr rfl fun j hj => h j (mem_range.mp hj)) (CycP.ext fun i => ?_)
    dsimp only; rw [h i.val (by omega), h (p - 1) (by omega)]
  add u v := by
    refine Prod.ext (by simp [Finset.sum_add_distrib]) (CycP.ext fun i => by simp; ring)
  zero := by
    refine Prod.ext (by simp) (CycP.ext fun i => by simp)
  conv u v := by
    have hd : 2 ≤ p - 1 := by omega
    have hz1 : (1 : S) ^ p = 1 := one_pow p
    have hzp : (CycP.zeta (d := p - 1) (R := S) hd) ^ p = 1 := by
      simpa only [Nat.sub_add_cancel (by omega : 1 ≤ p)] using CycP.zeta_pow_succ (R := S) hd
    have hf1 (w : ℕ → S) : ∑ j ∈ range p, w j = ∑ j ∈ range p, w j * (1 : S) ^ j := by
      simp only [one_pow, mul_one]
    have hf2 (w : ℕ → S) :
        (⟨fun i : Fin (p - 1) => w i.val - w (p - 1)⟩ : CycP (p - 1) S) =
          ∑ j ∈ range p, CycP.embed (w j) * (CycP.zeta (d := p - 1) (R := S) hd) ^ j := by
      apply CycP.ext; intro i
      have hval_sum : ∀ (S0 : Finset ℕ) (g : ℕ → CycP (p - 1) S),
          (∑ j ∈ S0, g j).val i = ∑ j ∈ S0, (g j).val i := fun S0 g => by
        classical
        induction S0 using Finset.induction_on with
        | empty => simp
        | insert a s ha ih => simp [ha, ih]
      have hsr : ∀ g : ℕ → S, ∑ j ∈ range p, g j = (∑ j ∈ range (p - 1), g j) + g (p - 1) := fun g => by
        rw [← Finset.sum_range_succ, Nat.sub_add_cancel (by omega)]
      rw [hval_sum, hsr]
      rw [CycP.zeta_pow_d hd, CycP.embed_mul]
      have hlt : ∑ j ∈ range (p - 1), (CycP.embed (w j) * CycP.zeta hd ^ j).val i = w i.val := by
        rw [Finset.sum_eq_single i.val]
        · rw [CycP.zeta_pow_lt hd i.val i.isLt, CycP.embed_mul]; simp
        · intro j hj hne
          rw [CycP.zeta_pow_lt hd j (mem_range.mp hj), CycP.embed_mul]
          simp [Ne.symm hne]
        · intro h; exact absurd (mem_range.mpr i.isLt) h
      rw [hlt]
      dsimp only; ring
    refine Prod.ext ?_ ?_
    · change ∑ j ∈ range p, cconv p u v j = (∑ j ∈ range p, u j) * (∑ j ∈ range p, v j)
      rw [hf1 (cconv p u v), hf1 u, hf1 v]; exact eval_cconv p (by omega) 1 hz1 u v
    · change (⟨fun i : Fin (p - 1) => cconv p u v i.val - cconv p u v (p - 1)⟩ : CycP (p - 1) S) =
        (⟨fun i : Fin (p - 1) => u i.val - u (p - 1)⟩ : CycP (p - 1) S) *
        ⟨fun i : Fin (p - 1) => v i.val - v (p - 1)⟩
      rw [hf2 (cconv p u v), hf2 u, hf2 v]
      exact eval_cconv_hom p (by omega) CycP.embed (CycP.zeta hd) hzp u v
  inv_fwd u j hj := by
    dsimp only
    have hA : ∑ i : Fin (p - 1), (u i.val - u (p - 1)) = (∑ k ∈ range (p - 1), u k) - ((p - 1 : ℕ) : S) * u (p - 1) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Fin.sum_univ_eq_sum_range]
    have htot : ∑ k ∈ range p, u k = (∑ k ∈ range (p - 1), u k) + u (p - 1) := by
      have hp1 : p = (p - 1) + 1 := by omega
      conv_lhs => rw [hp1, Finset.sum_range_succ]
    have hpcast : ((p - 1 : ℕ) : S) + 1 = (p : S) := by
      rw [← Nat.cast_one (R := S), ← Nat.cast_add, Nat.sub_add_cancel (by omega)]
    rw [hA, htot]
    split_ifs with hlt
    · linear_combination u (p - 1) * hpcast
    · have hjeq : j = p - 1 := by omega
      subst hjeq
      linear_combination u (p - 1) * hpcast
  inv_nat k x j := by
    dsimp only
    have hc : ((k : S × CycP (p - 1) S) * x) = ((k : S) * x.1, (k : CycP (p - 1) S) * x.2) := rfl
    rw [hc, CycP.natCast_mul]
    dsimp only
    rw [← Finset.mul_sum]
    split_ifs <;> ring

abbrev Cyc11 (S : Type) := CycP 10 S
abbrev Cyc23 (S : Type) := CycP 22 S
abbrev T11 (S : Type) := S × Cyc11 S
abbrev T23 (S : Type) := S × Cyc23 S
def stage11 : Stage S (T11 S) := stagePrime S 11 (by decide)
def stage23 : Stage S (T23 S) := stagePrime S 23 (by decide)
@[simp] theorem stage11_n : (stage11 S).n = 11 := rfl
@[simp] theorem stage23_n : (stage23 S).n = 23 := rfl


end ExtraStages

end O08DFourier
end
