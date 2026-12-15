import Mathlib
import Conjectures.Goldbach.BealFourBox.I000

/-
SPDX-License-Identifier: Apache-2.0
OpenAI/math, d8a83e95f2784780115951f4e26343f0de305676.
Adapted for v4.36.0 by cyanseek; files listed below combined,
scopes and dependencies adjusted, explicit proofs and data.
See https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/LICENSE
-/

-- OAI.NumberTheory.Beal.Edwards.Form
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
  m^10 * c0 + (n : ℕ) • (m^9 * c1 + (n : ℕ) • (m^8 * c2 + (n : ℕ) • (m^7 * c3 + (n : ℕ) • (m^6 * c4 + (n : ℕ) • (m^5 * c5 + (n : ℕ) •
    (m^4 * c6 + (n : ℕ) • (m^3 * c7 + (n : ℕ) • (m^2 * c8 + (n : ℕ) • (m^1 * c9 + (n : ℕ) • c10)))))))))
def eval [Add R] [Sub R] [Mul R] [Pow R ℕ] [SMul ℕ R]
    (v : Form R) (m : R) (n : ℕ) : R × R :=
  let a := hor10 m n v.a0 ((10 : ℕ) • v.a1) ((45 : ℕ) • v.a2) ((120 : ℕ) • v.a3) ((210 : ℕ) • v.a4) ((252 : ℕ) • v.a5) ((30 : ℕ) •
    v.a6) ((120 : ℕ) • v.a7) ((45 : ℕ) • v.a8) ((10 : ℕ) • v.a9) v.a10
  let b := hor10 m n v.a1 ((10 : ℕ) • v.a2) ((45 : ℕ) • v.a3) ((120 : ℕ) • v.a4) ((210 : ℕ) • v.a5) ((36 : ℕ) • v.a6) ((210 : ℕ) •
    v.a7) ((120 : ℕ) • v.a8) ((45 : ℕ) • v.a9) ((10 : ℕ) • v.a10) v.a11
  let c := hor10 m n v.a2 ((10 : ℕ) • v.a3) ((45 : ℕ) • v.a4) ((120 : ℕ) • v.a5) ((30 : ℕ) • v.a6) ((252 : ℕ) • v.a7) ((210 : ℕ) •
    v.a8) ((120 : ℕ) • v.a9) ((45 : ℕ) • v.a10) ((10 : ℕ) • v.a11) v.a12
  (m^2 * a + (n : ℕ) • ((2 : ℕ) • (m * b)) + (n : ℕ) • ((n : ℕ) • c), a * c - b^2)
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
  smul (k : ℕ) (x : R) : f ((k : ℕ) • x) = (k : ℕ) • f x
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

-- OAI.NumberTheory.Beal.Edwards.Spec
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

-- OAI.NumberTheory.Beal.Edwards.Bridge
section
namespace OAI.NumberTheory.Beal.Edwards
open Real
lemma log_close {M B : ℕ} (m : 0 < (M:ℝ)) (b : 0 < (B:ℝ)) (h : 31*M ≤ 32*B) :
    log M ≤ log B + 1/31 := by
  have hh : (M:ℝ)/B ≤ 32/31 := by
    have : 31*(M:ℝ) ≤ 32*B := by exact_mod_cast h
    apply (div_le_iff₀ b).mpr
    linarith only [this]
  have l := log_le_sub_one_of_pos (div_pos m b)
  rw [log_div m.ne' b.ne'] at l
  linarith only [hh,l]
set_option maxRecDepth 4096 in
lemma bound (d6 : Cyclic.DegreeSix) (d12 : Cyclic.DegreeTwelve) {T N Q : ℕ}
    (h : PrimitiveSum T N Q) (t : Full 3 T) (n : Full 4 N) (q : Full 5 Q) :
    max T (max N Q) ≤ 2^270 := by
  let M := max T (max N Q)
  have hT : 0 < (T:ℝ) := by exact_mod_cast h.a_pos
  have hN : 0 < (N:ℝ) := by exact_mod_cast h.b_pos
  have hQ : 0 < (Q:ℝ) := by exact_mod_cast h.c_pos
  have hM : 0 < (M:ℝ) := by
    exact_mod_cast h.a_pos.trans_le (le_max_left T (max N Q))
  by_contra! big
  have hi : 187 < log M := by
    have bigger : (2:ℝ)^270 < M := by exact_mod_cast big
    have l := log_lt_log (by positivity) bigger
    rw [log_pow, Nat.cast_ofNat] at l
    linarith only [l, log_two_gt_d9]
  rcases le_total M (32*T) with large | small
  · have gain := d12.bound h t n (q.mono (by decide))
      (show 60 ≤ log M by linarith only [hi])
    have lT : log M ≤ 5*log 2 + log T := by
      have lh : (M:ℝ) ≤ 2^5 * T := by exact_mod_cast large
      have l := log_le_log hM lh
      rwa [log_mul (by positivity) hT.ne', log_pow, Nat.cast_ofNat] at l
    have ls : log (sqrt N + sqrt Q) ≤ log 2 + log M / 2 := by
      have s : sqrt N + sqrt Q ≤ 2 * sqrt M := by
        rw [two_mul]
        apply add_le_add <;> apply sqrt_le_sqrt <;> exact_mod_cast (by omega)
      have l := log_le_log (by positivity) s
      rwa [log_mul (by norm_num) (by positivity), log_sqrt hM.le] at l
    linarith only [lT, ls, gain, hi, log_two_lt_d9]
  · have gain := d6.bound h.cba .five .four q n t
    have mx : logHt Q N T = log M := by
      unfold logHt
      rw [show max Q (max N T) = M by omega]
    rw [mx, max_eq_left (by linarith only [hi] : 10 ≤ log M / 3)] at gain
    have hh := h.eqn
    have nclose := log_close hM hN (by omega)
    have qclose := log_close hM hQ (by omega)
    linarith only [gain, nclose, qclose, hi]
theorem via_bad (d6 : Cyclic.DegreeSix) (d12 : Cyclic.DegreeTwelve)
    (contra : ∀ z y, ¬Bad z y) :
    Exclude 3 4 5 := by
  intro a b c h
  have base_pos {a k : ℕ} (k0 : k ≠ 0) (hp : 0 < a^k) : 0 < a := by
    cases a
    · rw [zero_pow k0] at hp; exact hp
    · omega
  have pa := base_pos (by decide) h.a_pos
  have pb := base_pos (by decide) h.b_pos
  have pc := base_pos (by decide) h.c_pos
  obtain ⟨z,y,hz,hy,eqn⟩ : ∃ z y : ℤ, z.natAbs = c ∧ y.natAbs = a ∧
      z^5 + y^3 + (b:ℤ)^4 = 0 := by
    rcases h.eqn with ha|hb|hc
    · have e : (a:ℤ)^3 = (b:ℤ)^4 + (c:ℤ)^5 := by exact_mod_cast ha
      exact ⟨c,-(a:ℤ), by simp, by simp, by linarith only [e]⟩
    · have e : (b:ℤ)^4 = (a:ℤ)^3 + (c:ℤ)^5 := by exact_mod_cast hb
      exact ⟨-(c:ℤ),-(a:ℤ), by simp, by simp, by linarith only [e]⟩
    · have e : (c:ℤ)^5 = (a:ℤ)^3 + (b:ℤ)^4 := by exact_mod_cast hc
      exact ⟨-(c:ℤ),a, by simp, by simp, by linarith only [e]⟩
  apply contra z y
  constructor
  · exact Int.natAbs_pos.mp (hz.symm ▸ pc)
  · exact Int.natAbs_pos.mp (hy.symm ▸ pa)
  · change z.natAbs.Coprime y.natAbs
    rw [hz,hy]
    exact Nat.Coprime.of_dvd (dvd_pow_self _ (by decide))
      (dvd_pow_self _ (by decide)) h.ac.symm
  · simp only [height, hz, hy]
    apply le_trans _ (bound d6 d12 h (Full.pow pa 3) (Full.pow pb 4) (Full.pow pc 5))
    exact max_le ((le_max_right _ _).trans (le_max_right _ _)) (le_max_left _ _)
  · exact ⟨b,pb,eqn⟩
end OAI.NumberTheory.Beal.Edwards
end

-- OAI.NumberTheory.Beal.Tactic.PackedRingCore
section
namespace OAI.NumberTheory.Beal.Tactic.PackedRing
variable {n : ℕ}
section
inductive Expr (n : ℕ) where
| var (i : Fin n)
| num (k : ℕ)
| neg (x : Expr n)
| add (x y : Expr n)
| sub (x y : Expr n)
| mul (x y : Expr n)
| pow (x : Expr n) (k : ℕ)
noncomputable section
def literal {R : Type*} [CommRing R] (k : ℕ) : R :=
  if k = 0 then 0 else if k = 1 then 1 else k
def Expr.eval {R : Type*} [CommRing R] (v : Fin n → R) : Expr n → R :=
  Expr.rec v literal (fun _ a => -a)
    (fun _ _ a b => a + b) (fun _ _ a b => a - b) (fun _ _ a b => a * b)
    (fun _ k a => a ^ k)
def Expr.major {R : Type*} [CommSemiring R] (v : Fin n → R) : Expr n → R :=
  Expr.rec v Nat.cast (fun _ a => a)
    (fun _ _ a b => a + b) (fun _ _ a b => a + b) (fun _ _ a b => a * b)
    (fun _ k a => a ^ k)
def Expr.bound (e : Expr n) : ℕ := Expr.major (fun _ => 1) e
def Expr.upper (w : Fin n → ℤ) : Expr n → WithBot ℤ :=
  Expr.rec (fun i => ↑(w i)) (fun k => if k = 0 then ⊥ else ↑(0 : ℤ))
    (fun _ a => a) (fun _ _ a b => max a b) (fun _ _ a b => max a b)
    (fun _ _ a b => a + b) (fun _ k a => k • a)
def Expr.width (e : Expr n) (w : Fin n → ℤ) : ℕ :=
  ((e.upper w + e.upper (-w)).unbotD 0).toNat
abbrev Hints (n : ℕ) := ℕ → Option (Fin n → ℤ)
def truncate (k : ℕ) (w : Fin n → ℤ) (i : Fin n) : ℤ :=
  if k < i.1 then 0 else w i
def axis (k : ℕ) (i : Fin n) : ℤ := if k = i.1 then 1 else 0
def Expr.skip (e : Expr n) (hs : Hints n) (k : ℕ) : Bool :=
  match hs k with
  | none => false
  | some w =>
    if h : k < n then w ⟨k, h⟩ != 0 && e.width (truncate k w) == 0 else true
def Expr.weight (e : Expr n) (hs : Hints n) : ℕ → Fin n → ℕ :=
  Nat.rec (fun _ => 0) (fun k prev =>
    if e.skip hs k then prev else
    fun i => (e.width (axis k) + 1) * prev i + (if k = i.1 then 1 else 0))
def Expr.test (e : Expr n) (hs : Hints n) : ℤ :=
  e.eval (fun i => (e.bound + 1 : ℕ) ^ e.weight hs n i)
end
end
open MvPolynomial
private lemma literal_eq {R : Type*} [CommRing R] (k : ℕ) : (literal k : R) = k := by
  simp [literal]
  split_ifs <;> simp_all
private lemma eval_natural {R : Type*} [CommRing R] (f : ℤ →+* R)
    (v : Fin n → R) (e : Expr n) :
    eval₂Hom f v (e.eval X) = e.eval v := by
  unfold Expr.eval
  induction e <;> simp only [literal_eq, eval₂Hom_X', map_natCast, map_neg,
    map_add, map_sub, map_mul, map_pow, *]
private lemma major_natural {R : Type*} [CommSemiring R] (f : ℕ →+* R)
    (v : Fin n → R) (e : Expr n) :
    eval₂Hom f v (e.major X) = e.major v := by
  unfold Expr.major
  induction e <;> simp only [eval₂Hom_X', map_natCast, map_add, map_mul, map_pow, *]
private def Dominated (p : MvPolynomial (Fin n) ℤ) (q : MvPolynomial (Fin n) ℕ) : Prop :=
  ∀ d, (p.coeff d).natAbs ≤ q.coeff d
section
variable {p p' : MvPolynomial (Fin n) ℤ} {q q' : MvPolynomial (Fin n) ℕ}
private lemma dominated_nat (k : ℕ) : Dominated (n := n) k k := by
  intro d
  rw [← map_natCast (C (R := ℤ) (σ := Fin n)), ← map_natCast (C (R := ℕ) (σ := Fin n)),
    coeff_C, coeff_C]
  split <;> simp
private lemma Dominated.neg (h : Dominated p q) : Dominated (-p) q := by
  intro d; simpa [coeff_neg] using h d
private lemma Dominated.add (h : Dominated p q) (h' : Dominated p' q') :
    Dominated (p + p') (q + q') := by
  intro d
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  exact (Int.natAbs_add_le ..).trans (Nat.add_le_add (h d) (h' d))
private lemma Dominated.mul (h : Dominated p q) (h' : Dominated p' q') :
    Dominated (p * p') (q * q') := by
  intro d
  rw [coeff_mul, coeff_mul]
  apply (Int.natAbs_sum_le ..).trans
  refine Finset.sum_le_sum fun x _ => ?_
  rw [Int.natAbs_mul]
  exact Nat.mul_le_mul (h x.1) (h' x.2)
private lemma Dominated.pow (h : Dominated p q) (k : ℕ) : Dominated (p ^ k) (q ^ k) := by
  induction k with
  | zero => simpa using dominated_nat (n := n) 1
  | succ _ ih => simpa only [pow_succ] using ih.mul h
end
private lemma eval_dominated (e : Expr n) : Dominated (e.eval X) (e.major X) := by
  unfold Expr.eval Expr.major
  induction e with
  | var i =>
    intro d
    change Int.natAbs ((X i).coeff d) ≤ (X i).coeff d
    rw [coeff_X, coeff_X]
    split <;> simp
  | num k => simpa only [literal_eq] using dominated_nat (n := n) k
  | neg _ h => exact h.neg
  | add _ _ h h' => exact h.add h'
  | sub _ _ h h' => simpa only [sub_eq_add_neg] using h.add h'.neg
  | mul _ _ h h' => exact h.mul h'
  | pow _ k h => exact h.pow k
private lemma coeff_le_bound (e : Expr n) (d : Fin n →₀ ℕ) :
    Int.natAbs ((e.eval X).coeff d) ≤ e.bound := by
  apply (eval_dominated e d).trans
  unfold Expr.bound
  rw [← major_natural (RingHom.id ℕ)]
  change (e.major X).coeff d ≤ eval₂ _ _ _
  rw [eval₂_eq]
  simp only [one_pow, Finset.prod_const_one, mul_one, RingHom.id_apply]
  by_cases hd : (e.major X).coeff d = 0
  · exact hd ▸ Nat.zero_le _
  · exact Finset.single_le_sum (fun i _ => Nat.zero_le _) (mem_support_iff.mpr hd)
private def linear {R : Type*} [CommSemiring R] (w : Fin n → R) (d : Fin n →₀ ℕ) : R :=
  ∑ i, w i * (d i : R)
private def Below (w : Fin n → ℤ) (p : MvPolynomial (Fin n) ℤ)
    (b : WithBot ℤ) : Prop := ∀ d ∈ p.support, ↑(linear w d) ≤ b
section
variable {w : Fin n → ℤ} {p q : MvPolynomial (Fin n) ℤ} {a b : WithBot ℤ}
private lemma Below.neg (h : Below w p a) : Below w (-p) a := by
  unfold Below
  rw [support_neg]
  exact h
private lemma Below.add (h : Below w p a) (h' : Below w q b) :
    Below w (p + q) (max a b) := by
  intro d hd
  rcases Finset.mem_union.mp (support_add hd) with hp | hq
  · exact le_max_of_le_left (h d hp)
  · exact le_max_of_le_right (h' d hq)
private lemma Below.mul (h : Below w p a) (h' : Below w q b) :
    Below w (p * q) (a + b) := by
  intro d hd
  obtain ⟨i, hi, j, hj, rfl⟩ := Finset.mem_add.mp (support_mul _ _ hd)
  have eqn : linear w (i + j) = linear w i + linear w j := by
    simp [linear, mul_add, Finset.sum_add_distrib]
  rw [eqn, WithBot.coe_add]
  exact add_le_add (h i hi) (h' j hj)
private lemma Below.pow (h : Below w p a) (k : ℕ) : Below w (p ^ k) (k • a) := by
  induction k with
  | zero => simp [Below, linear]
  | succ _ ih => simpa only [pow_succ, succ_nsmul] using ih.mul h
end
private lemma upper_correct (e : Expr n) (w : Fin n → ℤ) :
    Below w (e.eval X) (e.upper w) := by
  unfold Expr.eval Expr.upper
  induction e with
  | var i =>
    change Below w (X i) (w i)
    unfold Below
    rw [support_X]
    simp [linear, Finsupp.single_apply, apply_ite]
  | num k =>
    change Below w (literal k) (if k = 0 then ⊥ else ↑(0 : ℤ))
    rw [literal_eq]
    split
    · subst k; simp [Below]
    · intro d hd
      rw [mem_support_iff, ← map_natCast C, coeff_C] at hd
      split at hd
      · subst d; simp [linear]
      · contradiction
  | neg _ h => exact h.neg
  | add _ _ h h' => exact h.add h'
  | sub _ _ h h' => simpa only [sub_eq_add_neg] using h.add h'.neg
  | mul _ _ h h' => exact h.mul h'
  | pow _ k h => exact h.pow k
private noncomputable abbrev poly (e : Expr n) : MvPolynomial (Fin n) ℤ := e.eval X
private lemma width_correct (e : Expr n) (w : Fin n → ℤ)
    {a b : Fin n →₀ ℕ} (ha : a ∈ (poly e).support) (hb : b ∈ (poly e).support) :
    linear w a - linear w b ≤ (e.width w : ℤ) := by
  have h := add_le_add (upper_correct e w _ ha) (upper_correct e (-w) _ hb)
  have eqn : linear (-w) b = -linear w b := by simp [linear]
  rw [← WithBot.coe_add, eqn, ← sub_eq_add_neg] at h
  unfold Expr.width
  generalize e.upper w + e.upper (-w) = s at *
  cases s with
  | bot => simp at h
  | coe c => exact le_trans (WithBot.coe_le_coe.mp h) (Int.self_le_toNat _)
private lemma skip_recovers (e : Expr n) (hs : Hints n) {a b : Fin n →₀ ℕ}
    (ha : a ∈ (poly e).support) (hb : b ∈ (poly e).support) (k : Fin n)
    (skip : e.skip hs k.val = true)
    (prev : ∀ i : Fin n, i.val < k.val → a i = b i) :
    a k = b k := by
  cases hint : hs k.val with
  | none => simp [Expr.skip, hint] at skip
  | some w =>
    simp [Expr.skip, hint, k.isLt] at skip
    obtain ⟨hw, h0⟩ := skip
    have eqn : linear (truncate k.val w) a = linear (truncate k.val w) b := by
      have h := width_correct e (truncate k.val w) ha hb
      have h' := width_correct e (truncate k.val w) hb ha
      rw [h0] at h h'
      omega
    replace eqn := sub_eq_zero.mpr eqn
    unfold linear at eqn
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single k] at eqn
    · simp [truncate] at eqn
      have := mul_left_cancel₀ hw (sub_eq_zero.mp eqn)
      exact_mod_cast this
    · intro i _ hik
      by_cases h : k.val < i.val
      · simp [truncate, h]
      · rw [prev i (by omega), sub_self]
    · simp
private lemma recover_pair {rad x y a b : ℕ}
    (h₁ : (x : ℤ) - y ≤ rad) (h₂ : (y : ℤ) - x ≤ rad)
    (he : (rad + 1) * a + x = (rad + 1) * b + y) :
    a = b ∧ x = y := by
  rcases lt_trichotomy a b with hab | rfl | hab
  · have h := Nat.mul_le_mul_left (rad + 1) hab
    rw [Nat.mul_succ] at h
    omega
  · omega
  · have h := Nat.mul_le_mul_left (rad + 1) hab
    rw [Nat.mul_succ] at h
    omega
private lemma injective (e : Expr n) (hs : Hints n) {a b : Fin n →₀ ℕ}
    (ha : a ∈ (poly e).support) (hb : b ∈ (poly e).support)
    (m : ℕ) (hm : m ≤ n)
    (he : linear (e.weight hs m) a = linear (e.weight hs m) b) :
    ∀ i : Fin n, i.val < m → a i = b i := by
  induction m with
  | zero => simp
  | succ k ih =>
    let t : Fin n := ⟨k, by omega⟩
    specialize ih (by omega)
    change linear (if e.skip hs k then e.weight hs k else _) a =
      linear (if e.skip hs k then e.weight hs k else _) b at he
    suffices key : (∀ i : Fin n, i.val < k → a i = b i) ∧ a t = b t by
      intro i hi
      obtain lt | eq := lt_or_eq_of_le (Nat.lt_succ_iff.mp hi)
      · exact key.left i lt
      · exact (Fin.ext eq : i = t) ▸ key.right
    by_cases h : e.skip hs k = true
    · rw [ite_eq_left h] at he
      exact ⟨ih he, skip_recovers e hs ha hb t h (ih he)⟩
    · rw [ite_eq_right h] at he
      let r := e.width (axis k) + 1
      have axisEq (i : Fin n) : k = i.val ↔ t = i := ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
      have form (d : Fin n →₀ ℕ) :
          linear (fun i => r * e.weight hs k i + if k = i.1 then 1 else 0) d =
          r * linear (e.weight hs k) d + d t := by
        simp [linear, add_mul, mul_assoc, Finset.sum_add_distrib, axisEq, Finset.mul_sum]
      replace he := (form a).symm.trans (he.trans (form b))
      have ax (d : Fin n →₀ ℕ) : linear (axis k) d = (d t : ℤ) := by
        simp [linear, axis, axisEq]
      have h₁ := width_correct e (axis k) ha hb
      have h₂ := width_correct e (axis k) hb ha
      rw [ax, ax] at h₁ h₂
      obtain ⟨h₃, h₄⟩ := recover_pair h₁ h₂ he
      exact ⟨ih h₃, h₄⟩
private lemma zero_of_test (e : Expr n) (hs : Hints n) (h : e.test hs = 0) : poly e = 0 := by
  let w := e.weight hs n
  let B : ℤ := ↑(e.bound + 1 : ℕ)
  let f := fun d => (poly e).coeff d * B ^ linear w d
  have hc : ∑ d ∈ (poly e).support, f d = 0 := by
    change e.eval (fun i => B ^ w i) = 0 at h
    rw [← eval_natural (RingHom.id ℤ)] at h
    change eval₂ _ _ (poly e) = 0 at h
    rw [eval₂_eq'] at h
    simpa only [f, linear, Nat.cast_id, RingHom.id_apply, ← pow_mul,
      Finset.prod_pow_eq_pow_sum] using h
  by_contra hne
  obtain ⟨a, ha, hmin⟩ := (poly e).support.exists_min_image (linear w)
    (Finset.nonempty_iff_ne_empty.mpr fun he => hne (support_eq_empty.mp he))
  have hd : B ^ (linear w a + 1) ∣ f a := by
    rw [← Finset.add_sum_erase _ f ha] at hc
    rw [eq_neg_of_add_eq_zero_left hc]
    apply dvd_neg.mpr
    refine Finset.dvd_sum fun d hd => ?_
    apply dvd_mul_of_dvd_right
    apply pow_dvd_pow
    obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hd
    apply Nat.succ_le_of_lt
    refine lt_of_le_of_ne (hmin d hm) fun he => hne ?_
    exact Finsupp.ext fun i => injective e hs hm ha n le_rfl he.symm i i.isLt
  have hb : B ≠ 0 := by unfold B; omega
  dsimp only [f] at hd
  rw [pow_succ', mul_dvd_mul_iff_right (pow_ne_zero _ hb)] at hd
  have hlt : ((poly e).coeff a).natAbs < B.natAbs := by
    rw [show B.natAbs = e.bound + 1 from Int.natAbs_natCast _]
    exact Nat.lt_succ_iff.mpr (coeff_le_bound e a)
  exact hlt.not_ge (Nat.le_of_dvd
    (Int.natAbs_pos.mpr (mem_support_iff.mp ha))
    (Int.natAbs_dvd_natAbs.mpr hd))
theorem equal_of_test {R : Type*} [CommRing R] (v : Fin n → R)
    (a b : Expr n) (hs : Hints n) (h : (Expr.sub a b).test hs = 0) :
    a.eval v = b.eval v := by
  apply sub_eq_zero.mp
  change (Expr.sub a b).eval v = 0
  rw [← eval_natural (Int.castRingHom R)]
  change eval₂Hom _ _ (poly _) = 0
  rw [zero_of_test _ _ h, map_zero]
end OAI.NumberTheory.Beal.Tactic.PackedRing
end

-- OAI.NumberTheory.Beal.Tactic.PackedRing
-- Copyright (c) 2025 Amazon.com, Inc. or its affiliates. All Rights Reserved.
-- Authors: Leonardo de Moura
section
namespace OAI.NumberTheory.Beal.Tactic.PackedRing
def hintsOfList {n : Nat} (rows : List (Option (List Int))) : Hints n :=
  fun k => (rows.getD k none).map fun row i => row.getD i.val 0
def varsOfList {R : Type*} [CommRing R] (n : Nat) (xs : List R) : Fin n → R :=
  fun i => xs.getD i.val 0
end OAI.NumberTheory.Beal.Tactic.PackedRing
end
