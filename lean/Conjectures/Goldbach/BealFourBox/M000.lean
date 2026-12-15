import Mathlib.Algebra.Ring.GrindInstances
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Algebra.Ring.GeomSum

/- OpenAI/math d8a83e95f2784780115951f4e26343f0de305676 (Apache-2.0).
   Beal, Mordell arithmetic and checker. Adapted for 4.36 by cyanseek.
   The staged circuit is evaluated directly. Module titles follow below. -/


/- OAI.NumberTheory.Beal.Mordell.Cubic -/
section
/-!
# Binary cubic forms

Polynomial identities in a normalization useful for Mordell's correspondence.
In addition to the cubic `F`, we use the Hessian quadratic form `H` and the
associated cubic `G`. Our main tool is a two-vector identity `bracket` expressing
the determinant of the values of `F,G` on a pair in terms of the Hessian and the
determinant of the pair.
-/



namespace OAI.NumberTheory.Beal.Mordell

structure Cubic (R : Type*) where
  a : R
  b : R
  c : R
  d : R
  B : R

variable {R : Type*} [CommRing R]

def det (p q : R × R) : R := p.1 * q.2 - p.2 * q.1

def combo (p q t : R × R) : R × R :=
  (p.1 * t.1 + q.1 * t.2, p.2 * t.1 + q.2 * t.2)

namespace Cubic

variable (f : Cubic R)

def Valid := 2 * f.B = f.b * f.c - f.a * f.d

variable (hf : f.Valid) (p q t : R × R)

def F (p : R × R) : R :=
  f.a * p.1 ^ 3 + 3 * f.b * p.1 ^ 2 * p.2 + 3 * f.c * p.1 * p.2 ^ 2 + f.d * p.2 ^ 3

def A := f.b ^ 2 - f.a * f.c
def C := f.c ^ 2 - f.b * f.d

/-- `-108` times this is the ordinary discriminant when valid. -/
def disc := f.B ^ 2 - f.A * f.C

def h (p q : R × R) :=
  f.A * p.1 * q.1 + f.B * (p.1 * q.2 + p.2 * q.1) + f.C * p.2 * q.2

def H (p : R × R) := f.h p p

def adj (p : R × R) : R × R :=
  (f.b * p.1 ^ 2 + 2 * f.c * p.1 * p.2 + f.d * p.2 ^ 2,
    -(f.a * p.1 ^ 2 + 2 * f.b * p.1 * p.2 + f.c * p.2 ^ 2))

def G (p : R × R) := f.h (f.adj p) p

theorem polar :
    f.H t * f.h p q = f.h p t * f.h q t - f.disc * det p t * det q t := by
  unfold H h disc det
  grobner

theorem dot_sq :
    f.h p q ^ 2 = f.H p * f.H q + f.disc * det p q ^ 2 := by
  have := f.polar p p q
  unfold H at *
  grobner

namespace Valid
variable {f}
include hf

theorem bracket :
    f.F q * f.G p - f.F p * f.G q =
      det p q * (3 * f.H p * f.H q + 4 * f.disc * det p q ^ 2) := by
  unfold F G H h adj disc A C det
  unfold Valid at hf
  grobner

theorem syzygy :
    f.G p ^ 2 = f.H p ^ 3 + f.disc * f.F p ^ 2 := by
  unfold F G H h adj disc A C
  unfold Valid at hf
  grobner

end Valid

def g := f.b * f.A - f.a * f.B

theorem F_one : f.F (1, 0) = f.a := by unfold F; grobner
theorem H_one : f.H (1, 0) = f.A := by simp [H, h]
theorem G_one : f.G (1, 0) = f.g := by unfold G g h adj; grobner

/-- Change of variables with columns `p,q`. -/
def trans (p q : R × R) : Cubic R where
  a := f.F p
  b := det (f.adj p) q
  c := det (f.adj q) p
  d := f.F q
  B := det p q ^ 2 * f.h p q

theorem trans_a : (f.trans p q).a = f.F p := rfl
theorem trans_B : (f.trans p q).B = det p q ^ 2 * f.h p q := rfl

theorem trans_F : (f.trans p q).F t = f.F (combo p q t) := by
  unfold trans combo F det adj
  grobner

namespace Valid
variable {f}
include hf

theorem trans_valid : (f.trans p q).Valid := by
  unfold Valid at *
  unfold trans det adj F h A C
  grobner

theorem trans_A : (f.trans p q).A = det p q ^ 2 * f.H p := by
  unfold Valid at hf
  unfold A trans det adj F H h A C
  grobner

theorem trans_C : (f.trans p q).C = det p q ^ 2 * f.H q := by
  unfold Valid at hf
  unfold C trans det adj F H h A C
  grobner

theorem trans_H : (f.trans p q).H t = det p q ^ 2 * f.H (combo p q t) := by
  rw [H, h, hf.trans_A, trans_B, hf.trans_C]
  unfold H h combo
  grobner

theorem trans_disc : (f.trans p q).disc = (det p q ^ 2) ^ 3 * f.disc := by
  rw [disc, hf.trans_A, trans_B, hf.trans_C]
  have := f.dot_sq p q
  grobner

theorem trans_g : (f.trans p q).g = det p q ^ 3 * f.G p := by
  rw [g, hf.trans_A, trans_B, trans_a]
  have hh : f.F p = det (f.adj p) p := by unfold F det adj; grobner
  rw [hh]
  unfold G trans H h det
  grobner

end Valid

theorem trans_shear_b (k : R) :
    (f.trans p (combo p q (k, 1))).b = (f.trans p q).b + k * (f.trans p q).a := by
  unfold trans det adj F combo
  grobner

theorem trans_shear_c (k : R) :
    (f.trans p (combo p q (k, 1))).c =
      (f.trans p q).c + k * (2 * (f.trans p q).b) + k ^ 2 * (f.trans p q).a := by
  unfold trans det adj F combo
  grobner

end Cubic

end OAI.NumberTheory.Beal.Mordell
end

/- OAI.NumberTheory.Beal.Mordell.Equations -/
section
/-!
Problem and intermediate target for a finite exclusion of Mordell equations.
-/



namespace OAI.NumberTheory.Beal.Mordell

def Problem : Prop :=
  ∀ {x y z : ℤ} {m : ℕ}, 2 ≤ |z| → 5 ≤ m →
    |z| ^ (2 * m + 1) ≤ 2 ^ 167 → x ≤ 2 ^ 64 →
    IsCoprime x z → y ^ 2 = x ^ 3 + z ^ (2 * m + 1) → False

structure Cubic.Normal (f : Cubic ℤ) : Prop where
  ga : 0 ≤ f.g
  shortH : 3 * f.A ^ 2 ≤ 4 * |f.disc|
  shortF : 27 * f.a ^ 4 ≤ 256 * |f.disc|
  shear : (0 ≤ f.b ∧ f.b < f.a) ∨
    (f.a = 0 ∧ 0 ≤ f.c ∧ f.c < 2 * f.b)

structure Case (f : Cubic ℤ) (m : ℕ) (t : ℤ × ℤ) : Prop where
  valid : f.Valid
  normal : f.Normal
  two : 2 ≤ |f.disc|
  five : 5 ≤ m
  small : |f.disc| ^ (2 * m + 1) ≤ 2 ^ 167
  prim : IsCoprime t.1 t.2
  value : f.F t = |f.disc| ^ m
  upper : f.H t ≤ 2 ^ 64
  cop : IsCoprime (f.H t) f.disc

def Exclusion : Prop := ∀ {f m t}, ¬Case f m t

end OAI.NumberTheory.Beal.Mordell
end

/- OAI.NumberTheory.Beal.Mordell.Bounds -/
section
/-!
# Archimedean certificate tests

Again `t` solves `F(t) = T`. To use the determinant lower bound we need
archimedean control. We have an upper bound on `H(t)`, so often it's enough
to use the simple radial idea:

* `radial`: given a witness vector `p` short relative to the lower bound on
  `|det(p,t)|`, we improve a *lower* bound for `H(t)`. A convenient proxy for
  length is `score`, homogeneous of degree six.

To go higher when that fails:

* `angular`: given one or three witnesses `p` with `F(p)` small, we exclude a
  positive interval for `H(t)`. Indeed the cubic values being too small forces
  `(3 H(p) H(t) + 4 z det(p,t)²)² < (H(p) H(t))²` by the bracket identity, where `z`
  is the (normalized) discriminant. This contradicts `z ≥ 0`. For `z < 0`,
  this amounts to `p` forming an angle over 45° with `t`, unoriented in the
  Hessian metric. We use three witnesses well spread out so that doesn't work.
-/



namespace OAI.NumberTheory.Beal.Mordell.Cubic

def score (f : Cubic ℤ) (p : ℤ × ℤ) :=
  f.H p ^ 3 + (f.disc + |f.disc|) * f.F p ^ 2

def Far (f : Cubic ℤ) (t p : ℤ × ℤ) : Prop :=
  f.h p t ^ 2 < -f.disc * det p t ^ 2

namespace Valid

variable {f : Cubic ℤ} (hf : f.Valid) {p t : ℤ × ℤ}
include hf

theorem score_eq :
    f.score p = f.G p ^ 2 + |f.disc| * f.F p ^ 2 := by
  rw [score, hf.syzygy]
  grobner

theorem score_nonneg : 0 ≤ f.score p := by
  rw [hf.score_eq]
  positivity

theorem score_bound :
    (|f.disc| * det p t ^ 2) ^ 3 ≤ f.score p * f.score t := by
  rcases le_total f.disc 0 with hz|hz
  · rw [score, score, abs_of_nonpos hz, add_neg_cancel, zero_mul, add_zero, zero_mul, add_zero, ← mul_pow]
    exact (show Odd 3 by decide).pow_le_pow.mpr
      (by linarith only [f.dot_sq p t, sq_nonneg (f.h p t)])
  · rw [hf.score_eq, hf.score_eq, abs_of_nonneg hz]
    calc
      _ = (f.disc * det p t ^ 2) * (f.disc * det p t ^ 2) ^ 2 := by grobner
      _ ≤ (f.disc * det p t ^ 2) * (3 * f.H p * f.H t + 4 * f.disc * det p t ^ 2) ^ 2 := by
        gcongr
        linarith only [f.dot_sq p t, sq_nonneg (f.h p t)]
      _ = f.disc * (f.F t * f.G p - f.F p * f.G t) ^ 2 := by rw [hf.bracket]; grobner
      _ ≤ _ := by
        linarith only [sq_nonneg (f.G p * f.G t + f.disc * f.F p * f.F t)]

omit hf in
private theorem det_bound {M : ℕ} (hd : M ≤ (det p t).natAbs) :
    (M : ℤ) ^ 2 ≤ det p t ^ 2 := by
  have hx : (M : ℤ) ≤ |det p t| := Int.ofNat_le.mpr hd |>.trans (by simp)
  simpa only [sq_abs] using pow_le_pow_left₀ (by positivity) hx 2

theorem radial {B : ℤ} {M : ℕ} (hd : M ≤ (det p t).natAbs)
    (h : f.score p * (B ^ 3 + (f.disc + |f.disc|) * f.F t ^ 2) <
      (|f.disc| * (M : ℤ) ^ 2) ^ 3) :
    B < f.H t := by
  by_contra! hx
  apply h.not_ge
  calc
    _ ≤ (|f.disc| * det p t ^ 2) ^ 3 := by
      gcongr ?_ ^ _
      exact mul_le_mul_of_nonneg_left (det_bound hd) (abs_nonneg _)
    _ ≤ _ := hf.score_bound
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (add_le_add_left ((show Odd 3 by decide).pow_le_pow.mpr hx) _) hf.score_nonneg

private theorem angular_lower (hc : ¬f.Far t p) {M : ℕ} (hd : M ≤ (det p t).natAbs) :
    (M:ℤ) ^ 2 * (f.H p * f.H t) ^ 2 ≤
      2 * (f.H t ^ 3 * f.F p ^ 2 + f.F t ^ 2 * f.score p) := by
  unfold Far at hc
  calc
    _ ≤ det p t ^ 2 * (3 * f.H p * f.H t + 4 * f.disc * det p t ^ 2) ^ 2 := by
      apply mul_le_mul (det_bound hd) _ (sq_nonneg _) (sq_nonneg _)
      rw [mul_assoc, ← sub_eq_iff_eq_add.mpr (f.dot_sq p t)]
      linarith only [mul_le_mul_of_nonneg_left (not_lt.mp hc) (sq_nonneg (f.h p t))]
    _ ≤ 2 * (f.F t ^ 2 * f.G p ^ 2 + f.F p ^ 2 * f.G t ^ 2) := by
      rw [← mul_pow, ← hf.bracket]
      linarith only [sq_nonneg (f.F t * f.G p + f.F p * f.G t)]
    _ ≤ _ := by
      rw [hf.score_eq, hf.syzygy t]
      linarith only [mul_le_mul_of_nonneg_right (le_abs_self f.disc)
        (sq_nonneg (f.F p * f.F t))]

theorem angular {L U : ℤ} (hL : 0 ≤ L) (lo : L < f.H t) (hi : f.H t ≤ U)
    {M : ℕ} (hd : M ≤ (det p t).natAbs)
    (h : 2 * (L ^ 2 * U * f.F p ^ 2 + f.F t ^ 2 * f.score p) < ((M : ℤ) * L * f.H p) ^ 2) :
    f.Far t p := by
  by_contra hc
  have ht := sq_pos_of_pos (hL.trans_lt lo)
  linarith only [
    mul_lt_mul_of_pos_left h ht,
    mul_le_mul_of_nonneg_left (hf.angular_lower hc hd) (sq_nonneg L),
    mul_le_mul_of_nonneg_left hi (sq_nonneg (f.H t * L * f.F p)),
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hL lo.le 2)
      (mul_nonneg (sq_nonneg (f.F t)) (hf.score_nonneg (p := p)))]
end Valid

namespace Far

variable {f : Cubic ℤ} {p q r t : ℤ × ℤ}

theorem neg (hp : f.Far t p) : f.disc < 0 := by
  by_contra! h
  exact (not_lt_of_ge (le_trans
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h) (sq_nonneg _)) (sq_nonneg _))) hp

private theorem pair (hp : f.Far t p) (hq : f.Far t q) :
    0 < (f.H t * f.h p q) * (-f.disc * det p t * det q t) := by
  rw [f.polar]
  unfold Far at hp hq
  have h := mul_lt_mul_of_nonneg hp hq (sq_nonneg _) (sq_nonneg _)
  linarith only [h,
    sq_nonneg (f.h p t * f.h q t - f.disc * det p t * det q t)]

theorem triple (hp : f.Far t p) (hq : f.Far t q) (hr : f.Far t r) (ht : 0 ≤ f.H t) :
    0 < f.h p q * f.h q r * f.h r p := by
  by_contra! h
  linarith only [
    mul_pos (mul_pos (hp.pair hq) (hq.pair hr)) (hr.pair hp),
    mul_nonpos_of_nonpos_of_nonneg h
      (mul_nonneg (pow_nonneg (mul_nonneg ht (neg_nonneg.mpr hp.neg.le)) 3)
        (sq_nonneg (det p t * det q t * det r t)))]

end Far
end OAI.NumberTheory.Beal.Mordell.Cubic
end

/- OAI.NumberTheory.Beal.Mordell.Congruence -/
section
/-!
# Congruence conditions

Given a witness vector `p`, bound `|det(p,t)|` from below: `det_lower`.
This uses the bracket identity and that `t` solves

    F(t) = T := |z|^m

with `z` the (normalized) discriminant and `H(t)` invertible mod `z`. In
essence, the two vectors must have the same direction modulo the gcd of `T`
and `F(p)`, with losses controlled by `H(p)` and the number 3.

We also collect a couple necessary conditions not involving the witness.
-/



namespace OAI.NumberTheory.Beal.Mordell

open Cubic

/-- The determinant lower bound used by the checker.
`F` and `H` are the absolute values at `p`.
`k` can be 1 if agreement mod 3 is known; otherwise use 3. -/
def gap (T m F H k : ℕ) : ℕ :=
  let n := T.gcd F
  n / n.gcd (3 * (k * H) ^ m)

namespace Case

variable {f : Cubic ℤ} {m : ℕ} {t p : ℤ × ℤ}

private theorem collinear_dvd (hp : IsCoprime p.1 p.2) (hd : det p t = 0) :
    (f.F p).natAbs ∣ (f.F t).natAbs := by
  obtain ⟨a, b, h⟩ := hp
  let c := a * t.1 + b * t.2
  have ht : t = (c * p.1, c * p.2) := by
    unfold det at hd
    dsimp only [c]
    ext <;> grobner
  rw [ht, Int.natAbs_dvd_natAbs]
  refine ⟨c ^ 3, ?_⟩
  unfold F
  grobner

private theorem pow_cancel {D n a b : ℤ} (ha : n ∣ D * (a - b)) (hb : n ∣ b ^ m) :
    n ∣ D * a ^ m := by
  rw [← sub_add_cancel (a ^ m) (b ^ m), mul_add]
  exact dvd_add (ha.trans (mul_dvd_mul_left _ (sub_dvd_pow_sub_pow a b m)))
    (dvd_mul_of_dvd_right hb _)

theorem det_congruence (h : Case f m t) {n k : ℤ}
    (hnt : n ∣ f.F t) (hnp : n ∣ f.F p) (hk : 3 ∣ k * det p t) :
    n ∣ 3 * (k * f.H p) ^ m * det p t := by
  let D := det p t
  obtain ⟨u, hu⟩ := hk
  have hz : n ∣ f.disc ^ m := by
    rwa [h.value, ← abs_pow, dvd_abs] at hnt
  -- Cancel the unit H(t), then the nilpotent remainder via power m.
  have hc : IsCoprime n (f.H t ^ m) :=
    h.cop.symm.pow.of_isCoprime_of_dvd_left hz
  apply hc.dvd_of_dvd_mul_right
  rw [show 3 * _ * D * _ = 3 * D * (k * f.H p * f.H t) ^ m by
        rw [mul_pow (k * f.H p)]
        grobner]
  apply pow_cancel (b := f.disc * (-4 * D * u))
  · rw [show 3 * D * _ = k * (f.F t * f.G p - f.F p * f.G t) by
          rw [h.valid.bracket p t]
          dsimp only [D]
          grobner]
    exact dvd_mul_of_dvd_right
      (dvd_sub (dvd_mul_of_dvd_left hnt _) (dvd_mul_of_dvd_left hnp _)) _
  · rw [mul_pow]
    exact dvd_mul_of_dvd_left hz _

theorem det_lower (h : Case f m t) {k : ℕ}
    (hp : IsCoprime p.1 p.2) (hne : (f.F p).natAbs ≠ (f.F t).natAbs)
    (hk : (3:ℤ) ∣ k * det p t) :
    gap (f.F t).natAbs m (f.F p).natAbs (f.H p).natAbs k ≤ (det p t).natAbs := by
  have hd : det p t ≠ 0 := by
    intro he
    have he' : det t p = 0 := by unfold det at *; grobner
    exact hne (Nat.dvd_antisymm (collinear_dvd hp he) (collinear_dvd h.prim he'))
  have ht : 0 < (f.F t).natAbs := by
    rw [h.value, Int.natAbs_pos]
    exact pow_ne_zero _ (ne_of_gt (lt_of_lt_of_le (by decide) h.two))
  apply Nat.div_le_of_le_mul
  apply Nat.le_of_dvd
  · exact mul_pos (Nat.gcd_pos_of_pos_left _ (Nat.gcd_pos_of_pos_left _ ht))
      (Int.natAbs_pos.mpr hd)
  rw [Nat.dvd_gcd_mul_iff_dvd_mul]
  have hdvd := h.det_congruence (Int.gcd_dvd_left _ _) (Int.gcd_dvd_right _ _) hk
  rw [Int.natCast_dvd] at hdvd
  simpa [Int.gcd, Int.natAbs_mul, Int.natAbs_pow] using hdvd

theorem content (h : Case f m t) :
    (f.A.natAbs.gcd f.B.natAbs).gcd f.C.natAbs = 1 := by
  rw [Nat.gcd_eq_one_iff]
  intro n hn hc
  obtain ⟨ha, hb⟩ := Nat.dvd_gcd_iff.mp hn
  rw [← Int.natCast_dvd] at ha hb hc
  have hu : IsUnit (n:ℤ) := by
    apply h.cop.isUnit_of_dvd'
    · exact dvd_add (dvd_add
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ha _) _)
        (dvd_mul_of_dvd_left hb _))
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hc _) _)
    · rw [disc, sq]
      exact dvd_sub (dvd_mul_of_dvd_left hb _) (dvd_mul_of_dvd_left ha _)
  rw [← Nat.dvd_one, ← Int.ofNat_dvd, Int.natCast_one]
  exact hu.dvd

end Case

/-- `r` represents `t` up to sign mod 3. -/
def Line (t r : ℤ × ℤ) : Prop :=
  (3 ∣ t.1 - r.1 ∧ 3 ∣ t.2 - r.2) ∨ (3 ∣ t.1 + r.1 ∧ 3 ∣ t.2 + r.2)

variable {f : Cubic ℤ} {m : ℕ} {t r : ℤ × ℤ}

theorem Case.lines (h : Case f m t) :
    Line t (1, 0) ∨ Line t (0, 1) ∨ Line t (1, 1) ∨ Line t (1, -1) := by
  have hn : 3 ∣ t.1 → ¬3 ∣ t.2 :=
    fun h₁ h₂ => (by decide : ¬(3:ℤ) ∣ 1) (h.prim.isUnit_of_dvd' h₁ h₂).dvd
  unfold Line
  grind

private theorem Line.repr (hl : Line t r) :
    ∃ s q, (s = 1 ∨ s = -1) ∧ t = combo r q (s, 3) := by
  rcases hl with ⟨⟨x, hx⟩, ⟨y, hy⟩⟩|⟨⟨x, hx⟩, ⟨y, hy⟩⟩
  · exact ⟨1, (x, y), .inl rfl, by unfold combo; ext <;> grobner⟩
  · exact ⟨-1, (x, y), .inr rfl, by unfold combo; ext <;> grobner⟩

theorem Line.det_dvd (hl : Line t r) {p : ℤ × ℤ} (hd : 3 ∣ det p r) :
    3 ∣ det p t := by
  obtain ⟨s, q, -, rfl⟩ := hl.repr
  rw [show det _ _ = det p r * s + 3 * det p q by unfold det combo; grobner]
  exact dvd_add (dvd_mul_of_dvd_left hd _) (dvd_mul_right ..)

theorem Line.mod9 (hl : Line t r) :
    (f.F r).natAbs % 9 = (f.F t).natAbs % 9 ∨
    (f.F r).natAbs % 9 + (f.F t).natAbs % 9 = 9 := by
  obtain ⟨s, q, hs, ht⟩ := hl.repr
  have hd : 9 ∣ f.F t - f.F r * s ^ 3 := by
    rw [ht, ← trans_F, ← trans_a f r q]
    let g := f.trans r q
    change 9 ∣ g.F (s, 3) - g.a * _
    refine ⟨g.b * s ^ 2 + 3 * g.c * s + 3 * g.d, ?_⟩
    unfold F
    grobner
  rcases hs with rfl|rfl
  · simp at hd
    omega
  · rw [show (-1:ℤ) ^ 3 = -1 by decide] at hd
    omega

theorem Case.mod3 (h : Case f m t) (hl : Line t r) (hz : 3 ∣ f.disc) :
    ¬3 ∣ f.H r := by
  intro hd
  obtain ⟨s, q, -, ht⟩ := hl.repr
  have h3 : 3 ∣ f.H t := by
    rw [ht, show f.H (combo _ _ _) = f.H r * s ^ 2 + 3 * (2 * f.h r q * s + 3 * f.H q)
      by unfold H Cubic.h combo; grobner]
    exact dvd_add (dvd_mul_of_dvd_left hd _) (dvd_mul_right ..)
  exact (by decide : ¬(3:ℤ) ∣ 1) (h.cop.isUnit_of_dvd' h3 hz).dvd

end OAI.NumberTheory.Beal.Mordell
end

/- OAI.NumberTheory.Beal.Mordell.Axis -/
section
/-!
Sharpening on the axis (leading coefficient zero). Here the radial test
with witness (1,0) already handles large discriminants. We do the estimate
symbolically to save most of the enumeration in this family.
-/


namespace OAI.NumberTheory.Beal.Mordell

open Cubic

variable {f : Cubic ℤ} {m : ℕ} {t : ℤ × ℤ}

private theorem score_upper (h : Case f m t) :
    f.score t < (2 ^ 65) ^ 3 := by
  have he : |f.disc| * (f.F t) ^ 2 ≤ 2 ^ 167 := by
    rw [h.value, ← pow_mul, ← pow_succ', mul_comm m]
    exact h.small
  rw [score]
  calc
    _ ≤ (2 ^ 64) ^ 3 + (|f.disc| + |f.disc|) * (f.F t) ^ 2 := add_le_add ((show Odd 3 by decide).pow_le_pow.mpr h.upper)
        (mul_le_mul_of_nonneg_right (add_le_add_left (le_abs_self _) _) (sq_nonneg _))
    _ < _ := by rw [add_mul]; omega

theorem Case.axis (h : Case f m t) (ha : f.a = 0) :
    |f.disc| ≤ 204 * f.b ^ 2 := by
  have he : f.A = f.b ^ 2 := by simp [A, ha]
  rw [← he]
  have hb : 0 < f.b := by have := h.normal.shear; omega
  have hp : 0 < f.A := he.symm ▸ by positivity
  have hv : 0 < f.F t := by rw [h.value]; exact pow_pos (by have := h.two; omega) _

  by_contra! big
  let D := det (1, 0) t
  have hd : D ≠ 0 := by
    intro hz
    have : t.2 = 0 := by simpa [D, det] using hz
    exact hv.ne' (by simp [F, this, ha])

  have hdet : 68 ^ 5 ≤ 3 * |D| := by
    apply (pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 68) h.five).trans
    apply le_of_mul_le_mul_right _ (show 0 < (3 * f.A) ^ m from by positivity)
    calc
      _ = (204 * f.A) ^ m := by rw [← mul_pow, ← mul_assoc]; rfl
      _ ≤ f.F t := h.value.symm ▸ pow_le_pow_left₀ (by positivity) big.le _
      _ ≤ _ := by
        apply Int.le_of_dvd (by positivity)
        rw [mul_right_comm, ← abs_of_pos (by positivity : 0 < 3 * (3 * f.A) ^ m), ← abs_mul, dvd_abs]
        have hdiv := h.det_congruence (p := (1, 0)) dvd_rfl (by simp [F_one, ha]) (dvd_mul_right ..)
        rwa [H_one] at hdiv

  exact lt_irrefl _ (calc
    (f.A * 2 ^ 65) ^ 3 ≤ (|f.disc| * D ^ 2) ^ 3 := by
      have hd2 := pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 480000000) (show _ ≤ |D| by omega) 2
      rw [sq_abs] at hd2
      gcongr ?_ ^ _
      exact (show _ ≤ (204 * f.A) * 480000000 ^ 2 by omega).trans (by gcongr)
    _ ≤ _ := h.valid.score_bound
    _ < _ := by
      rw [show f.score (1, 0) = f.A ^ 3 by simp [score, F_one, H_one, ha], mul_pow]
      exact mul_lt_mul_of_pos_left (score_upper h) (by positivity))

end OAI.NumberTheory.Beal.Mordell
end

/- OAI.NumberTheory.Beal.Mordell.Key -/
section
/-!
# Cubic enumeration key

We encode the necessary coefficient bounds as conditions on a mixed-radix key.
Each of its four digits depends only on the corresponding initial sequence of coefficients,
and is monotone in the current coefficient. This makes it easy to chunk a proof by
key interval, cutting each coefficient loop to just the necessary range.

The subtle digit is the last one, bounding `d` implicitly. The raw expression
for `4 disc` is quadratic in `d`, but normality forces `g ≥ 0`, i.e. we're in the
increasing part.
-/



namespace OAI.NumberTheory.Beal.Mordell

namespace Enumeration

def limitB (a : ℤ) := if a = 0 then 14 else a
def digitB (a b : ℤ) := if a = 0 then b - 1 else b

def limitC (a b : ℤ) := if a = 0 then 2 * b else 445
def digitC (a b c : ℤ) := if a = 0 then c else 222 - (b ^ 2 - a * c)

def twiceB (a b c d : ℤ) := b * c - a * d
def raw (a b c d : ℤ) := twiceB a b c d ^ 2 - 4 * (b ^ 2 - a * c) * (c ^ 2 - b * d)
def slope (a b c d : ℤ) := 2 * b * (b ^ 2 - a * c) - a * twiceB a b c d

def offset (a b : ℤ) :=
  if a = 0 then min 148676 (816 * b ^ 2) else 148676

def limitD (a b : ℤ) := 2 * offset a b + 1

def digitD (a b c d : ℤ) :=
  if slope a b c d < 0 then -1 else max (-1) (offset a b + raw a b c d)

def suffixD (f : Cubic ℤ) := 4 * f.disc + offset f.a f.b
def suffixC (f : Cubic ℤ) := 300000 * digitC f.a f.b f.c + suffixD f
def suffixB (f : Cubic ℤ) := 150000000 * digitB f.a f.b + suffixC f
def key (f : Cubic ℤ) := 3750000000 * f.a + suffixB f

structure Step (weight limit : ℤ) (digit : ℤ → ℤ) (x s t : ℤ) : Prop where
  split : s = weight * digit x + t
  legal : 0 ≤ digit x ∧ digit x < limit
  tail : 0 ≤ t ∧ t < weight
  mono : Monotone digit

private theorem monoD (a b c : ℤ) : Monotone (digitD a b c) := by
  intro d e h
  have hs : slope a b c e - slope a b c d = (e - d) * a ^ 2 := by unfold slope twiceB; grobner
  have ht : slope a b c d ≤ slope a b c e := sub_nonneg.mp
    (hs.symm ▸ mul_nonneg (sub_nonneg.mpr h) (sq_nonneg _))
  have hr : raw a b c e - raw a b c d = (e - d) * (slope a b c d + slope a b c e) := by
    unfold raw slope twiceB
    grobner
  unfold digitD
  split
  · split
    · exact le_rfl
    · exact le_max_left ..
  · rw [ite_eq_right (by omega)]
    have : raw a b c d ≤ raw a b c e :=
      sub_nonneg.mp (hr.symm ▸ mul_nonneg (by omega) (by omega))
    omega

end Enumeration

open Enumeration

theorem Case.steps {f : Cubic ℤ} {m : ℕ} {t : ℤ × ℤ} (h : Case f m t) :
    Step 3750000000 25 id f.a (key f) (suffixB f) ∧
    Step 150000000 (limitB f.a) (digitB f.a) f.b (suffixB f) (suffixC f) ∧
    Step 300000 (limitC f.a f.b) (digitC f.a f.b) f.c (suffixC f) (suffixD f) ∧
    Step 1 (limitD f.a f.b) (digitD f.a f.b f.c) f.d (suffixD f) 0 := by
  have hz : |f.disc| < 37170 := by
    by_contra! hn
    apply h.small.not_gt
    calc
      _ < (37170:ℤ) ^ 11 := by decide
      _ ≤ |f.disc| ^ 11 := pow_le_pow_left₀ (by decide) hn _
      _ ≤ _ := pow_le_pow_right₀ (by omega) (by have := h.five; omega)
  have ha : f.a < 25 := by
    by_contra! hn
    have := pow_le_pow_left₀ (by decide) hn 4
    have := h.normal.shortF
    omega
  have hA : |f.A| < 223 := by
    by_contra! hn
    have hsq := pow_le_pow_left₀ (by decide) hn 2
    rw [sq_abs] at hsq
    have := h.normal.shortH
    omega
  rw [abs_lt] at hA hz
  have hb : f.a = 0 → f.b < 15 := by
    intro he
    by_contra! hn
    have := pow_le_pow_left₀ (by decide) hn 2
    rw [Cubic.A, he, zero_mul] at hA
    omega
  have shear := h.normal.shear
  have ha0 : 0 ≤ f.a := by omega
  have db : 0 ≤ digitB f.a f.b ∧ digitB f.a f.b < limitB f.a ∧ limitB f.a ≤ 24 := by
    unfold digitB limitB
    split <;> omega
  have dc : 0 ≤ digitC f.a f.b f.c ∧ digitC f.a f.b f.c < limitC f.a f.b ∧
      limitC f.a f.b ≤ 445 := by
    unfold digitC limitC
    unfold Cubic.A at hA
    split <;> omega
  have d : (0 ≤ suffixD f ∧ suffixD f < limitD f.a f.b) ∧ suffixD f < 297353 := by
    unfold suffixD limitD offset
    split
    · have := abs_le.mp (h.axis (by assumption))
      omega
    · omega
  refine ⟨⟨rfl, ⟨ha0, ha⟩, by unfold suffixB suffixC; omega, monotone_id⟩,
    ⟨rfl, ⟨db.1, db.2.1⟩, by unfold suffixC; omega, ?_⟩,
    ⟨rfl, ⟨dc.1, dc.2.1⟩, by omega, ?_⟩, ?_⟩
  · intro x y hxy
    unfold digitB
    split <;> omega
  · intro x y hxy
    have := mul_le_mul_of_nonneg_left hxy ha0
    unfold digitC
    split <;> omega
  · have eq : digitD f.a f.b f.c f.d = suffixD f := by
      have hv := h.valid
      unfold Cubic.Valid at hv
      have hg : slope f.a f.b f.c f.d = 2 * f.g := by
        unfold slope twiceB Cubic.g Cubic.A
        grobner
      have hd : raw f.a f.b f.c f.d = 4 * f.disc := by
        unfold raw twiceB Cubic.disc Cubic.A Cubic.C
        grobner
      have := h.normal.ga
      unfold digitD
      unfold suffixD at d ⊢
      split <;> omega
    exact ⟨by omega, by omega, by decide, monoD ..⟩

theorem Enumeration.Step.clip {w limit : ℤ} {digit : ℤ → ℤ} {x s t : ℤ}
    (hs : Step w limit digit x s t)
    {lo hi a b : ℤ} (inside : lo ≤ s ∧ s < hi)
    (left : digit a < 0 ∨ w * digit a + w ≤ lo)
    (right : limit ≤ digit b ∨ hi ≤ w * digit b) :
    (a < x ∧ x < b) ∧ (lo - w * digit x ≤ t ∧ t < hi - w * digit x) := by
  obtain ⟨he, hx, ht, hm⟩ := hs
  have hw : 0 ≤ w := by omega
  refine ⟨⟨?_, ?_⟩, by omega⟩
  · by_contra! hn
    have hd := hm hn
    have := mul_le_mul_of_nonneg_left hd hw
    omega
  · by_contra! hn
    have hd := hm hn
    have := mul_le_mul_of_nonneg_left hd hw
    omega

def Chunk (l r : ℕ) : Prop :=
  ∀ {f m t}, Case f m t → l ≤ key f ∧ key f < r → False

theorem Chunk.join {l mid r : ℕ} (hl : Chunk l mid) (hr : Chunk mid r) :
    Chunk l r := by
  intro f m t h inside
  rcases lt_or_ge (key f) mid with lt | ge
  · exact hl h ⟨inside.1, lt⟩
  · exact hr h ⟨ge, inside.2⟩

theorem Chunk.all (hc : Chunk 0 93750000000) : Exclusion := by
  intro f m t h
  apply hc h
  obtain ⟨he, hx, ht, _⟩ := h.steps.1
  omega

end OAI.NumberTheory.Beal.Mordell
end

/- OAI.NumberTheory.Beal.Mordell.Tape -/
section
/-!
Basic utilities for the kernel checker:

* small arithmetic circuits producing natural numbers; for conditions,
  zero means true, so that + is AND, × is OR
* signed differences
* testers that can fail or request more data from a tape
-/



noncomputable section

namespace OAI.NumberTheory.Beal.Mordell.Check

/-! ## Conditions -/

def eq (x y : ℕ) := x ^^^ y
def le (x y : ℕ) := x - y
def lt (x y : ℕ) := x + 1 - y
def neg (x : ℕ) := 1 - x

@[simp] theorem eq_ok (x y : ℕ) : eq x y = 0 ↔ x = y := by
  constructor
  · intro h
    simpa [Nat.xor_assoc] using congrArg (· ^^^ y) (show x ^^^ y = 0 from h)
  · rintro rfl; exact Nat.xor_self _
@[simp] theorem le_ok (x y : ℕ) : le x y = 0 ↔ x ≤ y := Nat.sub_eq_zero_iff_le
@[simp] theorem lt_ok (x y : ℕ) : lt x y = 0 ↔ x < y := Nat.sub_eq_zero_iff_le
@[simp] theorem neg_ok (x : ℕ) : neg x = 0 ↔ x ≠ 0 := by unfold neg; omega

variable {α : Type}

/- To optimize the checker, we first inline while the recursor
is a free variable. We will eventually apply to the actual recursor;
the abstraction helps with definitional equality. -/

abbrev Recursor : Type 1 :=
  ∀ {motive : ℕ → Type}, motive 0 → (∀ n, motive n → motive (n+1)) → ∀ n, motive n

class Folds where
  natRec : Recursor

instance : Folds := ⟨@Nat.rec⟩

def branch [Folds] (c : ℕ) (yes no : α) : α :=
  Folds.natRec (motive := fun _ => α) yes (fun _ _ => no) c

theorem branch_eq (c : ℕ) (yes no : α) :
    branch c yes no = if c = 0 then yes else no := by
  cases c <;> rfl

/-! ## Signed differences -/

structure Z where
  plus : ℕ
  minus : ℕ

namespace Z

def val (x : Z) : ℤ := x.plus - (x.minus : ℤ)

def nat (n : ℕ) : Z := ⟨n, 0⟩

instance : Zero Z := ⟨nat 0⟩
instance : One Z := ⟨nat 1⟩
instance : Neg Z := ⟨fun x => ⟨x.minus, x.plus⟩⟩
instance : Add Z := ⟨fun x y => ⟨x.plus + y.plus, x.minus + y.minus⟩⟩
instance : Sub Z := ⟨fun x y => x + -y⟩
instance : Mul Z :=
  ⟨fun x y => ⟨x.plus * y.plus + x.minus * y.minus, x.plus * y.minus + x.minus * y.plus⟩⟩

def scale (n : ℕ) (x : Z) : Z :=
  ⟨n * x.plus, n * x.minus⟩

def toNat (x : Z) := x.plus - x.minus
def abs (x : Z) := x.toNat + (-x).toNat
def sq (x : Z) : ℕ := x.abs ^ 2

def half (x : Z) : Z :=
  ⟨x.plus / 2, x.minus / 2⟩

def even (x : Z) := (x.plus + x.minus) % 2

def zero (x : Z) := eq x.plus x.minus
def negative (x : Z) := lt x.plus x.minus
def le (x y : Z) := (x - y).toNat

variable (x y : Z) (n : ℕ)

@[simp] theorem val_nat : (nat n).val = n := by simp [val, nat]

@[simp] theorem val_zero : (0:Z).val = 0 := rfl
@[simp] theorem val_one : (1:Z).val = 1 := rfl

@[simp] theorem val_neg : (-x).val = -x.val := by
  unfold val
  rw [neg_sub]
  rfl
@[simp] theorem val_add : (x + y).val = x.val + y.val := by
  unfold val
  change ↑(x.plus + y.plus) - (↑(x.minus + y.minus):ℤ) = _
  omega
@[simp] theorem val_sub : (x - y).val = x.val - y.val := by
  change (x + -y).val = _
  rw [val_add, val_neg, sub_eq_add_neg]

@[simp] theorem val_mul : (x * y).val = x.val * y.val := by
  unfold val
  change ↑(x.plus * y.plus + x.minus * y.minus) - (↑(x.plus * y.minus + x.minus * y.plus):ℤ) = _
  simp only [Nat.cast_add, Nat.cast_mul]
  grobner

@[simp] theorem val_scale : (scale n x).val = n * x.val := by
  simp [val, scale, mul_sub]

@[simp] theorem toNat_val : x.toNat = x.val.toNat := by unfold val toNat; omega

@[simp] theorem abs_val : x.abs = x.val.natAbs := by
  simp only [abs, toNat_val, val_neg]
  omega

@[simp] theorem sq_val : (x.sq : ℤ) = x.val ^ 2 := by simp [sq]

@[simp] theorem zero_ok : x.zero = 0 ↔ x.val = 0 := by simp [zero, val, sub_eq_zero]

@[simp] theorem negative_ok : x.negative = 0 ↔ x.val < 0 := by simp [negative, val]

@[simp] theorem le_ok : x.le y = 0 ↔ x.val ≤ y.val := by simp [le]

theorem even_ok {n : ℤ} (h : 2 * n = x.val) :
    x.even = 0 ∧ x.half.val = n := by
  dsimp [even, half, val]
  unfold val at h
  omega

end Z

/-! ## Testers -/

/-- On success, consume some tape (little-endian bits). A zero result
means failure. -/
abbrev Test := ℕ → ℕ

section
variable [Folds]

def reject : Test := fun _ => 0
def done : Test := fun tape => tape
def need (c : ℕ) (k : Test) : Test := branch c k reject
def ifNeeded (c : ℕ) (k : Test) : Test := branch c k done

/-- Sequence two tests, checking the first result is nonzero. -/
def both (f g : Test) : Test := fun tape =>
  Folds.natRec (motive := fun _ => ℕ) 0 (fun i _ => g (i + 1)) (f tape)

def field (bits : ℕ) (k : ℕ → Test) : Test := fun tape =>
  k (tape % 2 ^ bits) (tape >>> bits)

def loop (body : ℕ → Test) (n : ℕ) : Test :=
  Folds.natRec (motive := fun _ => Test) done (fun i rest => both (body i) rest) n

end

def Pass (f : Test) : Prop := ∃ tape, f tape ≠ 0

variable {c : ℕ} {f g : Test}

theorem noPass : ¬Pass reject := by simp [Pass, reject]

theorem Pass.need (h : Pass (need c f)) : c = 0 ∧ Pass f := by
  rw [Check.need, branch_eq] at h
  split at h
  · exact ⟨by assumption, h⟩
  · exact False.elim (noPass h)

theorem Pass.ifNeeded (h : Pass (ifNeeded c f)) (hc : c = 0) : Pass f := by
  rwa [Check.ifNeeded, branch_eq, ite_eq_left hc] at h

theorem Pass.both (h : Pass (both f g)) : Pass f ∧ Pass g := by
  obtain ⟨tape, h⟩ := h
  unfold Check.both at h
  cases he : f tape with
  | zero => rw [he] at h; exact False.elim (h rfl)
  | succ i =>
    rw [he] at h
    exact ⟨⟨tape, by simp [he]⟩, i + 1, h⟩

theorem Pass.field {bits : ℕ} {k : ℕ → Test} (h : Pass (field bits k)) :
    ∃ n, Pass (k n) := by
  obtain ⟨_, h⟩ := h
  unfold Check.field at h
  exact ⟨_, _, h⟩

theorem Pass.loop {body : ℕ → Test} {n : ℕ} (h : Pass (loop body n))
    (i : ℕ) (hi : i < n) : Pass (body i) := by
  induction n with
  | zero => omega
  | succ n ih =>
    obtain ⟨hl, hr⟩ := Pass.both
      (show Pass (Check.both (body n) (Check.loop body n)) from h)
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt|rfl
    · exact ih hr lt
    · exact hl

end OAI.NumberTheory.Beal.Mordell.Check
end
end

/- OAI.NumberTheory.Beal.Mordell.Checker -/
section
/-!
Certificate checker, from bottom (witness tests) to top
(coefficient enumeration).

Each tester consumes data from a bit tape; success means the final
tape is nonzero. Data read off the tape is entirely untrusted. For
conditions we use arithmetic on naturals with **zero** for true.

Tests are grouped into layers with a boundary for inlining:
`search`, `form`, `sieve`, `solve`, `angle`. Each layer takes a tester
argument for the next layer.
-/



noncomputable section

namespace OAI.NumberTheory.Beal.Mordell.Check

variable [Folds]

/-! ## Arithmetic -/

structure Vec where
  x : ℕ
  y : Z

def Vec.det (p r : Vec) := r.y.scale p.x - p.y.scale r.x

structure Form where
  a : ℕ
  b : ℕ
  c : Z
  d : Z

namespace Form

variable (f : Form)

def A := Z.nat (f.b ^ 2) - f.c.scale f.a
def B2 := f.c.scale f.b - f.d.scale f.a
def B := f.B2.half
def C := Z.nat f.c.sq - f.d.scale f.b
def disc := Z.nat f.B.sq - f.A * f.C
def D := f.disc.abs

def F (p : Vec) :=
  Z.nat (f.a * p.x ^ 3)
    + p.y.scale (3 * f.b * p.x ^ 2)
    + (f.c.scale (3 * p.x) + f.d * p.y).scale p.y.sq

def H (p : Vec) :=
  f.A.scale (p.x ^ 2) + (f.B * p.y).scale (2 * p.x) + f.C.scale p.y.sq

def dot (p q : Vec) :=
  f.A.scale (p.x * q.x) + f.B * (p.y.scale q.x + q.y.scale p.x) + f.C * p.y * q.y

def spread (p q r : Vec) :=
  (f.dot p q * f.dot q r * f.dot r p).toNat

def weight := 2 * f.disc.toNat

def score (p : Vec) :=
  let h := f.H p
  (h.scale h.sq + Z.nat (f.weight * (f.F p).sq)).toNat

/-! ## Witnesses -/

def T (m : ℕ) := f.D ^ m

/-- `r` is line information mod 3 (unused when 3 ∤ D). -/
def factor (r p : Vec) : ℕ :=
  branch (f.D % 3) (branch ((p.det r).abs % 3) 1 3) 3

def good (m : ℕ) (p : Vec) :=
  eq (p.x.gcd p.y.abs) 1 + neg (eq (f.F p).abs (f.T m))

def distance (m : ℕ) (r p : Vec) :=
  gap (f.T m) m (f.F p).abs (f.H p).abs (f.factor r p)

def radial (m : ℕ) (r : Vec) (L : ℕ) (p : Vec) :=
  f.good m p +
    lt (f.score p * (L ^ 3 + f.weight * f.T m ^ 2))
       ((f.D * f.distance m r p ^ 2) ^ 3)

def angular (m : ℕ) (r : Vec) (L U : ℕ) (p : Vec) :=
  f.good m p +
    lt (2 * (L ^ 2 * U * (f.F p).sq + f.T m ^ 2 * f.score p))
       ((f.distance m r p * L) ^ 2 * (f.H p).sq)

end Form

/-! ## Tape of witnesses -/

def vector (k : Vec → Test) : Test :=
  field 6 fun b =>
    field (b + 1) fun x =>
      field (b + 1) fun y =>
        k ⟨x, ⟨y, 2 ^ b⟩⟩

def bound (k : ℕ → Test) : Test :=
  field 7 fun n => k (2 ^ n)

/-- Certify `L < H(t)` implies `U < H(t)`. -/
def angle (f : Form) (m : ℕ) (r : Vec) (L U : ℕ) : Test :=
  vector fun p =>
    need (f.angular m r L U p) <|
      ifNeeded f.disc.negative <|
        vector fun q => vector fun s =>
          need (f.angular m r L U q + f.angular m r L U s + f.spread p q s) done

/-- Starting with `L < H(t)`, until `L ≥ 2^64`, move to a new bound. -/
def bands (test : ℕ → ℕ → Test) (fuel : ℕ) : ℕ → Test :=
  Folds.natRec (motive := fun _ => ℕ → Test) (fun _ => reject)
    (fun _ rest L =>
      ifNeeded (lt L (2 ^ 64)) <|
        bound fun U => both (test L U) (rest U))
    fuel

def solve (test : Form → ℕ → Vec → ℕ → ℕ → Test)
    (f : Form) (m : ℕ) (r : Vec) : Test :=
  bound fun L => vector fun p =>
    need (f.radial m r L p) (bands (test f m r) 16 L)

/-! ## Mod 3 sieve -/

/-- Visit four directions, with F and H at the direction. -/
def Form.four {α : Type} (f : Form) (join : α → α → α)
    (visit : Vec → Z → Z → α) : α :=
  let m := Z.nat f.a + f.c.scale 3
  let n := Z.nat (3 * f.b) + f.d
  let s := f.A + f.C
  let t := f.B.scale 2
  join (visit ⟨1, 0⟩ (Z.nat f.a) f.A) <|
  join (visit ⟨0, 1⟩ f.d f.C) <|
  join (visit ⟨1, 1⟩ (m + n) (s + t))
       (visit ⟨1, -1⟩ (m - n) (s - t))

def match9 (T : ℕ) (F : Z) :=
  eq (F.abs % 9) (T % 9) * eq (F.abs % 9 + T % 9) 9

/-- If 3∤D, just check once if any of the four lines survives.
If 3∣D, check each surviving line separately. -/
def sieve (test : Form → ℕ → Vec → Test) (f : Form) (m : ℕ) : Test :=
  branch (f.D % 3)
    (f.four both (fun r F H =>
      ifNeeded (match9 (f.T m) F + neg (H.abs % 3)) (test f m r)))
    (ifNeeded (f.four (· * ·) (fun _ F _ => match9 (f.T m) F)) (test f m ⟨0, 0⟩))

/-! ## Per form -/

/-- Test the starting exponent (even if already too large), then
keep incrementing as long as the size condition holds. -/
def exponents (D : ℕ) (test : ℕ → Test) (fuel : ℕ) : ℕ → Test :=
  Folds.natRec (motive := fun _ => ℕ → Test) (fun _ => reject)
    (fun _ rest m =>
      branch (le (D ^ (2 * (m + 1) + 1)) (2 ^ 167))
        (both (test m) (rest (m + 1)))
        (test m))
    fuel

def Form.necessary (f : Form) :=
  le 2 f.D + le (3 * f.A.sq) (4 * f.D) + le (27 * f.a ^ 4) (256 * f.D) +
  eq ((f.A.abs.gcd f.B.abs).gcd f.C.abs) 1

def form (test : Form → ℕ → Test) (f : Form) : Test :=
  ifNeeded f.B2.even <|
    ifNeeded f.necessary (exponents f.D (test f) 100 5)

/-! ## Enumerating coefficients

Digit functions etc mirror `Key.lean`.
-/

def endpoint (k : Z → Test) : Test :=
  field 20 fun n => k ⟨n, 524288⟩

/-- Read strict endpoints for the current coefficient and validate them
via its key digit. Loop over the necessary interval; send down the key
bounds adjusted for this digit. -/
def digitLoop (lo hi : Z) (w : ℕ) (limit : ℕ) (digit : Z → Z)
    (body : Z → Z → Z → Test) : Test :=
  endpoint fun left => endpoint fun right =>
    let l := digit left
    let r := digit right
    need (l.negative * (l.scale w + Z.nat w).le lo +
          (Z.nat limit).le r * hi.le (r.scale w)) <|
      loop (fun i =>
        let x := right - Z.nat (i + 1)
        let v := (digit x).scale w
        body x (lo - v) (hi - v))
      (right - left - 1).toNat

def limitB (a : ℕ) := branch a 14 a
def digitB (a : ℕ) (b : Z) := branch a (b - 1) b

def limitC (a b : ℕ) := branch a (2 * b) 445
def digitC (a b : ℕ) (c : Z) :=
  branch a c (Z.nat 222 - (Z.nat (b ^ 2) - c.scale a))

def offset (a b : ℕ) :=
  branch a (148676 - (148676 - 816 * b ^ 2)) 148676

def limitD (a b : ℕ) := 2 * offset a b + 1

def digitD (a b : ℕ) (c d : Z) : Z :=
  let f : Form := ⟨a, b, c, d⟩
  let slope := f.A.scale (2 * b) - f.B2.scale a
  let raw := Z.nat f.B2.sq - f.A.scale 4 * f.C
  Z.nat (branch slope.negative 0 (Z.nat (offset a b + 1) + raw).toNat) - 1

def search (test : Form → Test) (l r : ℕ) : Test :=
  digitLoop (Z.nat l) (Z.nat r) 3750000000 25 id fun a lo hi =>
    let a := a.toNat
    digitLoop lo hi 150000000 (limitB a) (digitB a) fun b lo hi =>
      let b := b.toNat
      digitLoop lo hi 300000 (limitC a b) (digitC a b) fun c lo hi =>
        digitLoop lo hi 1 (limitD a b) (digitD a b c) fun d _ _ =>
          test ⟨a, b, c, d⟩

/-- Check one key interval [l,r). -/
def checker : ℕ → ℕ → Test := search (form (sieve (solve angle)))

end OAI.NumberTheory.Beal.Mordell.Check
end
end

/- OAI.NumberTheory.Beal.Mordell.Fast -/
section
/- Source: OpenAI/math d8a83e95f2784780115951f4e26343f0de305676, Apache-2.0.
   OAI.NumberTheory.Beal.Mordell.Fast. Adapted for 4.36 by cyanseek. -/

/- Keep the original layer cuts but use the staged checker directly. -/
noncomputable section

namespace OAI.NumberTheory.Beal.Mordell.Check

def hold {α : Type} (x : α) := x

def cut {α : Type} (test : Form → α) (f : Form) : α :=
  hold (fun a b c₁ c₂ d₁ d₂ => test ⟨a, b, ⟨c₁, c₂⟩, ⟨d₁, d₂⟩⟩)
    f.a f.b f.c.plus f.c.minus f.d.plus f.d.minus

def staged (r : Recursor) : ℕ → ℕ → Test :=
  letI : Folds := ⟨@r⟩
  search (cut (form (cut (sieve (cut (solve (cut angle)))))))

set_option maxRecDepth 2000 in
def quick : Recursor → ℕ → ℕ → Test := staged

theorem quick_eq (r : Recursor) : quick (@r) = @checker ⟨@r⟩ := by rfl

def fast := quick (@Nat.rec)

theorem fast_eq : fast = checker := quick_eq _

end OAI.NumberTheory.Beal.Mordell.Check

end
end

/- OAI.NumberTheory.Beal.Mordell.Sound -/
section
/-!
Soundness of the checker.
-/


namespace OAI.NumberTheory.Beal.Mordell.Check

/-! ## Arithmetic -/

private def Vec.val (p : Vec) : ℤ × ℤ := (p.x, p.y.val)

private def Form.val (f : Form) : Cubic ℤ :=
  ⟨f.a, f.b, f.c.val, f.d.val, f.B.val⟩

variable (f : Form) (p q : Vec)

@[local simp] private theorem val_det : (p.det q).val = det p.val q.val := by
  simp [Vec.det, Vec.val, det, mul_comm]

@[local simp] private theorem val_A : f.A.val = f.val.A := by
  simp [Form.A, Form.val, Cubic.A]

@[local simp] private theorem val_B : f.B.val = f.val.B := rfl

@[local simp] private theorem val_C : f.C.val = f.val.C := by
  simp [Form.C, Form.val, Cubic.C, -val_B]

@[local simp] private theorem val_disc : f.disc.val = f.val.disc := by
  simp [Form.disc, Cubic.disc]

@[local simp] private theorem val_D : (f.D : ℤ) = |f.val.disc| := by
  simp [Form.D]

@[local simp] private theorem val_weight :
    (f.weight : ℤ) = f.val.disc + |f.val.disc| := by
  simp only [Form.weight, Z.toNat_val, val_disc]
  rcases le_total f.val.disc 0 with h|h
  · rw [abs_of_nonpos h]; omega
  · rw [abs_of_nonneg h]; omega

@[local simp] private theorem val_F : (f.F p).val = f.val.F p.val := by
  simp [Form.F, Cubic.F, Vec.val]
  dsimp only [Form.val]
  grobner

@[local simp] private theorem val_H : (f.H p).val = f.val.H p.val := by
  simp [Form.H, Cubic.H, Cubic.h, Vec.val]
  grobner

@[local simp] private theorem val_dot : (f.dot p q).val = f.val.h p.val q.val := by
  simp [Form.dot, Cubic.h, Vec.val]
  grobner

variable {f p q} {m : ℕ} {t : ℤ × ℤ}

private theorem val_score (h : f.val.Valid) :
    (f.score p : ℤ) = f.val.score p.val := by
  have := h.score_nonneg (p := p.val)
  simp [Form.score, Cubic.score, pow_succ _ 2] at *
  exact this

private theorem val_T (h : Case f.val m t) :
    (f.T m : ℤ) = f.val.F t := by simp [Form.T, h.value]

private theorem abs_T (h : Case f.val m t) :
    f.T m = (f.val.F t).natAbs := by rw [← val_T h]; rfl

/-! ## Witnesses -/

private def Aligned (f : Form) (t : ℤ × ℤ) (r : Vec) :=
  f.D % 3 = 0 → Line t r.val

variable {r : Vec} {L U : ℕ}

private theorem mod3 (x : Z) : x.abs % 3 = 0 ↔ 3 ∣ x.val := by
  rw [Z.abs_val, ← Nat.dvd_iff_mod_eq_zero, ← Int.natCast_dvd]; rfl

private theorem factor_ok (hr : Aligned f t r) :
    (3:ℤ) ∣ f.factor r p * det p.val t := by
  rw [Form.factor, branch_eq, branch_eq]
  split
  · rename_i hz
    split
    · simpa using (hr hz).det_dvd (p := p.val) (by rwa [← val_det, ← mod3])
    · exact dvd_mul_right _ _
  · exact dvd_mul_right _ _

private theorem distance_ok (h : Case f.val m t) (hr : Aligned f t r)
    (g : f.good m p = 0) :
    f.distance m r p ≤ (det p.val t).natAbs := by
  simp [Form.good, abs_T h] at g
  simpa [Form.distance, abs_T h] using
    h.det_lower (p := p.val) (Int.isCoprime_iff_gcd_eq_one.mpr g.1) g.2 (factor_ok hr)

private theorem radial_ok (h : Case f.val m t) (hr : Aligned f t r)
    (g : f.radial m r L p = 0) :
    L < f.val.H t := by
  simp [Form.radial] at g
  apply h.valid.radial (distance_ok h hr g.1)
  simpa [val_T h, val_score h.valid] using Int.ofNat_lt.mpr g.2

private theorem angular_ok (h : Case f.val m t) (hr : Aligned f t r)
    (lo : L < f.val.H t) (hi : f.val.H t ≤ U)
    (g : f.angular m r L U p = 0) :
    f.val.Far t p.val := by
  simp [Form.angular] at g
  apply h.valid.angular (Int.natCast_nonneg _) lo hi (distance_ok h hr g.1)
  rw [mul_pow (_ * _)]
  simpa [val_T h, val_score h.valid] using Int.ofNat_lt.mpr g.2

private theorem pass_vector {k : Vec → Test} (h : Pass (vector k)) :
    ∃ p, Pass (k p) := by
  unfold vector at h
  obtain ⟨_, h⟩ := h.field
  obtain ⟨_, h⟩ := h.field
  obtain ⟨_, h⟩ := h.field
  exact ⟨_, h⟩

private theorem pass_bound {k : ℕ → Test} (h : Pass (bound k)) :
    ∃ L, Pass (k L) := by
  unfold bound at h
  obtain ⟨_, h⟩ := h.field
  exact ⟨_, h⟩

private theorem angle_ok (h : Case f.val m t) (hr : Aligned f t r)
    (lo : L < f.val.H t) (hp : Pass (angle f m r L U)) :
    U < f.val.H t := by
  by_contra! hi
  unfold angle at hp
  obtain ⟨p, hp⟩ := pass_vector hp
  obtain ⟨cp, hp⟩ := hp.need
  have fp := angular_ok h hr lo hi cp
  obtain ⟨q, hp⟩ := pass_vector (hp.ifNeeded (by simpa using fp.neg))
  obtain ⟨s, hp⟩ := pass_vector hp
  have c := hp.need.1
  rw [Nat.add_eq_zero_iff, Nat.add_eq_zero_iff] at c
  have hpos := fp.triple (angular_ok h hr lo hi c.1.1)
    (angular_ok h hr lo hi c.1.2) (by omega)
  exact hpos.not_ge (by simpa [Form.spread] using c.2)

private theorem rec_succ {motive : ℕ → Type} (z : motive 0) (s : ∀ n, motive n → motive (n + 1))
    (n : ℕ) :
    Folds.natRec z s (n + 1) = s n (Folds.natRec z s n) := rfl

-- Abstracting the band loop keeps definitional equality work cheap.
private theorem no_bands {test : ℕ → ℕ → Test} {x : ℤ}
    (step : ∀ {L U : ℕ}, L < x → Pass (test L U) → U < x)
    (upper : x ≤ 2 ^ 64) (lo : L < x) {n : ℕ} :
    ¬Pass (bands test n L) := by
  induction n generalizing L with
  | zero => exact noPass
  | succ n ih =>
    intro hp
    rw [bands, rec_succ] at hp
    obtain ⟨U, hp⟩ := pass_bound (hp.ifNeeded (by rw [lt_ok]; omega))
    exact ih (step lo hp.both.1) hp.both.2

private theorem no_solve (h : Case f.val m t) (hr : Aligned f t r) :
    ¬Pass (solve angle f m r) := by
  intro hp
  unfold solve at hp
  obtain ⟨L, hp⟩ := pass_bound hp
  obtain ⟨p, hp⟩ := pass_vector hp
  obtain ⟨cp, hp⟩ := hp.need
  exact no_bands (angle_ok h hr) h.upper (radial_ok h hr cp) hp

/-! ## Sieve -/

/-- One visit was aligned mod 3, so any property established then
and preserved on joining holds at the root. -/
private theorem four_ok (h : Case f.val m t) {α : Type}
    {join : α → α → α} {visit : Vec → Z → Z → α}
    (P : α → Prop)
    (join_ok : ∀ {a b}, P a ∨ P b → P (join a b))
    (visit_ok : ∀ {r F H}, Line t r.val →
      F.val = f.val.F r.val → H.val = f.val.H r.val → P (visit r F H)) :
    P (f.four join visit) := by
  unfold Form.four
  refine join_ok (h.lines.imp ?_ (fun h => join_ok (h.imp ?_ (fun h => join_ok (h.imp ?_ ?_)))))
  all_goals
    intro l
    refine visit_ok l ?_ ?_ <;>
      simp [Vec.val, Cubic.F, Cubic.H, Cubic.h] <;>
      dsimp only [Form.val] <;> grobner

private theorem match9_ok (h : Case f.val m t) {F : Z}
    (hl : Line t r.val) (hF : F.val = f.val.F r.val) :
    match9 (f.T m) F = 0 := by
  simpa [match9, hF, abs_T h] using hl.mod9 (f := f.val)

private theorem no_sieve (h : Case f.val m t) :
    ¬Pass (sieve (solve angle) f m) := by
  rw [sieve, branch_eq]
  split
  · rename_i hz
    apply four_ok h (fun test => ¬Pass test)
    · intro a b hor hp
      exact hor.elim (· hp.both.1) (· hp.both.2)
    · intro r F H hl hF hH hp
      apply no_solve h (r := r) (fun _ => hl)
      apply hp.ifNeeded
      rw [match9_ok h hl hF, zero_add, neg_ok, Ne, mod3, hH]
      apply h.mod3 hl
      rwa [← val_disc, ← mod3]
  · rename_i hz
    intro hp
    apply no_solve h (r := ⟨0, 0⟩) (fun hd => False.elim (hz hd))
    apply hp.ifNeeded
    exact four_ok h (· = 0) (fun hor => mul_eq_zero.mpr hor)
      (fun hl hF _ => match9_ok h hl hF)

/-! ## Per form -/

private theorem no_exponents (h : Case f.val m t)
    {test : ℕ → Test} (bad : ¬Pass (test m))
    {n i : ℕ} (hi : i ≤ m) :
    ¬Pass (exponents f.D test n i) := by
  induction n generalizing i with
  | zero => exact noPass
  | succ n ih =>
    rw [exponents, rec_succ, branch_eq]
    split
    · intro hp
      rcases hi.eq_or_lt with rfl|lt
      · exact bad hp.both.1
      · exact ih lt hp.both.2
    · rename_i hn
      rcases hi.eq_or_lt with rfl|lt
      · exact bad
      · exfalso
        apply hn
        rw [le_ok, ← Int.ofNat_le]
        simp only [Nat.cast_pow, val_D, Nat.cast_ofNat]
        exact le_trans (pow_le_pow_right₀ (by have := h.two; omega) (by omega)) h.small

private theorem necessary_ok (h : Case f.val m t) :
    f.necessary = 0 := by
  simp [Form.necessary, h.content]
  simp only [← Int.ofNat_le, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Z.sq_val, val_A, val_D]
  exact ⟨⟨h.two, h.normal.shortH⟩, h.normal.shortF⟩

private theorem no_form (h : Case f.val m t) (he : f.B2.even = 0) :
    ¬Pass (form (sieve (solve angle)) f) := by
  intro hp
  unfold form at hp
  exact no_exponents h (no_sieve h) h.five
    ((hp.ifNeeded he).ifNeeded (necessary_ok h))

/-! ## Enumeration -/

private theorem pass_endpoint {k : Z → Test} (h : Pass (endpoint k)) :
    ∃ x, Pass (k x) := by
  unfold endpoint at h
  obtain ⟨_, h⟩ := h.field
  exact ⟨_, h⟩

private theorem no_digit {lo hi : Z} {w limit : ℕ} {digit : Z → Z}
    {body : Z → Z → Z → Test}
    {W B : ℤ} {d : ℤ → ℤ} {x s t : ℤ}
    (step : Enumeration.Step W B d x s t)
    (inside : lo.val ≤ s ∧ s < hi.val)
    (weight : (w : ℤ) = W)
    (bound : (limit : ℤ) = B)
    (read : ∀ y, (digit y).val = d y.val)
    (bad : ∀ v lo hi : Z, v.val = x → lo.val ≤ t ∧ t < hi.val → ¬Pass (body v lo hi)) :
    ¬Pass (digitLoop lo hi w limit digit body) := by
  intro h
  unfold digitLoop at h
  obtain ⟨l, h⟩ := pass_endpoint h
  obtain ⟨r, h⟩ := pass_endpoint h
  obtain ⟨ok, h⟩ := h.need
  simp [read, weight, bound] at ok
  obtain ⟨⟨xl, xr⟩, hx⟩ := step.clip inside ok.1 ok.2
  let i := (r.val - x - 1).toNat
  have hi' := h.loop i (by simp; unfold i; omega)
  have eq : (r - Z.nat (i + 1)).val = x := by simp; unfold i; omega
  refine bad _ _ _ eq ?_ hi'
  simpa only [Z.val_sub, Z.val_scale, read, weight, eq] using hx

@[local simp] private theorem val_limitB (a : ℕ) :
    (limitB a : ℤ) = Enumeration.limitB a := by
  simp [limitB, branch_eq, Enumeration.limitB]

@[local simp] private theorem val_limitC (a b : ℕ) :
    (limitC a b : ℤ) = Enumeration.limitC a b := by
  simp [limitC, branch_eq, Enumeration.limitC]

@[local simp] private theorem val_digitB (a : ℕ) (b : Z) :
    (digitB a b).val = Enumeration.digitB a b.val := by
  simp [digitB, branch_eq, Enumeration.digitB, apply_ite Z.val]

@[local simp] private theorem val_digitC (a b : ℕ) (c : Z) :
    (digitC a b c).val = Enumeration.digitC a b c.val := by
  simp [digitC, branch_eq, Enumeration.digitC, apply_ite Z.val]

@[local simp] private theorem val_offset (a b : ℕ) :
    (offset a b : ℤ) = Enumeration.offset a b := by
  simp [offset, branch_eq, Enumeration.offset]
  have := Nat.cast_pow (α := ℤ) b 2
  omega

@[local simp] private theorem val_limitD (a b : ℕ) :
    (limitD a b : ℤ) = Enumeration.limitD a b := by
  simp [limitD, Enumeration.limitD]

@[local simp] private theorem val_digitD (a b : ℕ) (c d : Z) :
    (digitD a b c d).val = Enumeration.digitD a b c.val d.val := by
  simp [digitD, branch_eq, Form.B2, Form.A, Form.C,
    Enumeration.digitD, Enumeration.slope, Enumeration.raw, Enumeration.twiceB]
  split <;> omega

private theorem lift_form {g : Cubic ℤ} (h : Case g m t)
    (ha : (f.a : ℤ) = g.a) (hb : (f.b : ℤ) = g.b)
    (hc : f.c.val = g.c) (hd : f.d.val = g.d) :
    ¬Pass (form (sieve (solve angle)) f) := by
  have he : 2 * g.B = f.B2.val := by
    simpa [Cubic.Valid, Form.B2, ha, hb, hc, hd] using h.valid
  obtain ⟨he, hB⟩ := f.B2.even_ok he
  have eq : f.val = g := by rw [Form.val, Form.B, hB, ha, hb, hc, hd]
  exact no_form (eq.symm ▸ h) he

theorem sound {l r : ℕ} (hp : Pass (checker l r)) : Chunk l r := by
  intro g m t h inside
  obtain ⟨sa, sb, sc, sd⟩ := h.steps
  have shear := h.normal.shear
  revert hp
  change ¬Pass _
  unfold checker search
  refine no_digit sa (by simpa using inside) rfl rfl (fun _ => rfl) ?_
  intro a _ _ ha inside
  have ha' : (a.toNat : ℤ) = g.a := by rw [Z.toNat_val, ha]; omega
  refine no_digit sb inside rfl (by rw [val_limitB, ha']) (fun _ => by rw [val_digitB, ha']) ?_
  intro b _ _ hb inside
  have hb' : (b.toNat : ℤ) = g.b := by rw [Z.toNat_val, hb]; omega
  refine no_digit sc inside rfl (by rw [val_limitC, ha', hb'])
    (fun _ => by rw [val_digitC, ha', hb']) ?_
  intro c _ _ hc inside
  refine no_digit sd inside rfl (by rw [val_limitD, ha', hb'])
    (fun _ => by rw [val_digitD, ha', hb', hc]) ?_
  intro d _ _ hd _
  exact lift_form h ha' hb' hc hd

end OAI.NumberTheory.Beal.Mordell.Check
end
