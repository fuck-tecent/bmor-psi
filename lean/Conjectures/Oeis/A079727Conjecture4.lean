import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic

/-
  Proof of OEIS A079727 Conjecture 4 (Peter Bala, July 2024):
    For any finite set S of primes p ≡ 3, 5, 6 (mod 7) (OEIS A003625),
    with P = ∏ p ∈ S, p, we have P^2 ∣ ∑_{k=0}^{(P-1)/2} C(2k, k)^3.

  Adapted from Formal Conjectures (Apache-2.0):
    FormalConjectures/OEIS/79727.lean, OeisA79727.conjecture4.
  OEIS A079727: https://oeis.org/A079727 (CC BY-SA 4.0).

  Method:
    1. Exact Clausen polynomial identity for shifted Legendre polynomials L_n(x):
       L_n(x)^2 = ∑_{k=0}^n C(n,k) C(n+k,k) C(2k,k) (x(x-1))^k,
       proved via a 3rd-order linear ODE in ℚ[X] whose indicial polynomial at X=0 is k^3.
    2. Degree-2 Landen endomorphism v(u) = (ω-1)u / (1 + (ω-2)u^2) over Z[ω] (ω^2 = ω - 2)
       on y^2 = (1 - u^2)(1 - x0 u^2) with x0 = (ω-2)^2 = 2 - 3ω (so x0(x0 - 1) = -16),
       yielding p ∣ L_{(p-1)/2}(x0) for all primes p ≡ 3, 5, 6 (mod 7).
    3. Schur's congruence via Lucas's theorem gives p ∣ L_{(3p-1)/2}(x0).
    4. Specializing Clausen at n = (p-1)/2 and n = (3p-1)/2 yields
       p^2 ∣ ∑_{b=0}^{(p-1)/2} C(2b, b)^3 and p ∣ ∑_{b=0}^{(p-1)/2} C(2b, b)^3 (H_{2b} - H_b)
       (for p ≥ 5), which via 1st-order Lucas expansion and carry vanishing proves
       p^2 ∣ ∑_{k=0}^{r p + (p-1)/2} C(2k, k)^3 for all r : ℕ.
-/

namespace A079727C4

open Finset Polynomial

structure ZOmega where
  re : ℤ
  im : ℤ
deriving DecidableEq

namespace ZOmega

lemma ext {x y : ZOmega} (hre : x.re = y.re) (him : x.im = y.im) : x = y := by
  cases x; cases y; congr

lemma ext_iff {x y : ZOmega} : x = y ↔ x.re = y.re ∧ x.im = y.im :=
  ⟨fun h => h ▸ ⟨rfl, rfl⟩, fun ⟨h1, h2⟩ => ext h1 h2⟩

instance : Zero ZOmega := ⟨⟨0, 0⟩⟩
instance : One ZOmega := ⟨⟨1, 0⟩⟩
instance : Add ZOmega := ⟨fun x y => ⟨x.re + y.re, x.im + y.im⟩⟩
instance : Neg ZOmega := ⟨fun x => ⟨-x.re, -x.im⟩⟩
instance : Sub ZOmega := ⟨fun x y => ⟨x.re - y.re, x.im - y.im⟩⟩
instance : Mul ZOmega := ⟨fun x y =>
  ⟨x.re * y.re - 2 * x.im * y.im, x.re * y.im + x.im * y.re + x.im * y.im⟩⟩

@[simp] lemma zero_re : (0 : ZOmega).re = 0 := rfl
@[simp] lemma zero_im : (0 : ZOmega).im = 0 := rfl
@[simp] lemma one_re : (1 : ZOmega).re = 1 := rfl
@[simp] lemma one_im : (1 : ZOmega).im = 0 := rfl
@[simp] lemma add_re (x y : ZOmega) : (x + y).re = x.re + y.re := rfl
@[simp] lemma add_im (x y : ZOmega) : (x + y).im = x.im + y.im := rfl
@[simp] lemma neg_re (x : ZOmega) : (-x).re = -x.re := rfl
@[simp] lemma neg_im (x : ZOmega) : (-x).im = -x.im := rfl
@[simp] lemma sub_re (x y : ZOmega) : (x - y).re = x.re - y.re := rfl
@[simp] lemma sub_im (x y : ZOmega) : (x - y).im = x.im - y.im := rfl
@[simp] lemma mul_re (x y : ZOmega) : (x * y).re = x.re * y.re - 2 * x.im * y.im := rfl
@[simp] lemma mul_im (x y : ZOmega) :
    (x * y).im = x.re * y.im + x.im * y.re + x.im * y.im := rfl

instance : CommRing ZOmega := {
  zero_add := fun a => by apply ZOmega.ext <;> simp, add_zero := fun a => by apply ZOmega.ext <;> simp,
  nsmul := nsmulRec, zsmul := zsmulRec, add_assoc := fun a b c => by apply ZOmega.ext <;> simp <;> ring,
  sub_eq_add_neg := fun a b => by apply ZOmega.ext <;> simp [sub_eq_add_neg],
  neg_add_cancel := fun a => by apply ZOmega.ext <;> simp, add_comm := fun a b => by apply ZOmega.ext <;> simp <;> ring,
  mul_assoc := fun a b c => by apply ZOmega.ext <;> simp <;> ring,
  one_mul := fun a => by apply ZOmega.ext <;> simp,
  mul_one := fun a => by apply ZOmega.ext <;> simp,
  left_distrib := fun a b c => by apply ZOmega.ext <;> simp <;> ring,
  right_distrib := fun a b c => by apply ZOmega.ext <;> simp <;> ring,
  zero_mul := fun a => by apply ZOmega.ext <;> simp,
  mul_zero := fun a => by apply ZOmega.ext <;> simp,
  mul_comm := fun a b => by apply ZOmega.ext <;> simp <;> ring }

@[simp] lemma natCast_re (n : ℕ) : (n : ZOmega).re = (n : ℤ) := by
  induction n with
  | zero => rfl
  | succ k ih => simp [ih]

@[simp] lemma natCast_im (n : ℕ) : (n : ZOmega).im = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp [ih]

@[simp] lemma intCast_re (n : ℤ) : (n : ZOmega).re = n := by
  cases n with
  | ofNat k => simp
  | negSucc k =>
    change (-(k + 1 : ℕ) : ZOmega).re = Int.negSucc k
    simp [Int.negSucc_eq]

@[simp] lemma intCast_im (n : ℤ) : (n : ZOmega).im = 0 := by
  cases n with
  | ofNat k => simp
  | negSucc k =>
    change (-(k + 1 : ℕ) : ZOmega).im = 0
    simp

def x0 : ZOmega := ⟨2, -3⟩

lemma x0_mul_x0_sub_one : x0 * (x0 - 1) = (-16 : ℤ) := by
  apply ZOmega.ext <;> decide

end ZOmega

structure FpOmega (p : ℕ) where
  re : ZMod p
  im : ZMod p
deriving DecidableEq

namespace FpOmega

variable {p : ℕ}

lemma ext {x y : FpOmega p} (hre : x.re = y.re) (him : x.im = y.im) : x = y := by
  cases x; cases y; congr

lemma ext_iff {x y : FpOmega p} : x = y ↔ x.re = y.re ∧ x.im = y.im :=
  ⟨fun h => h ▸ ⟨rfl, rfl⟩, fun ⟨h1, h2⟩ => ext h1 h2⟩

instance : Zero (FpOmega p) := ⟨⟨0, 0⟩⟩
instance : One (FpOmega p) := ⟨⟨1, 0⟩⟩
instance : Add (FpOmega p) := ⟨fun x y => ⟨x.re + y.re, x.im + y.im⟩⟩
instance : Neg (FpOmega p) := ⟨fun x => ⟨-x.re, -x.im⟩⟩
instance : Sub (FpOmega p) := ⟨fun x y => ⟨x.re - y.re, x.im - y.im⟩⟩
instance : Mul (FpOmega p) := ⟨fun x y =>
  ⟨x.re * y.re - 2 * x.im * y.im, x.re * y.im + x.im * y.re + x.im * y.im⟩⟩

@[simp] lemma zero_re : (0 : FpOmega p).re = 0 := rfl
@[simp] lemma zero_im : (0 : FpOmega p).im = 0 := rfl
@[simp] lemma one_re : (1 : FpOmega p).re = 1 := rfl
@[simp] lemma one_im : (1 : FpOmega p).im = 0 := rfl
@[simp] lemma add_re (x y : FpOmega p) : (x + y).re = x.re + y.re := rfl
@[simp] lemma add_im (x y : FpOmega p) : (x + y).im = x.im + y.im := rfl
@[simp] lemma neg_re (x : FpOmega p) : (-x).re = -x.re := rfl
@[simp] lemma neg_im (x : FpOmega p) : (-x).im = -x.im := rfl
@[simp] lemma sub_re (x y : FpOmega p) : (x - y).re = x.re - y.re := rfl
@[simp] lemma sub_im (x y : FpOmega p) : (x - y).im = x.im - y.im := rfl
@[simp] lemma mul_re (x y : FpOmega p) : (x * y).re = x.re * y.re - 2 * x.im * y.im := rfl
@[simp] lemma mul_im (x y : FpOmega p) :
    (x * y).im = x.re * y.im + x.im * y.re + x.im * y.im := rfl

instance : CommRing (FpOmega p) := {
  zero_add := fun a => by apply FpOmega.ext <;> simp, add_zero := fun a => by apply FpOmega.ext <;> simp,
  nsmul := nsmulRec, zsmul := zsmulRec, add_assoc := fun a b c => by apply FpOmega.ext <;> simp <;> ring,
  sub_eq_add_neg := fun a b => by apply FpOmega.ext <;> simp [sub_eq_add_neg],
  neg_add_cancel := fun a => by apply FpOmega.ext <;> simp, add_comm := fun a b => by apply FpOmega.ext <;> simp <;> ring,
  mul_assoc := fun a b c => by apply FpOmega.ext <;> simp <;> ring,
  one_mul := fun a => by apply FpOmega.ext <;> simp,
  mul_one := fun a => by apply FpOmega.ext <;> simp,
  left_distrib := fun a b c => by apply FpOmega.ext <;> simp <;> ring,
  right_distrib := fun a b c => by apply FpOmega.ext <;> simp <;> ring,
  zero_mul := fun a => by apply FpOmega.ext <;> simp,
  mul_zero := fun a => by apply FpOmega.ext <;> simp,
  mul_comm := fun a b => by apply FpOmega.ext <;> simp <;> ring }

@[simp] lemma natCast_re (n : ℕ) : (n : FpOmega p).re = (n : ZMod p) := by
  induction n with
  | zero => simp
  | succ k ih => simp [ih]

@[simp] lemma natCast_im (n : ℕ) : (n : FpOmega p).im = 0 := by
  induction n with
  | zero => simp
  | succ k ih => simp [ih]

@[simp] lemma intCast_re (n : ℤ) : (n : FpOmega p).re = (n : ZMod p) := by
  cases n with
  | ofNat k => simp
  | negSucc k =>
    change (-(k + 1 : ℕ) : FpOmega p).re = (Int.negSucc k : ZMod p)
    simp [Int.negSucc_eq]

@[simp] lemma intCast_im (n : ℤ) : (n : FpOmega p).im = 0 := by
  cases n with
  | ofNat k => simp
  | negSucc k =>
    change (-(k + 1 : ℕ) : FpOmega p).im = 0
    simp

@[simp] lemma ofNat_re (n : ℕ) [n.AtLeastTwo] :
    (no_index (OfNat.ofNat n : FpOmega p)).re = (no_index (OfNat.ofNat n : ZMod p)) := by
  change (n : FpOmega p).re = (n : ZMod p)
  exact natCast_re n

@[simp] lemma ofNat_im (n : ℕ) [n.AtLeastTwo] :
    (no_index (OfNat.ofNat n : FpOmega p)).im = 0 := by
  change (n : FpOmega p).im = 0
  exact natCast_im n

instance : CharP (FpOmega p) p where
  cast_eq_zero_iff n := by
    constructor
    · intro h
      have hre : (n : ZMod p) = 0 := by
        simpa [natCast_re] using congrArg FpOmega.re h
      exact (ZMod.natCast_eq_zero_iff n p).mp hre
    · intro h
      apply FpOmega.ext
      · simp [(ZMod.natCast_eq_zero_iff n p).mpr h]
      · simp

def ofZOmega (p : ℕ) : ZOmega →+* FpOmega p where
  toFun z := ⟨(z.re : ZMod p), (z.im : ZMod p)⟩
  map_one' := by apply FpOmega.ext <;> simp
  map_mul' x y := by apply FpOmega.ext <;> simp
  map_zero' := by apply FpOmega.ext <;> simp
  map_add' x y := by apply FpOmega.ext <;> simp

lemma ofZOmega_eq_zero_iff (z : ZOmega) :
    ofZOmega p z = 0 ↔ ((p : ℤ) ∣ z.re ∧ (p : ℤ) ∣ z.im) := by
  simp [FpOmega.ext_iff, ofZOmega, ZMod.intCast_zmod_eq_zero_iff_dvd]

lemma dvd_sq_re_of_ofZOmega_eq_zero (z : ZOmega) (hz : ofZOmega p z = 0) :
    ((p : ℤ) ^ 2) ∣ (z ^ 2).re := by
  rw [ofZOmega_eq_zero_iff] at hz
  rcases hz.1 with ⟨a, ha⟩
  rcases hz.2 with ⟨b, hb⟩
  refine ⟨a * a - 2 * b * b, ?_⟩
  simp [sq, ha, hb]
  ring

end FpOmega

noncomputable def Lpoly (n : ℕ) : ℚ[X] :=
  ∑ k ∈ range (n + 1), C ((n.choose k * (n + k).choose k : ℕ) : ℚ) * (-X) ^ k

noncomputable def Rpoly (n : ℕ) : ℚ[X] :=
  ∑ k ∈ range (n + 1),
    C ((n.choose k * (n + k).choose k * (2 * k).choose k : ℕ) : ℚ) * (X * (X - 1)) ^ k

private lemma coeff_Lpoly (n k : ℕ) :
    (Lpoly n).coeff k = if k ≤ n then
      (-1 : ℚ) ^ k * ((n.choose k * (n + k).choose k : ℕ) : ℚ) else 0 := by
  classical
  have hsum : (Lpoly n).coeff k =
      ∑ j ∈ range (n + 1), (C ((n.choose j * (n + j).choose j : ℕ) : ℚ) * (-X) ^ j).coeff k := by
    unfold Lpoly
    induction range (n + 1) using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => simp [Finset.sum_insert ha]
  rw [hsum]
  have hterm : ∀ j : ℕ,
      (C ((n.choose j * (n + j).choose j : ℕ) : ℚ) * (-X) ^ j).coeff k =
        if j = k then (-1 : ℚ) ^ k * ((n.choose k * (n + k).choose k : ℕ) : ℚ) else 0 := by
    intro j
    rw [show (-X : ℚ[X]) = C (-1 : ℚ) * X by simp]
    rw [mul_pow, ← mul_assoc, ← C_pow, ← C_mul, coeff_C_mul_X_pow]
    by_cases h : j = k
    · subst h; simp [mul_comm]
    · have h' : k ≠ j := Ne.symm h
      simp [h, h']
  simp_rw [hterm]
  rw [Finset.sum_ite_eq']
  simp only [mem_range, Nat.lt_succ_iff]

private lemma leg_coeff_rec (n k : ℕ) :
    ((k + 1 : ℚ) ^ 2) * ((n.choose (k + 1) * (n + (k + 1)).choose (k + 1) : ℕ) : ℚ) =
      ((n : ℚ) - k) * ((n : ℚ) + k + 1) * ((n.choose k * (n + k).choose k : ℕ) : ℚ) := by
  by_cases hk : k < n
  · have h1 : (n.choose (k + 1) : ℚ) * (k + 1 : ℚ) = (n.choose k : ℚ) * ((n - k : ℕ) : ℚ) := by
      exact_mod_cast Nat.choose_succ_right_eq n k
    have h2 : ((n + k + 1).choose (k + 1) : ℚ) * (k + 1 : ℚ) =
        ((n + k + 1 : ℕ) : ℚ) * ((n + k).choose k : ℚ) := by
      have hnat : (n + k + 1).choose (k + 1) * (k + 1) = (n + k + 1) * (n + k).choose k := by
        have := Nat.add_one_mul_choose_eq (n + k) k
        linarith
      exact_mod_cast hnat
    have hsub : ((n - k : ℕ) : ℚ) = (n : ℚ) - (k : ℚ) := by
      rw [Nat.cast_sub (le_of_lt hk)]
    push_cast at h1 h2 ⊢
    rw [hsub] at h1
    calc ((k : ℚ) + 1) ^ 2 * ((n.choose (k + 1) : ℚ) * ((n + (k + 1)).choose (k + 1) : ℚ))
        = ((n.choose (k + 1) : ℚ) * ((k : ℚ) + 1)) *
          (((n + k + 1).choose (k + 1) : ℚ) * ((k : ℚ) + 1)) := by
            rw [show n + (k + 1) = n + k + 1 by omega]; ring
      _ = ((n.choose k : ℚ) * ((n : ℚ) - k)) * (((n : ℚ) + k + 1) * ((n + k).choose k : ℚ)) := by
          rw [h1, h2]
      _ = ((n : ℚ) - k) * ((n : ℚ) + k + 1) * ((n.choose k : ℚ) * ((n + k).choose k : ℚ)) := by
          ring
  · push Not at hk
    have h0 : n.choose (k + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    by_cases heq : k = n
    · subst heq; simp
    · have h0' : n.choose k = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [h0, h0']

private lemma coeff_X_mul_any (p : ℚ[X]) (k : ℕ) :
    (X * p).coeff k = if k = 0 then 0 else p.coeff (k - 1) := by
  cases k with
  | zero => simp
  | succ m => simp

private lemma Lpoly_ode (n : ℕ) :
    (X - X ^ 2) * derivative (derivative (Lpoly n)) +
      (1 - 2 * X) * derivative (Lpoly n) +
      C ((n * (n + 1) : ℕ) : ℚ) * Lpoly n = 0 := by
  ext k
  simp only [coeff_zero, coeff_add, coeff_C_mul]
  have h1 : ((X - X ^ 2) * derivative (derivative (Lpoly n))).coeff k =
      (k : ℚ) * (k + 1 : ℚ) * (Lpoly n).coeff (k + 1) -
        (k : ℚ) * ((k : ℚ) - 1) * (Lpoly n).coeff k := by
    rw [sub_mul, coeff_sub, coeff_X_mul_any, coeff_X_pow_mul']
    cases k with
    | zero => simp
    | succ m =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, coeff_derivative,
        Nat.cast_add, Nat.cast_one]
      cases m with
      | zero => simp; ring
      | succ j =>
        simp only [show 2 ≤ j + 1 + 1 by omega, ↓reduceIte,
          show j + 1 + 1 - 2 = j by omega, Nat.cast_add, Nat.cast_one]
        ring
  have h2 : ((1 - 2 * X) * derivative (Lpoly n)).coeff k =
      ((k + 1 : ℚ)) * (Lpoly n).coeff (k + 1) - 2 * (k : ℚ) * (Lpoly n).coeff k := by
    rw [sub_mul, one_mul, coeff_sub, show (2 * X : ℚ[X]) = C (2 : ℚ) * X by simp only [map_ofNat],
      mul_assoc, coeff_C_mul, coeff_X_mul_any]
    cases k with
    | zero => simp [coeff_derivative]
    | succ m => simp [coeff_derivative]; ring
  rw [h1, h2]
  have hsum :
      (k : ℚ) * (k + 1 : ℚ) * (Lpoly n).coeff (k + 1) -
        (k : ℚ) * ((k : ℚ) - 1) * (Lpoly n).coeff k +
      ((k + 1 : ℚ) * (Lpoly n).coeff (k + 1) - 2 * (k : ℚ) * (Lpoly n).coeff k) +
      ((n * (n + 1) : ℕ) : ℚ) * (Lpoly n).coeff k =
      (k + 1 : ℚ) ^ 2 * (Lpoly n).coeff (k + 1) +
        ((n : ℚ) - k) * ((n : ℚ) + k + 1) * (Lpoly n).coeff k := by
    push_cast; ring
  rw [hsum, coeff_Lpoly, coeff_Lpoly]
  have hrec := leg_coeff_rec n k
  by_cases hk : k + 1 ≤ n
  · have hk' : k ≤ n := by omega
    simp only [hk, hk', ↓reduceIte]
    rw [pow_succ]
    linear_combination (-1 : ℚ) ^ k * (-1) * hrec
  · by_cases hk' : k ≤ n
    · have heq : k = n := by omega
      subst heq
      simp only [show ¬ k + 1 ≤ k by omega, le_refl, ↓reduceIte]
      ring
    · simp [hk, hk']

private noncomputable def clausenOp (n : ℕ) (z : ℚ[X]) : ℚ[X] :=
  (X * (1 - X)) ^ 2 * derivative (derivative (derivative z)) +
  3 * (X * (1 - X)) * (1 - 2 * X) * derivative (derivative z) +
  ((1 - 2 * X) ^ 2 + C ((4 * n * (n + 1) : ℕ) : ℚ) * (X * (1 - X)) - 2 * (X * (1 - X))) *
    derivative z +
  C ((2 * n * (n + 1) : ℕ) : ℚ) * (1 - 2 * X) * z

private lemma clausenOp_sq (n : ℕ) (y : ℚ[X])
    (hy : (X - X ^ 2) * derivative (derivative y) +
      (1 - 2 * X) * derivative y + C ((n * (n + 1) : ℕ) : ℚ) * y = 0) :
    clausenOp n (y ^ 2) = 0 := by
  set y1 := derivative y
  set y2 := derivative y1
  set y3 := derivative y2
  set lam : ℚ[X] := C ((n * (n + 1) : ℕ) : ℚ)
  have hdy : derivative (y ^ 2) = 2 * y * y1 := by
    rw [sq, derivative_mul]; ring
  have hd2y : derivative (derivative (y ^ 2)) = 2 * y1 ^ 2 + 2 * y * y2 := by
    rw [hdy, derivative_mul, derivative_mul]
    simp only [derivative_ofNat, zero_mul, zero_add]
    ring
  have hd3y : derivative (derivative (derivative (y ^ 2))) = 6 * y1 * y2 + 2 * y * y3 := by
    rw [hd2y, derivative_add, derivative_mul, derivative_mul, derivative_mul, sq, derivative_mul]
    simp only [derivative_ofNat, zero_mul, zero_add]
    ring
  have hode1 : (X * (1 - X)) * y2 + (1 - 2 * X) * y1 + lam * y = 0 := by
    have hX : (X * (1 - X) : ℚ[X]) = X - X ^ 2 := by ring
    rw [hX]
    exact hy
  have hode2 : (X * (1 - X)) * y3 + 2 * (1 - 2 * X) * y2 + (lam - 2) * y1 = 0 := by
    have hd := congrArg derivative hode1
    have hdlam : derivative lam = 0 := by simp [lam]
    simp only [derivative_zero, derivative_add, derivative_mul, derivative_sub, derivative_one,
      derivative_X, derivative_ofNat, hdlam, zero_mul, zero_add] at hd
    change (1 * (1 - X) + X * (0 - 1)) * y2 + X * (1 - X) * y3 +
      ((0 - 2 * 1) * y1 + (1 - 2 * X) * y2) + lam * y1 = 0 at hd
    linear_combination hd
  have h4lam : C ((4 * n * (n + 1) : ℕ) : ℚ) = 4 * lam := by
    simp only [lam, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat,
      map_mul, map_ofNat]
    ring
  have h2lam : C ((2 * n * (n + 1) : ℕ) : ℚ) = 2 * lam := by
    simp only [lam, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat,
      map_mul, map_ofNat]
    ring
  unfold clausenOp
  rw [hd3y, hd2y, hdy, h4lam, h2lam]
  linear_combination
    2 * (X * (1 - X)) * y * hode2 +
    (6 * (X * (1 - X)) * y1 + 2 * (1 - 2 * X) * y) * hode1

private lemma clausen_coeff_rec (n k : ℕ) :
    ((k + 1 : ℚ) ^ 3) *
      ((n.choose (k + 1) * (n + (k + 1)).choose (k + 1) * (2 * (k + 1)).choose (k + 1) : ℕ) : ℚ) =
    2 * (2 * (k : ℚ) + 1) * ((n : ℚ) - k) * ((n : ℚ) + k + 1) *
      ((n.choose k * (n + k).choose k * (2 * k).choose k : ℕ) : ℚ) := by
  have h1 := leg_coeff_rec n k
  have h2 : ((2 * (k + 1)).choose (k + 1) : ℚ) * (k + 1 : ℚ) =
      2 * (2 * (k : ℚ) + 1) * ((2 * k).choose k : ℚ) := by
    have ha : (2 * k + 2).choose (k + 1) * (k + 1) = (2 * k + 2) * (2 * k + 1).choose k := by
      have := Nat.add_one_mul_choose_eq (2 * k + 1) k
      linarith
    have hb : (2 * k + 1).choose k * (k + 1) = (2 * k + 1) * (2 * k).choose k := by
      have hsym : (2 * k + 1).choose (k + 1) = (2 * k + 1).choose k := by
        rw [← Nat.choose_symm (by omega : k ≤ 2 * k + 1)]
        congr 1; omega
      have hc := Nat.add_one_mul_choose_eq (2 * k) k
      rw [hsym] at hc
      linarith
    have hnat : (2 * (k + 1)).choose (k + 1) * (k + 1) = 2 * (2 * k + 1) * (2 * k).choose k := by
      have h1' : (2 * k + 2).choose (k + 1) * (k + 1) * (k + 1) =
          (2 * k + 2) * ((2 * k + 1).choose k * (k + 1)) := by
        rw [ha]; ring
      rw [hb] at h1'
      have h3' : (2 * k + 2) * ((2 * k + 1) * (2 * k).choose k) =
          (2 * (2 * k + 1) * (2 * k).choose k) * (k + 1) := by ring
      rw [h3'] at h1'
      exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos k) h1'
    exact_mod_cast hnat
  push_cast at h1 h2 ⊢
  calc ((k : ℚ) + 1) ^ 3 *
        ((n.choose (k + 1) : ℚ) * ((n + (k + 1)).choose (k + 1) : ℚ) *
          ((2 * (k + 1)).choose (k + 1) : ℚ))
      = (((k : ℚ) + 1) ^ 2 * ((n.choose (k + 1) : ℚ) * ((n + (k + 1)).choose (k + 1) : ℚ))) *
        (((2 * (k + 1)).choose (k + 1) : ℚ) * ((k : ℚ) + 1)) := by ring
    _ = (((n : ℚ) - k) * ((n : ℚ) + k + 1) * ((n.choose k : ℚ) * ((n + k).choose k : ℚ))) *
        (2 * (2 * (k : ℚ) + 1) * ((2 * k).choose k : ℚ)) := by rw [h1, h2]
    _ = 2 * (2 * (k : ℚ) + 1) * ((n : ℚ) - k) * ((n : ℚ) + k + 1) *
        ((n.choose k : ℚ) * ((n + k).choose k : ℚ) * ((2 * k).choose k : ℚ)) := by ring

private lemma clausenOp_pow_u (n k : ℕ) :
    clausenOp n ((X * (X - 1) : ℚ[X]) ^ k) =
    (1 - 2 * X) * (
      - C ((k : ℚ) ^ 3) * (X * (X - 1)) ^ (k - 1) +
      C (2 * (2 * (k : ℚ) + 1) * ((n : ℚ) - k) * ((n : ℚ) + k + 1)) * (X * (X - 1)) ^ k) := by
  set u : ℚ[X] := X * (X - 1)
  set w : ℚ[X] := 1 - 2 * X
  have hXu : X * (1 - X) = -u := by simp only [u]; ring
  have hw2 : w ^ 2 = 1 + 4 * u := by simp only [w, u]; ring
  have hdu : derivative u = -w := by
    simp only [u, w, derivative_mul, derivative_sub, derivative_X, derivative_one]; ring
  have hdw : derivative w = -2 := by
    simp only [w, derivative_sub, derivative_one, derivative_mul, derivative_ofNat, derivative_X]
    ring
  have hd1 : derivative (u ^ k) = -(k : ℚ[X]) * w * u ^ (k - 1) := by
    rw [derivative_pow, hdu]
    cases k with
    | zero => simp
    | succ m => simp; ring
  have hd2 : derivative (derivative (u ^ k)) =
      (k : ℚ[X]) * ((k : ℚ[X]) - 1) * (1 + 4 * u) * u ^ (k - 2) +
      2 * (k : ℚ[X]) * u ^ (k - 1) := by
    rw [hd1]
    cases k with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel]
      cases m with
      | zero =>
        simp only [zero_add, pow_zero, mul_one, Nat.cast_one, sub_self]
        rw [show -(1 : ℚ[X]) * w = -w by ring, derivative_neg, hdw]
        ring
      | succ j =>
        have hsub2 : j + 1 + 1 - 2 = j := by omega
        have hsub1 : j + 1 - 1 = j := by omega
        rw [hsub2, derivative_mul, derivative_mul, derivative_neg, derivative_natCast,
          neg_zero, zero_mul, zero_add, hdw, derivative_pow, hdu, hsub1]
        have hpw : w ^ 2 = 1 + 4 * u := hw2
        have hcast : ((j + 1 + 1 : ℕ) : ℚ[X]) - 1 = ((j + 1 : ℕ) : ℚ[X]) := by push_cast; ring
        have hC : C ((j + 1 : ℕ) : ℚ) = ((j + 1 : ℕ) : ℚ[X]) := map_natCast C (j + 1)
        rw [hcast, hC]
        linear_combination (((j + 1 + 1 : ℕ) : ℚ[X]) * ((j + 1 : ℕ) : ℚ[X]) * u ^ j) * (-hpw)
  have hd3 : derivative (derivative (derivative (u ^ k))) =
      w * (-(k : ℚ[X]) * ((k : ℚ[X]) - 1) * ((k : ℚ[X]) - 2) * (1 + 4 * u) * u ^ (k - 3) -
           6 * (k : ℚ[X]) * ((k : ℚ[X]) - 1) * u ^ (k - 2)) := by
    rw [hd2]
    cases k with
    | zero => simp
    | succ m =>
      cases m with
      | zero =>
        simp only [Nat.cast_one, sub_self, zero_mul, mul_zero, zero_add, mul_one]
        simp [derivative_ofNat]
      | succ j =>
        cases j with
        | zero =>
          have hs2 : 0 + 1 + 1 - 2 = 0 := rfl
          have hs1 : 0 + 1 + 1 - 1 = 1 := rfl
          have htwo : ((0 + 1 + 1 : ℕ) : ℚ[X]) = 2 := by norm_num
          rw [hs2, hs1, htwo]
          simp only [pow_zero, pow_one, mul_one]
          have h4u : derivative (4 * u) = -4 * w := by
            rw [derivative_mul, derivative_ofNat, zero_mul, zero_add, hdu]; ring
          have h14u : derivative (1 + 4 * u) = -4 * w := by
            rw [derivative_add, derivative_one, zero_add, h4u]
          have h21 : derivative ((2 : ℚ[X]) * (2 - 1)) = 0 := by
            rw [show (2 : ℚ[X]) * (2 - 1) = 2 by ring, derivative_ofNat]
          rw [derivative_add, derivative_mul, h21, zero_mul, zero_add, h14u,
            derivative_mul, derivative_mul, derivative_ofNat, zero_mul, zero_add, hdu]
          ring
        | succ r =>
          simp only [show r + 1 + 1 + 1 - 2 = r + 1 by omega,
            show r + 1 + 1 + 1 - 1 = r + 2 by omega,
            show r + 1 + 1 + 1 - 3 = r by omega]
          set K : ℚ[X] := ((r + 1 + 1 + 1 : ℕ) : ℚ[X])
          have hK1 : K - 1 = ((r + 2 : ℕ) : ℚ[X]) := by simp [K]; ring
          have hK2 : K - 2 = ((r + 1 : ℕ) : ℚ[X]) := by simp [K]; ring
          have hdu1 : derivative (1 + 4 * u) = -4 * w := by
            rw [derivative_add, derivative_one, zero_add, derivative_mul, derivative_ofNat,
              zero_mul, zero_add, hdu]; ring
          have hdK : derivative K = 0 := by simp [K]
          have hdK1 : derivative (K * (K - 1)) = 0 := by
            rw [derivative_mul, hdK, derivative_sub, hdK, derivative_one]; simp
          rw [derivative_add, derivative_mul, derivative_mul, hdK1, zero_mul, zero_add, hdu1,
            derivative_pow, hdu, derivative_mul, derivative_mul, derivative_ofNat, hdK,
            derivative_pow, hdu]
          simp only [zero_mul, mul_zero, zero_add, Nat.add_sub_cancel, map_natCast]
          rw [hK1, hK2]
          have hu1 : u ^ (r + 1) = u * u ^ r := by rw [pow_succ']
          have hsub : r + 2 - 1 = r + 1 := by omega
          rw [hsub, hu1]
          ring
  unfold clausenOp
  rw [hXu, hw2, hd3, hd2, hd1]
  have h4 : C ((4 * n * (n + 1) : ℕ) : ℚ) = 4 * C ((n : ℚ) * ((n : ℚ) + 1)) := by
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, map_mul, map_ofNat]
    ring
  have h2 : C ((2 * n * (n + 1) : ℕ) : ℚ) = 2 * C ((n : ℚ) * ((n : ℚ) + 1)) := by
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, map_mul, map_ofNat]
    ring
  rw [h4, h2]
  have hC1 : C ((k : ℚ) ^ 3) = (k : ℚ[X]) ^ 3 := by simp
  have hC2 : C (2 * (2 * (k : ℚ) + 1) * ((n : ℚ) - k) * ((n : ℚ) + k + 1)) =
      2 * (2 * (k : ℚ[X]) + 1) * (C ((n : ℚ) * ((n : ℚ) + 1)) - (k : ℚ[X]) * ((k : ℚ[X]) + 1)) := by
    simp only [map_mul, map_add, map_sub, map_ofNat, map_one, map_natCast]
    ring
  rw [hC1, hC2]
  cases k with
  | zero => simp; ring
  | succ m =>
    cases m with
    | zero =>
      simp only [Nat.reduceSub, Nat.cast_one, pow_zero, pow_one, mul_one, sub_self,
        zero_mul, mul_zero, zero_add]
      ring
    | succ j =>
      cases j with
      | zero =>
        have hs1 : 0 + 1 + 1 - 1 = 1 := rfl
        have hs2 : 0 + 1 + 1 - 2 = 0 := rfl
        rw [hs1, hs2]
        simp only [Nat.cast_add, Nat.cast_one, zero_add, pow_zero, pow_one, mul_one]
        ring
      | succ r =>
        simp only [show r + 1 + 1 + 1 - 1 = r + 2 by omega,
          show r + 1 + 1 + 1 - 2 = r + 1 by omega,
          show r + 1 + 1 + 1 - 3 = r by omega]
        have hu1 : u ^ (r + 1) = u * u ^ r := by rw [pow_succ']
        have hu2 : u ^ (r + 2) = u ^ 2 * u ^ r := by rw [pow_add, mul_comm]
        have hu3 : u ^ (r + 1 + 1 + 1) = u ^ 3 * u ^ r := by
          rw [show r + 1 + 1 + 1 = r + 3 by omega, pow_add, mul_comm]
        rw [hu1, hu2, hu3]
        ring

private lemma clausenOp_Rpoly (n : ℕ) : clausenOp n (Rpoly n) = 0 := by
  have hlin : ∀ (s : Finset ℕ) (f : ℕ → ℚ[X]),
      clausenOp n (∑ k ∈ s, f k) = ∑ k ∈ s, clausenOp n (f k) := by
    intro s f
    unfold clausenOp
    simp only [map_sum, Finset.mul_sum, Finset.sum_add_distrib]
  have hsmul : ∀ (c : ℚ) (p : ℚ[X]), clausenOp n (C c * p) = C c * clausenOp n p := by
    intro c p
    unfold clausenOp
    simp only [derivative_C_mul]
    ring
  unfold Rpoly
  rw [hlin]
  simp_rw [hsmul, clausenOp_pow_u]
  set d : ℕ → ℚ := fun k => ((n.choose k * (n + k).choose k * (2 * k).choose k : ℕ) : ℚ)
  set u : ℚ[X] := X * (X - 1)
  have hpull : ∀ k : ℕ,
      C (d k) * ((1 - 2 * X) * (- C ((k : ℚ) ^ 3) * u ^ (k - 1) +
        C (2 * (2 * (k : ℚ) + 1) * ((n : ℚ) - k) * ((n : ℚ) + k + 1)) * u ^ k)) =
      (1 - 2 * X) * (- C (d k * (k : ℚ) ^ 3) * u ^ (k - 1) +
        C (2 * (2 * (k : ℚ) + 1) * ((n : ℚ) - k) * ((n : ℚ) + k + 1) * d k) * u ^ k) := by
    intro k; simp only [map_mul]; ring
  have hpull_sum :
      ∑ k ∈ range (n + 1),
        C (d k) * ((1 - 2 * X) * (- C ((k : ℚ) ^ 3) * u ^ (k - 1) +
          C (2 * (2 * (k : ℚ) + 1) * ((n : ℚ) - k) * ((n : ℚ) + k + 1)) * u ^ k)) =
      (1 - 2 * X) * ∑ k ∈ range (n + 1),
        (- C (d k * (k : ℚ) ^ 3) * u ^ (k - 1) +
         C (2 * (2 * (k : ℚ) + 1) * ((n : ℚ) - k) * ((n : ℚ) + k + 1) * d k) * u ^ k) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    exact hpull k
  change ∑ k ∈ range (n + 1),
      C (d k) * ((1 - 2 * X) * (- C ((k : ℚ) ^ 3) * u ^ (k - 1) +
        C (2 * (2 * (k : ℚ) + 1) * ((n : ℚ) - k) * ((n : ℚ) + k + 1)) * u ^ k)) = 0
  rw [hpull_sum]
  suffices h0 :
      ∑ k ∈ range (n + 1),
        (- C (d k * (k : ℚ) ^ 3) * u ^ (k - 1) +
         C (2 * (2 * (k : ℚ) + 1) * ((n : ℚ) - k) * ((n : ℚ) + k + 1) * d k) * u ^ k) = 0 by
    rw [h0, mul_zero]
  rw [Finset.sum_add_distrib]
  rw [Finset.sum_range_succ']
  have hfirst : -C (d 0 * ((0 : ℕ) : ℚ) ^ 3) * u ^ (0 - 1) = 0 := by
    norm_num
  rw [hfirst, add_zero]
  rw [Finset.sum_range_succ]
  have hlast : C (2 * (2 * (n : ℚ) + 1) * ((n : ℚ) - n) * ((n : ℚ) + n + 1) * d n) * u ^ n = 0 := by
    rw [sub_self]; simp
  rw [hlast, add_zero]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro k _
  have hrec := clausen_coeff_rec n k
  have hEq : d (k + 1) * ((k + 1 : ℕ) : ℚ) ^ 3 =
      2 * (2 * (k : ℚ) + 1) * ((n : ℚ) - k) * ((n : ℚ) + k + 1) * d k := by
    simp only [d, Nat.cast_add, Nat.cast_one]
    linear_combination hrec
  rw [Nat.add_sub_cancel, hEq]
  ring

private lemma eq_zero_of_clausenOp_eq_zero (n : ℕ) (h : ℚ[X])
    (hode : clausenOp n h = 0) (h0 : h.coeff 0 = 0) : h = 0 := by
  by_contra hne
  have hex : ∃ k, h.coeff k ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (by ext k; simp [hall k])
  let k := Nat.find hex
  have hk_ne : h.coeff k ≠ 0 := Nat.find_spec hex
  have hk_min : ∀ j < k, h.coeff j = 0 := fun j hj => not_not.mp (Nat.find_min hex hj)
  have hk_pos : 1 ≤ k := by
    by_contra hk0
    have : k = 0 := by omega
    rw [this] at hk_ne
    exact hk_ne h0
  have hck := congrArg (fun p : ℚ[X] => p.coeff (k - 1)) hode
  simp only [coeff_zero] at hck
  set m := k - 1
  have hk_eq : k = m + 1 := by omega
  have hmin : ∀ j ≤ m, h.coeff j = 0 := fun j hj => hk_min j (by omega)
  have ht1 : ((X * (1 - X)) ^ 2 * derivative (derivative (derivative h))).coeff m =
      ((m + 1 : ℚ) * (m : ℚ) * ((m : ℚ) - 1)) * h.coeff (m + 1) := by
    have hpoly : (X * (1 - X) : ℚ[X]) ^ 2 = X ^ 2 - C (2 : ℚ) * X ^ 3 + X ^ 4 := by
      simp only [map_ofNat]; ring
    rw [hpoly, add_mul, sub_mul, coeff_add, coeff_sub, mul_assoc, coeff_C_mul,
      coeff_X_pow_mul', coeff_X_pow_mul', coeff_X_pow_mul']
    have h4 : (if 4 ≤ m then (derivative (derivative (derivative h))).coeff (m - 4) else 0) = 0 := by
      split_ifs with hm
      · simp only [coeff_derivative]
        have hz : h.coeff (m - 4 + 1 + 1 + 1) = 0 := hmin _ (by omega)
        simp [hz]
      · rfl
    have h3 : (if 3 ≤ m then (derivative (derivative (derivative h))).coeff (m - 3) else 0) = 0 := by
      split_ifs with hm
      · simp only [coeff_derivative]
        have hz : h.coeff (m - 3 + 1 + 1 + 1) = 0 := hmin _ (by omega)
        simp [hz]
      · rfl
    rw [h4, h3]
    split_ifs with hm2
    · simp only [coeff_derivative]
      have hm_eq : m - 2 + 1 + 1 + 1 = m + 1 := by omega
      have hc1 : ((m - 2 + 1 : ℕ) : ℚ) = (m : ℚ) - 1 := by
        rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub hm2]; ring
      have hc2 : ((m - 2 + 1 + 1 : ℕ) : ℚ) = (m : ℚ) := by
        rw [Nat.cast_add, Nat.cast_one, hc1]; ring
      have hc3 : ((m - 2 + 1 + 1 + 1 : ℕ) : ℚ) = (m : ℚ) + 1 := by
        rw [Nat.cast_add, Nat.cast_one, hc2]
      rw [hm_eq]
      push_cast [Nat.cast_sub hm2]
      ring
    · have hm01 : m = 0 ∨ m = 1 := by omega
      rcases hm01 with hm0 | hm1
      · rw [hm0]; simp
      · rw [hm1]; simp
  have ht2 : (3 * (X * (1 - X)) * (1 - 2 * X) * derivative (derivative h)).coeff m =
      3 * ((m + 1 : ℚ) * (m : ℚ)) * h.coeff (m + 1) := by
    have hpoly : 3 * (X * (1 - X)) * (1 - 2 * X) =
        C (3 : ℚ) * X - C (9 : ℚ) * X ^ 2 + C (6 : ℚ) * X ^ 3 := by
      simp only [map_ofNat]; ring
    rw [hpoly, add_mul, sub_mul, coeff_add, coeff_sub,
      mul_assoc, mul_assoc, mul_assoc, coeff_C_mul, coeff_C_mul, coeff_C_mul,
      coeff_X_mul_any, coeff_X_pow_mul', coeff_X_pow_mul']
    have h3 : (if 3 ≤ m then (derivative (derivative h)).coeff (m - 3) else 0) = 0 := by
      split_ifs with hm
      · simp only [coeff_derivative]
        have hz : h.coeff (m - 3 + 1 + 1) = 0 := hmin _ (by omega)
        simp [hz]
      · rfl
    have h2 : (if 2 ≤ m then (derivative (derivative h)).coeff (m - 2) else 0) = 0 := by
      split_ifs with hm
      · simp only [coeff_derivative]
        have hz : h.coeff (m - 2 + 1 + 1) = 0 := hmin _ (by omega)
        simp [hz]
      · rfl
    rw [h3, h2]
    cases m with
    | zero => simp
    | succ r =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, coeff_derivative,
        Nat.cast_add, Nat.cast_one]
      ring
  have ht3 : (((1 - 2 * X) ^ 2 + C ((4 * n * (n + 1) : ℕ) : ℚ) * (X * (1 - X)) -
      2 * (X * (1 - X))) * derivative h).coeff m =
      (m + 1 : ℚ) * h.coeff (m + 1) := by
    set c1 : ℚ := (4 * n * (n + 1) : ℕ) - 6
    set c2 : ℚ := 6 - (4 * n * (n + 1) : ℕ)
    have hpoly : (1 - 2 * X) ^ 2 + C ((4 * n * (n + 1) : ℕ) : ℚ) * (X * (1 - X)) -
        2 * (X * (1 - X)) = 1 + C c1 * X + C c2 * X ^ 2 := by
      simp only [c1, c2, map_sub, map_ofNat]
      ring
    rw [hpoly, add_mul, add_mul, one_mul, coeff_add, coeff_add, mul_assoc, mul_assoc,
      coeff_C_mul, coeff_C_mul, coeff_X_mul_any, coeff_X_pow_mul']
    have h2 : (if 2 ≤ m then (derivative h).coeff (m - 2) else 0) = 0 := by
      split_ifs with hm
      · simp only [coeff_derivative]
        have hz : h.coeff (m - 2 + 1) = 0 := hmin _ (by omega)
        simp [hz]
      · rfl
    have h1 : (if m = 0 then 0 else (derivative h).coeff (m - 1)) = 0 := by
      split_ifs with hm
      · rfl
      · simp only [coeff_derivative]
        have hz : h.coeff (m - 1 + 1) = 0 := hmin _ (by omega)
        simp [hz]
    rw [h2, h1]
    simp only [coeff_derivative, mul_zero, add_zero]
    ring
  have ht4 : (C ((2 * n * (n + 1) : ℕ) : ℚ) * (1 - 2 * X) * h).coeff m = 0 := by
    rw [mul_assoc, coeff_C_mul, sub_mul, one_mul, coeff_sub,
      show (2 * X : ℚ[X]) * h = C (2 : ℚ) * (X * h) by simp only [map_ofNat]; ring,
      coeff_C_mul, coeff_X_mul_any]
    have hzm : h.coeff m = 0 := hmin m (le_refl m)
    rw [hzm]
    by_cases hm0 : m = 0
    · simp [hm0]
    · have hzr : h.coeff (m - 1) = 0 := hmin (m - 1) (by omega)
      simp [hm0, hzr]
  unfold clausenOp at hck
  simp only [coeff_add] at hck
  rw [ht1, ht2, ht3, ht4] at hck
  have hfac : ((m + 1 : ℚ) ^ 3) * h.coeff (m + 1) = 0 := by linarith
  have hm_pos : ((m + 1 : ℚ) ^ 3) ≠ 0 := by positivity
  have hzero : h.coeff (m + 1) = 0 := (mul_eq_zero.mp hfac).resolve_left hm_pos
  rw [← hk_eq] at hzero
  exact hk_ne hzero

lemma clausen_poly_rat (n : ℕ) : (Lpoly n) ^ 2 = Rpoly n := by
  have hsub : clausenOp n ((Lpoly n) ^ 2 - Rpoly n) = 0 := by
    have hlin : ∀ p q : ℚ[X], clausenOp n (p - q) = clausenOp n p - clausenOp n q := by
      intro p q; unfold clausenOp; simp only [map_sub]; ring
    rw [hlin, clausenOp_sq n (Lpoly n) (Lpoly_ode n), clausenOp_Rpoly n, sub_self]
  have h0 : ((Lpoly n) ^ 2 - Rpoly n).coeff 0 = 0 := by
    rw [coeff_sub, sq, Polynomial.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
    have hL0 : (Lpoly n).coeff 0 = 1 := by
      rw [coeff_Lpoly]; simp
    have hR0 : (Rpoly n).coeff 0 = 1 := by
      unfold Rpoly
      have hsum : (∑ k ∈ range (n + 1),
          C ((n.choose k * (n + k).choose k * (2 * k).choose k : ℕ) : ℚ) *
            (X * (X - 1)) ^ k).coeff 0 =
          ∑ k ∈ range (n + 1), (C ((n.choose k * (n + k).choose k * (2 * k).choose k : ℕ) : ℚ) *
            (X * (X - 1)) ^ k).coeff 0 := by
        induction range (n + 1) using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih => simp [Finset.sum_insert ha]
      rw [hsum, Finset.sum_range_succ']
      simp only [Nat.choose_zero_right, add_zero, mul_zero, mul_one, Nat.cast_one, map_one,
        pow_zero, coeff_one, ↓reduceIte]
      suffices hrest :
          ∑ k ∈ range n, (C ((n.choose (k + 1) * (n + (k + 1)).choose (k + 1) *
            (2 * (k + 1)).choose (k + 1) : ℕ) : ℚ) * (X * (X - 1)) ^ (k + 1)).coeff 0 = 0 by
        rw [hrest, zero_add]
      apply Finset.sum_eq_zero
      intro k _
      rw [coeff_C_mul, mul_pow, pow_succ', mul_assoc X, coeff_X_mul_zero, mul_zero]
    rw [hL0, hR0]; ring
  exact sub_eq_zero.mp (eq_zero_of_clausenOp_eq_zero n _ hsub h0)

noncomputable def LpolyZ (n : ℕ) : ℤ[X] :=
  ∑ k ∈ range (n + 1), C ((n.choose k * (n + k).choose k : ℕ) : ℤ) * (-X) ^ k

noncomputable def RpolyZ (n : ℕ) : ℤ[X] :=
  ∑ k ∈ range (n + 1),
    C ((n.choose k * (n + k).choose k * (2 * k).choose k : ℕ) : ℤ) * (X * (X - 1)) ^ k

lemma clausen_poly_int (n : ℕ) : (LpolyZ n) ^ 2 = RpolyZ n := by
  apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
  have hL : (LpolyZ n).map (Int.castRingHom ℚ) = Lpoly n := by
    simp [LpolyZ, Lpoly, Polynomial.map_sum]
  have hR : (RpolyZ n).map (Int.castRingHom ℚ) = Rpoly n := by
    simp [RpolyZ, Rpoly, Polynomial.map_sum]
  rw [Polynomial.map_pow, hL, hR]
  exact clausen_poly_rat n

def Leval {R : Type*} [CommRing R] (n : ℕ) (x : R) : R :=
  ∑ k ∈ range (n + 1), ((n.choose k * (n + k).choose k : ℕ) : R) * (-x) ^ k

lemma clausen_eval {R : Type*} [CommRing R] (n : ℕ) (x : R) :
    (Leval n x) ^ 2 =
      ∑ k ∈ range (n + 1),
        ((n.choose k * (n + k).choose k * (2 * k).choose k : ℕ) : R) * (x * (x - 1)) ^ k := by
  have h := congrArg (Polynomial.eval₂RingHom (Int.castRingHom R) x) (clausen_poly_int n)
  simpa [Leval, LpolyZ, RpolyZ, map_pow, map_sum, map_mul, map_neg, map_sub, map_one] using h

end A079727C4

namespace A079727C4

open Finset Polynomial

private lemma neg_seven_pow_half {p : ℕ} (hp : p.Prime)
    (hp7 : p % 7 = 3 ∨ p % 7 = 5 ∨ p % 7 = 6) :
    ((-7 : ZMod p)) ^ ((p - 1) / 2) = -1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by intro h; subst h; omega
  have hp7ne : p ≠ 7 := by intro h; subst h; omega
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  have hdiv : p / 2 = (p - 1) / 2 := by omega
  have heul : (legendreSym p (-7) : ZMod p) = ((-7 : ℤ) : ZMod p) ^ (p / 2) :=
    legendreSym.eq_pow p (-7)
  rw [← hdiv, show (-7 : ZMod p) = ((-7 : ℤ) : ZMod p) by norm_num, ← heul]
  have hleg : legendreSym p (-7) = -1 := by
    have h7p : Fact (Nat.Prime 7) := ⟨by decide⟩
    have hmul : legendreSym p (-7) = legendreSym p (-1) * legendreSym p 7 := by
      rw [show (-7 : ℤ) = (-1 : ℤ) * 7 by norm_num, legendreSym.mul]
    have hqr := legendreSym.quadratic_reciprocity hp2 (by decide : (7 : ℕ) ≠ 2)
    have h7div : (7 : ℕ) / 2 = 3 := rfl
    have hneg1 : legendreSym p (-1) = (-1 : ℤ) ^ (p / 2) := by
      rw [legendreSym.at_neg_one hp2, ZMod.χ₄_nat_eq_if_mod_four]
      have : p % 4 = 1 ∨ p % 4 = 3 := by omega
      rcases this with h1 | h3
      · have hev : Even (p / 2) := ⟨p / 4, by omega⟩
        simp [hodd, h1, hev.neg_one_pow]
      · have hodd' : Odd (p / 2) := ⟨p / 4, by omega⟩
        simp [hodd, h3, hodd'.neg_one_pow]
    have hpow : (-1 : ℤ) ^ (p / 2 * (7 / 2)) = (-1 : ℤ) ^ (p / 2) := by
      rw [h7div, mul_comm, pow_mul]
      norm_num
    have hqr' : legendreSym 7 (p : ℤ) * legendreSym p (7 : ℤ) = legendreSym p (-1) := by
      have hqr'' := hqr hp7ne
      change legendreSym 7 (p : ℤ) * legendreSym p (7 : ℤ) = (-1 : ℤ) ^ (p / 2 * (7 / 2)) at hqr''
      rw [hqr'', hpow, ← hneg1]
    have hsq7 : legendreSym p (7 : ℤ) * legendreSym p (7 : ℤ) = 1 := by
      have h7ne0 : ((7 : ℤ) : ZMod p) ≠ 0 := by
        rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
        intro hdiv
        have hnat : p ∣ 7 := Int.ofNat_dvd.mp hdiv
        exact hp7ne ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7)).mp hnat)
      rcases legendreSym.eq_one_or_neg_one p h7ne0 with h1 | hm1
      · rw [h1]; ring
      · rw [hm1]; ring
    have hleg_eq : legendreSym p (-7) = legendreSym 7 (p : ℤ) := by
      calc legendreSym p (-7)
          = legendreSym p (-1) * legendreSym p (7 : ℤ) := hmul
        _ = (legendreSym 7 (p : ℤ) * legendreSym p (7 : ℤ)) * legendreSym p (7 : ℤ) := by
            rw [← hqr']
        _ = legendreSym 7 (p : ℤ) * (legendreSym p (7 : ℤ) * legendreSym p (7 : ℤ)) := by ring
        _ = legendreSym 7 (p : ℤ) := by rw [hsq7, mul_one]
    rw [hleg_eq, legendreSym.mod 7 (p : ℤ)]
    have hmod2 : (p : ℤ) % (7 : ℕ) = ((p % 7 : ℕ) : ℤ) := by omega
    rw [hmod2]
    rcases hp7 with h3 | h5 | h6
    · rw [h3]; exact (by decide : @legendreSym 7 ⟨by decide⟩ 3 = -1)
    · rw [h5]; exact (by decide : @legendreSym 7 ⟨by decide⟩ 5 = -1)
    · rw [h6]; exact (by decide : @legendreSym 7 ⟨by decide⟩ 6 = -1)
  rw [hleg]
  simp

private lemma X_pow_dvd_pow_sub_const_charP {R : Type*} [CommRing R] {p : ℕ}
    (hp : p.Prime) [CharP R p] (f : R[X]) :
    X ^ p ∣ f ^ p - C (f.coeff 0 ^ p) := by
  have : Fact p.Prime := ⟨hp⟩
  set c : R := f.coeff 0
  have hf : f = C c + X * f.divX := by
    have h := (Polynomial.X_mul_divX_add f).symm
    rw [add_comm] at h
    exact h
  have h1 : f ^ p - C (c ^ p) = (X * f.divX) ^ p := by
    conv_lhs => rw [hf]
    rw [add_pow_char, ← map_pow, add_sub_cancel_left]
  rw [h1, mul_pow]
  exact dvd_mul_right (X ^ p) (f.divX ^ p)

private lemma coeff_eq_of_X_pow_dvd_sub {R : Type*} [CommRing R] {p k : ℕ}
    (hk : k < p) {A B : R[X]} (h : X ^ p ∣ A - B) : A.coeff k = B.coeff k := by
  rcases h with ⟨q, hq⟩
  have h1 : (A - B).coeff k = (X ^ p * q).coeff k := congrArg (fun r => r.coeff k) hq
  rw [coeff_sub, coeff_X_pow_mul'] at h1
  have hnot : ¬ p ≤ k := by omega
  simp only [hnot, ↓reduceIte] at h1
  exact sub_eq_zero.mp h1

private lemma coeff_pred_mul_deriv_eq_zero {R : Type*} [CommRing R] {p : ℕ}
    (hp : p.Prime) [CharP R p] (f : R[X]) {k : ℕ} (_hk : 2 * k + 1 < p) :
    ((2 * k + 1 : ℕ) : R) * (f ^ (2 * k) * derivative f).coeff (p - 1) = 0 := by
  have hd : derivative (f ^ (2 * k + 1)) =
      C ((2 * k + 1 : ℕ) : R) * (f ^ (2 * k) * derivative f) := by
    rw [derivative_pow]
    simp only [Nat.add_sub_cancel, map_natCast]
    ring
  have h1 := congrArg (fun q : R[X] => q.coeff (p - 1)) hd
  rw [coeff_derivative, coeff_C_mul] at h1
  have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.one_le
  rw [hp1] at h1
  have hchar : (p : R) = 0 := CharP.cast_eq_zero R p
  have hcast : ((p - 1 : ℕ) : R) + 1 = (p : R) := by
    have h : ((p - 1 + 1 : ℕ) : R) = (p : R) := congrArg Nat.cast hp1
    simpa [Nat.cast_add, Nat.cast_one] using h
  rw [hcast, hchar, mul_zero] at h1
  exact h1.symm

private lemma choose_add_eq_neg_one_pow_choose_zmod {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    let m := (p - 1) / 2
    ∀ k ≤ m, (((m + k).choose k : ℕ) : ZMod p) = (-1 : ZMod p) ^ k * (m.choose k : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  intro m k hk
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  have h2m : 2 * m + 1 = p := by omega
  induction k with
  | zero => simp
  | succ j ih =>
    have hj : j ≤ m := by omega
    have hj_lt : j + 1 < p := by omega
    have hunit : ((j + 1 : ℕ) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos j) hj_lt
    apply mul_left_cancel₀ hunit
    have h1 : (j + 1 : ℕ) * (m + (j + 1)).choose (j + 1) = (m + j + 1) * (m + j).choose j := by
      have h := Nat.add_one_mul_choose_eq (m + j) j
      rw [show m + (j + 1) = m + j + 1 by omega]
      linarith
    have h2 : (j + 1 : ℕ) * m.choose (j + 1) = (m - j) * m.choose j := by
      have h := Nat.choose_succ_right_eq m j
      linarith
    have h1z : ((j + 1 : ℕ) : ZMod p) * (((m + (j + 1)).choose (j + 1) : ℕ) : ZMod p) =
        ((m + j + 1 : ℕ) : ZMod p) * (((m + j).choose j : ℕ) : ZMod p) := by
      simpa only [Nat.cast_mul] using congrArg (Nat.cast (R := ZMod p)) h1
    have h2z : ((j + 1 : ℕ) : ZMod p) * ((m.choose (j + 1) : ℕ) : ZMod p) =
        ((m - j : ℕ) : ZMod p) * ((m.choose j : ℕ) : ZMod p) := by
      simpa only [Nat.cast_mul] using congrArg (Nat.cast (R := ZMod p)) h2
    have hsum : ((m + j + 1 : ℕ) : ZMod p) + ((m - j : ℕ) : ZMod p) = 0 := by
      have hnat : (m + j + 1) + (m - j) = p := by omega
      have hcast : (((m + j + 1) + (m - j) : ℕ) : ZMod p) = (p : ZMod p) := congrArg Nat.cast hnat
      simpa [Nat.cast_add, ZMod.natCast_self] using hcast
    have hneg : ((m + j + 1 : ℕ) : ZMod p) = -((m - j : ℕ) : ZMod p) := eq_neg_of_add_eq_zero_left hsum
    calc ((j + 1 : ℕ) : ZMod p) * (((m + (j + 1)).choose (j + 1) : ℕ) : ZMod p)
        = ((m + j + 1 : ℕ) : ZMod p) * (((m + j).choose j : ℕ) : ZMod p) := h1z
      _ = -((m - j : ℕ) : ZMod p) * ((-1 : ZMod p) ^ j * (m.choose j : ZMod p)) := by
          rw [hneg, ih hj]
      _ = (-1 : ZMod p) ^ (j + 1) * (((m - j : ℕ) : ZMod p) * (m.choose j : ZMod p)) := by
          rw [pow_succ]; ring
      _ = (-1 : ZMod p) ^ (j + 1) * (((j + 1 : ℕ) : ZMod p) * (m.choose (j + 1) : ZMod p)) := by
          rw [← h2z]
      _ = ((j + 1 : ℕ) : ZMod p) * ((-1 : ZMod p) ^ (j + 1) * (m.choose (j + 1) : ZMod p)) := by
          ring

lemma Leval_half_eq_zero_mod_p {p : ℕ} (hp : p.Prime)
    (hp7 : p % 7 = 3 ∨ p % 7 = 5 ∨ p % 7 = 6) :
    FpOmega.ofZOmega p (Leval ((p - 1) / 2) ZOmega.x0) = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by intro h; subst h; omega
  have hp7ne : p ≠ 7 := by intro h; subst h; omega
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  set m : ℕ := (p - 1) / 2
  have h2m : 2 * m + 1 = p := by omega
  have h2m' : 2 * m = p - 1 := by omega
  let ω : FpOmega p := ⟨0, 1⟩
  let s : FpOmega p := ⟨-2, 1⟩
  let a : FpOmega p := ⟨-1, 1⟩
  let x0p : FpOmega p := FpOmega.ofZOmega p ZOmega.x0
  have hx0p_eq : x0p = ⟨2, -3⟩ := by
    apply FpOmega.ext <;> simp [x0p, FpOmega.ofZOmega, ZOmega.x0]
  have hs2 : s ^ 2 = x0p := by
    rw [sq, hx0p_eq]; apply FpOmega.ext <;> simp [s] <;> ring
  have ha_eq_s : a = s + 1 := by
    apply FpOmega.ext <;> simp [a, s]; ring
  have ha2 : a ^ 2 = 1 + 2 * s + x0p := by
    rw [ha_eq_s, ← hs2]; ring
  have hx0a2 : x0p * a ^ 2 = 4 * s := by
    rw [hx0p_eq, sq]; apply FpOmega.ext <;> simp [a, s] <;> ring
  have ha_mul : a * (-ω) = (2 : FpOmega p) := by
    apply FpOmega.ext <;> simp [a, ω]
  have h2w_sq : (2 * ω - 1) ^ 2 = ((-7 : ℤ) : FpOmega p) := by
    rw [sq]; apply FpOmega.ext <;> simp [ω] <;> ring
  have h2w_pow : (2 * ω - 1) ^ p = -(2 * ω - 1) := by
    have hsplit : (2 * ω - 1) ^ p = (2 * ω - 1) * ((2 * ω - 1) ^ 2) ^ m := by
      rw [← pow_mul, ← pow_succ', show 2 * m + 1 = p by omega]
    rw [hsplit, h2w_sq]
    have hcast_pow : (((-7 : ℤ) : FpOmega p)) ^ m = (-1 : FpOmega p) := by
      have hz := neg_seven_pow_half hp hp7
      have hre : (((-7 : ℤ) : FpOmega p) ^ m).re = (-1 : ZMod p) := by
        have hhom : ∀ k : ℕ, (((-7 : ℤ) : FpOmega p) ^ k) = ⟨((-7 : ZMod p) ^ k), 0⟩ := by
          intro k
          induction k with
          | zero => apply FpOmega.ext <;> simp
          | succ j ih =>
            rw [pow_succ, ih]
            apply FpOmega.ext <;> simp [pow_succ]
        rw [hhom m]; simpa [m] using hz
      have him : (((-7 : ℤ) : FpOmega p) ^ m).im = 0 := by
        have hhom : ∀ k : ℕ, (((-7 : ℤ) : FpOmega p) ^ k) = ⟨((-7 : ZMod p) ^ k), 0⟩ := by
          intro k
          induction k with
          | zero => apply FpOmega.ext <;> simp
          | succ j ih =>
            rw [pow_succ, ih]
            apply FpOmega.ext <;> simp [pow_succ]
        rw [hhom m]
      apply FpOmega.ext
      · simpa using hre
      · simpa using him
    rw [hcast_pow]; ring
  have h2_unit : (2 : ZMod p) ≠ 0 := by
    rw [Ne, ← Nat.cast_ofNat, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by norm_num) (by omega)
  have h7_unit : (7 : ZMod p) ≠ 0 := by
    rw [Ne, ← Nat.cast_ofNat, ZMod.natCast_eq_zero_iff]
    intro hdiv
    exact hp7ne ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7)).mp hdiv)
  have h2_cancel : ∀ z : FpOmega p, (2 : FpOmega p) * z = 0 → z = 0 := by
    intro z hz
    have hre : (2 : ZMod p) * z.re = 0 := by
      simpa using congrArg FpOmega.re hz
    have him : (2 : ZMod p) * z.im = 0 := by
      simpa using congrArg FpOmega.im hz
    apply FpOmega.ext
    · exact (mul_eq_zero.mp hre).resolve_left h2_unit
    · exact (mul_eq_zero.mp him).resolve_left h2_unit
  have h7_cancel : ∀ z : FpOmega p, ((-7 : ℤ) : FpOmega p) * z = 0 → z = 0 := by
    intro z hz
    have hneg7 : (-7 : ZMod p) ≠ 0 := neg_ne_zero.mpr h7_unit
    have hre : (-7 : ZMod p) * z.re = 0 := by
      simpa using congrArg FpOmega.re hz
    have him : (-7 : ZMod p) * z.im = 0 := by
      simpa using congrArg FpOmega.im hz
    apply FpOmega.ext
    · exact (mul_eq_zero.mp hre).resolve_left hneg7
    · exact (mul_eq_zero.mp him).resolve_left hneg7
  have hwp : ω ^ p = 1 - ω := by
    have h2p : (2 : FpOmega p) ^ p = 2 := by
      have hz2 : (2 : ZMod p) ^ p = 2 := ZMod.pow_card (2 : ZMod p)
      have hhom : ∀ k : ℕ, ((2 : FpOmega p) ^ k) = ⟨((2 : ZMod p) ^ k), 0⟩ := by
        intro k
        induction k with
        | zero => apply FpOmega.ext <;> simp
        | succ j ih => rw [pow_succ, ih]; apply FpOmega.ext <;> simp [pow_succ]
      rw [hhom p, hz2]; apply FpOmega.ext <;> simp
    have hlin : (2 * ω - 1) ^ p = 2 * ω ^ p - 1 := by
      rw [sub_pow_char, mul_pow, h2p, one_pow]
    have heq : 2 * ω ^ p - 1 = -(2 * ω - 1) := hlin.symm.trans h2w_pow
    have h2eq : (2 : FpOmega p) * (ω ^ p - (1 - ω)) = 0 := by linear_combination heq
    exact sub_eq_zero.mp (h2_cancel _ h2eq)
  have hap : a ^ p = -ω := by
    have ha_eq : a = ω - 1 := by apply FpOmega.ext <;> simp [a, ω]
    rw [ha_eq, sub_pow_char, hwp, one_pow]; ring
  have ha_factor_cancel : ∀ z : FpOmega p, a ^ p * (a ^ (p - 1) - 1) * z = 0 → z = 0 := by
    intro z hz
    have ha_cancel : ∀ y : FpOmega p, a * y = 0 → y = 0 := by
      intro y hy
      apply h2_cancel
      calc (2 : FpOmega p) * y = (a * (-ω)) * y := by rw [ha_mul]
        _ = (-ω) * (a * y) := by ring
        _ = 0 := by rw [hy, mul_zero]
    have ha_pow_cancel : ∀ k (y : FpOmega p), a ^ k * y = 0 → y = 0 := by
      intro k
      induction k with
      | zero => intro y hy; simpa using hy
      | succ j ih =>
        intro y hy
        apply ih
        apply ha_cancel
        rw [← mul_assoc, ← pow_succ']
        exact hy
    have hrew : a ^ (p - 1) * ((a ^ p - a) * z) = 0 := by
      have hpp : a ^ (p - 1) * a = a ^ p := by
        rw [← pow_succ, Nat.sub_add_cancel hp.one_le]
      calc a ^ (p - 1) * ((a ^ p - a) * z)
          = (a ^ (p - 1) * a ^ p - a ^ (p - 1) * a) * z := by ring
        _ = (a ^ (p - 1) * a ^ p - a ^ p) * z := by rw [hpp]
        _ = a ^ p * (a ^ (p - 1) - 1) * z := by ring
        _ = 0 := hz
    have h1 : (a ^ p - a) * z = 0 := ha_pow_cancel (p - 1) _ hrew
    have hdiff : a ^ p - a = -(2 * ω - 1) := by
      rw [hap]; apply FpOmega.ext <;> simp [a, ω]; ring
    rw [hdiff] at h1
    apply h7_cancel
    calc ((-7 : ℤ) : FpOmega p) * z = (2 * ω - 1) ^ 2 * z := by rw [h2w_sq]
      _ = (-(2 * ω - 1)) * (-(2 * ω - 1) * z) := by ring
      _ = 0 := by rw [h1, mul_zero]
  let Q : (FpOmega p)[X] := 1 + C s * X ^ 2
  let Qinv : (FpOmega p)[X] := ∑ j ∈ range p, (-C s * X ^ 2) ^ j
  let v : (FpOmega p)[X] := C a * X * Qinv
  have hQ_Qinv : Q * Qinv = 1 - (-C s * X ^ 2) ^ p := by
    have hgeom := geom_sum_mul (-C s * X ^ 2) p
    have hsub : (-C s * X ^ 2 : (FpOmega p)[X]) - 1 = -Q := by simp only [Q]; ring
    rw [hsub] at hgeom
    linear_combination -hgeom
  have hXp_Q : X ^ p ∣ Q * Qinv - 1 := by
    rw [hQ_Qinv]
    refine ⟨-((-C s) ^ p * X ^ p), ?_⟩
    rw [mul_pow, ← pow_mul, show 2 * p = p + p by omega, pow_add]
    ring
  have hdQ_Qinv : derivative (Q * Qinv) = 0 := by
    rw [hQ_Qinv, derivative_sub, derivative_one, zero_sub, derivative_pow]
    simp
  have hdQ : derivative Q = 2 * C s * X := by
    simp only [Q, derivative_add, derivative_one, zero_add, derivative_mul, derivative_C, zero_mul,
      derivative_pow, derivative_X, mul_one, Nat.cast_ofNat, map_ofNat]
    ring
  have hQ2_dv : Q ^ 2 * derivative v = C a * (Q * Qinv) * (1 - C s * X ^ 2) := by
    have hprod : derivative Q * Qinv + Q * derivative Qinv = 0 := by
      simpa [derivative_mul] using hdQ_Qinv
    have hQdv : Q * derivative Qinv = -(derivative Q * Qinv) := eq_neg_of_add_eq_zero_right hprod
    have hdv : derivative v = C a * Qinv + C a * X * derivative Qinv := by
      simp only [v, derivative_mul, derivative_C, zero_mul, zero_add, derivative_X, mul_one]
    calc Q ^ 2 * derivative v
        = C a * Q * (Q * Qinv) + C a * X * Q * (Q * derivative Qinv) := by rw [hdv]; ring
      _ = C a * Q * (Q * Qinv) + C a * X * Q * (-(derivative Q * Qinv)) := by rw [hQdv]
      _ = C a * (Q * Qinv) * (Q - X * derivative Q) := by ring
      _ = C a * (Q * Qinv) * (1 - C s * X ^ 2) := by rw [hdQ]; simp only [Q]; ring
  let G : (FpOmega p)[X] → (FpOmega p)[X] := fun T => (1 - T) * (1 - C x0p * T)
  have hlanden1 : Q ^ 2 - (C a * X) ^ 2 = G (X ^ 2) := by
    simp only [Q, G]
    have ha2C : (C a : (FpOmega p)[X]) ^ 2 = 1 + 2 * C s + C x0p := by
      rw [← map_pow, ha2, map_add, map_add, map_one, map_mul, map_ofNat]
    have hs2C : (C s : (FpOmega p)[X]) ^ 2 = C x0p := by rw [← map_pow, hs2]
    linear_combination (-X ^ 2) * ha2C + X ^ 4 * hs2C
  have hlanden2 : Q ^ 2 - C x0p * (C a * X) ^ 2 = (1 - C s * X ^ 2) ^ 2 := by
    simp only [Q]
    have hx0a2C : C x0p * (C a : (FpOmega p)[X]) ^ 2 = 4 * C s := by
      rw [← map_pow, ← map_mul, hx0a2, map_mul, map_ofNat]
    linear_combination (-X ^ 2) * hx0a2C
  have hXp_landen : X ^ p ∣ C a ^ 2 * G (v ^ 2) - (derivative v) ^ 2 * G (X ^ 2) := by
    have h1 : Q ^ 4 * G (v ^ 2) =
        (Q ^ 2 - (C a * X) ^ 2 * (Q * Qinv) ^ 2) *
        (Q ^ 2 - C x0p * (C a * X) ^ 2 * (Q * Qinv) ^ 2) := by
      simp only [G, v]; ring
    have h2 : Q ^ 4 * (derivative v) ^ 2 = C a ^ 2 * (Q * Qinv) ^ 2 * (1 - C s * X ^ 2) ^ 2 := by
      calc Q ^ 4 * (derivative v) ^ 2 = (Q ^ 2 * derivative v) ^ 2 := by ring
        _ = (C a * (Q * Qinv) * (1 - C s * X ^ 2)) ^ 2 := by rw [hQ2_dv]
        _ = C a ^ 2 * (Q * Qinv) ^ 2 * (1 - C s * X ^ 2) ^ 2 := by ring
    have h3 : (Q * Qinv) ^ 2 - 1 = (Q * Qinv - 1) * (Q * Qinv + 1) := by ring
    have hXp_sq : X ^ p ∣ (Q * Qinv) ^ 2 - 1 := by
      rw [h3]; exact dvd_mul_of_dvd_left hXp_Q _
    rcases hXp_sq with ⟨u2, hu2⟩
    have hQQ2 : (Q * Qinv) ^ 2 = 1 + X ^ p * u2 := eq_add_of_sub_eq' hu2
    have hQ4_dvd : X ^ p ∣ Q ^ 4 * (C a ^ 2 * G (v ^ 2) - (derivative v) ^ 2 * G (X ^ 2)) := by
      rw [mul_sub, mul_left_comm (Q ^ 4) (C a ^ 2), h1, ← mul_assoc (Q ^ 4), h2, hQQ2]
      have hzero : C a ^ 2 * ((Q ^ 2 - (C a * X) ^ 2) * (Q ^ 2 - C x0p * (C a * X) ^ 2)) -
          C a ^ 2 * (1 - C s * X ^ 2) ^ 2 * G (X ^ 2) = 0 := by
        rw [hlanden1, hlanden2]; ring
      refine ⟨C a ^ 2 * (-(C a * X) ^ 2 * u2 * (Q ^ 2 - C x0p * (C a * X) ^ 2) -
        (Q ^ 2 - (C a * X) ^ 2) * (C x0p * (C a * X) ^ 2 * u2) +
        (C a * X) ^ 2 * u2 * (C x0p * (C a * X) ^ 2 * u2 * X ^ p) -
        u2 * (1 - C s * X ^ 2) ^ 2 * G (X ^ 2)), ?_⟩
      linear_combination hzero
    have hQQ4 : X ^ p ∣ (Q * Qinv) ^ 4 - 1 := by
      have : (Q * Qinv) ^ 4 - 1 = ((Q * Qinv) ^ 2 - 1) * ((Q * Qinv) ^ 2 + 1) := by ring
      rw [this]; exact dvd_mul_of_dvd_left (⟨u2, hu2⟩) _
    set D := C a ^ 2 * G (v ^ 2) - (derivative v) ^ 2 * G (X ^ 2)
    have hdecomp : D = Qinv ^ 4 * (Q ^ 4 * D) - ((Q * Qinv) ^ 4 - 1) * D := by ring
    rw [hdecomp]
    exact dvd_sub (dvd_mul_of_dvd_right hQ4_dvd _) (dvd_mul_of_dvd_left hQQ4 _)
  have hXp_pow : X ^ p ∣
      C a ^ (p - 1) * derivative v * G (v ^ 2) ^ m -
      (derivative v) ^ p * G (X ^ 2) ^ m := by
    have hpow_dvd : X ^ p ∣ (C a ^ 2 * G (v ^ 2)) ^ m - ((derivative v) ^ 2 * G (X ^ 2)) ^ m :=
      dvd_trans hXp_landen (sub_dvd_pow_sub_pow _ _ m)
    have hmul := dvd_mul_of_dvd_right hpow_dvd (derivative v)
    have heq : C a ^ (p - 1) * derivative v * G (v ^ 2) ^ m -
        (derivative v) ^ p * G (X ^ 2) ^ m =
        derivative v * ((C a ^ 2 * G (v ^ 2)) ^ m - ((derivative v) ^ 2 * G (X ^ 2)) ^ m) := by
      rw [mul_pow (C a ^ 2), mul_pow (derivative v ^ 2), ← pow_mul (C a), ← pow_mul (derivative v), h2m']
      have hdp : derivative v * (derivative v) ^ (p - 1) = (derivative v) ^ p := by
        rw [← pow_succ', Nat.sub_add_cancel hp.one_le]
      linear_combination G (X ^ 2) ^ m * hdp
    rw [heq]
    exact hmul
  have hcoeff_eq := coeff_eq_of_X_pow_dvd_sub (Nat.sub_lt hp.pos Nat.one_pos) hXp_pow
  have hdv0 : (derivative v).coeff 0 = a := by
    have hQ0 : Q.coeff 0 = 1 := by simp [Q]
    have hQinv0 : Qinv.coeff 0 = 1 := by
      simp only [Qinv]
      have hsum : (∑ j ∈ range p, (-C s * X ^ 2) ^ j).coeff 0 =
          ∑ j ∈ range p, ((-C s * X ^ 2) ^ j).coeff 0 := by
        induction range p using Finset.induction_on with
        | empty => simp
        | @insert b t hb _ => simp [Finset.sum_insert hb]
      rw [hsum]
      obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, (Nat.sub_add_cancel hp.one_le).symm⟩
      have hrange : range p = range (q + 1) := congrArg range hq
      rw [hrange, Finset.sum_range_succ']
      simp only [pow_zero, coeff_one, ↓reduceIte]
      have hz : ∑ j ∈ range q, ((-C s * X ^ 2) ^ (j + 1)).coeff 0 = 0 := by
        apply Finset.sum_eq_zero; intro j _
        rw [mul_pow, pow_succ' (X ^ 2), mul_comm ((-C s) ^ (j + 1)), mul_assoc,
          show (X ^ 2 : (FpOmega p)[X]) = X * X by ring, mul_assoc X, coeff_X_mul_zero]
      rw [hz, zero_add]
    have hdv_eq : derivative v = C a * Qinv + C a * X * derivative Qinv := by
      simp only [v, derivative_mul, derivative_C, zero_mul, zero_add, derivative_X, mul_one]
    rw [hdv_eq, coeff_add, coeff_C_mul, hQinv0, mul_one, mul_assoc, coeff_C_mul, coeff_X_mul_zero,
      mul_zero, add_zero]
  have hRHS : ((derivative v) ^ p * G (X ^ 2) ^ m).coeff (p - 1) =
      a ^ p * (G (X ^ 2) ^ m).coeff (p - 1) := by
    have hd := X_pow_dvd_pow_sub_const_charP hp (derivative v)
    rw [hdv0] at hd
    have hdm := dvd_mul_of_dvd_left hd (G (X ^ 2) ^ m)
    have hsub : (derivative v) ^ p * G (X ^ 2) ^ m - C (a ^ p) * G (X ^ 2) ^ m =
        ((derivative v) ^ p - C (a ^ p)) * G (X ^ 2) ^ m := by ring
    rw [← hsub] at hdm
    rw [coeff_eq_of_X_pow_dvd_sub (Nat.sub_lt hp.pos Nat.one_pos) hdm, coeff_C_mul]
  set P : (FpOmega p)[X] := G X ^ m
  have hP_deg : P.natDegree < p := by
    have hGdeg : (G X).natDegree ≤ 2 := by
      have h1X : ((1 : (FpOmega p)[X]) - X).natDegree ≤ 1 := by
        refine (natDegree_sub_le (1 : (FpOmega p)[X]) X).trans ?_
        rw [natDegree_one]
        exact max_le (Nat.zero_le 1) (natDegree_X_le (R := FpOmega p))
      have h2X : ((1 : (FpOmega p)[X]) - C x0p * X).natDegree ≤ 1 := by
        refine (natDegree_sub_le (1 : (FpOmega p)[X]) (C x0p * X)).trans ?_
        rw [natDegree_one]
        refine max_le (Nat.zero_le 1) ?_
        calc (C x0p * X).natDegree ≤ (C x0p).natDegree + (X : (FpOmega p)[X]).natDegree := natDegree_mul_le
          _ ≤ 0 + 1 := Nat.add_le_add (natDegree_C x0p).le (natDegree_X_le (R := FpOmega p))
      calc (G X).natDegree ≤ ((1 : (FpOmega p)[X]) - X).natDegree +
            ((1 : (FpOmega p)[X]) - C x0p * X).natDegree := natDegree_mul_le
        _ ≤ 1 + 1 := Nat.add_le_add h1X h2X
        _ = 2 := rfl
    calc P.natDegree ≤ m * (G X).natDegree := natDegree_pow_le
      _ ≤ m * 2 := Nat.mul_le_mul_left m hGdeg
      _ < p := by omega
  have hP_sum : P = ∑ k ∈ range p, C (P.coeff k) * X ^ k := by
    ext1
    ext1 j
    have hsum : (∑ k ∈ range p, C (P.coeff k) * X ^ k).coeff j =
        ∑ k ∈ range p, (C (P.coeff k) * X ^ k).coeff j := by
      induction range p using Finset.induction_on with
      | empty => simp
      | @insert b t hb _ => simp [Finset.sum_insert hb]
    rw [hsum]
    simp_rw [coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
    by_cases hj : j < p
    · simp [hj]
    · simp only [mem_range, hj, ↓reduceIte]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hGv2 : G (v ^ 2) ^ m = ∑ k ∈ range p, C (P.coeff k) * v ^ (2 * k) := by
    have hcomp : G (v ^ 2) ^ m = P.comp (v ^ 2) := by
      simp [P, G, Polynomial.pow_comp, Polynomial.mul_comp, Polynomial.sub_comp]
    rw [hcomp]
    conv_lhs => rw [hP_sum]
    rw [Polynomial.sum_comp]
    apply Finset.sum_congr rfl
    intro k _
    simp [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, pow_mul]
  have hGX2 : (G (X ^ 2) ^ m).coeff (p - 1) = P.coeff m := by
    have hcomp : G (X ^ 2) ^ m = P.comp (X ^ 2) := by
      simp [P, G, Polynomial.pow_comp, Polynomial.mul_comp, Polynomial.sub_comp]
    rw [hcomp, hP_sum, Polynomial.sum_comp]
    have hsum : (∑ k ∈ range p, (C (P.coeff k) * X ^ k).comp (X ^ 2)).coeff (p - 1) =
        ∑ k ∈ range p, ((C (P.coeff k) * X ^ k).comp (X ^ 2)).coeff (p - 1) := by
      induction range p using Finset.induction_on with
      | empty => simp
      | @insert b t hb _ => simp [Finset.sum_insert hb]
    rw [hsum]
    have hterm : ∀ k : ℕ, ((C (P.coeff k) * X ^ k).comp (X ^ 2)).coeff (p - 1) =
        if k = m then P.coeff m else 0 := by
      intro k
      simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
        ← pow_mul, coeff_C_mul_X_pow]
      by_cases hk : k = m
      · subst hk; simp [h2m']
      · have hne : p - 1 ≠ 2 * k := by omega
        simp [hk, hne]
    simp_rw [hterm]
    rw [Finset.sum_ite_eq']
    simp [show m < p by omega]
  have hLHS : (C a ^ (p - 1) * derivative v * G (v ^ 2) ^ m).coeff (p - 1) =
      a ^ (p - 1) * a ^ p * P.coeff m := by
    rw [← map_pow, mul_assoc, coeff_C_mul, hGv2, Finset.mul_sum]
    have hsum : (∑ k ∈ range p, derivative v * (C (P.coeff k) * v ^ (2 * k))).coeff (p - 1) =
        ∑ k ∈ range p, (derivative v * (C (P.coeff k) * v ^ (2 * k))).coeff (p - 1) := by
      induction range p using Finset.induction_on with
      | empty => simp
      | @insert b t hb _ => simp [Finset.sum_insert hb]
    rw [hsum]
    have hterm : ∀ k ∈ range p,
        (derivative v * (C (P.coeff k) * v ^ (2 * k))).coeff (p - 1) =
          if k = m then P.coeff m * a ^ p else 0 := by
      intro k _
      rw [show derivative v * (C (P.coeff k) * v ^ (2 * k)) =
          C (P.coeff k) * (v ^ (2 * k) * derivative v) by ring, coeff_C_mul]
      by_cases hkm : k = m
      · subst hkm
        simp only [↓reduceIte]
        have hv_mod : X ^ 2 ∣ v - C a * X := by
          have hQinv_mod : X ^ 2 ∣ Qinv - 1 := by
            have hQsum : Qinv - 1 = ∑ j ∈ range (p - 1), (-C s * X ^ 2) ^ (j + 1) := by
              have hsplit : Qinv = (∑ j ∈ range (p - 1), (-C s * X ^ 2) ^ (j + 1)) + 1 := by
                have hp1 : p = (p - 1) + 1 := (Nat.sub_add_cancel hp.one_le).symm
                have hrange : range p = range ((p - 1) + 1) := congrArg range hp1
                simp only [Qinv]
                rw [hrange, Finset.sum_range_succ', pow_zero]
              rw [hsplit, add_sub_cancel_right]
            rw [hQsum]
            apply Finset.dvd_sum
            intro j _
            refine ⟨(X ^ 2) ^ j * (-C s) ^ (j + 1), ?_⟩
            rw [mul_pow, pow_succ' (X ^ 2) j]
            ring
          rcases hQinv_mod with ⟨r, hr⟩
          refine ⟨C a * X * r, ?_⟩
          have : v - C a * X = C a * X * (Qinv - 1) := by simp only [v]; ring
          rw [this, hr]; ring
        have hdv_mod : X ∣ derivative v - C a := by
          refine ⟨(derivative v - C a).divX, ?_⟩
          have h := (Polynomial.X_mul_divX_add (derivative v - C a)).symm
          have h0 : (derivative v - C a).coeff 0 = 0 := by simp [hdv0]
          rw [h0, map_zero, add_zero] at h
          exact h
        rcases hv_mod with ⟨rv, hrv⟩
        rcases hdv_mod with ⟨rdv, hrdv⟩
        have hv_eq : v = X * (C a + X * rv) := by
          have : v = C a * X + X ^ 2 * rv := eq_add_of_sub_eq' hrv
          rw [this]; ring
        have hX_dvd_pow : X ∣ (C a + X * rv) ^ (p - 1) - C a ^ (p - 1) := by
          have hbase : X ∣ (C a + X * rv) - C a := ⟨rv, by ring⟩
          exact dvd_trans hbase (sub_dvd_pow_sub_pow _ _ (p - 1))
        have hX_dvd_prod : X ∣ (C a + X * rv) ^ (p - 1) * derivative v - C (a ^ p) := by
          have h1 : (C a + X * rv) ^ (p - 1) * derivative v - C (a ^ p) =
              ((C a + X * rv) ^ (p - 1) - C a ^ (p - 1)) * derivative v +
              C a ^ (p - 1) * (derivative v - C a) := by
            have hap_C : C (a ^ p) = C a ^ (p - 1) * C a := by
              rw [← map_pow, ← map_mul, ← pow_succ, Nat.sub_add_cancel hp.one_le]
            rw [hap_C]; ring
          rw [h1]
          exact dvd_add (dvd_mul_of_dvd_left hX_dvd_pow _)
            (dvd_mul_of_dvd_right ⟨rdv, hrdv⟩ _)
        have hXp_prod : X ^ p ∣ v ^ (2 * m) * derivative v - C (a ^ p) * X ^ (p - 1) := by
          rcases hX_dvd_prod with ⟨q, hq⟩
          refine ⟨q, ?_⟩
          have hXp1 : (X : (FpOmega p)[X]) ^ p = X ^ (p - 1) * X := by
            rw [← pow_succ, Nat.sub_add_cancel hp.one_le]
          have hv_pow : v ^ (2 * m) = X ^ (p - 1) * (C a + X * rv) ^ (p - 1) := by
            rw [h2m', hv_eq, mul_pow]
          rw [hv_pow, hXp1]
          linear_combination X ^ (p - 1) * hq
        rw [coeff_eq_of_X_pow_dvd_sub (Nat.sub_lt hp.pos Nat.one_pos) hXp_prod,
          coeff_C_mul_X_pow]
        simp
      · simp only [hkm, ↓reduceIte]
        by_cases hlt : k < m
        · have h2k1 : 2 * k + 1 < p := by omega
          have h0 := coeff_pred_mul_deriv_eq_zero hp v h2k1
          have hunit : ((2 * k + 1 : ℕ) : ZMod p) ≠ 0 := by
            rw [Ne, ZMod.natCast_eq_zero_iff]
            exact Nat.not_dvd_of_pos_of_lt (by omega) h2k1
          have hcancel : ∀ z : FpOmega p, ((2 * k + 1 : ℕ) : FpOmega p) * z = 0 → z = 0 := by
            intro z hz
            have hre : ((2 * k + 1 : ℕ) : ZMod p) * z.re = 0 := by
              have := congrArg FpOmega.re hz
              simp only [FpOmega.mul_re, FpOmega.natCast_re, FpOmega.natCast_im, FpOmega.zero_re,
                mul_zero, zero_mul, sub_zero] at this
              exact this
            have him : ((2 * k + 1 : ℕ) : ZMod p) * z.im = 0 := by
              have := congrArg FpOmega.im hz
              simp only [FpOmega.mul_im, FpOmega.natCast_re, FpOmega.natCast_im, FpOmega.zero_im,
                zero_mul, add_zero] at this
              exact this
            apply FpOmega.ext
            · exact (mul_eq_zero.mp hre).resolve_left hunit
            · exact (mul_eq_zero.mp him).resolve_left hunit
          rw [hcancel _ h0, mul_zero]
        · have hgt : p ≤ 2 * k := by omega
          have hXv : X ∣ v := ⟨C a * Qinv, by simp only [v]; ring⟩
          have hX2k : X ^ (2 * k) ∣ v ^ (2 * k) := pow_dvd_pow_of_dvd hXv (2 * k)
          have hXp : X ^ p ∣ v ^ (2 * k) * derivative v - 0 := by
            rw [sub_zero]
            exact dvd_mul_of_dvd_left (dvd_trans (pow_dvd_pow X hgt) hX2k) _
          have hc0 := coeff_eq_of_X_pow_dvd_sub (Nat.sub_lt hp.pos Nat.one_pos) hXp
          rw [hc0, coeff_zero, mul_zero]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    simp only [mem_range, show m < p by omega, ↓reduceIte]
    ring
  rw [hLHS, hRHS, hGX2] at hcoeff_eq
  have hPm0 : P.coeff m = 0 := by
    apply ha_factor_cancel
    linear_combination hcoeff_eq
  have hPm_eq : P.coeff m = (-1 : FpOmega p) ^ m * FpOmega.ofZOmega p (Leval m ZOmega.x0) := by
    have hP_prod : P = (1 - C x0p * X) ^ m * (1 - X) ^ m := by
      simp only [P, G, mul_pow]; ring
    have h1 : ∀ (c : FpOmega p) (j : ℕ),
        ((1 - C c * X) ^ m).coeff j =
          if j ≤ m then ((m.choose j : ℕ) : FpOmega p) * (-c) ^ j else 0 := by
      intro c j
      rw [show (1 : (FpOmega p)[X]) - C c * X = C (-c) * X + 1 by simp [map_neg]; ring, add_pow]
      have hsum : (∑ i ∈ range (m + 1), (C (-c) * X) ^ i * (1 : (FpOmega p)[X]) ^ (m - i) *
          (m.choose i : (FpOmega p)[X])).coeff j =
          ∑ i ∈ range (m + 1), ((C (-c) * X) ^ i * (1 : (FpOmega p)[X]) ^ (m - i) *
            (m.choose i : (FpOmega p)[X])).coeff j := by
        induction range (m + 1) using Finset.induction_on with
        | empty => simp
        | @insert b t hb _ => simp [Finset.sum_insert hb]
      rw [hsum]
      have hterm' : ∀ i : ℕ,
          ((C (-c) * X) ^ i * (1 : (FpOmega p)[X]) ^ (m - i) *
            (m.choose i : (FpOmega p)[X])).coeff j =
          if i = j then ((m.choose j : ℕ) : FpOmega p) * (-c) ^ j else 0 := by
        intro i
        rw [one_pow, mul_one, mul_pow, ← map_pow, ← map_natCast C (m.choose i),
          show C ((-c) ^ i) * X ^ i * C ((m.choose i : ℕ) : FpOmega p) =
            C (((m.choose i : ℕ) : FpOmega p) * (-c) ^ i) * X ^ i by rw [map_mul]; ring,
          coeff_C_mul_X_pow]
        by_cases h : i = j
        · subst h; simp
        · have h' : j ≠ i := Ne.symm h
          simp [h, h']
      simp_rw [hterm']
      rw [Finset.sum_ite_eq']
      simp only [mem_range, Nat.lt_succ_iff]
    rw [hP_prod, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hterm2 : ∀ k ∈ range (m + 1),
        (((1 : (FpOmega p)[X]) - C x0p * X) ^ m).coeff k *
          (((1 : (FpOmega p)[X]) - X) ^ m).coeff (m - k) =
          (-1 : FpOmega p) ^ m * (((m.choose k * (m + k).choose k : ℕ) : FpOmega p) * (-x0p) ^ k) := by
      intro k hk
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hk)
      have h1_one := h1 1 (m - k)
      simp only [map_one, one_mul] at h1_one
      rw [h1_one, h1 x0p k]
      simp only [show m - k ≤ m by omega, hkm, ↓reduceIte, Nat.choose_symm hkm]
      have hch := choose_add_eq_neg_one_pow_choose_zmod hp hp2 k hkm
      have hneg1_re : ∀ r : ℕ, ((-1 : FpOmega p) ^ r).re = (-1 : ZMod p) ^ r := by
        intro r; induction r with
        | zero => simp
        | succ t ih => rw [pow_succ, pow_succ]; simp [ih]
      have hneg1_im : ∀ r : ℕ, ((-1 : FpOmega p) ^ r).im = 0 := by
        intro r; induction r with
        | zero => simp
        | succ t ih => rw [pow_succ]; simp [ih]
      have hchF : (((m + k).choose k : ℕ) : FpOmega p) =
          (-1 : FpOmega p) ^ k * (m.choose k : FpOmega p) := by
        apply FpOmega.ext
        · simp only [FpOmega.natCast_re, FpOmega.mul_re, hneg1_re, hneg1_im, FpOmega.natCast_im,
            mul_zero, sub_zero]
          simpa [m] using hch
        · simp only [FpOmega.natCast_im, FpOmega.mul_im, hneg1_im, mul_zero, zero_mul, add_zero]
      push_cast
      rw [hchF]
      have hpow : (-1 : FpOmega p) ^ (m - k) * (-1 : FpOmega p) ^ k = (-1 : FpOmega p) ^ m := by
        rw [← pow_add, Nat.sub_add_cancel hkm]
      calc ((m.choose k : ℕ) : FpOmega p) * (-x0p) ^ k *
            (((m.choose k : ℕ) : FpOmega p) * (-1 : FpOmega p) ^ (m - k))
          = (-1 : FpOmega p) ^ (m - k) * (((m.choose k : ℕ) : FpOmega p) *
              ((m.choose k : ℕ) : FpOmega p) * (-x0p) ^ k) := by ring
        _ = (-1 : FpOmega p) ^ m * (((m.choose k : ℕ) : FpOmega p) *
              ((-1 : FpOmega p) ^ k * ((m.choose k : ℕ) : FpOmega p)) * (-x0p) ^ k) := by
            rw [← hpow]
            have hsq : (-1 : FpOmega p) ^ k * (-1 : FpOmega p) ^ k = 1 := by
              rw [← mul_pow]; norm_num
            linear_combination (((m.choose k : ℕ) : FpOmega p) * ((m.choose k : ℕ) : FpOmega p) *
              (-x0p) ^ k * (-1 : FpOmega p) ^ (m - k)) * (-hsq)
    simpa only [Nat.succ_eq_add_one] using
      (by
        rw [Finset.sum_congr rfl hterm2, ← Finset.mul_sum]
        simp [Leval, x0p, map_sum, map_mul, map_pow, map_neg] :
        ∑ k ∈ range (m + 1),
          (((1 : (FpOmega p)[X]) - C x0p * X) ^ m).coeff k *
            (((1 : (FpOmega p)[X]) - X) ^ m).coeff (m - k) =
          (-1 : FpOmega p) ^ m * FpOmega.ofZOmega p (Leval m ZOmega.x0))
  rw [hPm0] at hPm_eq
  have hmul := congrArg (fun z => (-1 : FpOmega p) ^ m * z) hPm_eq.symm
  simp only [mul_zero, ← mul_assoc, ← mul_pow] at hmul
  simpa using hmul

end A079727C4

namespace A079727C4

open Finset

lemma Leval_three_halves_eq_zero_mod_p {p : ℕ} (hp : p.Prime)
    (hp7 : p % 7 = 3 ∨ p % 7 = 5 ∨ p % 7 = 6) :
    FpOmega.ofZOmega p (Leval (p + (p - 1) / 2) ZOmega.x0) = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by intro h; subst h; omega
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  set m : ℕ := (p - 1) / 2
  have h2m : 2 * m + 1 = p := by omega
  set x0p : FpOmega p := FpOmega.ofZOmega p ZOmega.x0
  have hhalf : Leval m x0p = 0 := by
    have h := Leval_half_eq_zero_mod_p hp hp7
    simpa [Leval, x0p, m, map_sum, map_mul, map_pow, map_neg] using h
  have hgoal : FpOmega.ofZOmega p (Leval (p + m) ZOmega.x0) = Leval (p + m) x0p := by
    simp [Leval, x0p, map_sum, map_mul, map_pow, map_neg]
  rw [hgoal]
  have hsplit : Leval (p + m) x0p =
      (∑ b ∈ range (m + 1), (((p + m).choose b * (p + m + b).choose b : ℕ) : FpOmega p) * (-x0p) ^ b) +
      (∑ k ∈ Ico (m + 1) p, (((p + m).choose k * (p + m + k).choose k : ℕ) : FpOmega p) * (-x0p) ^ k) +
      (∑ b ∈ range (m + 1), (((p + m).choose (p + b) * (p + m + (p + b)).choose (p + b) : ℕ) : FpOmega p) * (-x0p) ^ (p + b)) := by
    unfold Leval
    have h1 : range (p + m + 1) = range p ∪ Ico p (p + m + 1) := by
      ext k; simp only [mem_range, mem_union, mem_Ico]; omega
    have hd1 : Disjoint (range p) (Ico p (p + m + 1)) := by
      rw [Finset.disjoint_left]; intro k hk1 hk2; simp only [mem_range, mem_Ico] at hk1 hk2; omega
    have h2 : range p = range (m + 1) ∪ Ico (m + 1) p := by
      ext k; simp only [mem_range, mem_union, mem_Ico]; omega
    have hd2 : Disjoint (range (m + 1)) (Ico (m + 1) p) := by
      rw [Finset.disjoint_left]; intro k hk1 hk2; simp only [mem_range, mem_Ico] at hk1 hk2; omega
    rw [h1, Finset.sum_union hd1, h2, Finset.sum_union hd2]
    congr 1
    apply Finset.sum_bij (fun k _ => k - p)
    · intro k hk; simp only [mem_Ico, mem_range] at hk ⊢; omega
    · intro k1 hk1 k2 hk2 h; simp only [mem_Ico] at hk1 hk2; omega
    · intro b hb; refine ⟨p + b, ?_, by omega⟩; simp only [mem_range, mem_Ico] at hb ⊢; omega
    · intro k hk; simp only [mem_Ico] at hk; rw [Nat.add_sub_cancel' hk.1]
  rw [hsplit]
  have hcast_mod : ∀ a b : ℕ, a ≡ b [MOD p] → (a : FpOmega p) = (b : FpOmega p) := by
    intro a b hab
    apply FpOmega.ext
    · simp only [FpOmega.natCast_re]
      exact (ZMod.natCast_eq_natCast_iff a b p).mpr hab
    · simp
  have hblk0 :
      (∑ b ∈ range (m + 1), (((p + m).choose b * (p + m + b).choose b : ℕ) : FpOmega p) * (-x0p) ^ b) =
      Leval m x0p := by
    unfold Leval
    apply Finset.sum_congr rfl
    intro b hb
    have hbm : b ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hb)
    have h1 : (p + m).choose b ≡ m.choose b [MOD p] := by
      have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := p + m) (k := b) (p := p)
      have hdiv1 : (p + m) / p = 1 := by
        rw [Nat.add_div_left _ hp.pos, Nat.div_eq_of_lt (by omega)]
      have hmod1 : (p + m) % p = m := by
        rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      have hdiv2 : b / p = 0 := Nat.div_eq_of_lt (by omega)
      have hmod2 : b % p = b := Nat.mod_eq_of_lt (by omega)
      rw [hdiv1, hmod1, hdiv2, hmod2, Nat.choose_zero_right, mul_one] at h
      exact h
    have h2 : (p + m + b).choose b ≡ (m + b).choose b [MOD p] := by
      have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := p + m + b) (k := b) (p := p)
      have hdiv1 : (p + m + b) / p = 1 := by
        rw [show p + m + b = p + (m + b) by omega, Nat.add_div_left _ hp.pos,
          Nat.div_eq_of_lt (by omega)]
      have hmod1 : (p + m + b) % p = m + b := by
        rw [show p + m + b = p + (m + b) by omega, Nat.add_mod_left,
          Nat.mod_eq_of_lt (by omega)]
      have hdiv2 : b / p = 0 := Nat.div_eq_of_lt (by omega)
      have hmod2 : b % p = b := Nat.mod_eq_of_lt (by omega)
      rw [hdiv1, hmod1, hdiv2, hmod2, Nat.choose_zero_right, mul_one] at h
      exact h
    rw [hcast_mod _ _ (h1.mul h2)]
  have hmid :
      (∑ k ∈ Ico (m + 1) p, (((p + m).choose k * (p + m + k).choose k : ℕ) : FpOmega p) * (-x0p) ^ k) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    simp only [mem_Ico] at hk
    have h1 : (p + m).choose k ≡ 0 [MOD p] := by
      have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := p + m) (k := k) (p := p)
      have hmod1 : (p + m) % p = m := by rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      have hmod2 : k % p = k := Nat.mod_eq_of_lt hk.2
      have hzero : m.choose k = 0 := Nat.choose_eq_zero_of_lt (by omega)
      rw [hmod1, hmod2, hzero, zero_mul] at h
      exact h
    have h0 : ((p + m).choose k * (p + m + k).choose k : ℕ) ≡ 0 [MOD p] := by
      simpa using h1.mul_right ((p + m + k).choose k)
    rw [hcast_mod _ _ h0, Nat.cast_zero, zero_mul]
  have hblk1 :
      (∑ b ∈ range (m + 1), (((p + m).choose (p + b) * (p + m + (p + b)).choose (p + b) : ℕ) : FpOmega p) * (-x0p) ^ (p + b)) =
      2 * (-x0p) ^ p * Leval m x0p := by
    unfold Leval
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b hb
    have hbm : b ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hb)
    have h1 : (p + m).choose (p + b) ≡ m.choose b [MOD p] := by
      have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := p + m) (k := p + b) (p := p)
      have hdiv1 : (p + m) / p = 1 := by
        rw [Nat.add_div_left _ hp.pos, Nat.div_eq_of_lt (by omega)]
      have hmod1 : (p + m) % p = m := by rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      have hdiv2 : (p + b) / p = 1 := by
        rw [Nat.add_div_left _ hp.pos, Nat.div_eq_of_lt (by omega)]
      have hmod2 : (p + b) % p = b := by rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      rw [hdiv1, hmod1, hdiv2, hmod2, Nat.choose_self, mul_one] at h
      exact h
    have h2 : (p + m + (p + b)).choose (p + b) ≡ 2 * (m + b).choose b [MOD p] := by
      have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat
        (n := p + m + (p + b)) (k := p + b) (p := p)
      have hrew : p + m + (p + b) = p * 2 + (m + b) := by omega
      have hdiv1 : (p + m + (p + b)) / p = 2 := by
        rw [hrew, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt (by omega), add_zero]
      have hmod1 : (p + m + (p + b)) % p = m + b := by
        rw [hrew, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      have hdiv2 : (p + b) / p = 1 := by
        rw [Nat.add_div_left _ hp.pos, Nat.div_eq_of_lt (by omega)]
      have hmod2 : (p + b) % p = b := by rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      rw [hdiv1, hmod1, hdiv2, hmod2, Nat.choose_one_right, mul_comm] at h
      exact h
    have hmul : (p + m).choose (p + b) * (p + m + (p + b)).choose (p + b) ≡
        2 * (m.choose b * (m + b).choose b) [MOD p] := by
      have := h1.mul h2
      simpa [mul_left_comm, mul_assoc] using this
    rw [hcast_mod _ _ hmul, pow_add]
    push_cast
    ring
  rw [hblk0, hmid, hblk1, hhalf]
  ring

lemma clausen_term_identity (n k : ℕ) :
    ((n.choose k * (n + k).choose k : ℕ) : ℤ) * (-16 : ℤ) ^ k *
      (∏ j ∈ range k, ((2 * (j : ℤ) + 1) ^ 2)) =
    (((2 * k).choose k : ℕ) : ℤ) ^ 2 *
      (∏ j ∈ range k, (((2 * (j : ℤ) + 1) ^ 2) - ((2 * (n : ℤ) + 1) ^ 2))) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk_ne : ((k + 1 : ℤ) ^ 2) ≠ 0 := by positivity
    apply mul_left_cancel₀ hk_ne
    have hleg : ((k + 1 : ℤ) ^ 2) * ((n.choose (k + 1) * (n + (k + 1)).choose (k + 1) : ℕ) : ℤ) =
        ((n : ℤ) - k) * ((n : ℤ) + k + 1) * ((n.choose k * (n + k).choose k : ℕ) : ℤ) := by
      have hq := leg_coeff_rec n k
      exact_mod_cast hq
    have hcb : (((2 * (k + 1)).choose (k + 1) : ℕ) : ℤ) * (k + 1 : ℤ) =
        2 * (2 * (k : ℤ) + 1) * (((2 * k).choose k : ℕ) : ℤ) := by
      have ha : (2 * k + 2).choose (k + 1) * (k + 1) = (2 * k + 2) * (2 * k + 1).choose k := by
        have := Nat.add_one_mul_choose_eq (2 * k + 1) k
        linarith
      have hb : (2 * k + 1).choose k * (k + 1) = (2 * k + 1) * (2 * k).choose k := by
        have hsym : (2 * k + 1).choose (k + 1) = (2 * k + 1).choose k := by
          rw [← Nat.choose_symm (by omega : k ≤ 2 * k + 1)]
          congr 1; omega
        have hc := Nat.add_one_mul_choose_eq (2 * k) k
        rw [hsym] at hc
        linarith
      have hnat : (2 * (k + 1)).choose (k + 1) * (k + 1) = 2 * (2 * k + 1) * (2 * k).choose k := by
        have h1' : (2 * k + 2).choose (k + 1) * (k + 1) * (k + 1) =
            (2 * k + 2) * ((2 * k + 1).choose k * (k + 1)) := by rw [ha]; ring
        rw [hb] at h1'
        have h3' : (2 * k + 2) * ((2 * k + 1) * (2 * k).choose k) =
            (2 * (2 * k + 1) * (2 * k).choose k) * (k + 1) := by ring
        rw [h3'] at h1'
        exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos k) h1'
      exact_mod_cast hnat
    have hdiff : ((2 * (k : ℤ) + 1) ^ 2) - ((2 * (n : ℤ) + 1) ^ 2) =
        -4 * ((n : ℤ) - k) * ((n : ℤ) + k + 1) := by ring
    rw [Finset.prod_range_succ, Finset.prod_range_succ, pow_succ (-16 : ℤ)]
    calc ((k + 1 : ℤ) ^ 2) *
          (((n.choose (k + 1) * (n + (k + 1)).choose (k + 1) : ℕ) : ℤ) * ((-16 : ℤ) ^ k * -16) *
            ((∏ j ∈ range k, ((2 * (j : ℤ) + 1) ^ 2)) * (2 * (k : ℤ) + 1) ^ 2))
        = (((k + 1 : ℤ) ^ 2) * ((n.choose (k + 1) * (n + (k + 1)).choose (k + 1) : ℕ) : ℤ)) *
          (-16 : ℤ) ^ k * (∏ j ∈ range k, ((2 * (j : ℤ) + 1) ^ 2)) *
          (-16 * (2 * (k : ℤ) + 1) ^ 2) := by ring
      _ = (((n : ℤ) - k) * ((n : ℤ) + k + 1)) *
          (((n.choose k * (n + k).choose k : ℕ) : ℤ) * (-16 : ℤ) ^ k *
            (∏ j ∈ range k, ((2 * (j : ℤ) + 1) ^ 2))) *
          (-16 * (2 * (k : ℤ) + 1) ^ 2) := by rw [hleg]; ring
      _ = (((n : ℤ) - k) * ((n : ℤ) + k + 1)) *
          ((((2 * k).choose k : ℕ) : ℤ) ^ 2 *
            (∏ j ∈ range k, (((2 * (j : ℤ) + 1) ^ 2) - ((2 * (n : ℤ) + 1) ^ 2)))) *
          (-16 * (2 * (k : ℤ) + 1) ^ 2) := by rw [ih]
      _ = (2 * (2 * (k : ℤ) + 1) * (((2 * k).choose k : ℕ) : ℤ)) ^ 2 *
          (∏ j ∈ range k, (((2 * (j : ℤ) + 1) ^ 2) - ((2 * (n : ℤ) + 1) ^ 2))) *
          (-4 * ((n : ℤ) - k) * ((n : ℤ) + k + 1)) := by ring
      _ = ((((2 * (k + 1)).choose (k + 1) : ℕ) : ℤ) * (k + 1 : ℤ)) ^ 2 *
          (∏ j ∈ range k, (((2 * (j : ℤ) + 1) ^ 2) - ((2 * (n : ℤ) + 1) ^ 2))) *
          (((2 * (k : ℤ) + 1) ^ 2) - ((2 * (n : ℤ) + 1) ^ 2)) := by rw [← hcb, ← hdiff]
      _ = ((k + 1 : ℤ) ^ 2) *
          ((((2 * (k + 1)).choose (k + 1) : ℕ) : ℤ) ^ 2 *
            ((∏ j ∈ range k, (((2 * (j : ℤ) + 1) ^ 2) - ((2 * (n : ℤ) + 1) ^ 2))) *
              (((2 * (k : ℤ) + 1) ^ 2) - ((2 * (n : ℤ) + 1) ^ 2)))) := by ring

private lemma zmod_eq_of_mul_coprime {p : ℕ} {a b d : ℤ}
    (hd : IsCoprime d (p : ℤ)) (h : (a : ZMod (p ^ 2)) * (d : ZMod (p ^ 2)) =
      (b : ZMod (p ^ 2)) * (d : ZMod (p ^ 2))) :
    (a : ZMod (p ^ 2)) = (b : ZMod (p ^ 2)) := by
  have hd2 : IsCoprime d ((p : ℤ) ^ 2) := hd.pow_right
  rcases hd2 with ⟨u, v, huv⟩
  have huv_z : (u : ZMod (p ^ 2)) * (d : ZMod (p ^ 2)) = 1 := by
    have h1 := congrArg (Int.cast (R := ZMod (p ^ 2))) huv
    have hp0 : (((p : ℤ) ^ 2 : ℤ) : ZMod (p ^ 2)) = 0 := by
      rw [← Nat.cast_pow, Int.cast_natCast, ZMod.natCast_self]
    simpa [Int.cast_add, Int.cast_mul, hp0] using h1
  calc (a : ZMod (p ^ 2)) = (a : ZMod (p ^ 2)) * ((u : ZMod (p ^ 2)) * (d : ZMod (p ^ 2))) := by
        rw [huv_z, mul_one]
    _ = ((a : ZMod (p ^ 2)) * (d : ZMod (p ^ 2))) * (u : ZMod (p ^ 2)) := by ring
    _ = ((b : ZMod (p ^ 2)) * (d : ZMod (p ^ 2))) * (u : ZMod (p ^ 2)) := by rw [h]
    _ = (b : ZMod (p ^ 2)) * ((u : ZMod (p ^ 2)) * (d : ZMod (p ^ 2))) := by ring
    _ = (b : ZMod (p ^ 2)) := by rw [huv_z, mul_one]

private lemma clausen_coeff_mod_p2_small {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {n k : ℕ} (hn : p ∣ 2 * n + 1) (hk : k ≤ (p - 1) / 2) :
    (((n.choose k * (n + k).choose k : ℕ) : ℤ) * (-16 : ℤ) ^ k : ZMod (p ^ 2)) =
    (((2 * k).choose k : ℕ) : ZMod (p ^ 2)) ^ 2 := by
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  have hD_cop : IsCoprime (∏ j ∈ range k, ((2 * (j : ℤ) + 1) ^ 2)) (p : ℤ) := by
    apply IsCoprime.prod_left
    intro j hj
    have hjlt : 2 * j + 1 < p := by
      have := mem_range.mp hj
      omega
    have hcop_nat : Nat.Coprime (2 * j + 1) p :=
      (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) hjlt)).symm
    have hcop_int : IsCoprime (2 * (j : ℤ) + 1) (p : ℤ) := by
      simpa using hcop_nat.isCoprime
    exact hcop_int.pow_left
  have hres :
      ((((n.choose k * (n + k).choose k : ℕ) : ℤ) * (-16 : ℤ) ^ k : ℤ) : ZMod (p ^ 2)) =
      (((((2 * k).choose k : ℕ) : ℤ) ^ 2 : ℤ) : ZMod (p ^ 2)) := by
    apply zmod_eq_of_mul_coprime hD_cop
    have hid := congrArg (Int.cast (R := ZMod (p ^ 2))) (clausen_term_identity n k)
    push_cast at hid ⊢
    rw [hid]
    congr 1
    apply Finset.prod_congr rfl
    intro j _
    rcases hn with ⟨t, ht⟩
    have hzero : (((2 * (n : ℤ) + 1) ^ 2 : ℤ) : ZMod (p ^ 2)) = 0 := by
      have h1 : (2 * (n : ℤ) + 1) ^ 2 = ((p : ℤ) ^ 2) * (t : ℤ) ^ 2 := by
        have hnt : (2 * (n : ℤ) + 1) = (p : ℤ) * (t : ℤ) := by exact_mod_cast ht
        rw [hnt]; ring
      rw [h1, Int.cast_mul]
      have hp0 : (((p : ℤ) ^ 2 : ℤ) : ZMod (p ^ 2)) = 0 := by
        rw [← Nat.cast_pow, Int.cast_natCast, ZMod.natCast_self]
      rw [hp0, zero_mul]
    have hzero' : (2 * (n : ZMod (p ^ 2)) + 1) ^ 2 = 0 := by simpa using hzero
    rw [hzero', sub_zero]
  simpa using hres

private lemma clausen_coeff_mod_p2_upper {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {k : ℕ} (hkl : (p - 1) / 2 < k) (hku : k ≤ p + (p - 1) / 2) :
    let m := (p - 1) / 2
    ((((p + m).choose k * (p + m + k).choose k : ℕ) : ℤ) * (-16 : ℤ) ^ k : ZMod (p ^ 2)) =
    (-8 : ZMod (p ^ 2)) * (((2 * k).choose k : ℕ) : ZMod (p ^ 2)) ^ 2 := by
  intro m
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  have h2m : 2 * m + 1 = p := by omega
  have hm_mem : m ∈ range k := mem_range.mpr hkl
  have hid := clausen_term_identity (p + m) k
  rw [← Finset.mul_prod_erase _ _ hm_mem, ← Finset.mul_prod_erase _ _ hm_mem] at hid
  have hjm : (2 * (m : ℤ) + 1) ^ 2 = (p : ℤ) ^ 2 := by
    have : (2 * (m : ℤ) + 1) = (p : ℤ) := by exact_mod_cast h2m
    rw [this]
  have h3p : (2 * ((p + m : ℕ) : ℤ) + 1) = 3 * (p : ℤ) := by
    have : 2 * (p + m) + 1 = 3 * p := by omega
    exact_mod_cast this
  have hjm_rhs : (2 * (m : ℤ) + 1) ^ 2 - (2 * ((p + m : ℕ) : ℤ) + 1) ^ 2 =
      (p : ℤ) ^ 2 * (-8 : ℤ) := by
    rw [hjm, h3p]; ring
  rw [hjm_rhs, hjm] at hid
  have hp2_ne : (p : ℤ) ^ 2 ≠ 0 := by
    have : 0 < (p : ℤ) := Nat.cast_pos.mpr hp.pos
    positivity
  have hid' :
      (((p + m).choose k * (p + m + k).choose k : ℕ) : ℤ) * (-16 : ℤ) ^ k *
        (∏ j ∈ (range k).erase m, ((2 * (j : ℤ) + 1) ^ 2)) =
      (-8 : ℤ) * (((2 * k).choose k : ℕ) : ℤ) ^ 2 *
        (∏ j ∈ (range k).erase m, (((2 * (j : ℤ) + 1) ^ 2) - (3 * (p : ℤ)) ^ 2)) := by
    apply mul_left_cancel₀ hp2_ne
    rw [← h3p]
    linear_combination hid
  have hD_cop : IsCoprime (∏ j ∈ (range k).erase m, ((2 * (j : ℤ) + 1) ^ 2)) (p : ℤ) := by
    apply IsCoprime.prod_left
    intro j hj
    have hj_ne : j ≠ m := (mem_erase.mp hj).1
    have hj_lt : j < k := mem_range.mp (mem_erase.mp hj).2
    have hndvd : ¬ p ∣ 2 * j + 1 := by
      intro ⟨q, hq⟩
      have hq_odd : q % 2 = 1 := by
        have h1 : (p * q) % 2 = 1 := by omega
        rw [Nat.mul_mod, hodd] at h1
        omega
      have hq_lt : q < 3 := by
        have : p * q < 3 * p := by omega
        exact Nat.lt_of_mul_lt_mul_left (by omega : p * q < p * 3)
      have hq1 : q = 1 := by omega
      rw [hq1, mul_one] at hq
      exact hj_ne (by omega)
    have hcop_nat : Nat.Coprime (2 * j + 1) p := (hp.coprime_iff_not_dvd.mpr hndvd).symm
    exact (by simpa using hcop_nat.isCoprime : IsCoprime (2 * (j : ℤ) + 1) (p : ℤ)).pow_left
  have hres :
      (((((p + m).choose k * (p + m + k).choose k : ℕ) : ℤ) * (-16 : ℤ) ^ k : ℤ) : ZMod (p ^ 2)) =
      (((-8 : ℤ) * (((2 * k).choose k : ℕ) : ℤ) ^ 2 : ℤ) : ZMod (p ^ 2)) := by
    apply zmod_eq_of_mul_coprime hD_cop
    have hid_z := congrArg (Int.cast (R := ZMod (p ^ 2))) hid'
    push_cast at hid_z ⊢
    rw [hid_z]
    congr 1
    apply Finset.prod_congr rfl
    intro j _
    have h3p0 : ((3 : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) ^ 2 = 0 := by
      have : ((3 : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) ^ 2 = 9 * ((p ^ 2 : ℕ) : ZMod (p ^ 2)) := by
        push_cast; ring
      rw [this, ZMod.natCast_self, mul_zero]
    rw [h3p0, sub_zero]
  simpa using hres

lemma carry_vanish_dvd {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (a : ℕ) {b : ℕ}
    (hbl : (p - 1) / 2 < b) (hbu : b < p) :
    p ∣ (2 * (a * p + b)).choose (a * p + b) := by
  have : Fact p.Prime := ⟨hp⟩
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  have h2b : p ≤ 2 * b := by omega
  have hluc := Choose.choose_modEq_choose_mod_mul_choose_div_nat
    (n := 2 * (a * p + b)) (k := a * p + b) (p := p)
  have hmod1 : (2 * (a * p + b)) % p = 2 * b - p := by
    have heq : 2 * (a * p + b) = p * (2 * a + 1) + (2 * b - p) := by zify [h2b]; ring
    rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have hmod2 : (a * p + b) % p = b := by
    rw [mul_comm a p, Nat.mul_add_mod, Nat.mod_eq_of_lt hbu]
  have hzero : (2 * b - p).choose b = 0 := Nat.choose_eq_zero_of_lt (by omega)
  rw [hmod1, hmod2, hzero, zero_mul] at hluc
  exact Nat.dvd_of_mod_eq_zero hluc

lemma sum_half_dvd_p2 {p : ℕ} (hp : p.Prime)
    (hp7 : p % 7 = 3 ∨ p % 7 = 5 ∨ p % 7 = 6) :
    p ^ 2 ∣ ∑ b ∈ range ((p - 1) / 2 + 1), ((2 * b).choose b) ^ 3 := by
  have hp2 : p ≠ 2 := by intro h; subst h; omega
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  set m : ℕ := (p - 1) / 2
  have h2m : 2 * m + 1 = p := by omega
  have hdvd_re : ((p : ℤ) ^ 2) ∣ ((Leval m ZOmega.x0) ^ 2).re :=
    FpOmega.dvd_sq_re_of_ofZOmega_eq_zero _ (Leval_half_eq_zero_mod_p hp hp7)
  have hcl := congrArg ZOmega.re (clausen_eval m ZOmega.x0)
  rw [ZOmega.x0_mul_x0_sub_one] at hcl
  have hre_sum : (∑ k ∈ range (m + 1),
      ((m.choose k * (m + k).choose k * (2 * k).choose k : ℕ) : ZOmega) *
        ((-16 : ℤ) : ZOmega) ^ k).re =
      ∑ k ∈ range (m + 1),
        ((m.choose k * (m + k).choose k * (2 * k).choose k : ℕ) : ℤ) * (-16 : ℤ) ^ k := by
    have hre_pow : ∀ k : ℕ, (((-16 : ℤ) : ZOmega) ^ k) = (((-16 : ℤ) ^ k : ℤ) : ZOmega) := by
      intro k; push_cast; rfl
    simp_rw [hre_pow]
    have hsum : ∀ (s : Finset ℕ) (f : ℕ → ℤ),
        (∑ k ∈ s, (f k : ZOmega)).re = ∑ k ∈ s, f k := by
      intro s f
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a t ha ih => simp [Finset.sum_insert ha, ih]
    simpa [Int.cast_mul] using hsum (range (m + 1))
      (fun k => ((m.choose k * (m + k).choose k * (2 * k).choose k : ℕ) : ℤ) * (-16 : ℤ) ^ k)
  rw [hre_sum] at hcl
  rw [hcl] at hdvd_re
  rw [← ZMod.natCast_eq_zero_iff]
  have hcl_z : (∑ k ∈ range (m + 1),
      (((m.choose k * (m + k).choose k * (2 * k).choose k : ℕ) : ℤ) * (-16 : ℤ) ^ k : ZMod (p ^ 2))) = 0 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ 2)).mpr (by simpa using hdvd_re)
    simpa [Int.cast_sum] using this
  rw [← hcl_z, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hterm := clausen_coeff_mod_p2_small hp hp2 (n := m) (by rw [h2m]) hkm
  have hmul : (((m.choose k * (m + k).choose k * (2 * k).choose k : ℕ) : ℤ) *
      (-16 : ℤ) ^ k : ZMod (p ^ 2)) =
      (((m.choose k * (m + k).choose k : ℕ) : ℤ) * (-16 : ℤ) ^ k : ZMod (p ^ 2)) *
        (((2 * k).choose k : ℕ) : ZMod (p ^ 2)) := by
    push_cast; ring
  rw [hmul, hterm]
  push_cast; ring

private lemma prod_block_mod_p2 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (i : ℕ) :
    (∏ t ∈ Ico 1 p, ((i * p + t : ℕ) : ZMod (p ^ 2))) =
    ((p - 1).factorial : ZMod (p ^ 2)) := by
  have hp2_zero : ((p : ZMod (p ^ 2)) ^ 2) = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_self]
  have hexpand : ∀ (s : Finset ℕ) (c : ZMod (p ^ 2)), c ^ 2 = 0 →
      ∏ t ∈ s, ((t : ZMod (p ^ 2)) + c) =
      (∏ t ∈ s, (t : ZMod (p ^ 2))) +
        c * ∑ t ∈ s, ∏ u ∈ s.erase t, (u : ZMod (p ^ 2)) := by
    intro s c hc
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, ih, Finset.prod_insert ha, Finset.sum_insert ha,
        Finset.erase_insert ha]
      have hsum_er : ∑ t ∈ s, ∏ u ∈ (insert a s).erase t, (u : ZMod (p ^ 2)) =
          (a : ZMod (p ^ 2)) * ∑ t ∈ s, ∏ u ∈ s.erase t, (u : ZMod (p ^ 2)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro t ht
        have hat : a ≠ t := fun h => ha (h ▸ ht)
        rw [Finset.erase_insert_of_ne hat, Finset.prod_insert (fun h => ha (Finset.mem_of_mem_erase h))]
      rw [hsum_er]
      linear_combination (∑ t ∈ s, ∏ u ∈ s.erase t, (u : ZMod (p ^ 2))) * hc
  have hic2 : ((i : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) ^ 2 = 0 := by
    rw [mul_pow, hp2_zero, mul_zero]
  have h1 : (∏ t ∈ Ico 1 p, ((i * p + t : ℕ) : ZMod (p ^ 2))) =
      ∏ t ∈ Ico 1 p, ((t : ZMod (p ^ 2)) + (i : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) := by
    apply Finset.prod_congr rfl; intro t _; push_cast; ring
  rw [h1, hexpand _ _ hic2]
  have hfac : (∏ t ∈ Ico 1 p, (t : ZMod (p ^ 2))) = ((p - 1).factorial : ZMod (p ^ 2)) := by
    rw [← Nat.cast_prod]
    congr 1
    have hnat : ∀ n : ℕ, ∏ t ∈ Ico 1 (n + 1), t = n.factorial := by
      intro n
      induction n with
      | zero => simp
      | succ k ih =>
        rw [Finset.prod_Ico_succ_top (by omega), ih, Nat.factorial_succ, mul_comm]
    simpa [Nat.sub_add_cancel hp.one_le] using hnat (p - 1)
  rw [hfac]
  suffices hsum_dvd : p ∣ ∑ t ∈ Ico 1 p, ∏ u ∈ (Ico 1 p).erase t, u by
    rcases hsum_dvd with ⟨q, hq⟩
    have hsum_cast : (∑ t ∈ Ico 1 p, ∏ u ∈ (Ico 1 p).erase t, (u : ZMod (p ^ 2))) =
        (p : ZMod (p ^ 2)) * (q : ZMod (p ^ 2)) := by
      have := congrArg (Nat.cast (R := ZMod (p ^ 2))) hq
      simpa [Nat.cast_sum, Nat.cast_prod, Nat.cast_mul] using this
    rw [hsum_cast]
    linear_combination (i : ZMod (p ^ 2)) * (q : ZMod (p ^ 2)) * hp2_zero
  rw [← ZMod.natCast_eq_zero_iff]
  have : Fact p.Prime := ⟨hp⟩
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    rw [Ne, ← Nat.cast_ofNat, ZMod.natCast_eq_zero_iff]
    have h2_lt : 2 < p := by have := hp.two_le; omega
    exact Nat.not_dvd_of_pos_of_lt (by norm_num) h2_lt
  apply (mul_eq_zero.mp _).resolve_left h2_ne
  have hS : (∑ t ∈ Ico 1 p, ∏ u ∈ (Ico 1 p).erase t, (u : ZMod p)) =
      ∑ t ∈ Ico 1 p, ∏ u ∈ (Ico 1 p).erase (p - t), (u : ZMod p) := by
    apply Finset.sum_bij (fun t _ => p - t)
    · intro t ht; simp only [mem_Ico] at ht ⊢; omega
    · intro t1 ht1 t2 ht2 h; simp only [mem_Ico] at ht1 ht2; omega
    · intro t ht; refine ⟨p - t, ?_, ?_⟩ <;> (simp only [mem_Ico] at ht ⊢; omega)
    · intro t ht; simp only [mem_Ico] at ht; congr 2; omega
  have hpair : ∀ t ∈ Ico 1 p,
      (∏ u ∈ (Ico 1 p).erase t, (u : ZMod p)) +
      (∏ u ∈ (Ico 1 p).erase (p - t), (u : ZMod p)) = 0 := by
    intro t ht
    simp only [mem_Ico] at ht
    have ht_ne : (t : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt ht.1 ht.2
    have hpt_eq : ((p - t : ℕ) : ZMod p) = -(t : ZMod p) := by
      have : (p - t) + t = p := Nat.sub_add_cancel (le_of_lt ht.2)
      have hc := congrArg (Nat.cast (R := ZMod p)) this
      simp only [Nat.cast_add, ZMod.natCast_self] at hc
      exact eq_neg_of_add_eq_zero_left hc
    have hmul1 : (t : ZMod p) * ∏ u ∈ (Ico 1 p).erase t, (u : ZMod p) =
        ∏ u ∈ Ico 1 p, (u : ZMod p) := Finset.mul_prod_erase _ _ (mem_Ico.mpr ht)
    have hpt_mem : p - t ∈ Ico 1 p := mem_Ico.mpr ⟨by omega, by omega⟩
    have hmul2 : ((p - t : ℕ) : ZMod p) * ∏ u ∈ (Ico 1 p).erase (p - t), (u : ZMod p) =
        ∏ u ∈ Ico 1 p, (u : ZMod p) := Finset.mul_prod_erase _ _ hpt_mem
    rw [hpt_eq] at hmul2
    apply (mul_eq_zero.mp _).resolve_left ht_ne
    linear_combination hmul1 - hmul2
  rw [Nat.cast_sum]
  simp_rw [Nat.cast_prod]
  have h2sum : (2 : ZMod p) * (∑ t ∈ Ico 1 p, ∏ u ∈ (Ico 1 p).erase t, (u : ZMod p)) =
      ∑ t ∈ Ico 1 p, ((∏ u ∈ (Ico 1 p).erase t, (u : ZMod p)) +
        (∏ u ∈ (Ico 1 p).erase (p - t), (u : ZMod p))) := by
    rw [Finset.sum_add_distrib, ← hS]; ring
  rw [h2sum]
  exact Finset.sum_eq_zero hpair

private lemma factorial_block_decomp (p a r : ℕ) (hp : 0 < p) (hr : r < p) :
    (a * p + r).factorial =
    p ^ a * a.factorial * (∏ i ∈ range a, ∏ t ∈ Ico 1 p, (i * p + t)) *
      (∏ t ∈ Ico 1 (r + 1), (a * p + t)) := by
  induction r with
  | zero =>
    simp only [add_zero, Ico_self, prod_empty, mul_one]
    induction a with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul, Finset.prod_range_succ, Nat.factorial_succ, pow_succ]
      have hstep : ∀ m : ℕ, (k * p + m).factorial =
          (k * p).factorial * ∏ t ∈ Ico 1 (m + 1), (k * p + t) := by
        intro m
        induction m with
        | zero => simp
        | succ j ihj =>
          rw [show k * p + (j + 1) = (k * p + j) + 1 by omega, Nat.factorial_succ, ihj]
          conv_rhs => rw [Finset.prod_Ico_succ_top (by omega : 1 ≤ j + 1)]
          ring
      have hp1 : p = (p - 1) + 1 := (Nat.sub_add_cancel hp).symm
      rw [hstep p]
      conv_lhs => rw [hp1]
      rw [Finset.prod_Ico_succ_top (by omega), ← hp1, ih]
      have hlast : k * p + p = (k + 1) * p := by ring
      rw [hlast]
      ring
  | succ j ih =>
    have hj : j < p := by omega
    rw [show a * p + (j + 1) = (a * p + j) + 1 by omega, Nat.factorial_succ, ih hj]
    conv_rhs => rw [Finset.prod_Ico_succ_top (by omega : 1 ≤ j + 1)]
    ring

private lemma prod_Ico_one_succ (r : ℕ) : ∏ t ∈ Ico 1 (r + 1), t = r.factorial := by
  induction r with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_Ico_succ_top (by omega : 1 ≤ k + 1), ih, Nat.factorial_succ, mul_comm]

private def harmZMod (p r : ℕ) : ZMod p :=
  ∑ t ∈ Ico 1 (r + 1), (t : ZMod p)⁻¹

private lemma centralBinom_cube_lucas_p2 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (a : ℕ) {b : ℕ} (hb : b ≤ (p - 1) / 2) :
    let hval : ℕ := (harmZMod p (2 * b) - harmZMod p b).val
    (((2 * (a * p + b)).choose (a * p + b) : ℕ) : ZMod (p ^ 2)) ^ 3 =
    (((2 * a).choose a : ℕ) : ZMod (p ^ 2)) ^ 3 * (((2 * b).choose b : ℕ) : ZMod (p ^ 2)) ^ 3 *
      (1 + 6 * (a : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) * (hval : ZMod (p ^ 2))) := by
  have : Fact p.Prime := ⟨hp⟩
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  have h2b_lt : 2 * b < p := by omega
  have hb_lt : b < p := by omega
  intro hval
  have hlin :
      (((2 * (a * p + b)).choose (a * p + b) : ℕ) : ZMod (p ^ 2)) =
      (((2 * a).choose a : ℕ) : ZMod (p ^ 2)) * (((2 * b).choose b : ℕ) : ZMod (p ^ 2)) *
        (1 + 2 * (a : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) * (hval : ZMod (p ^ 2))) := by
    have hfact_N : (2 * (a * p + b)).choose (a * p + b) * ((a * p + b).factorial ^ 2) =
        (2 * (a * p + b)).factorial := by
      have h := Nat.choose_mul_factorial_mul_factorial (show a * p + b ≤ 2 * (a * p + b) by omega)
      rw [show 2 * (a * p + b) - (a * p + b) = a * p + b by omega] at h
      simpa [sq, mul_assoc] using h
    have hfact_a : (2 * a).choose a * (a.factorial ^ 2) = (2 * a).factorial := by
      have h := Nat.choose_mul_factorial_mul_factorial (show a ≤ 2 * a by omega)
      rw [show 2 * a - a = a by omega] at h
      simpa [sq, mul_assoc] using h
    have hfact_b : (2 * b).choose b * (b.factorial ^ 2) = (2 * b).factorial := by
      have h := Nat.choose_mul_factorial_mul_factorial (show b ≤ 2 * b by omega)
      rw [show 2 * b - b = b by omega] at h
      simpa [sq, mul_assoc] using h
    have hd1 := factorial_block_decomp p (2 * a) (2 * b) hp.pos h2b_lt
    have hd2 := factorial_block_decomp p a b hp.pos hb_lt
    rw [show 2 * (a * p + b) = 2 * a * p + 2 * b by ring] at hfact_N
    rw [hd1, hd2] at hfact_N
    have hcancel_pos : 0 < p ^ (2 * a) * a.factorial ^ 2 :=
      Nat.mul_pos (pow_pos hp.pos _) (pow_pos (Nat.factorial_pos a) _)
    have hfact_red :
        (2 * (a * p + b)).choose (a * p + b) *
          ((∏ i ∈ range a, ∏ t ∈ Ico 1 p, (i * p + t)) ^ 2 *
           (∏ t ∈ Ico 1 (b + 1), (a * p + t)) ^ 2) =
        (2 * a).choose a *
          ((∏ i ∈ range (2 * a), ∏ t ∈ Ico 1 p, (i * p + t)) *
           (∏ t ∈ Ico 1 (2 * b + 1), (2 * a * p + t))) := by
      apply Nat.eq_of_mul_eq_mul_left hcancel_pos
      calc p ^ (2 * a) * a.factorial ^ 2 *
            ((2 * (a * p + b)).choose (a * p + b) *
              ((∏ i ∈ range a, ∏ t ∈ Ico 1 p, (i * p + t)) ^ 2 *
               (∏ t ∈ Ico 1 (b + 1), (a * p + t)) ^ 2))
          = (2 * a * p + 2 * b).choose (a * p + b) *
              (p ^ a * a.factorial * (∏ i ∈ range a, ∏ t ∈ Ico 1 p, (i * p + t)) *
                ∏ t ∈ Ico 1 (b + 1), (a * p + t)) ^ 2 := by
              rw [show 2 * (a * p + b) = 2 * a * p + 2 * b by ring, pow_mul]; ring
        _ = p ^ (2 * a) * (2 * a).factorial *
              (∏ i ∈ range (2 * a), ∏ t ∈ Ico 1 p, (i * p + t)) *
              ∏ t ∈ Ico 1 (2 * b + 1), (2 * a * p + t) := hfact_N
        _ = p ^ (2 * a) * ((2 * a).choose a * a.factorial ^ 2) *
              (∏ i ∈ range (2 * a), ∏ t ∈ Ico 1 p, (i * p + t)) *
              ∏ t ∈ Ico 1 (2 * b + 1), (2 * a * p + t) := by rw [← hfact_a]
        _ = p ^ (2 * a) * a.factorial ^ 2 *
              ((2 * a).choose a *
                ((∏ i ∈ range (2 * a), ∏ t ∈ Ico 1 p, (i * p + t)) *
                 ∏ t ∈ Ico 1 (2 * b + 1), (2 * a * p + t))) := by ring
    have hred_z := congrArg (Nat.cast (R := ZMod (p ^ 2))) hfact_red
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_prod] at hred_z
    have hblk_a : (∏ i ∈ range a, ∏ t ∈ Ico 1 p, ((i * p + t : ℕ) : ZMod (p ^ 2))) =
        ((p - 1).factorial : ZMod (p ^ 2)) ^ a := by
      rw [Finset.prod_congr rfl (fun i _ => prod_block_mod_p2 hp hp2 i)]
      simp
    have hblk_2a : (∏ i ∈ range (2 * a), ∏ t ∈ Ico 1 p, ((i * p + t : ℕ) : ZMod (p ^ 2))) =
        ((p - 1).factorial : ZMod (p ^ 2)) ^ (2 * a) := by
      rw [Finset.prod_congr rfl (fun i _ => prod_block_mod_p2 hp hp2 i)]
      simp
    rw [hblk_a, hblk_2a] at hred_z
    have hpart : ∀ (c r : ℕ), r < p →
        (∏ t ∈ Ico 1 (r + 1), ((c * p + t : ℕ) : ZMod (p ^ 2))) =
        (r.factorial : ZMod (p ^ 2)) *
          (1 + (c : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) * ((harmZMod p r).val : ZMod (p ^ 2))) := by
      intro c r hr
      have hp2_zero : ((p : ZMod (p ^ 2)) ^ 2) = 0 := by
        rw [← Nat.cast_pow, ZMod.natCast_self]
      have hexpand : ∀ (s : Finset ℕ) (w : ZMod (p ^ 2)), w ^ 2 = 0 →
          ∏ t ∈ s, ((t : ZMod (p ^ 2)) + w) =
          (∏ t ∈ s, (t : ZMod (p ^ 2))) +
            w * ∑ t ∈ s, ∏ u ∈ s.erase t, (u : ZMod (p ^ 2)) := by
        intro s w hw
        induction s using Finset.induction_on with
        | empty => simp
        | @insert x s hx ih =>
          rw [Finset.prod_insert hx, ih, Finset.prod_insert hx, Finset.sum_insert hx,
            Finset.erase_insert hx]
          have hsum_er : ∑ t ∈ s, ∏ u ∈ (insert x s).erase t, (u : ZMod (p ^ 2)) =
              (x : ZMod (p ^ 2)) * ∑ t ∈ s, ∏ u ∈ s.erase t, (u : ZMod (p ^ 2)) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro t ht
            have hxt : x ≠ t := fun h => hx (h ▸ ht)
            rw [Finset.erase_insert_of_ne hxt,
              Finset.prod_insert (fun h => hx (Finset.mem_of_mem_erase h))]
          rw [hsum_er]
          linear_combination (∑ t ∈ s, ∏ u ∈ s.erase t, (u : ZMod (p ^ 2))) * hw
      have h1 : (∏ t ∈ Ico 1 (r + 1), ((c * p + t : ℕ) : ZMod (p ^ 2))) =
          ∏ t ∈ Ico 1 (r + 1), ((t : ZMod (p ^ 2)) + (c : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) := by
        apply Finset.prod_congr rfl; intro t _; push_cast; ring
      rw [h1, hexpand _ _ (by rw [mul_pow, hp2_zero, mul_zero])]
      have hfac_r : (∏ t ∈ Ico 1 (r + 1), (t : ZMod (p ^ 2))) = (r.factorial : ZMod (p ^ 2)) := by
        rw [← Nat.cast_prod, prod_Ico_one_succ]
      rw [hfac_r]
      have hmodp :
          ((∑ t ∈ Ico 1 (r + 1), ∏ u ∈ (Ico 1 (r + 1)).erase t, u : ℕ) : ZMod p) =
          (r.factorial : ZMod p) * ((harmZMod p r).val : ZMod p) := by
        rw [ZMod.natCast_zmod_val, Nat.cast_sum]
        simp only [harmZMod, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro t ht
        simp only [mem_Ico] at ht
        have ht_ne : (t : ZMod p) ≠ 0 := by
          rw [Ne, ZMod.natCast_eq_zero_iff]
          exact Nat.not_dvd_of_pos_of_lt ht.1 (by omega)
        have hfac_p : (∏ u ∈ Ico 1 (r + 1), (u : ZMod p)) = (r.factorial : ZMod p) := by
          rw [← Nat.cast_prod, prod_Ico_one_succ]
        have hmul : (t : ZMod p) * (∏ u ∈ (Ico 1 (r + 1)).erase t, (u : ZMod p)) =
            (r.factorial : ZMod p) := by
          rw [← hfac_p]
          exact Finset.mul_prod_erase _ _ (mem_Ico.mpr ht)
        rw [Nat.cast_prod]
        apply mul_left_cancel₀ ht_ne
        rw [hmul, mul_left_comm, mul_inv_cancel₀ ht_ne, mul_one]
      have hdvd_p : (p : ℤ) ∣
          ((∑ t ∈ Ico 1 (r + 1), ∏ u ∈ (Ico 1 (r + 1)).erase t, u : ℕ) : ℤ) -
          ((r.factorial * (harmZMod p r).val : ℕ) : ℤ) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        simpa [Nat.cast_mul] using sub_eq_zero.mpr hmodp
      rcases hdvd_p with ⟨q, hq⟩
      have hq_z := congrArg (Int.cast (R := ZMod (p ^ 2))) hq
      push_cast at hq_z
      have hdiff_p : (p : ZMod (p ^ 2)) *
          ((∑ t ∈ Ico 1 (r + 1), ∏ u ∈ (Ico 1 (r + 1)).erase t, (u : ZMod (p ^ 2))) -
            (r.factorial : ZMod (p ^ 2)) * ((harmZMod p r).val : ZMod (p ^ 2))) = 0 := by
        rw [hq_z]
        linear_combination (q : ZMod (p ^ 2)) * hp2_zero
      linear_combination (c : ZMod (p ^ 2)) * hdiff_p
    rw [hpart (2 * a) (2 * b) h2b_lt, hpart a b hb_lt] at hred_z
    have hp2_zero : ((p : ZMod (p ^ 2)) ^ 2) = 0 := by
      rw [← Nat.cast_pow, ZMod.natCast_self]
    have hval_p : (p : ZMod (p ^ 2)) * ((harmZMod p (2 * b)).val : ZMod (p ^ 2)) -
        (p : ZMod (p ^ 2)) * ((harmZMod p b).val : ZMod (p ^ 2)) =
        (p : ZMod (p ^ 2)) * (hval : ZMod (p ^ 2)) := by
      have hd : (p : ℤ) ∣
          (((harmZMod p (2 * b)).val : ℤ) - ((harmZMod p b).val : ℤ)) - (hval : ℤ) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        simp [hval]
      rcases hd with ⟨q, hq⟩
      have hqz := congrArg (Int.cast (R := ZMod (p ^ 2))) hq
      push_cast at hqz
      linear_combination (p : ZMod (p ^ 2)) * hqz + (q : ZMod (p ^ 2)) * hp2_zero
    have hcop_D : IsCoprime ((((p - 1).factorial ^ (2 * a) * b.factorial ^ 2 : ℕ) : ℤ)) (p : ℤ) := by
      have hfact_cop : ∀ n < p, Nat.Coprime n.factorial p := by
        intro n hn
        induction n with
        | zero => simp
        | succ k ih =>
          rw [Nat.factorial_succ]
          exact ((hp.coprime_iff_not_dvd.mpr
            (Nat.not_dvd_of_pos_of_lt (Nat.succ_pos k) hn)).symm).mul_left (ih (by omega))
      have h1 : Nat.Coprime (p - 1).factorial p := hfact_cop (p - 1) (Nat.sub_lt hp.pos Nat.one_pos)
      have h2 : Nat.Coprime b.factorial p := hfact_cop b hb_lt
      have hnat : Nat.Coprime ((p - 1).factorial ^ (2 * a) * b.factorial ^ 2) p :=
        (h1.pow_left _).mul_left (h2.pow_left _)
      simpa using hnat.isCoprime
    have hcop_D2 : IsCoprime ((((p - 1).factorial ^ (2 * a) * b.factorial ^ 2 : ℕ) : ℤ)) ((p : ℤ) ^ 2) :=
      hcop_D.pow_right
    rcases hcop_D2 with ⟨u, v, huv⟩
    have hD_inv : (u : ZMod (p ^ 2)) *
        ((((p - 1).factorial : ZMod (p ^ 2)) ^ (2 * a)) * ((b.factorial : ZMod (p ^ 2)) ^ 2)) = 1 := by
      have h1 := congrArg (Int.cast (R := ZMod (p ^ 2))) huv
      have hp0 : (((p : ℤ) ^ 2 : ℤ) : ZMod (p ^ 2)) = 0 := by
        rw [← Nat.cast_pow, Int.cast_natCast, ZMod.natCast_self]
      simpa [Int.cast_add, Int.cast_mul, hp0] using h1
    have hfact_bz : ((2 * b).choose b : ZMod (p ^ 2)) * ((b.factorial : ZMod (p ^ 2)) ^ 2) =
        ((2 * b).factorial : ZMod (p ^ 2)) := by
      have := congrArg (Nat.cast (R := ZMod (p ^ 2))) hfact_b
      simpa [Nat.cast_mul, Nat.cast_pow] using this
    have hstep1 :
        (((2 * (a * p + b)).choose (a * p + b) : ℕ) : ZMod (p ^ 2)) *
          (1 + 2 * (a : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) * ((harmZMod p b).val : ZMod (p ^ 2))) =
        (((2 * a).choose a : ℕ) : ZMod (p ^ 2)) * (((2 * b).choose b : ℕ) : ZMod (p ^ 2)) *
          (1 + 2 * (a : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) * ((harmZMod p (2 * b)).val : ZMod (p ^ 2))) := by
      have hmul_eq :
          (((2 * (a * p + b)).choose (a * p + b) : ℕ) : ZMod (p ^ 2)) *
            (1 + 2 * (a : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) * ((harmZMod p b).val : ZMod (p ^ 2))) *
            ((((p - 1).factorial : ZMod (p ^ 2)) ^ (2 * a)) * ((b.factorial : ZMod (p ^ 2)) ^ 2)) =
          (((2 * a).choose a : ℕ) : ZMod (p ^ 2)) * (((2 * b).choose b : ℕ) : ZMod (p ^ 2)) *
            (1 + 2 * (a : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) * ((harmZMod p (2 * b)).val : ZMod (p ^ 2))) *
            ((((p - 1).factorial : ZMod (p ^ 2)) ^ (2 * a)) * ((b.factorial : ZMod (p ^ 2)) ^ 2)) := by
        have hpow2 : (((p - 1).factorial : ZMod (p ^ 2)) ^ a) ^ 2 =
            ((p - 1).factorial : ZMod (p ^ 2)) ^ (2 * a) := by
          rw [← pow_mul, mul_comm]
        rw [hpow2] at hred_z
        rw [← hfact_bz] at hred_z
        push_cast at hred_z
        linear_combination hred_z -
          (((2 * (a * p + b)).choose (a * p + b) : ℕ) : ZMod (p ^ 2)) *
            (((p - 1).factorial : ZMod (p ^ 2)) ^ (2 * a)) * ((b.factorial : ZMod (p ^ 2)) ^ 2) *
            ((a : ZMod (p ^ 2)) ^ 2 * ((harmZMod p b).val : ZMod (p ^ 2)) ^ 2) * hp2_zero
      have hcancel := congrArg (fun z => (u : ZMod (p ^ 2)) * z) hmul_eq
      linear_combination hcancel -
        ((((2 * (a * p + b)).choose (a * p + b) : ℕ) : ZMod (p ^ 2)) *
          (1 + 2 * (a : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) * ((harmZMod p b).val : ZMod (p ^ 2))) -
        (((2 * a).choose a : ℕ) : ZMod (p ^ 2)) * (((2 * b).choose b : ℕ) : ZMod (p ^ 2)) *
          (1 + 2 * (a : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) * ((harmZMod p (2 * b)).val : ZMod (p ^ 2)))) * hD_inv
    have h1 := congrArg (fun z => z * (1 - 2 * (a : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) *
        ((harmZMod p b).val : ZMod (p ^ 2)))) hstep1
    linear_combination h1 +
      4 * (((2 * (a * p + b)).choose (a * p + b) : ℕ) : ZMod (p ^ 2)) *
        (a : ZMod (p ^ 2)) ^ 2 * ((harmZMod p b).val : ZMod (p ^ 2)) ^ 2 * hp2_zero -
      4 * (((2 * a).choose a : ℕ) : ZMod (p ^ 2)) * (((2 * b).choose b : ℕ) : ZMod (p ^ 2)) *
        (a : ZMod (p ^ 2)) ^ 2 * ((harmZMod p (2 * b)).val : ZMod (p ^ 2)) *
        ((harmZMod p b).val : ZMod (p ^ 2)) * hp2_zero +
      2 * (((2 * a).choose a : ℕ) : ZMod (p ^ 2)) * (((2 * b).choose b : ℕ) : ZMod (p ^ 2)) *
        (a : ZMod (p ^ 2)) * hval_p
  have hp2_zero : ((p : ZMod (p ^ 2)) ^ 2) = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_self]
  rw [hlin, mul_pow, mul_pow]
  set x : ZMod (p ^ 2) := (a : ZMod (p ^ 2)) * (hval : ZMod (p ^ 2))
  have hcube : (1 + 2 * (a : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) * (hval : ZMod (p ^ 2))) ^ 3 =
      1 + 6 * (a : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) * (hval : ZMod (p ^ 2)) := by
    linear_combination (12 * x ^ 2 + 8 * x ^ 3 * (p : ZMod (p ^ 2))) * hp2_zero
  rw [hcube]

lemma block_sum_dvd_p2 {p : ℕ} (hp : p.Prime)
    (hp7 : p % 7 = 3 ∨ p % 7 = 5 ∨ p % 7 = 6) (a : ℕ) :
    p ^ 2 ∣ ∑ b ∈ range ((p - 1) / 2 + 1), ((2 * (a * p + b)).choose (a * p + b)) ^ 3 := by
  have hp2 : p ≠ 2 := by intro h; subst h; omega
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  set m : ℕ := (p - 1) / 2
  have h2m : 2 * m + 1 = p := by omega
  have hS0 : (∑ b ∈ range (m + 1), (((2 * b).choose b : ℕ) : ZMod (p ^ 2)) ^ 3) = 0 := by
    have := (ZMod.natCast_eq_zero_iff _ (p ^ 2)).mpr (sum_half_dvd_p2 hp hp7)
    simpa [Nat.cast_sum, Nat.cast_pow] using this
  set S1_term : ℕ → ZMod (p ^ 2) := fun b =>
    (((2 * b).choose b : ℕ) : ZMod (p ^ 2)) ^ 3 *
      (((harmZMod p (2 * b) - harmZMod p b).val : ℕ) : ZMod (p ^ 2))
  have h6pS1 : (6 : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) * (∑ b ∈ range (m + 1), S1_term b) = 0 := by
    by_cases hp3 : p = 3
    · subst hp3
      have h18 : (6 : ZMod (3 ^ 2)) * ((3 : ℕ) : ZMod (3 ^ 2)) = 0 := by decide
      rw [h18, zero_mul]
    · -- p ≥ 5: use Clausen at n = p + m together with Schur (Leval_three_halves_eq_zero_mod_p)!
      have hdvd_re : ((p : ℤ) ^ 2) ∣ ((Leval (p + m) ZOmega.x0) ^ 2).re :=
        FpOmega.dvd_sq_re_of_ofZOmega_eq_zero _ (Leval_three_halves_eq_zero_mod_p hp hp7)
      have hcl := congrArg ZOmega.re (clausen_eval (p + m) ZOmega.x0)
      rw [ZOmega.x0_mul_x0_sub_one] at hcl
      have hre_sum : (∑ k ∈ range (p + m + 1),
          (((p + m).choose k * (p + m + k).choose k * (2 * k).choose k : ℕ) : ZOmega) *
            ((-16 : ℤ) : ZOmega) ^ k).re =
          ∑ k ∈ range (p + m + 1),
            (((p + m).choose k * (p + m + k).choose k * (2 * k).choose k : ℕ) : ℤ) *
              (-16 : ℤ) ^ k := by
        have hre_pow : ∀ k : ℕ, (((-16 : ℤ) : ZOmega) ^ k) = (((-16 : ℤ) ^ k : ℤ) : ZOmega) := by
          intro k; push_cast; rfl
        simp_rw [hre_pow]
        have hsum : ∀ (s : Finset ℕ) (f : ℕ → ℤ),
            (∑ k ∈ s, (f k : ZOmega)).re = ∑ k ∈ s, f k := by
          intro s f
          induction s using Finset.induction_on with
          | empty => simp
          | @insert x t hx ih => simp [Finset.sum_insert hx, ih]
        simpa [Int.cast_mul] using hsum (range (p + m + 1))
          (fun k => (((p + m).choose k * (p + m + k).choose k * (2 * k).choose k : ℕ) : ℤ) *
            (-16 : ℤ) ^ k)
      rw [hre_sum] at hcl
      rw [hcl] at hdvd_re
      have hcl_z : (∑ k ∈ range (p + m + 1),
          ((((p + m).choose k * (p + m + k).choose k * (2 * k).choose k : ℕ) : ℤ) *
            (-16 : ℤ) ^ k : ZMod (p ^ 2))) = 0 := by
        have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ 2)).mpr (by simpa using hdvd_re)
        simpa [Int.cast_sum] using this
      have hsplit : (∑ k ∈ range (p + m + 1),
          ((((p + m).choose k * (p + m + k).choose k * (2 * k).choose k : ℕ) : ℤ) *
            (-16 : ℤ) ^ k : ZMod (p ^ 2))) =
          (∑ k ∈ range (m + 1), (((2 * k).choose k : ℕ) : ZMod (p ^ 2)) ^ 3) +
          0 +
          (-8 : ZMod (p ^ 2)) * (∑ b ∈ range (m + 1),
            (((2 * (1 * p + b)).choose (1 * p + b) : ℕ) : ZMod (p ^ 2)) ^ 3) := by
        have h1 : range (p + m + 1) = range p ∪ Ico p (p + m + 1) := by
          ext k; simp only [mem_range, mem_union, mem_Ico]; omega
        have hd1 : Disjoint (range p) (Ico p (p + m + 1)) := by
          rw [Finset.disjoint_left]; intro k hk1 hk2; simp only [mem_range, mem_Ico] at hk1 hk2; omega
        have h2 : range p = range (m + 1) ∪ Ico (m + 1) p := by
          ext k; simp only [mem_range, mem_union, mem_Ico]; omega
        have hd2 : Disjoint (range (m + 1)) (Ico (m + 1) p) := by
          rw [Finset.disjoint_left]; intro k hk1 hk2; simp only [mem_range, mem_Ico] at hk1 hk2; omega
        rw [h1, Finset.sum_union hd1, h2, Finset.sum_union hd2]
        congr 1
        · congr 1
          · apply Finset.sum_congr rfl
            intro k hk
            have hkm : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hk)
            have h3p : p ∣ 2 * (p + m) + 1 := ⟨3, by omega⟩
            have ht := clausen_coeff_mod_p2_small hp hp2 h3p hkm
            have hmul : ((((p + m).choose k * (p + m + k).choose k * (2 * k).choose k : ℕ) : ℤ) *
                (-16 : ℤ) ^ k : ZMod (p ^ 2)) =
                ((((p + m).choose k * (p + m + k).choose k : ℕ) : ℤ) *
                  (-16 : ℤ) ^ k : ZMod (p ^ 2)) * (((2 * k).choose k : ℕ) : ZMod (p ^ 2)) := by
              push_cast; ring
            rw [hmul, ht]; ring
          · apply Finset.sum_eq_zero
            intro k hk
            simp only [mem_Ico] at hk
            have ht := clausen_coeff_mod_p2_upper hp hp2 (k := k) (by omega) (by omega)
            have hmul : ((((p + m).choose k * (p + m + k).choose k * (2 * k).choose k : ℕ) : ℤ) *
                (-16 : ℤ) ^ k : ZMod (p ^ 2)) =
                ((((p + m).choose k * (p + m + k).choose k : ℕ) : ℤ) *
                  (-16 : ℤ) ^ k : ZMod (p ^ 2)) * (((2 * k).choose k : ℕ) : ZMod (p ^ 2)) := by
              push_cast; ring
            rw [hmul, ht]
            have hdv : p ∣ (2 * k).choose k := by
              simpa using carry_vanish_dvd hp hp2 0 (b := k) (by omega) hk.2
            rcases hdv with ⟨q, hq⟩
            have hcube0 : (((2 * k).choose k : ℕ) : ZMod (p ^ 2)) ^ 3 = 0 := by
              rw [hq, Nat.cast_mul, mul_pow]
              have hp3_0 : (p : ZMod (p ^ 2)) ^ 3 = 0 := by
                rw [show (p : ZMod (p ^ 2)) ^ 3 = ((p ^ 2 : ℕ) : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) by
                  push_cast; ring, ZMod.natCast_self, zero_mul]
              rw [hp3_0, zero_mul]
            linear_combination (-8 : ZMod (p ^ 2)) * hcube0
        · rw [Finset.mul_sum]
          apply Finset.sum_bij (fun k _ => k - p)
          · intro k hk; simp only [mem_Ico, mem_range] at hk ⊢; omega
          · intro k1 hk1 k2 hk2 h; simp only [mem_Ico] at hk1 hk2; omega
          · intro b hb; refine ⟨p + b, ?_, by omega⟩; simp only [mem_range, mem_Ico] at hb ⊢; omega
          · intro k hk
            simp only [mem_Ico] at hk
            have hk_eq : 1 * p + (k - p) = k := by omega
            rw [hk_eq]
            have ht := clausen_coeff_mod_p2_upper hp hp2 (k := k) (by omega) (by omega)
            have hmul : ((((p + m).choose k * (p + m + k).choose k * (2 * k).choose k : ℕ) : ℤ) *
                (-16 : ℤ) ^ k : ZMod (p ^ 2)) =
                ((((p + m).choose k * (p + m + k).choose k : ℕ) : ℤ) *
                  (-16 : ℤ) ^ k : ZMod (p ^ 2)) * (((2 * k).choose k : ℕ) : ZMod (p ^ 2)) := by
              push_cast; ring
            rw [hmul, ht]; ring
      rw [hsplit, hS0, zero_add, zero_add] at hcl_z
      have hblk1 : (∑ b ∈ range (m + 1),
          (((2 * (1 * p + b)).choose (1 * p + b) : ℕ) : ZMod (p ^ 2)) ^ 3) =
          8 * (∑ b ∈ range (m + 1), (((2 * b).choose b : ℕ) : ZMod (p ^ 2)) ^ 3) +
          8 * (6 * (p : ZMod (p ^ 2)) * (∑ b ∈ range (m + 1), S1_term b)) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro b hb
        have hbm : b ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hb)
        rw [centralBinom_cube_lucas_p2 hp hp2 1 hbm]
        have hc21 : (((2 * 1).choose 1 : ℕ) : ZMod (p ^ 2)) ^ 3 = 8 := by norm_num
        rw [hc21]
        simp only [Nat.cast_one, mul_one, S1_term]
        ring
      rw [hblk1, hS0, mul_zero, zero_add] at hcl_z
      have hcop64 : IsCoprime (-64 : ℤ) ((p : ℤ) ^ 2) := by
        have hnat : Nat.Coprime 64 p := by
          rw [show (64 : ℕ) = 2 ^ 6 by norm_num]
          exact (hp.coprime_iff_not_dvd.mpr fun h => by
            have := Nat.le_of_dvd (by norm_num) h; omega).symm.pow_left 6
        exact (by simpa using hnat.isCoprime.neg_left : IsCoprime (-64 : ℤ) (p : ℤ)).pow_right
      rcases hcop64 with ⟨u, v, huv⟩
      have hinv64 : (u : ZMod (p ^ 2)) * (-64 : ZMod (p ^ 2)) = 1 := by
        have h1 := congrArg (Int.cast (R := ZMod (p ^ 2))) huv
        have hp0 : (((p : ℤ) ^ 2 : ℤ) : ZMod (p ^ 2)) = 0 := by
          rw [← Nat.cast_pow, Int.cast_natCast, ZMod.natCast_self]
        simpa [Int.cast_add, Int.cast_mul, hp0] using h1
      have h64_zero : (-64 : ZMod (p ^ 2)) *
          ((6 : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) * (∑ b ∈ range (m + 1), S1_term b)) = 0 := by
        linear_combination hcl_z
      calc (6 : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) * (∑ b ∈ range (m + 1), S1_term b)
          = ((u : ZMod (p ^ 2)) * (-64 : ZMod (p ^ 2))) *
              ((6 : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) * (∑ b ∈ range (m + 1), S1_term b)) := by
              rw [hinv64, one_mul]
        _ = (u : ZMod (p ^ 2)) * ((-64 : ZMod (p ^ 2)) *
              ((6 : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) * (∑ b ∈ range (m + 1), S1_term b))) := by
              ring
        _ = 0 := by rw [h64_zero, mul_zero]
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sum]
  simp_rw [Nat.cast_pow]
  have hsum_a : (∑ b ∈ range (m + 1),
      (((2 * (a * p + b)).choose (a * p + b) : ℕ) : ZMod (p ^ 2)) ^ 3) =
      (((2 * a).choose a : ℕ) : ZMod (p ^ 2)) ^ 3 *
        (∑ b ∈ range (m + 1), (((2 * b).choose b : ℕ) : ZMod (p ^ 2)) ^ 3) +
      (((2 * a).choose a : ℕ) : ZMod (p ^ 2)) ^ 3 * (a : ZMod (p ^ 2)) *
        ((6 : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) * (∑ b ∈ range (m + 1), S1_term b)) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro b hb
    have hbm : b ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hb)
    rw [centralBinom_cube_lucas_p2 hp hp2 a hbm]
    simp only [S1_term]
    ring
  rw [hsum_a, hS0, h6pS1]
  ring

lemma sum_blocks_dvd_p2 {p : ℕ} (hp : p.Prime)
    (hp7 : p % 7 = 3 ∨ p % 7 = 5 ∨ p % 7 = 6) (r : ℕ) :
    p ^ 2 ∣ ∑ k ∈ range (r * p + (p - 1) / 2 + 1), ((2 * k).choose k) ^ 3 := by
  have hp2 : p ≠ 2 := by intro h; subst h; omega
  set m : ℕ := (p - 1) / 2
  induction r with
  | zero =>
    simpa [m] using sum_half_dvd_p2 hp hp7
  | succ q ih =>
    have hqp : (q + 1) * p = q * p + p := by ring
    have h1 : range ((q + 1) * p + m + 1) =
        range ((q + 1) * p) ∪ Ico ((q + 1) * p) ((q + 1) * p + m + 1) := by
      ext k; simp only [mem_range, mem_union, mem_Ico]; omega
    have hd1 : Disjoint (range ((q + 1) * p)) (Ico ((q + 1) * p) ((q + 1) * p + m + 1)) := by
      rw [Finset.disjoint_left]; intro k hk1 hk2; simp only [mem_range, mem_Ico] at hk1 hk2; omega
    have h2 : range ((q + 1) * p) =
        range (q * p + m + 1) ∪ Ico (q * p + m + 1) ((q + 1) * p) := by
      ext k; simp only [mem_range, mem_union, mem_Ico]; omega
    have hd2 : Disjoint (range (q * p + m + 1)) (Ico (q * p + m + 1) ((q + 1) * p)) := by
      rw [Finset.disjoint_left]; intro k hk1 hk2; simp only [mem_range, mem_Ico] at hk1 hk2; omega
    rw [h1, Finset.sum_union hd1, h2, Finset.sum_union hd2]
    apply dvd_add
    · apply dvd_add ih
      apply Finset.dvd_sum
      intro k hk
      simp only [mem_Ico] at hk
      have hdv : p ∣ (2 * k).choose k := by
        have hk_eq : q * p + (k - q * p) = k := by omega
        rw [← hk_eq]
        exact carry_vanish_dvd hp hp2 q (b := k - q * p) (by omega) (by omega)
      rcases hdv with ⟨t, ht⟩
      refine ⟨p * t ^ 3, ?_⟩
      rw [ht]; ring
    · have hshift : ∑ k ∈ Ico ((q + 1) * p) ((q + 1) * p + m + 1), ((2 * k).choose k) ^ 3 =
          ∑ b ∈ range (m + 1), ((2 * ((q + 1) * p + b)).choose ((q + 1) * p + b)) ^ 3 := by
        apply Finset.sum_bij (fun k _ => k - (q + 1) * p)
        · intro k hk; simp only [mem_Ico, mem_range] at hk ⊢; omega
        · intro k1 hk1 k2 hk2 h; simp only [mem_Ico] at hk1 hk2; omega
        · intro b hb; refine ⟨(q + 1) * p + b, ?_, by omega⟩
          simp only [mem_range, mem_Ico] at hb ⊢; omega
        · intro k hk; simp only [mem_Ico] at hk; rw [Nat.add_sub_cancel' hk.1]
      rw [hshift]
      exact block_sum_dvd_p2 hp hp7 (q + 1)

end A079727C4

theorem Conjectures.Oeis.A079727Conjecture4 : (by
  classical
  exact
    let A := fun p : ℕ => p.Prime ∧ (p % 7 = 3 ∨ p % 7 = 5 ∨ p % 7 = 6)
    let a (n : ℕ) : ℕ :=
      ∑ k ∈ Finset.range (n + 1), (Nat.choose (2 * k) k) ^ 3
    ∀ (S : Finset ℕ) (hS : ∀ p ∈ S, A p), (∏ p ∈ S, p) ^ 2 ∣ a ((∏ p ∈ S, p - 1) / 2)) := by
  classical
  dsimp only
  intro S hS
  have hprod_dvd : ∀ (T : Finset ℕ) (N : ℕ),
      (∀ p ∈ T, p.Prime) → (∀ p ∈ T, p ^ 2 ∣ N) → (∏ p ∈ T, p) ^ 2 ∣ N := by
    intro T N hTp hTd
    induction T using Finset.induction_on with
    | empty => simp
    | @insert x t hx ih =>
      rw [Finset.prod_insert hx, mul_pow]
      have hx_prime : x.Prime := hTp x (Finset.mem_insert_self x t)
      have hcop : Nat.Coprime (x ^ 2) ((∏ p ∈ t, p) ^ 2) := by
        apply Nat.Coprime.pow
        rw [Nat.coprime_comm]
        apply Nat.Coprime.prod_left
        intro q hq
        have hq_prime : q.Prime := hTp q (Finset.mem_insert_of_mem hq)
        have hqx : q ≠ x := fun h => hx (h ▸ hq)
        exact (Nat.coprime_primes hq_prime hx_prime).mpr hqx
      exact hcop.mul_dvd_of_dvd_of_dvd
        (hTd x (Finset.mem_insert_self x t))
        (ih (fun q hq => hTp q (Finset.mem_insert_of_mem hq))
            (fun q hq => hTd q (Finset.mem_insert_of_mem hq)))
  apply hprod_dvd S _ (fun p hpS => (hS p hpS).1)
  intro p hpS
  have hAp := hS p hpS
  have hp : p.Prime := hAp.1
  have hp7 := hAp.2
  set M : ℕ := ∏ q ∈ S.erase p, q
  have hP : ∏ q ∈ S, q = p * M := (Finset.mul_prod_erase S id hpS).symm
  have hprod_odd : ∀ T : Finset ℕ, (∀ q ∈ T, q % 2 = 1) → (∏ q ∈ T, q) % 2 = 1 := by
    intro T hT
    induction T using Finset.induction_on with
    | empty => simp
    | @insert x t hx ih =>
      rw [Finset.prod_insert hx, Nat.mul_mod, hT x (Finset.mem_insert_self x t),
        ih (fun q hq => hT q (Finset.mem_insert_of_mem hq))]
  have hM_odd : M % 2 = 1 := by
    apply hprod_odd (S.erase p)
    intro q hq
    have hAq := hS q (Finset.mem_of_mem_erase hq)
    have hq2 : q ≠ 2 := by intro h; subst h; omega
    exact hAq.1.eq_two_or_odd.resolve_left hq2
  set r : ℕ := (M - 1) / 2
  have hM_eq : M = 2 * r + 1 := by omega
  have hhp2 : p ≠ 2 := by intro h; subst h; omega
  have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hhp2
  have hhalf_eq : (∏ q ∈ S, q - 1) / 2 = r * p + (p - 1) / 2 := by
    rw [hP, hM_eq]
    have hlin : p * (2 * r + 1) - 1 = 2 * (r * p) + (p - 1) := by
      have hp1 : 1 ≤ p := hp.one_le
      have hge1 : 1 ≤ p * (2 * r + 1) := by nlinarith
      zify [hp1, hge1]
      ring
    rw [hlin, Nat.mul_add_div (by norm_num : 0 < 2)]
  rw [hhalf_eq]
  exact A079727C4.sum_blocks_dvd_p2 hp hp7 r
