import Mathlib
import Conjectures.Goldbach.AntZsqrt3RademacherMitsuiTernary.ZS3Arithmetic
import Conjectures.Goldbach.AntZsqrt3RademacherMitsuiTernary.ZS3HeckeL1a
import Conjectures.Goldbach.AntZsqrt3RademacherMitsuiTernary.ZS3HeckeL1b

/-!
# ZS3KappaArith: the genus character of `ZS3 = ℤ[√3]`, arithmetic and analytic core

Self-contained part of HECKE_DESIGN 3.3 (file `ZS3Kappa`) that does not need `qDirCoeff` /
`qLFunction` (ZS3HeckeL2). The genus character `κ = (1 : QChar 1, true, 0)` is `z ↦ sgnN z`;
its coefficient sequence is the signed representation count `qSignCount`, and
`qSignCount = χ₋₄ * χ₋₃` (Dirichlet convolution), so `L(s, κ) = L(s, χ₋₄) L(s, χ₋₃)`.
Namespace `ZS3Mitsui`; depends on Mathlib, ZS3Arithmetic, ZS3HeckeL1a, ZS3HeckeL1b.

## PUBLIC DECLARATIONS (exact statements)

Section 1 (the rational characters `χ₋₄`, `χ₋₃`):
* `def chi4 : DirichletCharacter ℂ 4`   (`1 ↦ 1`, `3 ↦ -1`, else `0`)
* `def chi3 : DirichletCharacter ℂ 3`   (`1 ↦ 1`, `2 ↦ -1`, else `0`)
* `chi4_apply_nat (n : ℕ) : chi4 (n : ZMod 4) =
    if Nat.mod n 4 = 1 then 1 else if Nat.mod n 4 = 3 then -1 else 0`
* `chi3_apply_nat (n : ℕ) : chi3 (n : ZMod 3) =
    if Nat.mod n 3 = 1 then 1 else if Nat.mod n 3 = 2 then -1 else 0`
* `chi4_im (x : ZMod 4) : (chi4 x).im = 0`, `chi3_im (x : ZMod 3) : (chi3 x).im = 0`
* `chi4_ne_one : chi4 ≠ 1`, `chi3_ne_one : chi3 ≠ 1`
* `chi4_sq : chi4 ^ 2 = 1`, `chi3_sq : chi3 ^ 2 = 1`
* `chi4_natCast_pow (q i : ℕ) : chi4 ((q ^ i : ℕ) : ZMod 4) = chi4 ((q : ℕ) : ZMod 4) ^ i`
* `chi3_natCast_pow (q i : ℕ) : chi3 ((q ^ i : ℕ) : ZMod 3) = chi3 ((q : ℕ) : ZMod 3) ^ i`
* `chi12_eq_chi4_mul_chi3 (n : ℕ) :
    chi12 (n : ZMod 12) = chi4 (n : ZMod 4) * chi3 (n : ZMod 3)`
* `chi3_sq_of_not_dvd {n : ℕ} (h : ¬ 3 ∣ n) : chi3 (n : ZMod 3) ^ 2 = 1`
* `chi4_sq_of_not_dvd {n : ℕ} (h : ¬ 2 ∣ n) : chi4 (n : ZMod 4) ^ 2 = 1`

Section 2 (sign of the norm from congruences):
* `sgnN_pi2 : sgnN pi2 = -1`, `sgnN_pi3 : sgnN pi3 = -1`
* `sgnN_natCast {n : ℕ} (hn : 0 < n) : sgnN (n : ZS3) = 1`
* `sgnN_eq_one_of_qnorm_mod_three {z : ZS3} (h : Nat.mod (qnorm z) 3 = 1) : sgnN z = 1`
* `sgnN_eq_neg_one_of_qnorm_mod_three {z : ZS3} (h : Nat.mod (qnorm z) 3 = 2) : sgnN z = -1`
* `sgnN_eq_one_of_qnorm_mod_four {z : ZS3} (h : Nat.mod (qnorm z) 4 = 1) : sgnN z = 1`
* `sgnN_eq_neg_one_of_qnorm_mod_four {z : ZS3} (h : Nat.mod (qnorm z) 4 = 3) : sgnN z = -1`
* `sgnN_eq_chi3 {z : ZS3} (hz : z ≠ 0) (h3 : ¬ 3 ∣ qnorm z) :
    ((sgnN z : ℤ) : ℂ) = chi3 ((qnorm z : ℕ) : ZMod 3)`
* `sgnN_eq_chi4 {z : ZS3} (hz : z ≠ 0) (h2 : ¬ 2 ∣ qnorm z) :
    ((sgnN z : ℤ) : ℂ) = chi4 ((qnorm z : ℕ) : ZMod 4)`

Section 3 (signed representation count):
* `def qSignCount (n : ℕ) : ℂ := ∑ z ∈ qRepNormSet n, ((sgnN z : ℤ) : ℂ)`
* `qSignCount_zero : qSignCount 0 = 0`, `qSignCount_one : qSignCount 1 = 1`
* `norm_qSignCount_le (n : ℕ) : ‖qSignCount n‖ ≤ (qRepCount n : ℝ)`
* `qSignCount_mul_of_coprime {a b : ℕ} (hcop : Nat.Coprime a b) :
    qSignCount (a * b) = qSignCount a * qSignCount b`
* `qSignCount_two_pow (k : ℕ) : qSignCount (2 ^ k) = (-1) ^ k`
* `qSignCount_three_pow (k : ℕ) : qSignCount (3 ^ k) = (-1) ^ k`
* `qSignCount_inert_pow_even {q : ℕ} (hq : Nat.Prime q)
    (hmod : Nat.mod q 12 = 5 ∨ Nat.mod q 12 = 7) (m : ℕ) : qSignCount (q ^ (2 * m)) = 1`
* `qSignCount_inert_pow_odd {q : ℕ} (hq : Nat.Prime q)
    (hmod : Nat.mod q 12 = 5 ∨ Nat.mod q 12 = 7) (m : ℕ) : qSignCount (q ^ (2 * m + 1)) = 0`
* `qSignCount_of_not_dvd {n : ℕ} (h3 : ¬ 3 ∣ n) :
    qSignCount n = chi3 (n : ZMod 3) * (qRepCount n : ℂ)`
* `qSignCount_split_pow_one {q : ℕ} (hq : Nat.Prime q) (hmod : Nat.mod q 12 = 1) (k : ℕ) :
    qSignCount (q ^ k) = (k : ℂ) + 1`
* `qSignCount_split_pow_eleven {q : ℕ} (hq : Nat.Prime q) (hmod : Nat.mod q 12 = 11) (k : ℕ) :
    qSignCount (q ^ k) = (-1) ^ k * ((k : ℂ) + 1)`

Section 4 (convolution identity):
* `def kappaCoeff : ArithmeticFunction ℂ :=
    toArithmeticFunction (fun n : ℕ => chi4 (n : ZMod 4)) *
      toArithmeticFunction (fun n : ℕ => chi3 (n : ZMod 3))`
* `kappaCoeff_isMultiplicative : ArithmeticFunction.IsMultiplicative kappaCoeff`
* `kappaCoeff_apply (n : ℕ) :
    kappaCoeff n = ∑ d ∈ n.divisors, chi4 (d : ZMod 4) * chi3 ((n / d : ℕ) : ZMod 3)`
* `kappaCoeff_prime_pow {q : ℕ} (hq : Nat.Prime q) (k : ℕ) :
    kappaCoeff (q ^ k) = ∑ i ∈ Finset.range (k + 1),
      chi4 ((q ^ i : ℕ) : ZMod 4) * chi3 ((q ^ (k - i) : ℕ) : ZMod 3)`
* `qSignCount_prime_pow {q : ℕ} (hq : Nat.Prime q) (k : ℕ) :
    qSignCount (q ^ k) = kappaCoeff (q ^ k)`
* `qSignCount_eq_kappaCoeff (n : ℕ) : qSignCount n = kappaCoeff n`
* `qSignCount_eq_sum_divisors (n : ℕ) :
    qSignCount n = ∑ d ∈ n.divisors, chi4 (d : ZMod 4) * chi3 ((n / d : ℕ) : ZMod 3)`

Section 5 (Dirichlet series and the function `kappaL = L(·, χ₋₄) L(·, χ₋₃)`):
* `def kappaL (s : ℂ) : ℂ := chi4.LFunction s * chi3.LFunction s`
* `kappaL_apply (s : ℂ) : kappaL s = chi4.LFunction s * chi3.LFunction s`
* `LSeriesSummable_kappaCoeff {s : ℂ} (hs : 1 < s.re) : LSeriesSummable kappaCoeff s`
* `LSeries_kappaCoeff {s : ℂ} (hs : 1 < s.re) : LSeries kappaCoeff s = kappaL s`
* `LSeriesSummable_qSignCount {s : ℂ} (hs : 1 < s.re) : LSeriesSummable qSignCount s`
* `LSeries_qSignCount {s : ℂ} (hs : 1 < s.re) :
    LSeries qSignCount s = chi4.LFunction s * chi3.LFunction s`
* `LSeriesSummable_of_eq_qSignCount {f : ℕ → ℂ} (hf : ∀ n : ℕ, f n = qSignCount n) {s : ℂ}
    (hs : 1 < s.re) : LSeriesSummable f s`
* `LSeries_eq_of_eq_qSignCount {f : ℕ → ℂ} (hf : ∀ n : ℕ, f n = qSignCount n) {s : ℂ}
    (hs : 1 < s.re) : LSeries f s = chi4.LFunction s * chi3.LFunction s`
* `chi4_LFunction_one_ne_zero : chi4.LFunction 1 ≠ 0`
* `chi3_LFunction_one_ne_zero : chi3.LFunction 1 ≠ 0`
* `chi4_mul_chi3_LFunction_one_ne_zero : chi4.LFunction 1 * chi3.LFunction 1 ≠ 0`
* `kappaL_one_ne_zero : kappaL 1 ≠ 0`
* `kappaL_differentiable : Differentiable ℂ kappaL`
* `chi4_mul_chi3_LFunction_differentiable :
    Differentiable ℂ (fun s : ℂ => chi4.LFunction s * chi3.LFunction s)`
* `kappaL_analyticAt (s : ℂ) : AnalyticAt ℂ kappaL s`
* `kappaL_im {x : ℝ} (hx : 0 < x) : (kappaL (x : ℂ)).im = 0`
* `kappaL_re_pos {x : ℝ} (hx : 1 ≤ x) : 0 < (kappaL (x : ℂ)).re`
* `kappaL_one_pos : 0 < (kappaL 1).re ∧ (kappaL 1).im = 0`

## BRIDGE EXPECTED IN ZS3Kappa (which has ZS3HeckeL2 and this file)

The only new fact ZS3Kappa has to prove is the coefficient identification
  `qDirCoeff_kappa (n : ℕ) : qDirCoeff (1 : QChar 1) true 0 n = qSignCount n`
(unfold `qDirCoeff`, `Finset.sum_congr`, and for `IsRep z`:
`psiChar (1 : QChar 1) true 0 z = ((sgnN z : ℤ) : ℂ)`). Then:
* `LSeries_qDirCoeff_kappa {s} (hs : 1 < s.re) :
    LSeries (qDirCoeff (1 : QChar 1) true 0) s = chi4.LFunction s * chi3.LFunction s`
  is `LSeries_eq_of_eq_qSignCount qDirCoeff_kappa hs`
  (summability: `LSeriesSummable_of_eq_qSignCount qDirCoeff_kappa hs`);
* `qLFunction_kappa_eq {s} (hs : 1 / 2 < s.re) :
    qLFunction (1 : QChar 1) true 0 s = chi4.LFunction s * chi3.LFunction s`
  by the identity theorem, the right side being entire by
  `chi4_mul_chi3_LFunction_differentiable` (or `kappaL_differentiable`, `kappaL_analyticAt`
  after rewriting with `kappaL_apply`);
* `qLFunction_kappa_one_ne_zero` from `chi4_mul_chi3_LFunction_one_ne_zero`
  (or `kappaL_one_ne_zero`); reality and positivity on the real axis, if wanted, from
  `kappaL_im`, `kappaL_re_pos`, `kappaL_one_pos`.
Following RECONCILE item 7, downstream real inequalities should be phrased with `kappaL`
(or an abstract function), not with the explicit product of the two L-functions.

## DEVIATIONS FROM THE BLUEPRINT (HECKE_DESIGN 3.3)

* All blueprint statements that do not mention `qDirCoeff` / `qLFunction` are provided with
  the blueprint names and statements (`chi4`, `chi3`, `chi4_ne_one`, `chi3_ne_one`,
  `chi12_eq_chi4_mul_chi3`, `chi3_sq_of_not_dvd`, `sgnN_eq_chi3`, `qSignCount`,
  `qSignCount_mul_of_coprime`, `qSignCount_three_pow`, `qSignCount_of_not_dvd`, `kappaCoeff`,
  `kappaCoeff_prime_pow`, `qSignCount_eq_kappaCoeff`). Everything else listed above is extra.
* `kappaCoeff` is a plain `def` inside the file-wide noncomputable section.
* The sign of the norm of the primes above a split prime is obtained from the congruence
  `N z ≡ 0, 1 (mod 3)` (`sgnN_eq_one_of_qnorm_mod_three`, `sgnN_eq_neg_one_of_qnorm_mod_three`),
  and the split prime-power values are stated separately for `q ≡ 1` and `q ≡ 11 (mod 12)`.
-/

namespace ZS3Mitsui

open scoped BigOperators Classical Topology

noncomputable section

/-! ### Section 1: the characters `chi4` and `chi3` -/

private def chi4Int (x : ZMod 4) : ℤ :=
  match x.val with
  | 1 => 1
  | 3 => -1
  | _ => 0

private def chi3Int (x : ZMod 3) : ℤ :=
  match x.val with
  | 1 => 1
  | 2 => -1
  | _ => 0

/-- The odd Dirichlet character modulo 4 (`χ₋₄`): `1 ↦ 1`, `3 ↦ -1`, else `0`. -/
def chi4 : DirichletCharacter ℂ 4 where
  toFun x := (chi4Int x : ℂ)
  map_one' := by exact_mod_cast (by decide : chi4Int 1 = 1)
  map_mul' a b := by
    have hint : ∀ x y : ZMod 4, chi4Int (x * y) = chi4Int x * chi4Int y := by decide
    have h := congrArg (Int.cast (R := ℂ)) (hint a b)
    simpa only [Int.cast_mul] using h
  map_nonunit' a ha := by
    have hint : ∀ x : ZMod 4, chi4Int x ≠ 0 → x * x = 1 := by decide
    by_contra h
    have h' : chi4Int a ≠ 0 := by
      intro h0
      apply h
      show ((chi4Int a : ℤ) : ℂ) = 0
      rw [h0, Int.cast_zero]
    exact ha ⟨⟨a, a, hint a h', hint a h'⟩, rfl⟩

/-- The odd Dirichlet character modulo 3 (`χ₋₃`): `1 ↦ 1`, `2 ↦ -1`, else `0`. -/
def chi3 : DirichletCharacter ℂ 3 where
  toFun x := (chi3Int x : ℂ)
  map_one' := by exact_mod_cast (by decide : chi3Int 1 = 1)
  map_mul' a b := by
    have hint : ∀ x y : ZMod 3, chi3Int (x * y) = chi3Int x * chi3Int y := by decide
    have h := congrArg (Int.cast (R := ℂ)) (hint a b)
    simpa only [Int.cast_mul] using h
  map_nonunit' a ha := by
    have hint : ∀ x : ZMod 3, chi3Int x ≠ 0 → x * x = 1 := by decide
    by_contra h
    have h' : chi3Int a ≠ 0 := by
      intro h0
      apply h
      show ((chi3Int a : ℤ) : ℂ) = 0
      rw [h0, Int.cast_zero]
    exact ha ⟨⟨a, a, hint a h', hint a h'⟩, rfl⟩

private lemma chi4_coe (x : ZMod 4) : chi4 x = ((chi4Int x : ℤ) : ℂ) := rfl

private lemma chi3_coe (x : ZMod 3) : chi3 x = ((chi3Int x : ℤ) : ℂ) := rfl

lemma chi4_apply_nat (n : ℕ) :
    chi4 (n : ZMod 4) =
      if Nat.mod n 4 = 1 then 1 else if Nat.mod n 4 = 3 then -1 else 0 := by
  have key : ∀ m : ℕ, m < 4 → chi4Int ((m : ℕ) : ZMod 4) =
      (if m = 1 then 1 else if m = 3 then -1 else 0 : ℤ) := by decide
  have hcast : (n : ZMod 4) = ((Nat.mod n 4 : ℕ) : ZMod 4) := (ZMod.natCast_mod n 4).symm
  have hlt : Nat.mod n 4 < 4 := Nat.mod_lt n (by norm_num)
  rw [hcast, chi4_coe, key _ hlt]
  split_ifs <;> simp

lemma chi3_apply_nat (n : ℕ) :
    chi3 (n : ZMod 3) =
      if Nat.mod n 3 = 1 then 1 else if Nat.mod n 3 = 2 then -1 else 0 := by
  have key : ∀ m : ℕ, m < 3 → chi3Int ((m : ℕ) : ZMod 3) =
      (if m = 1 then 1 else if m = 2 then -1 else 0 : ℤ) := by decide
  have hcast : (n : ZMod 3) = ((Nat.mod n 3 : ℕ) : ZMod 3) := (ZMod.natCast_mod n 3).symm
  have hlt : Nat.mod n 3 < 3 := Nat.mod_lt n (by norm_num)
  rw [hcast, chi3_coe, key _ hlt]
  split_ifs <;> simp

lemma chi4_im (x : ZMod 4) : (chi4 x).im = 0 := by
  rw [chi4_coe]; exact Complex.intCast_im _

lemma chi3_im (x : ZMod 3) : (chi3 x).im = 0 := by
  rw [chi3_coe]; exact Complex.intCast_im _

private lemma chi4_of_mod_one {n : ℕ} (h : Nat.mod n 4 = 1) : chi4 (n : ZMod 4) = 1 := by
  rw [chi4_apply_nat, ite_eq_left h]

private lemma chi4_of_mod_three {n : ℕ} (h : Nat.mod n 4 = 3) : chi4 (n : ZMod 4) = -1 := by
  rw [chi4_apply_nat, ite_eq_right (by rw [h]; decide), ite_eq_left h]

private lemma chi3_of_mod_one {n : ℕ} (h : Nat.mod n 3 = 1) : chi3 (n : ZMod 3) = 1 := by
  rw [chi3_apply_nat, ite_eq_left h]

private lemma chi3_of_mod_two {n : ℕ} (h : Nat.mod n 3 = 2) : chi3 (n : ZMod 3) = -1 := by
  rw [chi3_apply_nat, ite_eq_right (by rw [h]; decide), ite_eq_left h]

private lemma chi3_of_mod_zero {n : ℕ} (h : Nat.mod n 3 = 0) : chi3 (n : ZMod 3) = 0 := by
  rw [chi3_apply_nat, ite_eq_right (by rw [h]; decide), ite_eq_right (by rw [h]; decide)]

private lemma chi4_three : chi4 (3 : ZMod 4) = -1 := by
  rw [chi4_coe]; exact_mod_cast (by decide : chi4Int 3 = -1)

private lemma chi3_two : chi3 (2 : ZMod 3) = -1 := by
  rw [chi3_coe]; exact_mod_cast (by decide : chi3Int 2 = -1)

lemma chi4_ne_one : chi4 ≠ 1 := by
  intro h
  have h2 := congrArg (fun f : DirichletCharacter ℂ 4 => f (3 : ZMod 4)) h
  have hR : (1 : DirichletCharacter ℂ 4) (3 : ZMod 4) = 1 :=
    MulChar.one_apply ⟨⟨3, 3, by decide, by decide⟩, rfl⟩
  simp only [chi4_three, hR] at h2
  norm_num at h2

lemma chi3_ne_one : chi3 ≠ 1 := by
  intro h
  have h2 := congrArg (fun f : DirichletCharacter ℂ 3 => f (2 : ZMod 3)) h
  have hR : (1 : DirichletCharacter ℂ 3) (2 : ZMod 3) = 1 :=
    MulChar.one_apply ⟨⟨2, 2, by decide, by decide⟩, rfl⟩
  simp only [chi3_two, hR] at h2
  norm_num at h2

lemma chi4_sq : chi4 ^ 2 = 1 := by
  ext u
  have hsq : ∀ x y : ZMod 4, x * y = 1 → chi4Int x * chi4Int x = 1 := by decide
  rw [pow_two, MulChar.mul_apply, MulChar.one_apply u.isUnit, chi4_coe]
  exact_mod_cast hsq (u : ZMod 4) ((u⁻¹ : (ZMod 4)ˣ) : ZMod 4) (Units.mul_inv u)

lemma chi3_sq : chi3 ^ 2 = 1 := by
  ext u
  have hsq : ∀ x y : ZMod 3, x * y = 1 → chi3Int x * chi3Int x = 1 := by decide
  rw [pow_two, MulChar.mul_apply, MulChar.one_apply u.isUnit, chi3_coe]
  exact_mod_cast hsq (u : ZMod 3) ((u⁻¹ : (ZMod 3)ˣ) : ZMod 3) (Units.mul_inv u)

lemma chi4_natCast_pow (q i : ℕ) :
    chi4 ((q ^ i : ℕ) : ZMod 4) = chi4 ((q : ℕ) : ZMod 4) ^ i := by
  rw [Nat.cast_pow, map_pow]

lemma chi3_natCast_pow (q i : ℕ) :
    chi3 ((q ^ i : ℕ) : ZMod 3) = chi3 ((q : ℕ) : ZMod 3) ^ i := by
  rw [Nat.cast_pow, map_pow]

private lemma chi_table (r : ℕ) (hr : r < 12) :
    (if r = 1 ∨ r = 11 then (1 : ℤ) else if r = 5 ∨ r = 7 then -1 else 0) =
      (if Nat.mod r 4 = 1 then (1 : ℤ) else if Nat.mod r 4 = 3 then -1 else 0) *
        (if Nat.mod r 3 = 1 then (1 : ℤ) else if Nat.mod r 3 = 2 then -1 else 0) := by
  revert r; decide

/-- `χ₁₂ = χ₋₄ χ₋₃` on natural numbers. -/
lemma chi12_eq_chi4_mul_chi3 (n : ℕ) :
    chi12 (n : ZMod 12) = chi4 (n : ZMod 4) * chi3 (n : ZMod 3) := by
  rw [chi12_apply_nat, chi4_apply_nat, chi3_apply_nat]
  have h4 : Nat.mod n 4 = Nat.mod (Nat.mod n 12) 4 := by
    change n % 4 = n % 12 % 4; omega
  have h3 : Nat.mod n 3 = Nat.mod (Nat.mod n 12) 3 := by
    change n % 3 = n % 12 % 3; omega
  have hlt : Nat.mod n 12 < 12 := Nat.mod_lt n (by norm_num)
  rw [h4, h3]
  have h := congrArg (Int.cast (R := ℂ)) (chi_table (Nat.mod n 12) hlt)
  push_cast at h
  exact h

lemma chi3_sq_of_not_dvd {n : ℕ} (h : ¬ 3 ∣ n) : chi3 (n : ZMod 3) ^ 2 = 1 := by
  have hcases : Nat.mod n 3 = 1 ∨ Nat.mod n 3 = 2 := by
    change n % 3 = 1 ∨ n % 3 = 2; omega
  rcases hcases with h1 | h1
  · rw [chi3_of_mod_one h1]; norm_num
  · rw [chi3_of_mod_two h1]; norm_num

lemma chi4_sq_of_not_dvd {n : ℕ} (h : ¬ 2 ∣ n) : chi4 (n : ZMod 4) ^ 2 = 1 := by
  have hcases : Nat.mod n 4 = 1 ∨ Nat.mod n 4 = 3 := by
    change n % 4 = 1 ∨ n % 4 = 3; omega
  rcases hcases with h1 | h1
  · rw [chi4_of_mod_one h1]; norm_num
  · rw [chi4_of_mod_three h1]; norm_num

/-! ### Section 2: the sign of the norm from congruences -/

lemma sgnN_pi2 : sgnN pi2 = -1 := by
  rw [sgnN_eq_neg_one_iff]
  simp [pi2, Zsqrtd.norm_def]

lemma sgnN_pi3 : sgnN pi3 = -1 := by
  rw [sgnN_eq_neg_one_iff]
  simp [pi3, Zsqrtd.norm_def]

lemma sgnN_natCast {n : ℕ} (hn : 0 < n) : sgnN (n : ZS3) = 1 := by
  rw [sgnN_eq_one_iff, Zsqrtd.norm_natCast]
  have h : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hn
  exact mul_pos h h

private lemma ne_zero_of_qnorm_ne_zero {z : ZS3} (h : qnorm z ≠ 0) : z ≠ 0 := fun h0 =>
  h ((qnorm_eq_zero_iff z).mpr h0)

/-- `N z = x² - 3 y² ≡ 0, 1 (mod 3)`: if `|N z| ≡ 1 (mod 3)` the norm is positive. -/
lemma sgnN_eq_one_of_qnorm_mod_three {z : ZS3} (h : Nat.mod (qnorm z) 3 = 1) : sgnN z = 1 := by
  have h' : qnorm z % 3 = 1 := h
  have hz : z ≠ 0 := ne_zero_of_qnorm_ne_zero (by omega)
  rcases sgnN_eq_one_or_neg_one hz with hs | hs
  · exact hs
  · exfalso
    have hm := sgnN_mul_qnorm z
    rw [hs] at hm
    have h3 : z.norm % 3 = 0 ∨ z.norm % 3 = 1 := norm_emod_three z
    omega

/-- If `|N z| ≡ 2 (mod 3)` the norm is negative. -/
lemma sgnN_eq_neg_one_of_qnorm_mod_three {z : ZS3} (h : Nat.mod (qnorm z) 3 = 2) :
    sgnN z = -1 := by
  have h' : qnorm z % 3 = 2 := h
  have hz : z ≠ 0 := ne_zero_of_qnorm_ne_zero (by omega)
  rcases sgnN_eq_one_or_neg_one hz with hs | hs
  · exfalso
    have hm := sgnN_mul_qnorm z
    rw [hs] at hm
    have h3 : z.norm % 3 = 0 ∨ z.norm % 3 = 1 := norm_emod_three z
    omega
  · exact hs

/-- `N z ≡ 0, 1, 2 (mod 4)`: if `|N z| ≡ 1 (mod 4)` the norm is positive. -/
lemma sgnN_eq_one_of_qnorm_mod_four {z : ZS3} (h : Nat.mod (qnorm z) 4 = 1) : sgnN z = 1 := by
  have h' : qnorm z % 4 = 1 := h
  have hz : z ≠ 0 := ne_zero_of_qnorm_ne_zero (by omega)
  rcases sgnN_eq_one_or_neg_one hz with hs | hs
  · exact hs
  · exfalso
    have hm := sgnN_mul_qnorm z
    rw [hs] at hm
    have h4 : z.norm % 4 = 0 ∨ z.norm % 4 = 1 ∨ z.norm % 4 = 2 := norm_emod_four z
    omega

/-- If `|N z| ≡ 3 (mod 4)` the norm is negative. -/
lemma sgnN_eq_neg_one_of_qnorm_mod_four {z : ZS3} (h : Nat.mod (qnorm z) 4 = 3) :
    sgnN z = -1 := by
  have h' : qnorm z % 4 = 3 := h
  have hz : z ≠ 0 := ne_zero_of_qnorm_ne_zero (by omega)
  rcases sgnN_eq_one_or_neg_one hz with hs | hs
  · exfalso
    have hm := sgnN_mul_qnorm z
    rw [hs] at hm
    have h4 : z.norm % 4 = 0 ∨ z.norm % 4 = 1 ∨ z.norm % 4 = 2 := norm_emod_four z
    omega
  · exact hs

/-- The key arithmetic fact: `sgnN z = χ₋₃(|N z|)` when `3 ∤ N z`. -/
lemma sgnN_eq_chi3 {z : ZS3} (hz : z ≠ 0) (h3 : ¬ 3 ∣ qnorm z) :
    ((sgnN z : ℤ) : ℂ) = chi3 ((qnorm z : ℕ) : ZMod 3) := by
  have _ := hz
  have hcases : Nat.mod (qnorm z) 3 = 1 ∨ Nat.mod (qnorm z) 3 = 2 := by
    change qnorm z % 3 = 1 ∨ qnorm z % 3 = 2; omega
  rcases hcases with h1 | h1
  · rw [chi3_of_mod_one h1, sgnN_eq_one_of_qnorm_mod_three h1]; norm_num
  · rw [chi3_of_mod_two h1, sgnN_eq_neg_one_of_qnorm_mod_three h1]; norm_num

/-- Companion fact: `sgnN z = χ₋₄(|N z|)` when `N z` is odd. -/
lemma sgnN_eq_chi4 {z : ZS3} (hz : z ≠ 0) (h2 : ¬ 2 ∣ qnorm z) :
    ((sgnN z : ℤ) : ℂ) = chi4 ((qnorm z : ℕ) : ZMod 4) := by
  have _ := hz
  have hcases : Nat.mod (qnorm z) 4 = 1 ∨ Nat.mod (qnorm z) 4 = 3 := by
    change qnorm z % 4 = 1 ∨ qnorm z % 4 = 3; omega
  rcases hcases with h1 | h1
  · rw [chi4_of_mod_one h1, sgnN_eq_one_of_qnorm_mod_four h1]; norm_num
  · rw [chi4_of_mod_three h1, sgnN_eq_neg_one_of_qnorm_mod_four h1]; norm_num

/-! ### Section 3: the signed representation count -/

/-- Signed number of ideals of norm `n`: the Dirichlet coefficient of the genus character. -/
def qSignCount (n : ℕ) : ℂ := ∑ z ∈ qRepNormSet n, ((sgnN z : ℤ) : ℂ)

lemma qSignCount_zero : qSignCount 0 = 0 := by
  rw [qSignCount, qRepNormSet_zero, Finset.sum_empty]

lemma qSignCount_one : qSignCount 1 = 1 := by
  rw [qSignCount, qRepNormSet_one, Finset.sum_singleton, sgnN_one, Int.cast_one]

lemma norm_qSignCount_le (n : ℕ) : ‖qSignCount n‖ ≤ (qRepCount n : ℝ) := by
  unfold qSignCount qRepCount
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum (fun z _ => sgnN_ccast_norm_le_one z)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, mul_one]

lemma qSignCount_mul_of_coprime {a b : ℕ} (hcop : Nat.Coprime a b) :
    qSignCount (a * b) = qSignCount a * qSignCount b :=
  sum_qRepNormSet_mul_of_coprime hcop (fun z => ((sgnN z : ℤ) : ℂ))
    (fun x y _ _ => by rw [sgnN_toRep, sgnN_ccast_mul])

private lemma qSignCount_of_singleton {n : ℕ} {p : ZS3} {k : ℕ}
    (hset : qRepNormSet n = {toRep (p ^ k)}) :
    qSignCount n = ((sgnN p : ℤ) : ℂ) ^ k := by
  rw [qSignCount, hset, Finset.sum_singleton, sgnN_toRep, sgnN_pow, Int.cast_pow]

lemma qSignCount_two_pow (k : ℕ) : qSignCount (2 ^ k) = (-1) ^ k := by
  rw [qSignCount_of_singleton (qRepNormSet_two_pow k), sgnN_pi2]; norm_num

lemma qSignCount_three_pow (k : ℕ) : qSignCount (3 ^ k) = (-1) ^ k := by
  rw [qSignCount_of_singleton (qRepNormSet_three_pow k), sgnN_pi3]; norm_num

lemma qSignCount_inert_pow_even {q : ℕ} (hq : Nat.Prime q)
    (hmod : Nat.mod q 12 = 5 ∨ Nat.mod q 12 = 7) (m : ℕ) :
    qSignCount (q ^ (2 * m)) = 1 := by
  rw [qSignCount_of_singleton (qRepNormSet_inert_pow_even hq hmod m), sgnN_natCast hq.pos]
  norm_num

lemma qSignCount_inert_pow_odd {q : ℕ} (hq : Nat.Prime q)
    (hmod : Nat.mod q 12 = 5 ∨ Nat.mod q 12 = 7) (m : ℕ) :
    qSignCount (q ^ (2 * m + 1)) = 0 := by
  rw [qSignCount, qRepNormSet_inert_pow_odd hq hmod m, Finset.sum_empty]

lemma qSignCount_of_not_dvd {n : ℕ} (h3 : ¬ 3 ∣ n) :
    qSignCount n = chi3 (n : ZMod 3) * (qRepCount n : ℂ) := by
  have hterm : ∀ z ∈ qRepNormSet n, ((sgnN z : ℤ) : ℂ) = chi3 (n : ZMod 3) := by
    intro z hz
    obtain ⟨hzr, hzn⟩ := mem_qRepNormSet.mp hz
    have h := sgnN_eq_chi3 hzr.ne_zero (by rw [hzn]; exact h3)
    rw [hzn] at h
    exact h
  rw [qSignCount, Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rfl

private lemma not_three_dvd_pow {q : ℕ} (h : ¬ 3 ∣ q) (k : ℕ) : ¬ 3 ∣ q ^ k := fun hd =>
  h (Nat.prime_three.dvd_of_dvd_pow hd)

/-- Split prime `q ≡ 1 (mod 12)`: all `k + 1` ideals of norm `q ^ k` have positive norm
generators. -/
lemma qSignCount_split_pow_one {q : ℕ} (hq : Nat.Prime q) (hmod : Nat.mod q 12 = 1) (k : ℕ) :
    qSignCount (q ^ k) = (k : ℂ) + 1 := by
  have hmod' : q % 12 = 1 := hmod
  have h3 : ¬ 3 ∣ q := by omega
  have hq3 : Nat.mod q 3 = 1 := by change q % 3 = 1; omega
  rw [qSignCount_of_not_dvd (not_three_dvd_pow h3 k), chi3_natCast_pow, chi3_of_mod_one hq3,
    qRepCount, card_qRepNormSet_split_pow hq (Or.inl hmod) k]
  push_cast; ring

/-- Split prime `q ≡ 11 (mod 12)`: both primes above `q` have negative norm generators. -/
lemma qSignCount_split_pow_eleven {q : ℕ} (hq : Nat.Prime q) (hmod : Nat.mod q 12 = 11)
    (k : ℕ) : qSignCount (q ^ k) = (-1) ^ k * ((k : ℂ) + 1) := by
  have hmod' : q % 12 = 11 := hmod
  have h3 : ¬ 3 ∣ q := by omega
  have hq3 : Nat.mod q 3 = 2 := by change q % 3 = 2; omega
  rw [qSignCount_of_not_dvd (not_three_dvd_pow h3 k), chi3_natCast_pow, chi3_of_mod_two hq3,
    qRepCount, card_qRepNormSet_split_pow hq (Or.inr hmod) k]
  push_cast; ring

/-! ### Section 4: the convolution identity `qSignCount = chi4 * chi3` -/

/-- Dirichlet convolution of `χ₋₄` and `χ₋₃`. -/
def kappaCoeff : ArithmeticFunction ℂ :=
  toArithmeticFunction (fun n : ℕ => chi4 (n : ZMod 4)) *
    toArithmeticFunction (fun n : ℕ => chi3 (n : ZMod 3))

lemma kappaCoeff_isMultiplicative : ArithmeticFunction.IsMultiplicative kappaCoeff :=
  (DirichletCharacter.isMultiplicative_toArithmeticFunction chi4).mul
    (DirichletCharacter.isMultiplicative_toArithmeticFunction chi3)

lemma kappaCoeff_apply (n : ℕ) :
    kappaCoeff n = ∑ d ∈ n.divisors, chi4 (d : ZMod 4) * chi3 ((n / d : ℕ) : ZMod 3) := by
  rw [kappaCoeff, ArithmeticFunction.mul_apply]
  have hanti := Nat.sum_divisorsAntidiagonal (n := n) (f := fun a b =>
    (toArithmeticFunction (fun n : ℕ => chi4 (n : ZMod 4))) a *
      (toArithmeticFunction (fun n : ℕ => chi3 (n : ZMod 3))) b)
  rw [hanti]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdn : d ∣ n := Nat.dvd_of_mem_divisors hd
  have hn0 : n ≠ 0 := (Nat.mem_divisors.mp hd).2
  have hd0 : d ≠ 0 := fun h => hn0 (by rw [h] at hdn; exact Nat.eq_zero_of_zero_dvd hdn)
  have hnd0 : n / d ≠ 0 :=
    Nat.div_ne_zero_iff.mpr ⟨hd0, Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hdn⟩
  have h4 : (toArithmeticFunction (fun n : ℕ => chi4 (n : ZMod 4))) d = chi4 (d : ZMod 4) := by
    change (if d = 0 then 0 else chi4 (d : ZMod 4)) = _
    rw [ite_eq_right hd0]
  have h3 : (toArithmeticFunction (fun n : ℕ => chi3 (n : ZMod 3))) (n / d) =
      chi3 ((n / d : ℕ) : ZMod 3) := by
    change (if n / d = 0 then 0 else chi3 ((n / d : ℕ) : ZMod 3)) = _
    rw [ite_eq_right hnd0]
  rw [h4, h3]

lemma kappaCoeff_prime_pow {q : ℕ} (hq : Nat.Prime q) (k : ℕ) :
    kappaCoeff (q ^ k) = ∑ i ∈ Finset.range (k + 1),
      chi4 ((q ^ i : ℕ) : ZMod 4) * chi3 ((q ^ (k - i) : ℕ) : ZMod 3) := by
  rw [kappaCoeff_apply, Nat.divisors_prime_pow hq, Finset.sum_map]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp only [Function.Embedding.coeFn_mk]
  rw [Nat.pow_div (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hq.pos]

private lemma kappa_term_identity (a c : ℂ) (hc : c ^ 2 = 1) {i k : ℕ} (hik : i ≤ k) :
    c ^ k * (a * c) ^ i = a ^ i * c ^ (k - i) := by
  have hk : c ^ k = c ^ (k - i) * c ^ i := by rw [← pow_add, Nat.sub_add_cancel hik]
  have h2 : c ^ i * c ^ i = 1 := by rw [← mul_pow, ← sq, hc, one_pow]
  rw [hk, mul_pow]
  calc c ^ (k - i) * c ^ i * (a ^ i * c ^ i) = a ^ i * c ^ (k - i) * (c ^ i * c ^ i) := by ring
    _ = a ^ i * c ^ (k - i) := by rw [h2, mul_one]

/-- Prime-power case of `qSignCount = chi4 * chi3`. -/
lemma qSignCount_prime_pow {q : ℕ} (hq : Nat.Prime q) (k : ℕ) :
    qSignCount (q ^ k) = kappaCoeff (q ^ k) := by
  rw [kappaCoeff_prime_pow hq k]
  simp only [chi4_natCast_pow, chi3_natCast_pow]
  by_cases hq3 : q = 3
  · subst hq3
    rw [qSignCount_three_pow, chi3_of_mod_zero (by decide), chi4_of_mod_three (by decide)]
    rw [Finset.sum_eq_single k]
    · rw [Nat.sub_self, pow_zero, mul_one]
    · intro i hi hik
      have hlt : i < k := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hik
      rw [zero_pow (by omega), mul_zero]
    · intro hk
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self k)) hk
  · have h3 : ¬ 3 ∣ q := fun h =>
      hq3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp h).symm
    rw [qSignCount_of_not_dvd (not_three_dvd_pow h3 k), qRepCount_prime_pow hq k,
      chi12_zetaMul_prime_pow hq k, chi3_natCast_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [chi12_natCast_pow, chi12_eq_chi4_mul_chi3]
    exact kappa_term_identity _ _ (chi3_sq_of_not_dvd h3)
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))

/-- The signed representation count is the Dirichlet convolution `χ₋₄ * χ₋₃`. -/
theorem qSignCount_eq_kappaCoeff (n : ℕ) : qSignCount n = kappaCoeff n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn0 : n = 0
    · subst hn0; rw [qSignCount_zero, ArithmeticFunction.map_zero]
    by_cases hn1 : n = 1
    · subst hn1; rw [qSignCount_one, kappaCoeff_isMultiplicative.map_one]
    let p := n.minFac
    have hp : Nat.Prime p := Nat.minFac_prime (by omega)
    let k := n.factorization p
    have hpk : p ^ k ∣ n := Nat.ordProj_dvd n p
    let m := n / p ^ k
    have hmul : p ^ k * m = n := Nat.mul_div_cancel' hpk
    have hcop : Nat.Coprime (p ^ k) m := (Nat.coprime_ordCompl hp hn0).pow_left k
    have hk_pos : 0 < k := Nat.Prime.factorization_pos_of_dvd hp hn0 (Nat.minFac_dvd n)
    have hpk_gt1 : 1 < p ^ k := one_lt_pow₀ hp.one_lt hk_pos.ne'
    have hm_lt : m < n := Nat.div_lt_self (by omega) hpk_gt1
    rw [← hmul, qSignCount_mul_of_coprime hcop,
      kappaCoeff_isMultiplicative.map_mul_of_coprime hcop,
      qSignCount_prime_pow hp k, ih m hm_lt]

/-- Explicit divisor-sum form of the convolution identity. -/
theorem qSignCount_eq_sum_divisors (n : ℕ) :
    qSignCount n = ∑ d ∈ n.divisors, chi4 (d : ZMod 4) * chi3 ((n / d : ℕ) : ZMod 3) := by
  rw [qSignCount_eq_kappaCoeff, kappaCoeff_apply]

/-! ### Section 5: the Dirichlet series and `L(s, χ₋₄) L(s, χ₋₃)` -/

/-- The L-function of the genus character, as a product of two rational Dirichlet
L-functions. -/
def kappaL (s : ℂ) : ℂ := chi4.LFunction s * chi3.LFunction s

lemma kappaL_apply (s : ℂ) : kappaL s = chi4.LFunction s * chi3.LFunction s := rfl

lemma LSeriesSummable_kappaCoeff {s : ℂ} (hs : 1 < s.re) : LSeriesSummable kappaCoeff s :=
  ArithmeticFunction.LSeriesSummable_mul (OAI.LargePrimeGaps.LSeries_character_summable chi4 hs)
    (OAI.LargePrimeGaps.LSeries_character_summable chi3 hs)

lemma LSeries_kappaCoeff {s : ℂ} (hs : 1 < s.re) : LSeries kappaCoeff s = kappaL s := by
  rw [kappaCoeff, ArithmeticFunction.LSeries_mul'
    (OAI.LargePrimeGaps.LSeries_character_summable chi4 hs)
    (OAI.LargePrimeGaps.LSeries_character_summable chi3 hs),
    OAI.LargePrimeGaps.LSeries_character_eq chi4 hs,
    OAI.LargePrimeGaps.LSeries_character_eq chi3 hs]
  rfl

lemma LSeriesSummable_of_eq_qSignCount {f : ℕ → ℂ} (hf : ∀ n : ℕ, f n = qSignCount n) {s : ℂ}
    (hs : 1 < s.re) : LSeriesSummable f s :=
  (LSeriesSummable_congr s
    (fun {n} _ => (hf n).trans (qSignCount_eq_kappaCoeff n))).mpr (LSeriesSummable_kappaCoeff hs)

lemma LSeries_eq_of_eq_qSignCount {f : ℕ → ℂ} (hf : ∀ n : ℕ, f n = qSignCount n) {s : ℂ}
    (hs : 1 < s.re) : LSeries f s = chi4.LFunction s * chi3.LFunction s := by
  rw [LSeries_congr (fun {n} _ => (hf n).trans (qSignCount_eq_kappaCoeff n)) s]
  exact LSeries_kappaCoeff hs

lemma LSeriesSummable_qSignCount {s : ℂ} (hs : 1 < s.re) : LSeriesSummable qSignCount s :=
  LSeriesSummable_of_eq_qSignCount (fun _ => rfl) hs

lemma LSeries_qSignCount {s : ℂ} (hs : 1 < s.re) :
    LSeries qSignCount s = chi4.LFunction s * chi3.LFunction s :=
  LSeries_eq_of_eq_qSignCount (fun _ => rfl) hs

lemma chi4_LFunction_one_ne_zero : chi4.LFunction 1 ≠ 0 :=
  DirichletCharacter.LFunction_apply_one_ne_zero chi4_ne_one

lemma chi3_LFunction_one_ne_zero : chi3.LFunction 1 ≠ 0 :=
  DirichletCharacter.LFunction_apply_one_ne_zero chi3_ne_one

lemma chi4_mul_chi3_LFunction_one_ne_zero : chi4.LFunction 1 * chi3.LFunction 1 ≠ 0 :=
  mul_ne_zero chi4_LFunction_one_ne_zero chi3_LFunction_one_ne_zero

lemma kappaL_one_ne_zero : kappaL 1 ≠ 0 := chi4_mul_chi3_LFunction_one_ne_zero

lemma chi4_mul_chi3_LFunction_differentiable :
    Differentiable ℂ (fun s : ℂ => chi4.LFunction s * chi3.LFunction s) :=
  (DirichletCharacter.differentiable_LFunction chi4_ne_one).mul
    (DirichletCharacter.differentiable_LFunction chi3_ne_one)

lemma kappaL_differentiable : Differentiable ℂ kappaL := chi4_mul_chi3_LFunction_differentiable

lemma kappaL_analyticAt (s : ℂ) : AnalyticAt ℂ kappaL s :=
  kappaL_differentiable.analyticAt s

/-- Generic real-positivity of a product (abstract complex numbers, so that nothing
has to look inside an explicit L-function). -/
private lemma mul_im_zero_of {a b : ℂ} (ha : a.im = 0) (hb : b.im = 0) : (a * b).im = 0 := by
  rw [Complex.mul_im, ha, hb, mul_zero, zero_mul, add_zero]

private lemma mul_re_pos_of {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) (ha' : a.im = 0)
    (hb' : b.im = 0) : 0 < (a * b).re := by
  rw [Complex.mul_re, ha', hb', mul_zero, sub_zero]
  exact mul_pos ha hb

private lemma quadratic_re_pos {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    (hχ2 : χ ^ 2 = 1) {x : ℝ} (hx : 1 ≤ x) : 0 < (χ.LFunction (x : ℂ)).re := by
  rcases eq_or_lt_of_le hx with h | h
  · rw [← h, Complex.ofReal_one]
    exact OAI.LargePrimeGaps.quadratic_LFunction_re_pos_one hχ hχ2
  · exact OAI.LargePrimeGaps.quadratic_LFunction_re_pos_of_one_lt hχ2 h

lemma kappaL_im {x : ℝ} (hx : 0 < x) : (kappaL (x : ℂ)).im = 0 :=
  mul_im_zero_of (OAI.LargePrimeGaps.quadratic_LFunction_im chi4_ne_one chi4_sq hx)
    (OAI.LargePrimeGaps.quadratic_LFunction_im chi3_ne_one chi3_sq hx)

lemma kappaL_re_pos {x : ℝ} (hx : 1 ≤ x) : 0 < (kappaL (x : ℂ)).re :=
  mul_re_pos_of (quadratic_re_pos chi4_ne_one chi4_sq hx) (quadratic_re_pos chi3_ne_one chi3_sq hx)
    (OAI.LargePrimeGaps.quadratic_LFunction_im chi4_ne_one chi4_sq (lt_of_lt_of_le one_pos hx))
    (OAI.LargePrimeGaps.quadratic_LFunction_im chi3_ne_one chi3_sq (lt_of_lt_of_le one_pos hx))

lemma kappaL_one_pos : 0 < (kappaL 1).re ∧ (kappaL 1).im = 0 := by
  have h1 := kappaL_re_pos (x := 1) le_rfl
  have h2 := kappaL_im (x := 1) one_pos
  rw [Complex.ofReal_one] at h1 h2
  exact ⟨h1, h2⟩

end

end ZS3Mitsui
