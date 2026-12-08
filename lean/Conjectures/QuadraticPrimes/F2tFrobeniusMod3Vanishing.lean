import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.UniqueFactorizationDomain.Moebius
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.PowerBasis
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.Separable
import Mathlib.Tactic

/-!
Proof of `Conjectures.QuadraticPrimes.F2tFrobeniusMod3Vanishing`:
For every `n : ℕ` with `n % 3 = 2`,
  `∑ c : Fin n → ZMod 2, μ((polyOf c)^2 + X) = 0`.

Proof structure:
1. Swan / Stickelberger mod-8 bridge: for monic `F : (ZMod 2)[X]` of degree `n ≥ 2`,
   the sign `μ(F^2 + X) ∈ {-1, 1}` flips whenever `((X * (derivative F)^3) %ₘ F).coeff (n - 1)`
   flips in `ZMod 2`. Helper sections `DetMod8`, `EulerTrace`, `ResultantBridge`,
   `StickelbergerMod8`, and the companion-matrix/mod-8 bridge are adapted from
   `Conjectures.QuadraticPrimes.F2tFrobenius4ptRigidity` and
   https://github.com/CappuChira/fq-char2-full-chowla-collapse
   (commit cc6df1b, MIT License, Copyright (c) 2026 CappuChira).
2. Unified continued-fraction sign-reversing involution (`CFInvolution.polyInvolution`):
   writing `F = E^2 + X * O^2` over `ZMod 2` and running the Euclidean algorithm on
   `(evenPart F, oddPart F)` (even `n`) or `(oddPart F, evenPart F)` (odd `n`) up to the
   unique convergent `(Hk, Gk)` with `3 * Hk.natDegree ≤ n < 3 * H_next.natDegree` gives
   a self-inverse pairing `F ↦ F'` preserving monicity and degree `n` while flipping
   `((X * (derivative F)^3) %ₘ F).coeff (n - 1)` by `+1` in `ZMod 2`.
-/

/-!
Adapted from https://github.com/CappuChira/fq-char2-full-chowla-collapse
(commit cc6df1b, MIT License, Copyright (c) 2026 CappuChira).
-/

/-!
# Part 8: Witt--Hensel mod-8 arithmetic and the exact differential collapse

This module formalizes the arithmetic and Hensel--Witt mod-8 machinery that underlies the
characteristic-2 quadratic collapse.  It is deliberately self-contained: it imports only
`Mathlib` modules, so it compiles on its own.

Contents.

1. `int_lift_deriv_splitting` -- the integral-lift Frobenius-split derivative identities and the
   top-coefficient identity `(F0 * F0' + X * F1 * F1').coeff (2m-1) = m`.
2. `hensel_mod8_factorization_exists` / `hensel_mod8_shift_invariance` -- the explicit mod-8
   Hensel factorization `(F1^2 + 2*A1 + 4*A2) * (1 + 2*B1 + 4*B2) = F1^2 + 2*G` and the
   invariance of `B1` under a perturbation `G ↦ G + dG` of degree below `2 * d`.
3. `signed_infinity_phase_mod4` -- the signed infinity-place phase `(-1)^m * (1 + 2m) ≡ 1`
   modulo 4, together with the parity `m * (2m-1) ≡ m` modulo 2 that produces the sign.
4. `det_one_add_two_X_add_four_Y_mod8` -- the mod-8 norm identity for `det (1 + 2X + 4Y)`.
5. `block_lower_tri_same_diag_char2` -- trace, characteristic polynomial and second
   characteristic coefficient of a block lower-triangular matrix with equal diagonal blocks
   in characteristic 2.
6. `char2_exact_differential_cancel` and `char2_squarefull_deriv_cube_vanish` -- the two exact
   differential identities and the squarefull cubic-derivative vanishing.
-/

namespace Conjectures.QuadraticPrimes.F2tFrobeniusMod3VanishingAux.DetMod8

open Polynomial

/-! ## 1. Integral-lift derivative splitting -/

/-- A top-coefficient helper: if the degrees of `p` and `q` are bounded by `a` and `b`, then the
coefficient of `p * q` at `a + b` is the product of the top coefficients. -/
theorem coeff_mul_of_natDegree_le {R : Type*} [CommSemiring R] {p q : R[X]} {a b : ℕ}
    (hp : p.natDegree ≤ a) (hq : q.natDegree ≤ b) :
    (p * q).coeff (a + b) = p.coeff a * q.coeff b := by
  rw [Polynomial.coeff_mul]
  refine Finset.sum_eq_single (a, b) ?_ ?_
  · intro x hx hne
    rw [Finset.mem_antidiagonal] at hx
    by_cases h1 : a < x.1
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp h1), zero_mul]
    · have h2 : b < x.2 := by
        have hx1 : x.1 ≠ a := fun h' => hne (Prod.ext h' (by omega))
        omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq h2), mul_zero]
  · intro habs
    exact absurd (by simp [Finset.mem_antidiagonal]) habs

/-- **Integral-lift Frobenius-split derivative identities.**  For `F := F0 ^ 2 + X * F1 ^ 2`
and `Fh := (F0 + h0) ^ 2 + X * F1 ^ 2`, with `G := F0 * F0' + X * F1 * F1'` and
`dG := F0 * h0' + F0' * h0 + h0 * h0'`, one has `F' = F1 ^ 2 + 2 * G`,
`Fh = F + 2 * F0 * h0 + h0 ^ 2` and `Fh' = F1 ^ 2 + 2 * (G + dG)`. -/
theorem int_lift_deriv_splitting (F0 F1 h0 : ℤ[X]) :
    derivative (F0 ^ 2 + X * F1 ^ 2)
      = F1 ^ 2 + 2 * (F0 * derivative F0 + X * F1 * derivative F1) ∧
    (F0 + h0) ^ 2 + X * F1 ^ 2 = F0 ^ 2 + X * F1 ^ 2 + 2 * F0 * h0 + h0 ^ 2 ∧
    derivative ((F0 + h0) ^ 2 + X * F1 ^ 2)
      = F1 ^ 2 + 2 * (F0 * derivative F0 + X * F1 * derivative F1
          + (F0 * derivative h0 + derivative F0 * h0 + h0 * derivative h0)) := by
  refine ⟨?_, by ring, ?_⟩
  · simp only [derivative_add, derivative_mul, derivative_X, derivative_sq, Polynomial.C_ofNat]
    ring
  · simp only [derivative_add, derivative_mul, derivative_X, derivative_sq, Polynomial.C_ofNat]
    ring

/-- **Top-coefficient identity.**  If `F0` is monic of degree `m ≥ 1` and `deg F1 < m`, then
`F0 * F0' + X * F1 * F1'` has coefficient `m` in degree `2m - 1`. -/
theorem int_lift_G_coeff_top {F0 F1 : ℤ[X]} {m : ℕ}
    (h0 : F0.Monic) (hm : F0.natDegree = m) (hm1 : 1 ≤ m) (h1 : F1.natDegree < m) :
    (F0 * derivative F0 + X * F1 * derivative F1).coeff (2 * m - 1) = (m : ℤ) := by
  have hdF0 : (derivative F0).natDegree ≤ m - 1 := by
    have := Polynomial.natDegree_derivative_le F0
    omega
  have h1a : (F0 * derivative F0).coeff (2 * m - 1) = F0.coeff m * (derivative F0).coeff (m - 1) := by
    have : 2 * m - 1 = m + (m - 1) := by omega
    rw [this]
    exact coeff_mul_of_natDegree_le (by omega) hdF0
  have hcm : F0.coeff m = 1 := by
    rw [← hm, Polynomial.coeff_natDegree, h0.leadingCoeff]
  have hdm : (derivative F0).coeff (m - 1) = (m : ℤ) := by
    rw [Polynomial.coeff_derivative, show m - 1 + 1 = m by omega, hcm]
    have : ((m - 1 : ℕ) : ℤ) + 1 = (m : ℤ) := by omega
    rw [this]
    ring
  have hdF1 : (derivative F1).natDegree ≤ m - 1 := by
    have := Polynomial.natDegree_derivative_le F1
    omega
  have h1b : (X * (F1 * derivative F1)).coeff (2 * m - 1) = 0 := by
    rw [show 2 * m - 1 = (2 * m - 2) + 1 by omega, Polynomial.coeff_X_mul]
    rw [show 2 * m - 2 = (m - 1) + (m - 1) by omega]
    rw [coeff_mul_of_natDegree_le (by omega) hdF1]
    rw [Polynomial.coeff_derivative, show m - 1 + 1 = m by omega]
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt h1]
    ring
  rw [Polynomial.coeff_add, mul_assoc X F1 (derivative F1), h1a, hcm, hdm, h1b]
  ring

/-! ## 2. Hensel--Weierstrass mod-8 factorization and shift invariance -/

/-- **Hensel mod-8 factorization.**  For a monic `F1` and any `G`, polynomial division by the monic
`F1 ^ 2` produces `A1 A2` of degree below `deg (F1 ^ 2)` and `B1 B2` with
`(F1 ^ 2 + 2 * A1 + 4 * A2) * (1 + 2 * B1 + 4 * B2) ≡ F1 ^ 2 + 2 * G` modulo 8. -/
theorem hensel_mod8_factorization_exists (F1 G : ℤ[X]) (hF1 : F1.Monic) :
    ∃ A1 B1 A2 B2 : ℤ[X],
      A1.degree < (F1 ^ 2).degree ∧ A2.degree < (F1 ^ 2).degree ∧
      Polynomial.map (Int.castRingHom (ZMod 8))
        ((F1 ^ 2 + 2 * A1 + 4 * A2) * (1 + 2 * B1 + 4 * B2))
        = Polynomial.map (Int.castRingHom (ZMod 8)) (F1 ^ 2 + 2 * G) := by
  have hP : (F1 ^ 2).Monic := hF1.pow 2
  let A1 : ℤ[X] := G %ₘ F1 ^ 2
  let B1 : ℤ[X] := G /ₘ F1 ^ 2
  let B2 : ℤ[X] := (A1 * B1) /ₘ F1 ^ 2
  let A2 : ℤ[X] := -(A1 * B1 %ₘ F1 ^ 2)
  have hGA : G = F1 ^ 2 * B1 + A1 := by
    have h := Polynomial.modByMonic_add_div G (F1 ^ 2)
    rw [add_comm] at h
    exact h.symm
  have hAB : A1 * B1 = F1 ^ 2 * B2 - A2 := by
    have h := Polynomial.modByMonic_add_div (A1 * B1) (F1 ^ 2)
    rw [add_comm] at h
    calc A1 * B1 = F1 ^ 2 * B2 + A1 * B1 %ₘ F1 ^ 2 := h.symm
      _ = F1 ^ 2 * B2 - A2 := by dsimp [A2]; ring
  have hid : (F1 ^ 2 + 2 * A1 + 4 * A2) * (1 + 2 * B1 + 4 * B2)
      = F1 ^ 2 + 2 * G + 8 * (F1 ^ 2 * B2 + A1 * B2 + A2 * B1 + 2 * A2 * B2) := by
    calc (F1 ^ 2 + 2 * A1 + 4 * A2) * (1 + 2 * B1 + 4 * B2)
        = F1 ^ 2 + 2 * (F1 ^ 2 * B1 + A1) + 4 * (F1 ^ 2 * B2 + A1 * B1 + A2)
            + 8 * (A1 * B2 + A2 * B1 + 2 * A2 * B2) := by ring
      _ = F1 ^ 2 + 2 * G + 8 * (F1 ^ 2 * B2 + A1 * B2 + A2 * B1 + 2 * A2 * B2) := by
            rw [← hGA, hAB]
            ring
  refine ⟨A1, B1, A2, B2, Polynomial.degree_modByMonic_lt G hP, ?_, ?_⟩
  · rw [Polynomial.degree_neg]
    exact Polynomial.degree_modByMonic_lt (A1 * B1) hP
  · let φ : ℤ[X] →+* (ZMod 8)[X] := Polynomial.mapRingHom (Int.castRingHom (ZMod 8))
    have h8 : φ 8 = 0 := by
      have : (8 : (ZMod 8)[X]) = 0 := by simpa using (CharP.cast_eq_zero (ZMod 8)[X] 8)
      rw [map_ofNat, this]
    change φ ((F1 ^ 2 + 2 * A1 + 4 * A2) * (1 + 2 * B1 + 4 * B2)) = φ (F1 ^ 2 + 2 * G)
    rw [hid, map_add, map_mul, h8, zero_mul, add_zero]

/-- **Shift invariance of the first Hensel coefficient.**  If `deg dG < deg (F1 ^ 2)`, then
replacing `G` by `G + dG` leaves `B1 = G /ₘ F1 ^ 2` unchanged, and the correction
`(dG * B1) /ₘ F1 ^ 2` has degree at most `deg dG + deg B1 - 2 * deg F1`. -/
theorem hensel_mod8_shift_invariance (F1 G dG : ℤ[X]) (hF1 : F1.Monic)
    (hdG : dG.degree < (F1 ^ 2).degree) :
    (G + dG) /ₘ F1 ^ 2 = G /ₘ F1 ^ 2 ∧
    ((dG * (G /ₘ F1 ^ 2)) /ₘ F1 ^ 2).natDegree
      ≤ dG.natDegree + (G /ₘ F1 ^ 2).natDegree - 2 * F1.natDegree := by
  have hP : (F1 ^ 2).Monic := hF1.pow 2
  refine ⟨?_, ?_⟩
  · have h1 : G %ₘ F1 ^ 2 + dG + F1 ^ 2 * (G /ₘ F1 ^ 2) = G + dG := by
      have hm := Polynomial.modByMonic_add_div G (F1 ^ 2)
      rw [add_comm] at hm
      calc G %ₘ F1 ^ 2 + dG + F1 ^ 2 * (G /ₘ F1 ^ 2)
          = (F1 ^ 2 * (G /ₘ F1 ^ 2) + G %ₘ F1 ^ 2) + dG := by ring
        _ = G + dG := by rw [hm]
    have h2 : (G %ₘ F1 ^ 2 + dG).degree < (F1 ^ 2).degree :=
      lt_of_le_of_lt (Polynomial.degree_add_le _ _)
        (max_lt (Polynomial.degree_modByMonic_lt G hP) hdG)
    exact (Polynomial.div_modByMonic_unique (G /ₘ F1 ^ 2) (G %ₘ F1 ^ 2 + dG) hP ⟨h1, h2⟩).1
  · have hnd : ((dG * (G /ₘ F1 ^ 2)) /ₘ F1 ^ 2).natDegree
        = (dG * (G /ₘ F1 ^ 2)).natDegree - (F1 ^ 2).natDegree :=
      Polynomial.natDegree_divByMonic _ hP
    have hmul : (dG * (G /ₘ F1 ^ 2)).natDegree ≤ dG.natDegree + (G /ₘ F1 ^ 2).natDegree :=
      Polynomial.natDegree_mul_le
    have hpow : (F1 ^ 2).natDegree = 2 * F1.natDegree := Polynomial.natDegree_pow F1 2
    rw [hnd, hpow]
    exact Nat.sub_le_sub_right hmul _

/-- The arithmetic form of the degree check of the shift invariance: for `1 ≤ k ≤ g` and `d ≥ 1`,
the degree bound `(2d + k - g - 1) + (2k - 1) - 2d` is at most `2k - 2`. -/
theorem hensel_mod8_shift_degree_arith (d k g : ℕ) (hd : 1 ≤ d) (hk : 1 ≤ k) (hkg : k ≤ g) :
    (2 * d + k - g - 1) + (2 * k - 1) - 2 * d ≤ 2 * k - 2 := by omega

/-! ## 3. The signed infinity-place phase modulo 4 -/

/-- **Signed infinity-place phase.**  The exponent `m * (2m - 1)` of the discriminant sign has
the parity of `m`, and the signed infinity factor `(-1)^m * (1 + 2m)` is always `1` modulo 4. -/
theorem signed_infinity_phase_mod4 (m : ℕ) :
    (m * (2 * m - 1)) % 2 = m % 2 ∧ (-1 : ℤ) ^ m * (1 + 2 * (m : ℤ)) ≡ 1 [ZMOD 4] := by
  refine ⟨?_, ?_⟩
  · rcases m with _ | m
    · simp
    · rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega, Nat.mul_mod,
        show (2 * m + 1) % 2 = 1 by omega, mul_one, Nat.mod_mod]
  · rw [Int.modEq_iff_dvd]
    rcases Nat.even_or_odd m with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · have hp : (-1 : ℤ) ^ (t + t) = 1 := by
        rw [show t + t = 2 * t by omega, pow_mul]
        simp
      refine ⟨-(t : ℤ), ?_⟩
      rw [hp]
      push_cast
      ring
    · have hp : (-1 : ℤ) ^ (2 * t + 1) = -1 := by
        rw [pow_succ, pow_mul]
        simp
      refine ⟨(t : ℤ) + 1, ?_⟩
      rw [hp]
      push_cast
      ring

/-- The unsigned factor `1 + 2m` is `3` modulo 4 whenever `m` is odd, so it cannot itself be of
the form `u^2 * (1 + 4κ)`. -/
theorem unsigned_infinity_phase_mod4_odd {m : ℕ} (hm : Odd m) :
    (1 + 2 * (m : ℤ)) % 4 = 3 := by
  obtain ⟨t, rfl⟩ := hm
  have : 1 + 2 * ((2 * t + 1 : ℕ) : ℤ) = 4 * (t : ℤ) + 3 := by
    push_cast
    ring
  rw [this]
  omega

/-! ## 4. The mod-8 norm identity for `det (1 + 2X + 4Y)` -/

/-- The second characteristic invariant `e₂` of an integer matrix, defined as the sum of its
`2 × 2` principal minors (the coefficient of `t²` in `det (1 + t • X)`). -/
def e2Mat {d : ℕ} (X : Matrix (Fin d) (Fin d) ℤ) : ℤ :=
  ∑ s ∈ Finset.univ.powersetCard 2,
    (X.submatrix (Subtype.val : s → Fin d) (Subtype.val : s → Fin d)).det

/-- `e₂` is exactly the coefficient of degree `d - 2` in the characteristic polynomial. -/
theorem e2Mat_eq_charpoly_coeff {d : ℕ} (hd : 2 ≤ d) (X : Matrix (Fin d) (Fin d) ℤ) :
    e2Mat X = X.charpoly.coeff (d - 2) := by
  unfold e2Mat
  have hk : 2 ≤ Fintype.card (Fin d) := by
    rw [Fintype.card_fin]
    omega
  have h := Matrix.charpoly_coeff_eq_sum_minors X 2 hk
  rw [Fintype.card_fin] at h
  rw [h]
  ring

/-- A principal minor of `X + 2 • Y` agrees with the corresponding principal minor of `X`
modulo 2. -/
theorem det_submatrix_add_two_smul_cast {d : ℕ} (X Y : Matrix (Fin d) (Fin d) ℤ)
    (s : Finset (Fin d)) :
    (((X + (2 : ℤ) • Y).submatrix (Subtype.val : s → Fin d) (Subtype.val : s → Fin d)).det :
        ZMod 2)
      = ((X.submatrix (Subtype.val : s → Fin d) (Subtype.val : s → Fin d)).det : ZMod 2) := by
  let f : ℤ →+* ZMod 2 := Int.castRingHom (ZMod 2)
  have h2 : (2 : ZMod 2) = 0 := by decide
  have hm : (X + (2 : ℤ) • Y).map f = X.map f := by
    ext i j
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply]
    simp only [smul_eq_mul, f, Int.coe_castRingHom, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
    rw [h2, zero_mul, add_zero]
  have h1 : (((X + (2 : ℤ) • Y).submatrix (Subtype.val : s → Fin d) (Subtype.val : s → Fin d)).det :
      ZMod 2)
      = (((X + (2 : ℤ) • Y).submatrix (Subtype.val : s → Fin d) (Subtype.val : s → Fin d)).map
          f).det := f.map_det _
  have h3 : ((X.submatrix (Subtype.val : s → Fin d) (Subtype.val : s → Fin d)).det : ZMod 2)
      = ((X.submatrix (Subtype.val : s → Fin d) (Subtype.val : s → Fin d)).map f).det :=
    f.map_det _
  rw [h1, ← Matrix.submatrix_map, hm, Matrix.submatrix_map, ← h3]

/-- **The mod-8 norm identity.**  For `X Y : Matrix (Fin d) (Fin d) ℤ`,
`det (1 + 2X + 4Y) ≡ 1 + 2 * trace X + 4 * (trace Y + e₂(X))` modulo 8. -/
theorem det_one_add_two_X_add_four_Y_mod8 (d : ℕ) (X Y : Matrix (Fin d) (Fin d) ℤ) :
    ((1 + (2 : ℤ) • X + (4 : ℤ) • Y).det : ZMod 8)
      = ((1 + 2 * Matrix.trace X + 4 * (Matrix.trace Y + e2Mat X) : ℤ) : ZMod 8) := by
  let M : Matrix (Fin d) (Fin d) ℤ := X + (2 : ℤ) • Y
  have hM : (1 + (2 : ℤ) • X + (4 : ℤ) • Y : Matrix (Fin d) (Fin d) ℤ) = 1 + (2 : ℤ) • M := by
    ext i j
    simp only [M, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  let P : ℤ[X] := (1 + (Polynomial.X : ℤ[X]) • M.map Polynomial.C).det
  have hdet : (1 + (2 : ℤ) • M).det = 1 + Matrix.trace M * 2 + P.divX.divX.eval 2 * 2 ^ 2 :=
    Matrix.det_one_add_smul 2 M
  have hq : 4 * P.divX.divX.eval 2 ≡ 4 * P.coeff 2 [ZMOD 8] := by
    have h1 := congrArg (Polynomial.eval 2) (Polynomial.X_mul_divX_add P.divX.divX)
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
      at h1
    have h2 : 4 * P.divX.divX.eval 2
        = 4 * P.divX.divX.coeff 0 + 8 * P.divX.divX.divX.eval 2 := by linarith
    have h3 : P.divX.divX.coeff 0 = P.coeff 2 := by
      rw [Polynomial.coeff_divX, Polynomial.coeff_divX]
    rw [h2, h3, Int.modEq_iff_dvd]
    exact ⟨-P.divX.divX.divX.eval 2, by ring⟩
  have hcoeff2 : P.coeff 2 = ∑ s ∈ Finset.univ.powersetCard 2,
      (M.submatrix (Subtype.val : s → Fin d) (Subtype.val : s → Fin d)).det :=
    Matrix.coeff_det_one_add_X_smul_eq_sum_minors M 2
  have hminors : 4 * (∑ s ∈ Finset.univ.powersetCard 2,
        (M.submatrix (Subtype.val : s → Fin d) (Subtype.val : s → Fin d)).det)
      ≡ 4 * e2Mat X [ZMOD 8] := by
    unfold e2Mat
    rw [Int.modEq_iff_dvd]
    have hsum : 4 * (∑ s ∈ Finset.univ.powersetCard 2,
          (X.submatrix (Subtype.val : s → Fin d) (Subtype.val : s → Fin d)).det)
        - 4 * (∑ s ∈ Finset.univ.powersetCard 2,
          (M.submatrix (Subtype.val : s → Fin d) (Subtype.val : s → Fin d)).det)
        = ∑ s ∈ Finset.univ.powersetCard 2,
          (4 * (X.submatrix (Subtype.val : s → Fin d) (Subtype.val : s → Fin d)).det
            - 4 * (M.submatrix (Subtype.val : s → Fin d) (Subtype.val : s → Fin d)).det) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    rw [hsum]
    refine Finset.dvd_sum fun s _ => ?_
    have hmod : (M.submatrix (Subtype.val : s → Fin d) (Subtype.val : s → Fin d)).det
        ≡ (X.submatrix (Subtype.val : s → Fin d) (Subtype.val : s → Fin d)).det [ZMOD 2] :=
      (ZMod.intCast_eq_intCast_iff _ _ 2).mp (det_submatrix_add_two_smul_cast X Y s)
    obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hmod
    exact ⟨t, by linear_combination 4 * ht⟩
  have htr : Matrix.trace M = Matrix.trace X + 2 * Matrix.trace Y := by
    simp only [M, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
  have hq' : 4 * P.divX.divX.eval 2 ≡ 4 * e2Mat X [ZMOD 8] := by
    rw [hcoeff2] at hq
    exact hq.trans hminors
  have hmain : (1 + (2 : ℤ) • M).det
      ≡ 1 + 2 * Matrix.trace X + 4 * (Matrix.trace Y + e2Mat X) [ZMOD 8] := by
    rw [hdet]
    have e1 : P.divX.divX.eval 2 * 2 ^ 2 = 4 * P.divX.divX.eval 2 := by ring
    have e2 : Matrix.trace M * 2 = 2 * Matrix.trace X + 4 * Matrix.trace Y := by
      rw [htr]; ring
    rw [e1, e2]
    have hstep : 1 + (2 * Matrix.trace X + 4 * Matrix.trace Y) + 4 * P.divX.divX.eval 2
        ≡ 1 + (2 * Matrix.trace X + 4 * Matrix.trace Y) + 4 * e2Mat X [ZMOD 8] := by
      rw [Int.modEq_iff_dvd] at hq' ⊢
      obtain ⟨u, hu⟩ := hq'
      exact ⟨u, by linear_combination hu⟩
    calc 1 + (2 * Matrix.trace X + 4 * Matrix.trace Y) + 4 * P.divX.divX.eval 2
        ≡ 1 + (2 * Matrix.trace X + 4 * Matrix.trace Y) + 4 * e2Mat X [ZMOD 8] := hstep
      _ = 1 + 2 * Matrix.trace X + 4 * (Matrix.trace Y + e2Mat X) := by ring
  rw [ZMod.intCast_eq_intCast_iff, hM]
  exact hmain

/-! ## 5. Block lower-triangular matrices with equal diagonal blocks in characteristic 2 -/

/-- The block lower-triangular matrix with equal diagonal blocks. -/
def blockLT {d : ℕ} (A C : Matrix (Fin d) (Fin d) (ZMod 2)) :
    Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) (ZMod 2) := Matrix.fromBlocks A 0 C A

/-- In characteristic 2, `(p ^ 2).coeff (2d - 2) = (p.coeff (d - 1)) ^ 2` for `p` of degree `d`. -/
theorem coeff_sq_top_char2 {d : ℕ} (p : (ZMod 2)[X]) (hp : p.natDegree = d) :
    (p ^ 2).coeff (2 * d - 2) = (p.coeff (d - 1)) ^ 2 := by
  have h2 : (2 : ZMod 2) = 0 := by decide
  rcases le_or_gt d 1 with hd1 | hd2
  · have hn : 2 * d - 2 = 0 := by omega
    have hm : d - 1 = 0 := by omega
    rw [hn, hm, sq, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_one]
    ring
  · have hsub : ({d - 2, d - 1, d} : Finset ℕ) ⊆ Finset.range (2 * d - 2 + 1) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [Finset.mem_range]
      omega
    rw [sq, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
        Finset.sum_singleton]
      have e1 : 2 * d - 2 - (d - 2) = d := by omega
      have e2 : 2 * d - 2 - (d - 1) = d - 1 := by omega
      have e3 : 2 * d - 2 - d = d - 2 := by omega
      rw [e1, e2, e3]
      have hx : p.coeff (d - 2) * p.coeff d + p.coeff d * p.coeff (d - 2) = 0 := by
        rw [mul_comm (p.coeff d) (p.coeff (d - 2)), ← two_mul, h2, zero_mul]
      calc p.coeff (d - 2) * p.coeff d
            + (p.coeff (d - 1) * p.coeff (d - 1) + p.coeff d * p.coeff (d - 2))
          = (p.coeff (d - 2) * p.coeff d + p.coeff d * p.coeff (d - 2))
              + p.coeff (d - 1) * p.coeff (d - 1) := by ring
        _ = p.coeff (d - 1) * p.coeff (d - 1) := by rw [hx, zero_add]
        _ = p.coeff (d - 1) ^ 2 := by ring
    · intro x hx hxnot
      rw [Finset.mem_range] at hx
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hxnot
      by_cases hx1 : d < x
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < x), zero_mul]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < 2 * d - 2 - x),
          mul_zero]

/-- **Block lower-triangular matrix with equal diagonal blocks.**  Over `ZMod 2` the matrix
`fromBlocks A 0 C A` has trace `0`, characteristic polynomial `(charpoly A) ^ 2`, and its
coefficient in degree `2d - 2` (the `e₂` invariant) is `(trace A) ^ 2`. -/
theorem block_lower_tri_same_diag_char2 {d : ℕ} (hd : 1 ≤ d)
    (A C : Matrix (Fin d) (Fin d) (ZMod 2)) :
    Matrix.trace (blockLT A C) = 0 ∧
    (blockLT A C).charpoly = A.charpoly ^ 2 ∧
    (blockLT A C).charpoly.coeff (2 * d - 2) = (Matrix.trace A) ^ 2 := by
  have h2 : (2 : ZMod 2) = 0 := by decide
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have hneg : ∀ x : ZMod 2, -x = x := fun x => by
    have hx : x + x = 0 := by rw [← two_mul, h2, zero_mul]
    calc -x = -x + 0 := by ring
      _ = -x + (x + x) := by rw [hx]
      _ = x := by ring
  refine ⟨?_, ?_, ?_⟩
  · simp only [blockLT, Matrix.trace, Matrix.diag_apply, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₂₂, Fintype.sum_sum_type]
    rw [← two_mul, h2, zero_mul]
  · unfold blockLT
    rw [Matrix.charpoly_fromBlocks_zero₁₂, sq]
  · have hch : (blockLT A C).charpoly = A.charpoly ^ 2 := by
      unfold blockLT
      rw [Matrix.charpoly_fromBlocks_zero₁₂, sq]
    have hdeg : A.charpoly.natDegree = d := by
      rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    have htr : A.charpoly.coeff (d - 1) = Matrix.trace A := by
      have h := Matrix.trace_eq_neg_charpoly_coeff A
      rw [Fintype.card_fin] at h
      have h' : A.charpoly.coeff (d - 1) = -Matrix.trace A := by rw [h]; ring
      rw [h', hneg]
    rw [hch, coeff_sq_top_char2 A.charpoly hdeg, htr]

/-! ## 6. Exact differential identities and squarefull vanishing in characteristic 2 -/

/-- **Exact differential identity for the `(F1')^2` term.**  Clearing the denominators
`R^2 * F1^2` in the rational-function identity
`(F1')^2 * (Q^2 + T)^2 / F1^2 * (F1 * Q / R)' = d((F1')^2 * (Q^4 + T^2) * Q / (R * F1))`
gives the following polynomial identity over `(ZMod 2)[X]`. -/
theorem char2_exact_differential_cancel (F1 Q R : (ZMod 2)[X]) :
    (derivative F1) ^ 2 * (Q ^ 2 + X) ^ 2 *
        (derivative F1 * Q * R + F1 * derivative Q * R + F1 * Q * derivative R)
      = derivative ((derivative F1) ^ 2 * (Q ^ 4 + X ^ 2) * Q) * R * F1
        + (derivative F1) ^ 2 * (Q ^ 4 + X ^ 2) * Q * (derivative R * F1 + R * derivative F1) := by
  have h2 : (2 : (ZMod 2)[X]) = 0 := by
    simpa using (CharP.cast_eq_zero (ZMod 2)[X] 2)
  have h4 : (4 : (ZMod 2)[X]) = 0 := by
    have : (4 : (ZMod 2)[X]) = 2 * 2 := by norm_num
    rw [this, h2, zero_mul]
  have hsq : (Q ^ 2 + X) ^ 2 = Q ^ 4 + X ^ 2 := by
    have : (Q ^ 2 + X) ^ 2 = Q ^ 4 + 2 * (Q ^ 2 * X) + X ^ 2 := by ring
    rw [this, h2, zero_mul, add_zero]
  rw [hsq]
  simp only [derivative_mul, derivative_add, derivative_pow, derivative_X, Nat.cast_ofNat,
    Polynomial.C_ofNat, h2, h4]
  ring

/-- **Exact differential identity for the `(R')^2` term.**  Clearing the denominators
`R^2 * F1^2` in `(R')^2 * Q^2 / F1^2 * (F1 * Q / R)' = d((R')^2 * Q^3 / (R * F1))`. -/
theorem char2_exact_differential_cancel_R (F1 Q R : (ZMod 2)[X]) :
    (derivative R) ^ 2 * Q ^ 2 *
        (derivative F1 * Q * R + F1 * derivative Q * R + F1 * Q * derivative R)
      = derivative ((derivative R) ^ 2 * Q ^ 3) * R * F1
        + (derivative R) ^ 2 * Q ^ 3 * (derivative R * F1 + R * derivative F1) := by
  have h2 : (2 : (ZMod 2)[X]) = 0 := by
    simpa using (CharP.cast_eq_zero (ZMod 2)[X] 2)
  have h3 : (3 : (ZMod 2)[X]) = 1 := by
    have : (3 : (ZMod 2)[X]) = 2 + 1 := by norm_num
    rw [this, h2, zero_add]
  have hq : Q ^ (3 - 1) = Q ^ 2 := by norm_num
  simp only [derivative_mul, derivative_pow, Nat.cast_ofNat, Polynomial.C_ofNat, h2, h3]
  rw [hq]
  ring

/-- **Squarefull cubic-derivative vanishing.**  If `P^e ∣ F1` with `e ≥ 2`, then
`P^(e+1) ∣ (F1')^3`; consequently the rational function `(F1')^3 / F1` is regular at every
squarefull prime of `F1`, and only simple factors contribute a quadratic term.  (The
irreducibility hypothesis is recorded for the application; the proof does not need it.) -/
theorem char2_squarefull_deriv_cube_vanish {F1 P : (ZMod 2)[X]} (hP : Irreducible P) {e : ℕ}
    (he : 2 ≤ e) (hdvd : P ^ e ∣ F1) : P ^ (e + 1) ∣ (derivative F1) ^ 3 := by
  have _ := hP
  obtain ⟨G, hG⟩ := hdvd
  have hder : derivative F1
      = Polynomial.C (e : ZMod 2) * P ^ (e - 1) * derivative P * G + P ^ e * derivative G := by
    rw [hG, derivative_mul, derivative_pow]
  by_cases he2 : Even e
  · have hce : (e : ZMod 2) = 0 := by
      rw [← ZMod.natCast_mod, Nat.even_iff.mp he2]
      simp
    have hd : derivative F1 = P ^ e * derivative G := by
      rw [hder, hce, map_zero, zero_mul, zero_mul, zero_mul, zero_add]
    have hle : e + 1 ≤ 3 * e := by omega
    rw [hd, mul_pow, ← pow_mul, Nat.mul_comm e 3]
    exact dvd_mul_of_dvd_left (pow_dvd_pow P hle) _
  · have hodd : Odd e := Nat.not_even_iff_odd.mp he2
    have hce : (e : ZMod 2) = 1 := by
      rw [← ZMod.natCast_mod, Nat.odd_iff.mp hodd]
      simp
    have hd : derivative F1 = P ^ (e - 1) * (derivative P * G + P * derivative G) := by
      rw [hder, hce, map_one, one_mul]
      have hp : P ^ e = P ^ (e - 1) * P := by
        rw [← pow_succ, show e - 1 + 1 = e by omega]
      rw [hp]
      ring
    have hle : e + 1 ≤ 3 * (e - 1) := by omega
    rw [hd, mul_pow, ← pow_mul, Nat.mul_comm (e - 1) 3]
    exact dvd_mul_of_dvd_left (pow_dvd_pow P hle) _

end Conjectures.QuadraticPrimes.F2tFrobeniusMod3VanishingAux.DetMod8

/-!
Adapted from https://github.com/CappuChira/fq-char2-full-chowla-collapse
(commit cc6df1b, MIT License, Copyright (c) 2026 CappuChira).
-/

/-!
# Part 11: Algebraic Euler trace, rational-function residues and the characteristic-2 collapse

This module is self-contained: it imports only `Mathlib` modules.

Contents.

1. `resInf` -- the residue at infinity of `N / A`, and `redPow A m` -- the reduced power
   `X^m mod A`.
2. `companionMat` -- the Frobenius companion matrix, its powers, and the trace formula
   `euler_trace_formula_companion`: for a monic `A` of degree `n ≥ 1`,
   `trace (aeval (companionMat A) P) = ((derivative A * P) %ₘ A).coeff (n - 1)`, i.e. the
   residue at infinity of `P · A' / A`.  The proof runs through the Newton-type triangular
   system satisfied by both sides (`sum_diagSum_eq`, `sum_derivTrace_eq`) and the shared
   recurrence (`diagSum_add`, `derivTrace_add`).
3. `resInf_add`, `resInf_smul`, `resInf_eq_zero_of_natDegree_add_two_le` -- `R`-linearity and
   the degree bound; `resInf_derivative_sq_eq_zero_char2` -- exact differentials `(U/V)'` have
   zero residue at infinity in characteristic 2; `local_residue_sum_partial_fraction` -- the
   part_ial-fraction identity identifying the residue at infinity with the sum of the local
   residues at the primes dividing the denominator.
4. `char2_deriv_frob_coset` -- the two coset Frobenius derivative identities of Theorem 3.1
   Step 3; `dvd_pow_derivative_cube_of_sq` -- the squarefull primes die;
   `char2_polar_cubic`, `char2_third_diff_cubic` -- the polarization of the cubic monomial in
   characteristic 2; and `coset_finite_place_quadratic_collapse_step3` -- the finite-place
   quadratic collapse: the cubic trace form has vanishing third discrete difference and the
   explicit polar alternating bilinear form `resInf (W (U V² + U² V)) F₁` of eq. (3.4).
-/

namespace Conjectures.QuadraticPrimes.F2tFrobeniusMod3VanishingAux.EulerTrace

open Polynomial Matrix



/-! ## 1. Basic definitions -/

/-- The residue at infinity of the rational function `N / A`: the coefficient of `X⁻¹` in the
Laurent expansion of `N / A` at infinity.  For a monic `A` of degree `n ≥ 1` this is the
coefficient of `X^(n-1)` in the remainder `N %ₘ A`. -/
noncomputable def resInf {R : Type*} [CommRing R] (N A : R[X]) : R :=
  if A.natDegree = 0 then 0 else (N %ₘ A).coeff (A.natDegree - 1)

/-- The `m`-th power of `X`, reduced modulo `A`. -/
noncomputable def redPow {R : Type*} [CommRing R] (A : R[X]) (m : ℕ) : R[X] :=
  X ^ m %ₘ A

/-! ## 2. Elementary facts about reduction modulo a monic polynomial -/

theorem coeff_finset_sum {R : Type*} [CommRing R] {ι : Type*} (s : Finset ι) (f : ι → R[X])
    (j : ℕ) : (∑ i ∈ s, f i).coeff j = ∑ i ∈ s, (f i).coeff j := by
  simp only [← lcoeff_apply, map_sum]

theorem coeff_smul_eq {R : Type*} [CommRing R] (c : R) (p : R[X]) (j : ℕ) :
    (c • p).coeff j = c * p.coeff j := by
  simp only [← lcoeff_apply, map_smul, smul_eq_mul]

/-- A polynomial of positive degree forces the coefficient ring to be nontrivial. -/
theorem nontrivial_of_one_le_natDegree {R : Type*} [CommRing R] {A : R[X]}
    (h : 1 ≤ A.natDegree) : Nontrivial R := by
  by_contra h'
  rw [not_nontrivial_iff_subsingleton] at h'
  have hA : A = 0 := Subsingleton.elim _ _
  rw [hA] at h
  simp at h

theorem ne_zero_of_one_le_natDegree {R : Type*} [CommRing R] {A : R[X]}
    (h : 1 ≤ A.natDegree) : A ≠ 0 := by
  intro hA
  rw [hA] at h
  simp at h

theorem ne_one_of_one_le_natDegree {R : Type*} [CommRing R] {A : R[X]}
    (h : 1 ≤ A.natDegree) : A ≠ 1 := by
  intro hA
  rw [hA] at h
  simp at h

theorem modByMonic_eq_self_of_natDegree_lt {R : Type*} [CommRing R] {A p : R[X]}
    (hA : A.Monic) (h : p.natDegree < A.natDegree) : p %ₘ A = p := by
  have h1 : 1 ≤ A.natDegree := Nat.succ_le_of_lt (Nat.zero_lt_of_lt h)
  have hnt : Nontrivial R := nontrivial_of_one_le_natDegree h1
  have hA0 : A ≠ 0 := ne_zero_of_one_le_natDegree h1
  exact (@modByMonic_eq_self_iff R _ p A hnt hA).mpr <|
    calc degree p ≤ (p.natDegree : WithBot ℕ) := degree_le_natDegree
      _ < (A.natDegree : WithBot ℕ) := WithBot.coe_lt_coe.mpr h
      _ = degree A := (degree_eq_natDegree hA0).symm

theorem redPow_eq_self {R : Type*} [CommRing R] {A : R[X]} (hA : A.Monic) {m : ℕ}
    (hm : m < A.natDegree) : redPow A m = X ^ m := by
  unfold redPow
  exact modByMonic_eq_self_of_natDegree_lt hA (Nat.lt_of_le_of_lt (natDegree_X_pow_le m) hm)

theorem coeff_redPow_of_lt {R : Type*} [CommRing R] {A : R[X]} (hA : A.Monic) {m j : ℕ}
    (hm : m < A.natDegree) (hj : m ≠ j) : (redPow A m).coeff j = 0 := by
  rw [redPow_eq_self hA hm, coeff_X_pow]
  exact ite_eq_right (Ne.symm hj)

theorem coeff_redPow_self {R : Type*} [CommRing R] {A : R[X]} (hA : A.Monic) {m : ℕ}
    (hm : m < A.natDegree) : (redPow A m).coeff m = 1 := by
  rw [redPow_eq_self hA hm, coeff_X_pow]
  exact ite_eq_left rfl

theorem natDegree_redPow_lt {R : Type*} [CommRing R] {A : R[X]} (hA : A.Monic)
    (h1 : 1 ≤ A.natDegree) (m : ℕ) : (redPow A m).natDegree < A.natDegree :=
  natDegree_modByMonic_lt (X ^ m) hA (ne_one_of_one_le_natDegree h1)

/-- The reduction of `X^m` modulo a monic `A` of degree `n` satisfies the recurrence
`X^n ≡ -∑_{i<n} a_i X^i`. -/
theorem redPow_add {R : Type*} [CommRing R] {A : R[X]} (hA : A.Monic) {n : ℕ}
    (hn : A.natDegree = n) {m : ℕ} (hm : n ≤ m) :
    redPow A m = - ∑ i ∈ Finset.range n, A.coeff i • redPow A (m - n + i) := by
  set S : R[X] := ∑ i ∈ Finset.range n, A.coeff i • X ^ (m - n + i)
  have hA_sum : A = X ^ n + ∑ i ∈ Finset.range n, A.coeff i • X ^ i := by
    conv_lhs => rw [as_sum_range_C_mul_X_pow A]
    rw [Finset.sum_range_succ, hA.coeff_natDegree]
    simp only [← hn, smul_eq_C_mul, map_one, one_mul, add_comm]
  have hmul : X ^ m + S = X ^ (m - n) * A := by
    rw [hA_sum, mul_add, Finset.mul_sum]
    have hxn : (X : R[X]) ^ (m - n) * X ^ n = X ^ m := by rw [← pow_add, Nat.sub_add_cancel hm]
    rw [hxn]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    calc A.coeff i • X ^ (m - n + i)
        = A.coeff i • (X ^ (m - n) * X ^ i) := by rw [pow_add]
      _ = X ^ (m - n) * (A.coeff i • X ^ i) := by rw [mul_smul_comm]
  have hdvd : A ∣ X ^ m - (-S) := by
    rw [sub_neg_eq_add]
    exact ⟨X ^ (m - n), by rw [hmul, mul_comm]⟩
  have hmod : X ^ m %ₘ A = (-S) %ₘ A := modByMonic_eq_of_dvd_sub hA hdvd
  have hS : S %ₘ A = ∑ i ∈ Finset.range n, A.coeff i • (X ^ (m - n + i) %ₘ A) := by
    rw [← modByMonicHom_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, modByMonicHom_apply]
  have hneg : (-S) %ₘ A = -(S %ₘ A) := by
    rw [← modByMonicHom_apply, map_neg, modByMonicHom_apply]
  unfold redPow
  rw [hmod, hneg, hS]

/-- The `A`-coefficient recurrence for the reduced powers of `X`. -/
theorem sum_coeff_redPow_eq_zero {R : Type*} [CommRing R] {A : R[X]} (hA : A.Monic) {n : ℕ}
    (hn : A.natDegree = n) {m : ℕ} (hm : n ≤ m) (j : ℕ) :
    ∑ v ∈ Finset.range (n + 1), A.coeff v * (redPow A (m - n + v)).coeff j = 0 := by
  have hcn : A.coeff n = 1 := by rw [← hn, hA.coeff_natDegree]
  rw [Finset.sum_range_succ, hcn, one_mul, Nat.sub_add_cancel hm]
  rw [redPow_add hA hn hm, coeff_neg, coeff_finset_sum]
  have h2 : (∑ i ∈ Finset.range n, (A.coeff i • redPow A (m - n + i)).coeff j) =
      ∑ i ∈ Finset.range n, A.coeff i * (redPow A (m - n + i)).coeff j :=
    Finset.sum_congr rfl fun i _ => coeff_smul_eq _ _ _
  rw [h2]
  ring


/-! ## 3. The companion matrix and its powers -/

/-- The Frobenius companion matrix of `A`: `1` on the subdiagonal, `-A.coeff i` in the last
column, `0` elsewhere.  It is the matrix of multiplication by `X` on `R[X]/(A)` in the basis
`1, X, …, X^(n-1)`. -/
def companionMat {R : Type*} [CommRing R] (A : R[X]) :
    Matrix (Fin A.natDegree) (Fin A.natDegree) R :=
  Matrix.of fun i j =>
    (if i.1 = j.1 + 1 then 1 else 0) - (if j.1 = A.natDegree - 1 then A.coeff i.1 else 0)

theorem companionMat_apply {R : Type*} [CommRing R] (A : R[X]) (i j : Fin A.natDegree) :
    companionMat A i j =
      (if i.1 = j.1 + 1 then 1 else 0) - (if j.1 = A.natDegree - 1 then A.coeff i.1 else 0) := rfl

/-- The standard `ite` form of the companion matrix. -/
theorem companionMat_apply_ite {R : Type*} [CommRing R] (A : R[X]) (i j : Fin A.natDegree) :
    companionMat A i j =
      if i.1 = j.1 + 1 then 1 else if j.1 = A.natDegree - 1 then -A.coeff i.1 else 0 := by
  rw [companionMat_apply]
  by_cases h1 : i.1 = j.1 + 1
  · have h2 : j.1 ≠ A.natDegree - 1 := by have := i.2; omega
    simp [h1, h2]
  · by_cases h2 : j.1 = A.natDegree - 1
    · have h1' : i.1 ≠ A.natDegree - 1 + 1 := by omega
      simp [h2, h1']
    · simp [h1, h2]

theorem sum_ite_subdiag {R : Type*} [AddCommMonoid R] {n : ℕ} (i : Fin n) (c : ℕ → R) :
    (∑ l : Fin n, if i.1 = l.1 + 1 then c l.1 else 0) = if i.1 = 0 then 0 else c (i.1 - 1) := by
  by_cases hi0 : i.1 = 0
  · simp [hi0]
  · have hiff : ∀ l : Fin n, (i.1 = l.1 + 1) ↔ l = ⟨i.1 - 1, by omega⟩ := fun l => by
      rw [Fin.ext_iff]
      change i.1 = l.1 + 1 ↔ l.1 = i.1 - 1
      omega
    simp_rw [hiff]
    rw [Finset.sum_ite_eq']
    simp [hi0]

theorem sum_ite_last {R : Type*} [AddCommMonoid R] [Mul R] {n : ℕ} (hn : 1 ≤ n) (c : ℕ → R)
    (a : R) : (∑ l : Fin n, if l.1 = n - 1 then a * c l.1 else 0) = a * c (n - 1) := by
  have hiff : ∀ l : Fin n, (l.1 = n - 1) ↔ l = ⟨n - 1, by omega⟩ := fun l => by
    rw [Fin.ext_iff]
  simp_rw [hiff]
  rw [Finset.sum_ite_eq']
  simp

/-- Multiplication by `X` on representatives of degree `< n` modulo a monic `A`. -/
theorem X_mul_modByMonic {R : Type*} [CommRing R] {A Q : R[X]} (hA : A.Monic) {n : ℕ}
    (hn : A.natDegree = n) (hQ : Q.natDegree < n) :
    (X * Q) %ₘ A = X * Q - C (Q.coeff (n - 1)) * A := by
  set r : R[X] := X * Q - C (Q.coeff (n - 1)) * A
  have hr : r.natDegree ≤ n - 1 := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro m hm
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    simp only [r, coeff_sub, coeff_C_mul, coeff_X_mul]
    by_cases hmn : m' = n - 1
    · have hcn : A.coeff n = 1 := by rw [← hn, hA.coeff_natDegree]
      have hmn' : m' + 1 = n := by omega
      rw [hmn', hcn, hmn, mul_one, sub_self]
    · have h1 : Q.coeff m' = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
      have h2 : A.coeff (m' + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
      rw [h1, h2, mul_zero, sub_zero]
  have hr0 : r %ₘ A = r := modByMonic_eq_self_of_natDegree_lt hA (by omega)
  have hCA : (C (Q.coeff (n - 1)) * A) %ₘ A = 0 := by
    rw [modByMonic_eq_zero_iff_dvd hA]
    exact ⟨C (Q.coeff (n - 1)), mul_comm _ _⟩
  have hsplit : X * Q = r + C (Q.coeff (n - 1)) * A := by simp [r]
  rw [hsplit, add_modByMonic, hr0, hCA, add_zero]

/-- The coefficient recurrence for the reduced powers of `X`. -/
theorem coeff_redPow_succ {R : Type*} [CommRing R] {A : R[X]} (hA : A.Monic) {n : ℕ}
    (hn : A.natDegree = n) (h1 : 1 ≤ n) (m : ℕ) {i : ℕ} (hi : i < n) :
    (redPow A (m + 1)).coeff i =
      (if i = 0 then 0 else (redPow A m).coeff (i - 1)) - A.coeff i * (redPow A m).coeff (n - 1) := by
  have hQ : (redPow A m).natDegree < n := by
    rw [← hn]; exact natDegree_redPow_lt hA (by omega) m
  have hdvd : A ∣ X ^ (m + 1) - X * redPow A m := by
    have hsub : X ^ m - redPow A m = A * (X ^ m /ₘ A) := by
      unfold redPow
      rw [modByMonic_eq_sub_mul_div, sub_sub_cancel]
    refine ⟨X * (X ^ m /ₘ A), ?_⟩
    calc X ^ (m + 1) - X * redPow A m = X * (X ^ m - redPow A m) := by rw [pow_succ']; ring
      _ = X * (A * (X ^ m /ₘ A)) := by rw [hsub]
      _ = A * (X * (X ^ m /ₘ A)) := by ring
  have hred : redPow A (m + 1) = (X * redPow A m) %ₘ A :=
    modByMonic_eq_of_dvd_sub hA hdvd
  rw [hred, X_mul_modByMonic hA hn hQ, coeff_sub, coeff_C_mul]
  cases i with
  | zero => simp only [coeff_X_mul_zero, ite_true]; ring
  | succ i' => simp only [coeff_X_mul, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]; ring

/-- The entries of the powers of the companion matrix. -/
theorem companionMat_pow_apply {R : Type*} [CommRing R] {A : R[X]} (hA : A.Monic)
    (h1 : 1 ≤ A.natDegree) (k : ℕ) (i j : Fin A.natDegree) :
    (companionMat A ^ k) i j = (redPow A (k + j.1)).coeff i.1 := by
  induction k generalizing i j with
  | zero =>
    rw [pow_zero, Matrix.one_apply, Nat.zero_add, redPow_eq_self hA j.2, coeff_X_pow]
    by_cases h : i = j
    · subst h; simp
    · have h' : i.1 ≠ j.1 := fun h' => h (Fin.ext h')
      simp [h, h']
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply]
    simp_rw [ih]
    have hsum : (∑ l : Fin A.natDegree, companionMat A i l * (redPow A (k + j.1)).coeff l.1) =
        (if i.1 = 0 then 0 else (redPow A (k + j.1)).coeff (i.1 - 1)) -
          A.coeff i.1 * (redPow A (k + j.1)).coeff (A.natDegree - 1) := by
      simp only [companionMat, Matrix.of_apply]
      simp_rw [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul]
      rw [sum_ite_subdiag i (fun l => (redPow A (k + j.1)).coeff l),
        sum_ite_last h1 (fun l => (redPow A (k + j.1)).coeff l) (A.coeff i.1)]
    rw [hsum]
    have hsucc := coeff_redPow_succ hA rfl h1 (k + j.1) i.2
    have hkj : k + 1 + j.1 = k + j.1 + 1 := by omega
    rw [hkj]
    exact hsucc.symm

/-- The trace of the `k`-th power of the companion matrix is the diagonal sum of the reduced
powers. -/
theorem trace_companionMat_pow {R : Type*} [CommRing R] {A : R[X]} (hA : A.Monic)
    (h1 : 1 ≤ A.natDegree) (k : ℕ) :
    Matrix.trace (companionMat A ^ k) =
      ∑ j ∈ Finset.range A.natDegree, (redPow A (k + j)).coeff j := by
  calc Matrix.trace (companionMat A ^ k)
      = ∑ j : Fin A.natDegree, (companionMat A ^ k) j j := by simp [Matrix.trace]
    _ = ∑ j : Fin A.natDegree, (redPow A (k + j.1)).coeff j.1 :=
        Finset.sum_congr rfl fun j _ => companionMat_pow_apply hA h1 k j j
    _ = ∑ j ∈ Finset.range A.natDegree, (redPow A (k + j)).coeff j :=
        Fin.sum_univ_eq_sum_range (fun j => (redPow A (k + j)).coeff j) A.natDegree


/-! ## 4. The algebraic Euler trace formula -/

/-- The diagonal trace sum of the reduced powers of `X`: the trace of `companionMat A ^ k`. -/
noncomputable def diagSum {R : Type*} [CommRing R] (A : R[X]) (k : ℕ) : R :=
  ∑ j ∈ Finset.range A.natDegree, (redPow A (k + j)).coeff j

/-- The residue-side sum: the top coefficient of `(X^k · A') mod A`, expanded in the
coefficients of `A`. -/
noncomputable def derivTrace {R : Type*} [CommRing R] (A : R[X]) (k : ℕ) : R :=
  ∑ v ∈ Finset.range A.natDegree,
    A.coeff (v + 1) * ((v : R) + 1) * (redPow A (k + v)).coeff (A.natDegree - 1)

/-- The key part_ial-sum identity for the reduced powers. -/
theorem sum_range_add_coeff {R : Type*} [CommRing R] {A : R[X]} (hA : A.Monic) {n : ℕ}
    (hn : A.natDegree = n) {k : ℕ} (hk : k < n) {o j : ℕ} (hj : j < n) (hoj : o ≤ j) :
    (∑ i ∈ Finset.range (k + 1), A.coeff (n - k + i) * (redPow A (i + o)).coeff j) =
      if o + k < n ∧ j ≤ o + k then A.coeff (n - (o + k) + j) else 0 := by
  by_cases hm : o + k < n ∧ j ≤ o + k
  · rw [ite_eq_left hm]
    have hterm : ∀ i ∈ Finset.range (k + 1),
        A.coeff (n - k + i) * (redPow A (i + o)).coeff j =
          if i = j - o then A.coeff (n - k + i) else 0 := by
      intro i hi
      rw [Finset.mem_range] at hi
      have hlt : i + o < A.natDegree := by omega
      rw [redPow_eq_self hA hlt, coeff_X_pow]
      by_cases h : i = j - o
      · have h' : j = i + o := by omega
        rw [ite_eq_left h', ite_eq_left h, mul_one]
      · have h' : j ≠ i + o := by omega
        rw [ite_eq_right h', ite_eq_right h, mul_zero]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    rw [ite_eq_left (Finset.mem_range.mpr (by omega))]
    have hidx : n - k + (j - o) = n - (o + k) + j := by omega
    rw [hidx]
  · rw [ite_eq_right hm]
    by_cases hmn : n ≤ o + k
    · set m := o + k
      set f : ℕ → R := fun v => A.coeff v * (redPow A (m - n + v)).coeff j
      have hfull : (∑ v ∈ Finset.range (n + 1), f v) = 0 :=
        sum_coeff_redPow_eq_zero hA hn hmn j
      have hsplit : (∑ v ∈ Finset.range (n + 1), f v) =
          (∑ v ∈ Finset.range (n - k), f v) + (∑ i ∈ Finset.range (k + 1), f (n - k + i)) := by
        have h := Finset.sum_range_add f (n - k) (k + 1)
        have hnk : n - k + (k + 1) = n + 1 := by omega
        rwa [hnk] at h
      have hhead : (∑ v ∈ Finset.range (n - k), f v) = 0 := by
        refine Finset.sum_eq_zero fun v hv => ?_
        rw [Finset.mem_range] at hv
        have hlt : m - n + v < A.natDegree := by omega
        have hne : m - n + v ≠ j := by omega
        dsimp only [f]
        rw [coeff_redPow_of_lt hA hlt hne, mul_zero]
      rw [hhead, zero_add] at hsplit
      rw [hfull] at hsplit
      calc (∑ i ∈ Finset.range (k + 1), A.coeff (n - k + i) * (redPow A (i + o)).coeff j)
          = ∑ i ∈ Finset.range (k + 1), f (n - k + i) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            have hidx : m - n + (n - k + i) = i + o := by omega
            dsimp only [f]
            rw [hidx]
        _ = 0 := hsplit.symm
    · refine Finset.sum_eq_zero fun i hi => ?_
      rw [Finset.mem_range] at hi
      have hlt : i + o < A.natDegree := by omega
      have hne : i + o ≠ j := by omega
      rw [coeff_redPow_of_lt hA hlt hne, mul_zero]

/-- The Newton-type triangular system for the diagonal trace sums. -/
theorem sum_diagSum_eq {R : Type*} [CommRing R] {A : R[X]} (hA : A.Monic) {n : ℕ}
    (hn : A.natDegree = n) {k : ℕ} (hk : k < n) :
    (∑ i ∈ Finset.range (k + 1), A.coeff (n - k + i) * diagSum A i) = (n - k) * A.coeff (n - k) := by
  unfold diagSum
  simp only [hn]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ j ∈ Finset.range n,
      (∑ i ∈ Finset.range (k + 1), A.coeff (n - k + i) * (redPow A (i + j)).coeff j) =
        if j + k < n then A.coeff (n - k) else 0 := by
    intro j hj
    rw [Finset.mem_range] at hj
    have h := sum_range_add_coeff hA hn hk (o := j) (j := j) hj (le_refl j)
    by_cases hc : j + k < n
    · have hcond : j + k < n ∧ j ≤ j + k := ⟨hc, by omega⟩
      have hidx : n - (j + k) + j = n - k := by omega
      rw [ite_eq_left hcond] at h
      rw [hidx] at h
      rw [ite_eq_left hc]
      exact h
    · have hcond : ¬(j + k < n ∧ j ≤ j + k) := fun h' => hc h'.1
      rw [ite_eq_right hcond] at h
      rw [ite_eq_right hc]
      exact h
  rw [Finset.sum_congr rfl hinner]
  have hnk : n - k + k = n := by omega
  have hiff : ∀ j, (j + k < n) ↔ j ∈ Finset.range (n - k) := fun j => by
    rw [Finset.mem_range]
    omega
  simp only [hiff]
  rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr (Finset.range_mono (by omega))]
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  simp only [Nat.cast_sub (by omega : k ≤ n)]

/-- The same triangular system for the residue-side sums. -/
theorem sum_derivTrace_eq {R : Type*} [CommRing R] {A : R[X]} (hA : A.Monic) {n : ℕ}
    (hn : A.natDegree = n) {k : ℕ} (hk : k < n) :
    (∑ i ∈ Finset.range (k + 1), A.coeff (n - k + i) * derivTrace A i) =
      (n - k) * A.coeff (n - k) := by
  unfold derivTrace
  simp only [hn]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ v ∈ Finset.range n,
      (∑ i ∈ Finset.range (k + 1),
        A.coeff (n - k + i) *
          (A.coeff (v + 1) * ((v : R) + 1) * (redPow A (i + v)).coeff (n - 1))) =
      (A.coeff (v + 1) * ((v : R) + 1)) *
        (if v + k < n ∧ n - 1 ≤ v + k then A.coeff (n - (v + k) + (n - 1)) else 0) := by
    intro v hv
    rw [Finset.mem_range] at hv
    have h := sum_range_add_coeff hA hn hk (o := v) (j := n - 1) (by omega) (by omega)
    calc (∑ i ∈ Finset.range (k + 1),
          A.coeff (n - k + i) *
            (A.coeff (v + 1) * ((v : R) + 1) * (redPow A (i + v)).coeff (n - 1)))
        = (A.coeff (v + 1) * ((v : R) + 1)) *
            ∑ i ∈ Finset.range (k + 1), A.coeff (n - k + i) * (redPow A (i + v)).coeff (n - 1) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
      _ = (A.coeff (v + 1) * ((v : R) + 1)) *
            (if v + k < n ∧ n - 1 ≤ v + k then A.coeff (n - (v + k) + (n - 1)) else 0) := by
          rw [h]
  rw [Finset.sum_congr rfl hinner]
  have hiff : ∀ v, (v + k < n ∧ n - 1 ≤ v + k) ↔ v = n - 1 - k := fun v => by omega
  simp only [hiff]
  simp_rw [mul_ite, mul_zero]
  rw [Finset.sum_ite_eq']
  rw [ite_eq_left (Finset.mem_range.mpr (by omega))]
  have hidx1 : n - 1 - k + 1 = n - k := by omega
  have hidx2 : n - (n - 1 - k + k) + (n - 1) = n := by omega
  rw [hidx1, hidx2]
  have hcn : A.coeff n = 1 := by rw [← hn, hA.coeff_natDegree]
  rw [hcn, mul_one]
  calc A.coeff (n - k) * (((n - 1 - k : ℕ) : R) + 1)
      = A.coeff (n - k) * ((n - k : ℕ) : R) := by
        congr 1
        rw [← Nat.cast_add_one, hidx1]
    _ = ((n - k : ℕ) : R) * A.coeff (n - k) := mul_comm _ _
    _ = (n - k) * A.coeff (n - k) := by simp only [Nat.cast_sub (by omega : k ≤ n)]

/-- The recurrence for the diagonal trace sums. -/
theorem diagSum_add {R : Type*} [CommRing R] {A : R[X]} (hA : A.Monic) {n : ℕ}
    (hn : A.natDegree = n) {k : ℕ} (hk : n ≤ k) :
    diagSum A k = - ∑ i ∈ Finset.range n, A.coeff i * diagSum A (k - n + i) := by
  unfold diagSum
  simp only [hn]
  have h1 : ∀ j ∈ Finset.range n, (redPow A (k + j)).coeff j =
      - ∑ i ∈ Finset.range n, A.coeff i * (redPow A (k - n + i + j)).coeff j := by
    intro j _
    have hred := redPow_add hA hn (m := k + j) (by omega)
    rw [hred, coeff_neg, coeff_finset_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have hidx : k + j - n + i = k - n + i + j := by omega
    rw [coeff_smul_eq, hidx]
  have h2 : (∑ j ∈ Finset.range n, - ∑ i ∈ Finset.range n,
      A.coeff i * (redPow A (k - n + i + j)).coeff j) =
      - ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range n,
        A.coeff i * (redPow A (k - n + i + j)).coeff j :=
    Finset.sum_neg_distrib (fun j => ∑ i ∈ Finset.range n,
      A.coeff i * (redPow A (k - n + i + j)).coeff j)
  have h3 : (∑ j ∈ Finset.range n, ∑ i ∈ Finset.range n,
      A.coeff i * (redPow A (k - n + i + j)).coeff j) =
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
        A.coeff i * (redPow A (k - n + i + j)).coeff j := Finset.sum_comm
  rw [Finset.sum_congr rfl h1, h2, h3]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]

/-- The recurrence for the residue-side sums. -/
theorem derivTrace_add {R : Type*} [CommRing R] {A : R[X]} (hA : A.Monic) {n : ℕ}
    (hn : A.natDegree = n) {k : ℕ} (hk : n ≤ k) :
    derivTrace A k = - ∑ i ∈ Finset.range n, A.coeff i * derivTrace A (k - n + i) := by
  unfold derivTrace
  simp only [hn]
  have h1 : ∀ v ∈ Finset.range n, (redPow A (k + v)).coeff (n - 1) =
      - ∑ i ∈ Finset.range n, A.coeff i * (redPow A (k - n + i + v)).coeff (n - 1) := by
    intro v _
    have hred := redPow_add hA hn (m := k + v) (by omega)
    rw [hred, coeff_neg, coeff_finset_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have hidx : k + v - n + i = k - n + i + v := by omega
    rw [coeff_smul_eq, hidx]
  have h2 : (∑ v ∈ Finset.range n,
      A.coeff (v + 1) * ((v : R) + 1) * (redPow A (k + v)).coeff (n - 1)) =
      ∑ v ∈ Finset.range n, - ∑ i ∈ Finset.range n,
        A.coeff (v + 1) * ((v : R) + 1) * (A.coeff i * (redPow A (k - n + i + v)).coeff (n - 1)) := by
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [h1 v hv, mul_neg, Finset.mul_sum]
  have h3 : (∑ v ∈ Finset.range n, - ∑ i ∈ Finset.range n,
      A.coeff (v + 1) * ((v : R) + 1) * (A.coeff i * (redPow A (k - n + i + v)).coeff (n - 1))) =
      - ∑ v ∈ Finset.range n, ∑ i ∈ Finset.range n,
        A.coeff (v + 1) * ((v : R) + 1) * (A.coeff i * (redPow A (k - n + i + v)).coeff (n - 1)) :=
    Finset.sum_neg_distrib (fun v => ∑ i ∈ Finset.range n,
      A.coeff (v + 1) * ((v : R) + 1) * (A.coeff i * (redPow A (k - n + i + v)).coeff (n - 1)))
  have h4 : (∑ v ∈ Finset.range n, ∑ i ∈ Finset.range n,
      A.coeff (v + 1) * ((v : R) + 1) * (A.coeff i * (redPow A (k - n + i + v)).coeff (n - 1))) =
      ∑ i ∈ Finset.range n, ∑ v ∈ Finset.range n,
        A.coeff (v + 1) * ((v : R) + 1) * (A.coeff i * (redPow A (k - n + i + v)).coeff (n - 1)) :=
    Finset.sum_comm
  rw [h2, h3, h4]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => by ring

/-- The two triangular systems have the same unique solution, and both sides satisfy the same
recurrence; hence `diagSum A k = derivTrace A k` for every `k`. -/
theorem diagSum_eq_derivTrace {R : Type*} [CommRing R] {A : R[X]} (hA : A.Monic) {n : ℕ}
    (hn : A.natDegree = n) (k : ℕ) : diagSum A k = derivTrace A k := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases hk : k < n
    · have hs := sum_diagSum_eq hA hn hk
      have hd := sum_derivTrace_eq hA hn hk
      have hdiff : (∑ i ∈ Finset.range (k + 1),
          A.coeff (n - k + i) * (diagSum A i - derivTrace A i)) = 0 := by
        have hsplit : (∑ i ∈ Finset.range (k + 1),
            A.coeff (n - k + i) * (diagSum A i - derivTrace A i)) =
            (∑ i ∈ Finset.range (k + 1), A.coeff (n - k + i) * diagSum A i) -
            (∑ i ∈ Finset.range (k + 1), A.coeff (n - k + i) * derivTrace A i) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => by ring
        rw [hsplit, hs, hd, sub_self]
      rw [Finset.sum_range_succ] at hdiff
      have hzero : (∑ i ∈ Finset.range k,
          A.coeff (n - k + i) * (diagSum A i - derivTrace A i)) = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        rw [Finset.mem_range] at hi
        rw [ih i (by omega), sub_self, mul_zero]
      rw [hzero, zero_add] at hdiff
      have hidx : n - k + k = n := by omega
      rw [hidx] at hdiff
      have hcn : A.coeff n = 1 := by rw [← hn, hA.coeff_natDegree]
      rw [hcn, one_mul] at hdiff
      exact sub_eq_zero.mp hdiff
    · rw [diagSum_add hA hn (by omega), derivTrace_add hA hn (by omega)]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      rw [ih (k - n + i) (by omega)]

/-- The residue-side sum is the top coefficient of `(X^k · A') mod A`. -/
theorem derivTrace_eq_coeff {R : Type*} [CommRing R] {A : R[X]} {n : ℕ}
    (hn : A.natDegree = n) (k : ℕ) :
    derivTrace A k = ((X ^ k * derivative A) %ₘ A).coeff (A.natDegree - 1) := by
  have hA1 : A = ∑ i ∈ Finset.range (n + 1), A.coeff i • X ^ i := by
    conv_lhs => rw [A.as_sum_range' (n + 1) (by omega)]
    refine Finset.sum_congr rfl fun i _ => (smul_X_eq_monomial (a := A.coeff i) (n := i)).symm
  have hderiv : derivative A = ∑ v ∈ Finset.range n, A.coeff (v + 1) • (C ((v : R) + 1) * X ^ v) := by
    conv_lhs => rw [hA1, map_sum, Finset.sum_range_succ']
    have h0 : derivative (A.coeff 0 • (X : R[X]) ^ 0) = 0 := by
      rw [map_smul, derivative_X_pow, Nat.cast_zero, C_0, zero_mul, smul_zero]
    rw [h0, add_zero]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [map_smul, derivative_X_pow, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  have hmul : (X : R[X]) ^ k * derivative A =
      ∑ v ∈ Finset.range n, A.coeff (v + 1) • (C ((v : R) + 1) * X ^ (k + v)) := by
    rw [hderiv, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    calc (X : R[X]) ^ k * (A.coeff (v + 1) • (C ((v : R) + 1) * X ^ v))
        = A.coeff (v + 1) • ((X : R[X]) ^ k * (C ((v : R) + 1) * X ^ v)) := by rw [mul_smul_comm]
      _ = A.coeff (v + 1) • (C ((v : R) + 1) * (X : R[X]) ^ (k + v)) := by
          rw [← mul_assoc, mul_comm (X ^ k), mul_assoc, ← pow_add]
  have hmod : (X ^ k * derivative A) %ₘ A =
      ∑ v ∈ Finset.range n, A.coeff (v + 1) • ((C ((v : R) + 1) * X ^ (k + v)) %ₘ A) := by
    rw [hmul, ← modByMonicHom_apply, map_sum]
    refine Finset.sum_congr rfl fun v _ => by rw [map_smul, modByMonicHom_apply]
  rw [hmod, coeff_finset_sum]
  unfold derivTrace
  simp only [hn]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [coeff_smul_eq, ← smul_eq_C_mul, smul_modByMonic, smul_eq_C_mul, coeff_C_mul]
  dsimp only [redPow]
  ring

/-- **Euler's trace formula for the companion matrix.**  For a monic `A` of degree `n ≥ 1` and
any `P`, the trace of `P(companionMat A)` is the coefficient of `X^(n-1)` in `(P · A') mod A`,
i.e. the residue at infinity of `P · A' / A`. -/
theorem euler_trace_formula_companion {R : Type*} [CommRing R] {A P : R[X]} (hA : A.Monic)
    (h1 : 1 ≤ A.natDegree) :
    Matrix.trace (Polynomial.aeval (companionMat A) P) =
      ((Polynomial.derivative A * P) %ₘ A).coeff (A.natDegree - 1) := by
  obtain ⟨n, hn⟩ : ∃ n, A.natDegree = n := ⟨A.natDegree, rfl⟩
  have hdiag : ∀ k, diagSum A k = derivTrace A k := diagSum_eq_derivTrace hA hn
  have hL : Matrix.trace (Polynomial.aeval (companionMat A) P) =
      ∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k * derivTrace A k := by
    rw [Polynomial.aeval_eq_sum_range, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.trace_smul, trace_companionMat_pow hA h1 k]
    change P.coeff k • diagSum A k = P.coeff k * derivTrace A k
    rw [hdiag k, smul_eq_mul]
  have hR : ((Polynomial.derivative A * P) %ₘ A).coeff (A.natDegree - 1) =
      ∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k * derivTrace A k := by
    have hP : derivative A * P =
        ∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k • (derivative A * X ^ k) := by
      conv_lhs => rw [P.as_sum_range' (P.natDegree + 1) (Nat.lt_succ_self _)]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← smul_X_eq_monomial, mul_smul_comm]
    have hmod : (derivative A * P) %ₘ A =
        ∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k • ((derivative A * X ^ k) %ₘ A) := by
      rw [hP, ← modByMonicHom_apply, map_sum]
      refine Finset.sum_congr rfl fun k _ => by rw [map_smul, modByMonicHom_apply]
    rw [hmod, coeff_finset_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [coeff_smul_eq, derivTrace_eq_coeff hn k, mul_comm (derivative A) (X ^ k)]
  rw [hL, hR]


end Conjectures.QuadraticPrimes.F2tFrobeniusMod3VanishingAux.EulerTrace

/-!
Adapted from https://github.com/CappuChira/fq-char2-full-chowla-collapse
(commit cc6df1b, MIT License, Copyright (c) 2026 CappuChira).
-/

/-!
# Part 10: Companion-matrix resultant calculus and the Stickelberger--Swan--Dalén mod-8 bridge

This module is self-contained: it imports only `Mathlib` modules.

Contents.

1. `companionMat` -- the Frobenius companion matrix of a polynomial, `polyRes` -- the
   companion-matrix resultant, and `signedDisc` -- the signed discriminant of an integer
   polynomial.
2. `companionMat_charpoly_eq` -- the characteristic polynomial of the companion matrix of a
   monic polynomial is the polynomial itself.
3. Basic functoriality and multiplicativity of `polyRes`, and the identification
   `polyRes_eq_resultant` with `Polynomial.resultant` for monic polynomials over a domain.
4. The mod-2 coprimality criterion `polyRes_odd_of_isCoprime_zmod2` and the mod-8
   discriminant multiplicativity `disc_mul_mod8_of_coprime_zmod2`.
-/

namespace Conjectures.QuadraticPrimes.F2tFrobeniusMod3VanishingAux.ResultantBridge

open Polynomial Matrix

/-! ## 1. Definitions -/

/-- The Frobenius companion matrix of `F` with an explicit size `n`: `1` on the subdiagonal,
`-F.coeff i` in the last column, `0` elsewhere. -/
def companionMatAux {R : Type*} [CommRing R] (F : R[X]) (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => if i.1 = j.1 + 1 then 1 else if j.1 = n - 1 then -F.coeff i.1 else 0

/-- The Frobenius companion matrix of `F`, of size `F.natDegree`. -/
def companionMat {R : Type*} [CommRing R] (F : R[X]) :
    Matrix (Fin F.natDegree) (Fin F.natDegree) R :=
  companionMatAux F F.natDegree

/-- The companion-matrix resultant of `F` and `G`. -/
noncomputable def polyRes {R : Type*} [CommRing R] (F G : R[X]) : R :=
  Matrix.det (Polynomial.aeval (companionMat F) G)

/-- The signed discriminant `(-1)^{n(n-1)/2} Res(F, F')` of an integer polynomial. -/
noncomputable def signedDisc (F : Polynomial ℤ) : ℤ :=
  (-1 : ℤ) ^ (F.natDegree * (F.natDegree - 1) / 2) * polyRes F (Polynomial.derivative F)

/-! ## 2. The characteristic polynomial of the companion matrix -/

theorem companionMatAux_apply {R : Type*} [CommRing R] (F : R[X]) (n : ℕ) (i j : Fin n) :
    companionMatAux F n i j =
      if i.1 = j.1 + 1 then 1 else if j.1 = n - 1 then -F.coeff i.1 else 0 := rfl

theorem charmatrix_apply {R : Type*} [CommRing R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R)
    (i j : Fin n) :
    Matrix.charmatrix A i j = (if i = j then X else 0) - C (A i j) := by
  simp only [Matrix.charmatrix, Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
    RingHom.mapMatrix_apply, Matrix.map_apply]

/-- The upper-bidiagonal matrix with `-1` on the diagonal and `X` on the superdiagonal. -/
private noncomputable def bidiag {R : Type*} [CommRing R] (n : ℕ) : Matrix (Fin n) (Fin n) R[X] :=
  Matrix.of fun i j => (if i.1 + 1 = j.1 then X else 0) - (if i = j then 1 else 0)

private theorem bidiag_det {R : Type*} [CommRing R] (n : ℕ) :
    (bidiag (R := R) n).det = (-1) ^ n := by
  rw [Matrix.det_of_isUpperTriangular]
  · simp [bidiag]
  · intro i j hij
    have hij' : j.1 < i.1 := Fin.lt_def.mp hij
    simp only [bidiag, Matrix.of_apply]
    have h1 : i.1 + 1 ≠ j.1 := by omega
    have h2 : i ≠ j := fun h => by subst h; omega
    simp [h1, h2]

/-- **Characteristic polynomial of the companion matrix.**  For a monic `F` of degree `n`, the
characteristic polynomial of `companionMatAux F n` is `F`. -/
private theorem charpoly_companionMatAux {R : Type*} [CommRing R] [Nontrivial R] :
    ∀ (n : ℕ) (F : R[X]), F.Monic → F.natDegree = n → (companionMatAux F n).charpoly = F := by
  intro n
  induction n with
  | zero =>
    intro F hF hn
    have h1 : F = 1 := Polynomial.eq_one_of_monic_natDegree_zero hF hn
    rw [h1]
    simp [Matrix.charpoly, Matrix.charmatrix, companionMatAux]
  | succ m ih =>
    intro F hF hn
    rcases m with _ | m
    · -- degree 1
      have hF1 : F = X + C (F.coeff 0) := by
        have hle : F.natDegree ≤ 1 := by omega
        have h := Polynomial.eq_X_add_C_of_natDegree_le_one hle
        have hc : F.coeff 1 = 1 := by
          rw [← show F.natDegree = 1 by omega, Polynomial.coeff_natDegree, hF.leadingCoeff]
        calc F = C (F.coeff 1) * X + C (F.coeff 0) := h
          _ = X + C (F.coeff 0) := by rw [hc, map_one, one_mul]
      rw [Matrix.charpoly, Matrix.det_succ_row_zero, Fin.sum_univ_one]
      have h00 : (Matrix.charmatrix (companionMatAux F 1)) 0 0 = X + C (F.coeff 0) := by
        rw [charmatrix_apply, companionMatAux_apply]
        rw [ite_eq_left (rfl : (0 : Fin 1) = 0),
          ite_eq_right (by decide : ¬((0 : Fin 1).1 = (0 : Fin 1).1 + 1)),
          ite_eq_left (by decide : (0 : Fin 1).1 = 1 - 1)]
        rw [map_neg, sub_neg_eq_add, Fin.val_zero]
      have hempty : ((Matrix.charmatrix (companionMatAux F 1)).submatrix Fin.succ
          (0 : Fin 1).succAbove).det = 1 := Matrix.det_isEmpty
      rw [h00, hempty, Fin.val_zero, pow_zero, one_mul, mul_one]
      exact hF1.symm
    · -- degree m + 2
      set M := Matrix.charmatrix (companionMatAux F (m + 2))
      have hM0 : ∀ j : Fin (m + 2),
          M 0 j = (if (0 : Fin (m + 2)) = j then X else 0) -
            C (if j.1 = m + 1 then -F.coeff 0 else 0) := by
        intro j
        dsimp only [M]
        rw [charmatrix_apply, companionMatAux_apply]
        have hne : ¬((0 : Fin (m + 2)).1 = j.1 + 1) := by
          have hz : (0 : Fin (m + 2)).1 = 0 := rfl
          omega
        rw [ite_eq_right hne]
        rfl
      have hM0_zero : ∀ j : Fin (m + 2), j ≠ 0 → j ≠ Fin.last (m + 1) → M 0 j = 0 := by
        intro j hj0 hjl
        rw [hM0 j, ite_eq_right (Ne.symm hj0), ite_eq_right]
        · simp
        · intro h
          apply hjl
          ext
          simp [Fin.last, h]
      have hdet : M.det = (-1 : R[X]) ^ (0 : Fin (m + 2)).1 * M 0 0 *
            (M.submatrix Fin.succ (0 : Fin (m + 2)).succAbove).det +
          (-1 : R[X]) ^ (Fin.last (m + 1)).1 * M 0 (Fin.last (m + 1)) *
            (M.submatrix Fin.succ (Fin.last (m + 1)).succAbove).det := by
        rw [Matrix.det_succ_row_zero,
          ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (m + 2)))]
        congr 1
        refine Finset.sum_eq_single (Fin.last (m + 1)) ?_ ?_
        · intro b hb hne
          rw [Finset.mem_erase] at hb
          rw [hM0_zero b hb.1 hne, mul_zero, zero_mul]
        · intro h
          exfalso
          apply h
          rw [Finset.mem_erase]
          refine ⟨?_, Finset.mem_univ _⟩
          intro h'
          have hv : (Fin.last (m + 1)).1 = (0 : Fin (m + 2)).1 := congrArg Fin.val h'
          simp [Fin.last] at hv
      have h00 : M 0 0 = X := by
        have hne : ¬((0 : Fin (m + 2)).1 = m + 1) := by
          have hz : (0 : Fin (m + 2)).1 = 0 := rfl
          omega
        rw [hM0 0, ite_eq_left rfl, ite_eq_right hne]
        simp
      have h0last : M 0 (Fin.last (m + 1)) = C (F.coeff 0) := by
        rw [hM0 (Fin.last (m + 1))]
        have hne : (0 : Fin (m + 2)) ≠ Fin.last (m + 1) := by
          intro h
          have hv : (Fin.last (m + 1)).1 = (0 : Fin (m + 2)).1 := congrArg Fin.val h.symm
          simp [Fin.last] at hv
        rw [ite_eq_right hne, ite_eq_left (by simp [Fin.last] : (Fin.last (m + 1)).1 = m + 1)]
        simp
      have hmin0 : M.submatrix Fin.succ Fin.succ =
          Matrix.charmatrix (companionMatAux F.divX (m + 1)) := by
        ext i j
        simp only [Matrix.submatrix_apply]
        dsimp only [M]
        rw [charmatrix_apply, charmatrix_apply, companionMatAux_apply, companionMatAux_apply]
        simp only [Fin.val_succ, Polynomial.coeff_divX]
        have e1 : (Fin.succ i : Fin (m + 2)) = Fin.succ j ↔ i = j :=
          ⟨fun h => Fin.succ_inj.mp h, fun h => by rw [h]⟩
        have e2 : i.1 + 1 = j.1 + 1 + 1 ↔ i.1 = j.1 + 1 := by omega
        have e3 : j.1 + 1 = m + 2 - 1 ↔ j.1 = m + 1 - 1 := by omega
        simp only [e1, e2, e3]
      have hmin1 : M.submatrix Fin.succ Fin.castSucc = bidiag (m + 1) := by
        ext i j
        simp only [Matrix.submatrix_apply, bidiag, Matrix.of_apply]
        dsimp only [M]
        rw [charmatrix_apply, companionMatAux_apply]
        simp only [Fin.val_succ, Fin.val_castSucc]
        have e1 : (Fin.succ i : Fin (m + 2)) = Fin.castSucc j ↔ i.1 + 1 = j.1 :=
          ⟨fun h => by have hv := congrArg Fin.val h; simpa using hv,
           fun h => by ext; simpa using h⟩
        have e2 : i.1 + 1 = j.1 + 1 ↔ i = j :=
          ⟨fun h => by ext; omega, fun h => by subst h; omega⟩
        have e3 : j.1 ≠ m + 2 - 1 := by
          have hj : j.1 < m + 1 := j.isLt
          omega
        simp only [e1, e2]
        rw [ite_eq_right e3]
        rw [apply_ite (C : R →+* R[X]), map_one, map_zero]
      have hdivX_deg : F.divX.natDegree = m + 1 := by
        apply le_antisymm
        · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
          intro k hk
          rw [Polynomial.coeff_divX]
          exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        · apply Polynomial.le_natDegree_of_ne_zero
          rw [Polynomial.coeff_divX, ← hn, Polynomial.coeff_natDegree, hF.leadingCoeff]
          exact one_ne_zero
      have hdivX_monic : F.divX.Monic := by
        rw [Polynomial.Monic, Polynomial.leadingCoeff, hdivX_deg, Polynomial.coeff_divX, ← hn,
          Polynomial.coeff_natDegree, hF.leadingCoeff]
      have hminor0 : (M.submatrix Fin.succ (0 : Fin (m + 2)).succAbove).det = F.divX := by
        rw [Fin.succAbove_zero, hmin0, ← Matrix.charpoly]
        exact ih F.divX hdivX_monic hdivX_deg
      have hminor1 : (M.submatrix Fin.succ (Fin.last (m + 1)).succAbove).det = (-1) ^ (m + 1) := by
        rw [Fin.succAbove_last, hmin1, bidiag_det]
      change M.det = F
      rw [hdet, h00, h0last, hminor0, hminor1]
      simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_last]
      have hsign : (-1 : R[X]) ^ (m + 1) * C (F.coeff 0) * (-1 : R[X]) ^ (m + 1)
          = C (F.coeff 0) := by
        calc (-1 : R[X]) ^ (m + 1) * C (F.coeff 0) * (-1 : R[X]) ^ (m + 1)
            = ((-1 : R[X]) ^ (m + 1) * (-1 : R[X]) ^ (m + 1)) * C (F.coeff 0) := by ring
          _ = C (F.coeff 0) := by
            rw [← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
      rw [hsign, Polynomial.X_mul_divX_add]

/-- **Item 1.**  The characteristic polynomial of the companion matrix of a monic polynomial is
the polynomial itself. -/
theorem companionMat_charpoly_eq {R : Type*} [CommRing R] [Nontrivial R] {F : R[X]}
    (hF : F.Monic) : (companionMat F).charpoly = F :=
  charpoly_companionMatAux F.natDegree F hF rfl

/-! ## 3. Functoriality and multiplicativity of `polyRes` -/

/-- Entrywise application of a ring hom, as a ring hom between matrix rings. -/
def matrixMapRingHom {R S : Type*} [CommRing R] [CommRing S] {n : Type*}
    [Fintype n] [DecidableEq n] (φ : R →+* S) : Matrix n n R →+* Matrix n n S where
  toFun M := M.map φ
  map_one' := by
    ext i j
    simp only [Matrix.map_apply, Matrix.one_apply]
    split_ifs <;> simp
  map_mul' A B := by
    ext i j
    simp [Matrix.mul_apply, Matrix.map_apply, map_sum, map_mul]
  map_zero' := by
    ext i j
    simp
  map_add' A B := by
    ext i j
    simp

theorem map_scalar_matrix {R S : Type*} [CommRing R] [CommRing S] {n : Type*}
    [Fintype n] [DecidableEq n] (φ : R →+* S) (a : R) :
    (Matrix.scalar n a).map φ = Matrix.scalar n (φ a) := by
  ext i j
  simp only [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.map_apply, apply_ite φ, map_zero]

/-- Entrywise application of a ring hom commutes with polynomial evaluation in a matrix. -/
theorem map_aeval_matrix {R S : Type*} [CommRing R] [CommRing S] {n : Type*}
    [Fintype n] [DecidableEq n] (φ : R →+* S) (A : Matrix n n R) (G : R[X]) :
    (Polynomial.aeval A G).map φ = Polynomial.aeval (A.map φ) (G.map φ) := by
  have h : (algebraMap S (Matrix n n S)).comp φ =
      (matrixMapRingHom (n := n) φ).comp (algebraMap R (Matrix n n R)) :=
    RingHom.ext fun r => (map_scalar_matrix φ r).symm
  exact Polynomial.map_aeval_eq_aeval_map h G A

/-- **Item 2.**  `polyRes` is multiplicative in its second argument. -/
theorem polyRes_mul_right {R : Type*} [CommRing R] (F G₁ G₂ : R[X]) :
    polyRes F (G₁ * G₂) = polyRes F G₁ * polyRes F G₂ := by
  unfold polyRes
  rw [map_mul, Matrix.det_mul]

/-- **Item 3.**  `polyRes F 1 = 1`. -/
theorem polyRes_one_right {R : Type*} [CommRing R] (F : R[X]) : polyRes F 1 = 1 := by
  unfold polyRes
  rw [map_one, Matrix.det_one]

theorem polyRes_C_right {R : Type*} [CommRing R] (F : R[X]) (c : R) :
    polyRes F (C c) = c ^ F.natDegree := by
  unfold polyRes
  rw [Polynomial.aeval_C]
  change Matrix.det (Matrix.scalar (Fin F.natDegree) c) = c ^ F.natDegree
  rw [Matrix.scalar_apply, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

/-- The companion-matrix resultant of `F` and a linear polynomial `X - C r`. -/
theorem polyRes_X_sub_C_right {R : Type*} [CommRing R] [Nontrivial R] {F : R[X]} (hF : F.Monic)
    (r : R) : polyRes F (X - C r) = (-1) ^ F.natDegree * F.eval r := by
  unfold polyRes
  rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
  have h1 : (companionMat F - algebraMap R (Matrix (Fin F.natDegree) (Fin F.natDegree) R) r) =
      -(algebraMap R (Matrix (Fin F.natDegree) (Fin F.natDegree) R) r - companionMat F) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.neg_apply]
    ring
  rw [h1, Matrix.det_neg, Fintype.card_fin]
  change (-1 : R) ^ F.natDegree * (Matrix.scalar (Fin F.natDegree) r - companionMat F).det = _
  rw [← Matrix.eval_charpoly, companionMat_charpoly_eq hF]

/-- **Item 4.**  `polyRes F G` modulo `N` depends only on `G` modulo `N`. -/
theorem polyRes_modEq_of_modEq (F G₁ G₂ : ℤ[X]) (N : ℕ)
    (h : Polynomial.map (Int.castRingHom (ZMod N)) G₁ =
      Polynomial.map (Int.castRingHom (ZMod N)) G₂) :
    ((polyRes F G₁ : ℤ) : ZMod N) = ((polyRes F G₂ : ℤ) : ZMod N) := by
  let φ : ℤ →+* ZMod N := Int.castRingHom (ZMod N)
  have h1 : φ (polyRes F G₁) =
      Matrix.det (Polynomial.aeval ((companionMat F).map φ) (G₁.map φ)) := by
    unfold polyRes
    rw [RingHom.map_det, RingHom.mapMatrix_apply, map_aeval_matrix]
  have h2 : φ (polyRes F G₂) =
      Matrix.det (Polynomial.aeval ((companionMat F).map φ) (G₂.map φ)) := by
    unfold polyRes
    rw [RingHom.map_det, RingHom.mapMatrix_apply, map_aeval_matrix]
  change φ (polyRes F G₁) = φ (polyRes F G₂)
  rw [h1, h2]
  change Matrix.det (Polynomial.aeval ((companionMat F).map φ)
      (Polynomial.map (Int.castRingHom (ZMod N)) G₁)) =
    Matrix.det (Polynomial.aeval ((companionMat F).map φ)
      (Polynomial.map (Int.castRingHom (ZMod N)) G₂))
  rw [h]

theorem reindexAlgEquiv_apply_eq {S : Type*} [CommRing S] {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (e : m ≃ n) (N : Matrix m m S) :
    (Matrix.reindexAlgEquiv S S e) N = N.reindex e e := by
  rw [Matrix.coe_reindexAlgEquiv]

/-- **Item 5.**  `polyRes` is functorial in the coefficient ring, for monic `F`. -/
theorem polyRes_cast_eq {R S : Type*} [CommRing R] [CommRing S] [Nontrivial S]
    (φ : R →+* S) {F : R[X]} (hF : F.Monic) (G : R[X]) :
    φ (polyRes F G) = polyRes (F.map φ) (G.map φ) := by
  have hn : (F.map φ).natDegree = F.natDegree := by
    apply le_antisymm
    · exact Polynomial.natDegree_map_le
    · apply Polynomial.le_natDegree_of_ne_zero
      rw [Polynomial.coeff_map, Polynomial.coeff_natDegree, hF.leadingCoeff, map_one]
      exact one_ne_zero
  let e : Fin F.natDegree ≃ Fin (F.map φ).natDegree := finCongr hn.symm
  have hcomp : companionMat (F.map φ) = ((companionMat F).map φ).reindex e e := by
    ext i j
    simp only [companionMat, companionMatAux_apply, Matrix.reindex_apply, Matrix.map_apply,
      Matrix.submatrix_apply]
    have he : (e.symm i).1 = i.1 := rfl
    have he' : (e.symm j).1 = j.1 := rfl
    rw [he, he']
    have h2 : j.1 = (F.map φ).natDegree - 1 ↔ j.1 = F.natDegree - 1 := by omega
    simp only [h2, Polynomial.coeff_map]
    split_ifs <;> simp
  have hae : Polynomial.aeval (((companionMat F).map φ).reindex e e) (G.map φ) =
      (Polynomial.aeval ((companionMat F).map φ) (G.map φ)).reindex e e := by
    rw [← reindexAlgEquiv_apply_eq e ((companionMat F).map φ),
      Polynomial.aeval_algHom_apply, reindexAlgEquiv_apply_eq]
  unfold polyRes
  rw [RingHom.map_det, RingHom.mapMatrix_apply, map_aeval_matrix, hcomp, hae,
    Matrix.det_reindex_self]

/-! ## 4. Identification with `Polynomial.resultant` -/

/-- Cayley--Hamilton for the companion matrix: `F(companionMat F) = 0`. -/
theorem aeval_companionMat_self {R : Type*} [CommRing R] [Nontrivial R] {F : R[X]} (hF : F.Monic) :
    Polynomial.aeval (companionMat F) F = 0 := by
  have h := Matrix.aeval_self_charpoly (companionMat F)
  rwa [companionMat_charpoly_eq hF] at h

/-- `polyRes F` is unchanged by adding a multiple of `F`. -/
theorem polyRes_add_mul_left {R : Type*} [CommRing R] [Nontrivial R] {F : R[X]} (hF : F.Monic)
    (G H : R[X]) : polyRes F (G + F * H) = polyRes F G := by
  unfold polyRes
  rw [map_add, map_mul, aeval_companionMat_self hF, zero_mul, add_zero]

private theorem polyRes_multiset_prod_right {R : Type*} [CommRing R] (F : R[X])
    (s : Multiset R[X]) : polyRes F s.prod = (s.map (polyRes F)).prod := by
  induction s using Multiset.induction_on with
  | empty => simp [polyRes_one_right]
  | cons a s ih => simp [Multiset.prod_cons, Multiset.map_cons, polyRes_mul_right, ih]

private theorem multiset_prod_mul_const {R : Type*} [CommRing R] {β : Type*} (s : Multiset β)
    (c : R) (f : β → R) :
    (s.map (fun x => c * f x)).prod = c ^ s.card * (s.map f).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, ih, pow_succ]
    ring

/-- For a splitting `G` over a field, `polyRes F G` is the product of `F` over the roots of `G`,
up to the expected sign. -/
theorem polyRes_of_splits {K : Type*} [Field K] {F G : K[X]} (hF : F.Monic) (hG : G.Splits) :
    polyRes F G = (-1) ^ (F.natDegree * G.natDegree) * G.leadingCoeff ^ F.natDegree *
      (G.roots.map (fun μ => F.eval μ)).prod := by
  have hcard : G.roots.card = G.natDegree := hG.natDegree_eq_card_roots.symm
  conv_lhs => rw [hG.eq_prod_roots]
  rw [polyRes_mul_right, polyRes_C_right, polyRes_multiset_prod_right, Multiset.map_map]
  have h1 : (G.roots.map (polyRes F ∘ fun x => X - C x)).prod =
      (G.roots.map (fun μ => (-1) ^ F.natDegree * F.eval μ)).prod := by
    congr 1
    refine Multiset.map_congr rfl fun μ _ => ?_
    exact polyRes_X_sub_C_right hF μ
  rw [h1, multiset_prod_mul_const, hcard, ← pow_mul]
  ring

/-- For a splitting `G` over a field, the companion-matrix resultant is `Polynomial.resultant`. -/
theorem polyRes_eq_resultant_of_splits {K : Type*} [Field K] {F G : K[X]} (hF : F.Monic)
    (hG : G.Splits) :
    polyRes F G = Polynomial.resultant F G F.natDegree G.natDegree := by
  rw [polyRes_of_splits hF hG, Polynomial.resultant_comm F G F.natDegree G.natDegree,
    Polynomial.resultant_eq_prod_eval G F F.natDegree le_rfl hG]
  ring

/-- The companion-matrix resultant agrees with `Polynomial.resultant` over a field. -/
theorem polyRes_eq_resultant_field {K : Type*} [Field K] {F : K[X]} (hF : F.Monic) (G : K[X]) :
    polyRes F G = Polynomial.resultant F G F.natDegree G.natDegree := by
  let L := G.SplittingField
  have hinj : Function.Injective (algebraMap K L) := RingHom.injective (algebraMap K L)
  have hF' : (F.map (algebraMap K L)).Monic := hF.map (algebraMap K L)
  have hG' : (G.map (algebraMap K L)).Splits := Polynomial.SplittingField.splits G
  apply hinj
  rw [polyRes_cast_eq (algebraMap K L) hF G, ← Polynomial.resultant_map_map,
    ← Polynomial.natDegree_map_eq_of_injective hinj F,
    ← Polynomial.natDegree_map_eq_of_injective hinj G]
  exact polyRes_eq_resultant_of_splits hF' hG'

/-- **The resultant bridge.**  For monic `F` over a domain, the companion-matrix resultant is
`Polynomial.resultant F G`. -/
theorem polyRes_eq_resultant {R : Type*} [CommRing R] [IsDomain R] {F : R[X]} (hF : F.Monic)
    (G : R[X]) : polyRes F G = Polynomial.resultant F G F.natDegree G.natDegree := by
  let K := FractionRing R
  have hinj : Function.Injective (algebraMap R K) := FaithfulSMul.algebraMap_injective R K
  apply hinj
  rw [polyRes_cast_eq (algebraMap R K) hF G, ← Polynomial.resultant_map_map,
    ← Polynomial.natDegree_map_eq_of_injective hinj F,
    ← Polynomial.natDegree_map_eq_of_injective hinj G]
  exact polyRes_eq_resultant_field (hF.map (algebraMap R K)) (G.map (algebraMap R K))

/-- **Item 6.**  `polyRes` is multiplicative in its first argument. -/
theorem polyRes_mul_left {R : Type*} [CommRing R] [IsDomain R] {F₁ F₂ : R[X]} (hF₁ : F₁.Monic)
    (hF₂ : F₂.Monic) (G : R[X]) :
    polyRes (F₁ * F₂) G = polyRes F₁ G * polyRes F₂ G := by
  rw [polyRes_eq_resultant (hF₁.mul hF₂) G, polyRes_eq_resultant hF₁ G,
    polyRes_eq_resultant hF₂ G,
    ← Polynomial.resultant_mul_left F₁ F₂ G G.natDegree le_rfl,
    Polynomial.natDegree_mul hF₁.ne_zero hF₂.ne_zero]

/-- **Item 7.**  The companion-matrix resultant is symmetric up to the usual sign. -/
theorem polyRes_swap_monic {R : Type*} [CommRing R] [IsDomain R] {F G : R[X]} (hF : F.Monic)
    (hG : G.Monic) : polyRes F G = (-1 : R) ^ (F.natDegree * G.natDegree) * polyRes G F := by
  rw [polyRes_eq_resultant hF G, polyRes_eq_resultant hG F, Polynomial.resultant_comm]

/-- If `F` has even degree, the companion-matrix resultant is symmetric. -/
theorem polyRes_swap_even_deg {R : Type*} [CommRing R] [IsDomain R] {F G : R[X]} (hF : F.Monic)
    (hG : G.Monic) (hEven : Even F.natDegree) : polyRes F G = polyRes G F := by
  rw [polyRes_swap_monic hF hG]
  have hEven' : Even (F.natDegree * G.natDegree) := hEven.mul_right G.natDegree
  rw [hEven'.neg_one_pow, one_mul]

/-! ## 5. The mod-2 coprimality criterion and mod-8 discriminant multiplicativity -/

private theorem mul_pred_add_mul (a b : ℕ) :
    (a + b) * (a + b - 1) = a * (a - 1) + b * (b - 1) + 2 * a * b := by
  rcases a with _ | a <;> rcases b with _ | b
  · simp
  · simp
  · simp
  · have h : a + 1 + (b + 1) - 1 = a + b + 1 := by omega
    rw [h]
    simp only [Nat.add_sub_cancel]
    ring

private theorem half_mul_pred_add (a b : ℕ) :
    (a + b) * (a + b - 1) / 2 = a * (a - 1) / 2 + b * (b - 1) / 2 + a * b := by
  have h1 : 2 * ((a + b) * (a + b - 1) / 2) = (a + b) * (a + b - 1) :=
    Nat.mul_div_cancel' (Nat.even_mul_pred_self (a + b)).two_dvd
  have h2 : 2 * (a * (a - 1) / 2) = a * (a - 1) :=
    Nat.mul_div_cancel' (Nat.even_mul_pred_self a).two_dvd
  have h3 : 2 * (b * (b - 1) / 2) = b * (b - 1) :=
    Nat.mul_div_cancel' (Nat.even_mul_pred_self b).two_dvd
  have h4 := mul_pred_add_mul a b
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  calc 2 * ((a + b) * (a + b - 1) / 2) = (a + b) * (a + b - 1) := h1
    _ = a * (a - 1) + b * (b - 1) + 2 * a * b := h4
    _ = 2 * (a * (a - 1) / 2) + 2 * (b * (b - 1) / 2) + 2 * a * b := by rw [h2, h3]
    _ = 2 * (a * (a - 1) / 2 + b * (b - 1) / 2 + a * b) := by ring

/-- **Multiplicativity of the signed discriminant.**  For monic `F₁ F₂` over `ℤ`,
`signedDisc (F₁ * F₂) = signedDisc F₁ * signedDisc F₂ * (polyRes F₁ F₂) ^ 2`. -/
theorem signedDisc_mul {F₁ F₂ : ℤ[X]} (hF₁ : F₁.Monic) (hF₂ : F₂.Monic) :
    signedDisc (F₁ * F₂) = signedDisc F₁ * signedDisc F₂ * (polyRes F₁ F₂) ^ 2 := by
  have h1 : polyRes (F₁ * F₂) (derivative (F₁ * F₂)) =
      polyRes F₁ (derivative F₁ * F₂ + F₁ * derivative F₂) *
        polyRes F₂ (derivative F₁ * F₂ + F₁ * derivative F₂) := by
    rw [derivative_mul]
    exact polyRes_mul_left hF₁ hF₂ _
  have h2 : polyRes F₁ (derivative F₁ * F₂ + F₁ * derivative F₂) =
      polyRes F₁ (derivative F₁) * polyRes F₁ F₂ := by
    rw [polyRes_add_mul_left hF₁, polyRes_mul_right]
  have h3 : polyRes F₂ (derivative F₁ * F₂ + F₁ * derivative F₂) =
      polyRes F₂ F₁ * polyRes F₂ (derivative F₂) := by
    have e : derivative F₁ * F₂ + F₁ * derivative F₂ =
        F₁ * derivative F₂ + F₂ * derivative F₁ := by ring
    rw [e, polyRes_add_mul_left hF₂, polyRes_mul_right]
  have h4 : polyRes F₂ F₁ = (-1 : ℤ) ^ (F₂.natDegree * F₁.natDegree) * polyRes F₁ F₂ :=
    polyRes_swap_monic hF₂ hF₁
  have h4' : (-1 : ℤ) ^ (F₂.natDegree * F₁.natDegree) =
      (-1 : ℤ) ^ (F₁.natDegree * F₂.natDegree) := by rw [mul_comm]
  have hn : (F₁ * F₂).natDegree = F₁.natDegree + F₂.natDegree :=
    Polynomial.natDegree_mul hF₁.ne_zero hF₂.ne_zero
  have hsign : (-1 : ℤ) ^ ((F₁ * F₂).natDegree * ((F₁ * F₂).natDegree - 1) / 2) =
      (-1 : ℤ) ^ (F₁.natDegree * (F₁.natDegree - 1) / 2) *
        (-1 : ℤ) ^ (F₂.natDegree * (F₂.natDegree - 1) / 2) *
        (-1 : ℤ) ^ (F₁.natDegree * F₂.natDegree) := by
    rw [hn, half_mul_pred_add, pow_add, pow_add]
  unfold signedDisc
  rw [h1, h2, h3, h4, h4', hsign]
  set c := (-1 : ℤ) ^ (F₁.natDegree * F₂.natDegree)
  set a := (-1 : ℤ) ^ (F₁.natDegree * (F₁.natDegree - 1) / 2)
  set b := (-1 : ℤ) ^ (F₂.natDegree * (F₂.natDegree - 1) / 2)
  set P1 := polyRes F₁ (derivative F₁)
  set Q1 := polyRes F₁ F₂
  set P2 := polyRes F₂ (derivative F₂)
  have hcc : c * c = 1 := by
    dsimp only [c]
    rw [← pow_add, ← two_mul, pow_mul]
    simp
  calc a * b * c * ((P1 * Q1) * (c * Q1 * P2))
      = a * b * (c * c) * (P1 * Q1 * Q1 * P2) := by ring
    _ = a * b * (P1 * Q1 * Q1 * P2) := by rw [hcc, mul_one]
    _ = (a * P1) * (b * P2) * Q1 ^ 2 := by ring

/-- **Item 8.**  If the mod-2 reductions of monic `F` and `G` are coprime, then `polyRes F G` is
odd and its square is `1` modulo `8`. -/
theorem polyRes_odd_of_isCoprime_zmod2 {F G : ℤ[X]} (hF : F.Monic) (_hG : G.Monic)
    (hcop : IsCoprime (Polynomial.map (Int.castRingHom (ZMod 2)) F)
      (Polynomial.map (Int.castRingHom (ZMod 2)) G)) :
    Odd (polyRes F G) ∧ ((polyRes F G) ^ 2 : ZMod 8) = 1 := by
  let φ : ℤ →+* ZMod 2 := Int.castRingHom (ZMod 2)
  let f : (ZMod 2)[X] := F.map φ
  let g : (ZMod 2)[X] := G.map φ
  have hf : f.Monic := hF.map φ
  obtain ⟨U, V, hUV⟩ := hcop
  have haeval : Polynomial.aeval (companionMat f) V * Polynomial.aeval (companionMat f) g = 1 := by
    have h1 : Polynomial.aeval (companionMat f) (U * f + V * g) = 1 := by
      rw [hUV, map_one]
    rw [map_add, map_mul, map_mul, aeval_companionMat_self hf, mul_zero, zero_add] at h1
    exact h1
  have hdet : Matrix.det (Polynomial.aeval (companionMat f) V) * polyRes f g = 1 := by
    have hd := congrArg Matrix.det haeval
    rwa [Matrix.det_mul, Matrix.det_one] at hd
  have hne : polyRes f g ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hdet
    exact zero_ne_one hdet
  have hone : polyRes f g = 1 := by
    have h2 : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
    exact h2 _ hne
  have hcast : φ (polyRes F G) = 1 := by
    rw [polyRes_cast_eq φ hF G]
    exact hone
  have hmod : polyRes F G ≡ 1 [ZMOD 2] := (ZMod.intCast_eq_intCast_iff _ _ 2).mp hcast
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hmod
  have hodd : Odd (polyRes F G) := ⟨-k, by omega⟩
  refine ⟨hodd, ?_⟩
  have h8 : (8 : ℤ) ∣ 1 - (polyRes F G) ^ 2 := by
    obtain ⟨m, hm⟩ : ∃ m, polyRes F G = 2 * m + 1 := hodd
    obtain ⟨a, rfl⟩ | ⟨a, rfl⟩ := Int.even_or_odd m
    · refine ⟨-(a * (2 * a + 1)), ?_⟩
      have hx : polyRes F G = 4 * a + 1 := by omega
      rw [hx]
      ring
    · refine ⟨-(2 * a ^ 2 + 3 * a + 1), ?_⟩
      have hx : polyRes F G = 4 * a + 3 := by omega
      rw [hx]
      ring
  have hfinal : (((polyRes F G : ℤ) : ZMod 8) ^ 2) = ((1 : ℤ) : ZMod 8) := by
    rw [← Int.cast_pow]
    exact (ZMod.intCast_eq_intCast_iff _ _ 8).mpr (Int.modEq_iff_dvd.mpr h8)
  rwa [Int.cast_one] at hfinal

/-- **Item 9.**  If the mod-2 reductions of monic `F₁` and `F₂` are coprime, then the signed
discriminants multiply modulo `8`. -/
theorem disc_mul_mod8_of_coprime_zmod2 {F₁ F₂ : ℤ[X]} (hF₁ : F₁.Monic) (hF₂ : F₂.Monic)
    (hcop : IsCoprime (Polynomial.map (Int.castRingHom (ZMod 2)) F₁)
      (Polynomial.map (Int.castRingHom (ZMod 2)) F₂)) :
    (signedDisc (F₁ * F₂) : ZMod 8) = (signedDisc F₁ : ZMod 8) * (signedDisc F₂ : ZMod 8) := by
  obtain ⟨_, hsq⟩ := polyRes_odd_of_isCoprime_zmod2 hF₁ hF₂ hcop
  rw [signedDisc_mul hF₁ hF₂]
  have hcast : ((signedDisc F₁ * signedDisc F₂ * (polyRes F₁ F₂) ^ 2 : ℤ) : ZMod 8) =
      (signedDisc F₁ : ZMod 8) * (signedDisc F₂ : ZMod 8) *
        ((polyRes F₁ F₂) ^ 2 : ZMod 8) := by
    rw [Int.cast_mul, Int.cast_mul, Int.cast_pow]
  rw [hcast, hsq, mul_one]

/-! ## 6. The Stickelberger--Swan--Dalén bridge: reduction to the irreducible case -/

private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- **The Dalén invariant.**  The parity of the number of even-degree normalized irreducible
factors of a polynomial over `ℤ/2`.  (The contract's draft definition
`f.natDegree + num_even` has the wrong parity: for `f = X ^ 3 + X + 1` over `ℤ/2`, which is
irreducible of odd degree `3`, the correct invariant is `0` and `signedDisc` of any monic lift is
`1` modulo `8`, whereas the draft formula gives `3 + 0 = 1`.  The parity of the number of
even-degree factors is the invariant that satisfies both the mod-8 discriminant dichotomy and
the Möbius identity below.) -/
noncomputable def dalenInv (f : (ZMod 2)[X]) : ZMod 2 :=
  ((UniqueFactorizationMonoid.factors f).filter (fun P => P.natDegree % 2 = 0)).card

/-- The signed discriminant of a monic polynomial of degree at most `1` is `1`. -/
theorem signedDisc_of_natDegree_le_one {F : ℤ[X]} (hF : F.Monic) (h1 : F.natDegree ≤ 1) :
    signedDisc F = 1 := by
  unfold signedDisc
  have hexp : F.natDegree * (F.natDegree - 1) / 2 = 0 := by
    have : F.natDegree = 0 ∨ F.natDegree = 1 := by omega
    rcases this with h | h <;> simp [h]
  rw [hexp, pow_zero, one_mul]
  rcases Nat.eq_zero_or_pos F.natDegree with h0 | hpos
  · have hF1 : F = 1 := Polynomial.eq_one_of_monic_natDegree_zero hF h0
    rw [hF1, Polynomial.derivative_one]
    unfold polyRes
    rw [map_zero]
    have : IsEmpty (Fin (1 : ℤ[X]).natDegree) := by
      rw [Polynomial.natDegree_one]
      infer_instance
    exact Matrix.det_isEmpty
  · have hn1 : F.natDegree = 1 := by omega
    have hF1 : F = X + C (F.coeff 0) := by
      have h := Polynomial.eq_X_add_C_of_natDegree_le_one h1
      have hc : F.coeff 1 = 1 := by
        rw [← hn1, Polynomial.coeff_natDegree, hF.leadingCoeff]
      calc F = C (F.coeff 1) * X + C (F.coeff 0) := h
        _ = X + C (F.coeff 0) := by rw [hc, map_one, one_mul]
    rw [hF1, derivative_add, derivative_X, derivative_C, add_zero, polyRes_one_right]

/-- **Item 10 (reduction step).**  Assume the irreducible base case of the
Stickelberger--Swan--Dalén theorem: for every monic factor `P i` of degree `d`, the signed
discriminant of `P i` is `5` modulo `8` when `d` is even and `1` modulo `8` when `d` is odd.
Then the signed discriminant of the product is `1` modulo `8` exactly when the number of
even-degree factors is even, and `5` modulo `8` otherwise. -/
theorem stickelberger_swan_mod8_of_factorization {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (P : ι → ℤ[X])
    (hmon : ∀ i ∈ s, (P i).Monic)
    (hcop : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      IsCoprime (Polynomial.map (Int.castRingHom (ZMod 2)) (P i))
        (Polynomial.map (Int.castRingHom (ZMod 2)) (P j)))
    (hbase : ∀ i ∈ s, (signedDisc (P i) : ZMod 8) =
      if (P i).natDegree % 2 = 0 then 5 else 1) :
    (signedDisc (∏ i ∈ s, P i) : ZMod 8) =
      if (s.filter (fun i => (P i).natDegree % 2 = 0)).card % 2 = 0 then 1 else 5 := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.filter_empty, Finset.card_empty]
    have h1 : signedDisc (1 : ℤ[X]) = 1 := signedDisc_of_natDegree_le_one Polynomial.monic_one
      (by simp)
    rw [h1]
    simp
  | insert a s has ih =>
    have hmon_a : (P a).Monic := hmon a (Finset.mem_insert_self a s)
    have hmon_s : (∏ i ∈ s, P i).Monic :=
      Polynomial.monic_prod_of_monic s P fun i hi => hmon i (Finset.mem_insert_of_mem hi)
    have hcop_as : IsCoprime (Polynomial.map (Int.castRingHom (ZMod 2)) (P a))
        (Polynomial.map (Int.castRingHom (ZMod 2)) (∏ i ∈ s, P i)) := by
      rw [Polynomial.map_prod]
      refine IsCoprime.prod_right fun i hi => ?_
      exact hcop a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi)
        (fun h => has (h ▸ hi))
    obtain ⟨_, hsq⟩ := polyRes_odd_of_isCoprime_zmod2 hmon_a hmon_s hcop_as
    rw [Finset.prod_insert has, signedDisc_mul hmon_a hmon_s, Int.cast_mul, Int.cast_mul,
      Int.cast_pow, hsq, mul_one]
    have ih' : (signedDisc (∏ i ∈ s, P i) : ZMod 8) =
        if (s.filter (fun i => (P i).natDegree % 2 = 0)).card % 2 = 0 then 1 else 5 :=
      ih (fun i hi => hmon i (Finset.mem_insert_of_mem hi))
        (fun i hi j hj hij => hcop i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj)
          hij)
        (fun i hi => hbase i (Finset.mem_insert_of_mem hi))
    rw [ih', hbase a (Finset.mem_insert_self a s)]
    have hfilt : (insert a s).filter (fun i => (P i).natDegree % 2 = 0) =
        if (P a).natDegree % 2 = 0 then
          insert a (s.filter (fun i => (P i).natDegree % 2 = 0))
        else s.filter (fun i => (P i).natDegree % 2 = 0) := Finset.filter_insert _ _ _
    rw [hfilt]
    have hcard : (insert a (s.filter (fun i => (P i).natDegree % 2 = 0))).card =
        (s.filter (fun i => (P i).natDegree % 2 = 0)).card + 1 :=
      Finset.card_insert_of_notMem fun h => has (Finset.mem_filter.mp h).1
    by_cases ha : (P a).natDegree % 2 = 0
    · rw [ite_eq_left ha, ite_eq_left ha, hcard]
      by_cases hc : (s.filter (fun i => (P i).natDegree % 2 = 0)).card % 2 = 0
      · rw [ite_eq_left hc, ite_eq_right (by omega : ¬((s.filter (fun i => (P i).natDegree % 2 = 0)).card + 1)
          % 2 = 0)]
        decide
      · rw [ite_eq_right hc, ite_eq_left (by omega : ((s.filter (fun i => (P i).natDegree % 2 = 0)).card + 1)
          % 2 = 0)]
        decide
    · rw [ite_eq_right ha, ite_eq_right ha]
      ring

private theorem multiset_even_card {β : Type*} (s : Multiset β) (d : β → ℕ) :
    (-1 : ℤ) ^ ((s.map d).sum + s.card) =
      (-1 : ℤ) ^ (s.filter (fun x => d x % 2 = 0)).card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Multiset.filter_cons,
      Multiset.card_add]
    have heq : d a + (s.map d).sum + (s.card + 1) = d a + ((s.map d).sum + s.card) + 1 := by
      omega
    rw [heq, pow_add, pow_add, ih]
    by_cases ha : d a % 2 = 0
    · rw [ite_eq_left ha, Multiset.card_singleton, pow_add]
      have h1 : (-1 : ℤ) ^ d a = 1 := by
        obtain ⟨k, hk⟩ | ⟨k, hk⟩ := Nat.even_or_odd (d a)
        · rw [hk, show k + k = 2 * k by omega, pow_mul]
          simp
        · exfalso; omega
      rw [h1]
      ring
    · rw [ite_eq_right ha, Multiset.card_zero, zero_add]
      have h1 : (-1 : ℤ) ^ d a = -1 := by
        obtain ⟨k, hk⟩ | ⟨k, hk⟩ := Nat.even_or_odd (d a)
        · exfalso; omega
        · rw [hk, pow_succ, pow_mul]
          simp
      rw [h1]
      ring

/-- **Item 10 (Möbius half).**  For a squarefree `f` over `ℤ/2`, the Dalén invariant is the
parity of the number of even-degree irreducible factors, and
`(-1)^(dalenInv f) = μ(f) * (-1)^(deg f)`. -/
theorem dalenInv_moebius {f : (ZMod 2)[X]} (hf : Squarefree f) :
    (if dalenInv f = 0 then (1 : ℤ) else -1) =
      UniqueFactorizationMonoid.moebius f * (-1 : ℤ) ^ f.natDegree := by
  have hf0 : f ≠ 0 := hf.ne_zero
  set s := UniqueFactorizationMonoid.factors f
  have h0 : (0 : (ZMod 2)[X]) ∉ s := by
    intro hmem
    exact hf0 (zero_dvd_iff.mp (UniqueFactorizationMonoid.dvd_of_mem_factors hmem))
  have hdeg : f.natDegree = ((UniqueFactorizationMonoid.factors f).map natDegree).sum := by
    obtain ⟨u, hu⟩ := (UniqueFactorizationMonoid.factors_prod hf0).symm
    have h1 : ((UniqueFactorizationMonoid.factors f).prod).natDegree = f.natDegree := by
      rw [← hu, Polynomial.natDegree_mul hf0 u.ne_zero,
        Polynomial.natDegree_eq_zero_of_isUnit u.isUnit, add_zero]
    rw [← Polynomial.natDegree_multiset_prod _ h0, h1]
  rw [Squarefree.moebius_eq hf, ← pow_add, hdeg, add_comm,
    multiset_even_card (UniqueFactorizationMonoid.factors f) natDegree]
  unfold dalenInv
  set c := (s.filter (fun P => P.natDegree % 2 = 0)).card
  have hc : ((c : ℕ) : ZMod 2) = 0 ↔ c % 2 = 0 := by
    rw [ZMod.natCast_eq_zero_iff]
    omega
  simp only [hc]
  obtain ⟨k, hk⟩ | ⟨k, hk⟩ := Nat.even_or_odd c
  · rw [ite_eq_left (by omega : c % 2 = 0), hk, show k + k = 2 * k by omega, pow_mul]
    simp
  · rw [ite_eq_right (by omega : ¬(c % 2 = 0)), hk, pow_succ, pow_mul]
    simp

end Conjectures.QuadraticPrimes.F2tFrobeniusMod3VanishingAux.ResultantBridge

/-!
Adapted from https://github.com/CappuChira/fq-char2-full-chowla-collapse
(commit cc6df1b, MIT License, Copyright (c) 2026 CappuChira).
-/

/-!
# Part 13: Unconditional Stickelberger--Swan--Dalén mod-8 discriminant theorem over `ℤ[X]`

This module is standalone: it imports only `Mathlib` modules.
-/

namespace Conjectures.QuadraticPrimes.F2tFrobeniusMod3VanishingAux.StickelbergerMod8

open Polynomial Matrix

/-! ## 0. Basic definitions -/

/-- The signed discriminant `(-1)^{n(n-1)/2} Res(F, F')` over an arbitrary commutative ring. -/
noncomputable def signedDiscAux {R : Type*} [CommRing R] (F : R[X]) : R :=
  if F.natDegree = 0 then 1
  else (-1 : R) ^ (F.natDegree * (F.natDegree - 1) / 2) *
    Polynomial.resultant F (Polynomial.derivative F) F.natDegree
      (Polynomial.derivative F).natDegree

/-- The signed discriminant of an integer polynomial. -/
noncomputable def signedDisc (F : ℤ[X]) : ℤ := signedDiscAux F

/-- The Vieta vector of a polynomial of nominal degree `n`. -/
def vietaVecAux {R : Type*} [CommRing R] (F : R[X]) (n : ℕ) : Fin n → R :=
  fun i => (-1 : R) ^ ((i : ℕ) + 1) * F.coeff (n - 1 - (i : ℕ))

/-- The Vieta vector of a polynomial. -/
def vietaVec {R : Type*} [CommRing R] (F : R[X]) : Fin F.natDegree → R :=
  vietaVecAux F F.natDegree

/-- The Dalén invariant: the parity of the number of even-degree normalized irreducible
factors of a polynomial over `ℤ/2`. -/
noncomputable def dalenInv (f : (ZMod 2)[X]) : ZMod 2 :=
  ((UniqueFactorizationMonoid.factors f).filter (fun P => P.natDegree % 2 = 0)).card

/-! ## 1. The universal Vandermonde symmetric split -/

/-- The Vandermonde monomial attached to a permutation. -/
noncomputable def vanderTerm (n : ℕ) (σ : Equiv.Perm (Fin n)) : MvPolynomial (Fin n) ℤ :=
  ∏ i : Fin n, MvPolynomial.X (σ i) ^ (i : ℕ)

/-- The sum of Vandermonde monomials over a permutation property. -/
noncomputable def vanderSum (n : ℕ) (P : Equiv.Perm (Fin n) → Prop) [DecidablePred P] :
    MvPolynomial (Fin n) ℤ :=
  ∑ σ ∈ Finset.univ.filter P, vanderTerm n σ

/-- The even part of the Vandermonde determinant expansion. -/
noncomputable def vanderEven (n : ℕ) : MvPolynomial (Fin n) ℤ :=
  vanderSum n (fun σ => Equiv.Perm.sign σ = 1)

/-- The odd part of the Vandermonde determinant expansion. -/
noncomputable def vanderOdd (n : ℕ) : MvPolynomial (Fin n) ℤ :=
  vanderSum n (fun σ => Equiv.Perm.sign σ = -1)

theorem rename_vanderTerm (n : ℕ) (τ σ : Equiv.Perm (Fin n)) :
    MvPolynomial.rename τ (vanderTerm n σ) = vanderTerm n (τ * σ) := by
  simp [vanderTerm, map_prod, MvPolynomial.rename_X]

theorem rename_vanderSum (n : ℕ) (τ : Equiv.Perm (Fin n))
    (P : Equiv.Perm (Fin n) → Prop) [DecidablePred P] :
    MvPolynomial.rename τ (vanderSum n P) = vanderSum n (fun σ => P (τ⁻¹ * σ)) := by
  unfold vanderSum
  rw [map_sum]
  refine Finset.sum_bij (fun σ _ => τ * σ) ?_ ?_ ?_ ?_
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    simpa using hσ
  · intro σ₁ _ σ₂ _ h
    exact mul_left_cancel h
  · intro σ' hσ'
    refine ⟨τ⁻¹ * σ', ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ' ⊢
    simpa using hσ'
  · intro σ _
    exact rename_vanderTerm n τ σ

theorem rename_vanderEven (n : ℕ) (τ : Equiv.Perm (Fin n)) :
    MvPolynomial.rename τ (vanderEven n) =
      if Equiv.Perm.sign τ = 1 then vanderEven n else vanderOdd n := by
  unfold vanderEven
  rw [rename_vanderSum]
  split_ifs with h
  · congr 1; ext σ
    simp [h, Equiv.Perm.sign_mul, Equiv.Perm.sign_inv]
  · have h' : Equiv.Perm.sign τ = -1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h1 | h1
      · exact absurd h1 h
      · exact h1
    congr 1; ext σ
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hσ | hσ <;>
      simp [h', hσ, Equiv.Perm.sign_mul, Equiv.Perm.sign_inv]

theorem rename_vanderOdd (n : ℕ) (τ : Equiv.Perm (Fin n)) :
    MvPolynomial.rename τ (vanderOdd n) =
      if Equiv.Perm.sign τ = 1 then vanderOdd n else vanderEven n := by
  unfold vanderOdd
  rw [rename_vanderSum]
  split_ifs with h
  · congr 1; ext σ
    simp [h, Equiv.Perm.sign_mul, Equiv.Perm.sign_inv]
  · have h' : Equiv.Perm.sign τ = -1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h1 | h1
      · exact absurd h1 h
      · exact h1
    congr 1; ext σ
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hσ | hσ <;>
      simp [h', hσ, Equiv.Perm.sign_mul, Equiv.Perm.sign_inv]

theorem isSymmetric_vanderEven_add_vanderOdd (n : ℕ) :
    (vanderEven n + vanderOdd n).IsSymmetric := by
  intro τ
  rw [map_add, rename_vanderEven, rename_vanderOdd]
  split_ifs with h
  · rfl
  · ring

theorem isSymmetric_vanderEven_mul_vanderOdd (n : ℕ) :
    (vanderEven n * vanderOdd n).IsSymmetric := by
  intro τ
  rw [map_mul, rename_vanderEven, rename_vanderOdd]
  split_ifs with h
  · rfl
  · ring

/-- **Step 1.**  The universal Vandermonde symmetric split: there are integer polynomials
`S_n, P_n` in the elementary symmetric functions representing `vanderEven n + vanderOdd n`
and `vanderEven n * vanderOdd n`, and the Vandermonde determinant squared is
`S_n ^ 2 - 4 P_n`. -/
theorem vander_split_symm_poly (n : ℕ) :
    ∃ (S P : MvPolynomial (Fin n) ℤ),
      (MvPolynomial.esymmAlgHom (Fin n) ℤ n S).val = vanderEven n + vanderOdd n ∧
      (MvPolynomial.esymmAlgHom (Fin n) ℤ n P).val = vanderEven n * vanderOdd n ∧
      (vanderEven n - vanderOdd n) ^ 2 =
        (vanderEven n + vanderOdd n) ^ 2 - 4 * (vanderEven n * vanderOdd n) := by
  let e := MvPolynomial.esymmAlgEquiv (Fin n) ℤ (Fintype.card_fin n)
  refine ⟨e.symm ⟨vanderEven n + vanderOdd n, isSymmetric_vanderEven_add_vanderOdd n⟩,
    e.symm ⟨vanderEven n * vanderOdd n, isSymmetric_vanderEven_mul_vanderOdd n⟩, ?_, ?_, ?_⟩
  · exact congrArg Subtype.val (AlgEquiv.apply_symm_apply e _)
  · exact congrArg Subtype.val (AlgEquiv.apply_symm_apply e _)
  · ring

/-! ## 2. Evaluation of the Vandermonde split and the split-polynomial discriminant -/

private theorem aeval_vanderTerm {R : Type*} [CommRing R] {n : ℕ} (v : Fin n → R)
    (σ : Equiv.Perm (Fin n)) :
    MvPolynomial.aeval v (vanderTerm n σ) = ∏ i : Fin n, v (σ i) ^ (i : ℕ) := by
  unfold vanderTerm
  rw [map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_pow, MvPolynomial.aeval_X]

theorem eval_vanderEven_sub_vanderOdd {R : Type*} [CommRing R] (n : ℕ) (v : Fin n → R) :
    MvPolynomial.aeval v (vanderEven n - vanderOdd n) = (Matrix.vandermonde v).det := by
  rw [Matrix.det_apply]
  simp only [Matrix.vandermonde_apply]
  have hE : MvPolynomial.aeval v (vanderEven n) =
      ∑ σ ∈ Finset.univ.filter (fun σ => Equiv.Perm.sign σ = 1),
        ∏ i : Fin n, v (σ i) ^ (i : ℕ) := by
    unfold vanderEven vanderSum
    rw [map_sum]
    exact Finset.sum_congr rfl fun σ _ => aeval_vanderTerm v σ
  have hO : MvPolynomial.aeval v (vanderOdd n) =
      ∑ σ ∈ Finset.univ.filter (fun σ => Equiv.Perm.sign σ = -1),
        ∏ i : Fin n, v (σ i) ^ (i : ℕ) := by
    unfold vanderOdd vanderSum
    rw [map_sum]
    exact Finset.sum_congr rfl fun σ _ => aeval_vanderTerm v σ
  rw [map_sub, hE, hO]
  simp_rw [Finset.sum_filter]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
  · rw [h, ite_eq_left rfl, ite_eq_right (by decide : ¬((1 : ℤˣ) = -1)), one_smul, sub_zero]
  · rw [h, ite_eq_right (by decide : ¬((-1 : ℤˣ) = 1)), ite_eq_left rfl]
    simp [Units.smul_def]

theorem eval_vanderEven_sub_vanderOdd_eq_prod {R : Type*} [CommRing R] (n : ℕ) (v : Fin n → R) :
    MvPolynomial.aeval v (vanderEven n - vanderOdd n) =
      ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (v j - v i) := by
  rw [eval_vanderEven_sub_vanderOdd, Matrix.det_vandermonde]

private theorem prod_Iio_eq_prod_Ioi {R : Type*} [CommMonoid R] {n : ℕ}
    (f : Fin n → Fin n → R) :
    ∏ i : Fin n, ∏ j ∈ Finset.Iio i, f i j = ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, f j i := by
  rw [Finset.prod_sigma' Finset.univ (fun i : Fin n => Finset.Iio i) f,
      Finset.prod_sigma' Finset.univ (fun i : Fin n => Finset.Ioi i) (fun i j => f j i)]
  refine Finset.prod_bij (fun p _ => (⟨p.2, p.1⟩ : Σ _ : Fin n, Fin n)) ?_ ?_ ?_ ?_
  · rintro ⟨i, j⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Iio, Finset.mem_Ioi, true_and] at hp ⊢
    exact hp
  · rintro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ h
    obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.mp h
    have h2' : i₁ = i₂ := eq_of_heq h2
    cases h1; cases h2'; rfl
  · rintro ⟨i, j⟩ hp
    refine ⟨⟨j, i⟩, ?_, rfl⟩
    simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Iio, Finset.mem_Ioi, true_and] at hp ⊢
    exact hp
  · rintro ⟨i, j⟩ _; rfl

private theorem prod_erase_sub {R : Type*} [CommRing R] {n : ℕ} (v : Fin n → R) :
    ∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, (v i - v j) =
      (-1 : R) ^ (n * (n - 1) / 2) * (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (v j - v i)) ^ 2 := by
  have hsplit : ∀ i : Fin n, ∏ j ∈ Finset.univ.erase i, (v i - v j) =
      (∏ j ∈ Finset.Iio i, (v i - v j)) * (∏ j ∈ Finset.Ioi i, (v i - v j)) := by
    intro i
    have h : (Finset.univ : Finset (Fin n)).erase i = Finset.Iio i ∪ Finset.Ioi i := by
      ext j
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_Iio,
        Finset.mem_Ioi]
      exact ne_iff_lt_or_gt
    have hd : Disjoint (Finset.Iio i) (Finset.Ioi i) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      exact lt_irrefl j (lt_trans (Finset.mem_Iio.mp hj1) (Finset.mem_Ioi.mp hj2))
    rw [h, Finset.prod_union hd]
  simp_rw [hsplit, Finset.prod_mul_distrib]
  have hA : ∏ i : Fin n, ∏ j ∈ Finset.Iio i, (v i - v j) =
      ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (v j - v i) :=
    prod_Iio_eq_prod_Ioi (fun i j => v i - v j)
  have hB : ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (v i - v j) =
      (-1 : R) ^ (n * (n - 1) / 2) * ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (v j - v i) := by
    have hneg : ∀ i : Fin n, ∏ j ∈ Finset.Ioi i, (v i - v j) =
        (∏ _j ∈ Finset.Ioi i, (-1 : R)) * ∏ j ∈ Finset.Ioi i, (v j - v i) := by
      intro i
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      ring
    simp_rw [hneg, Finset.prod_mul_distrib]
    have hc : ∏ i : Fin n, ∏ _j ∈ Finset.Ioi i, (-1 : R) = (-1 : R) ^ (n * (n - 1) / 2) := by
      simp_rw [Finset.prod_const, Finset.prod_pow_eq_pow_sum, Fin.card_Ioi]
      rw [Fin.sum_univ_eq_sum_range (fun k => n - 1 - k) n,
        Finset.sum_range_reflect (fun k => k) n, Finset.sum_range_id]
    rw [hc]
  rw [hA, hB]
  ring

private theorem eval_derivative_prod_X_sub_C {R : Type*} [CommRing R] {n : ℕ}
    (v : Fin n → R) (k : Fin n) :
    (Polynomial.derivative (∏ i : Fin n, (X - C (v i)))).eval (v k) =
      ∏ j ∈ Finset.univ.erase k, (v k - v j) := by
  have hterm : ∀ a : Fin n,
      ((∏ b ∈ Finset.univ.erase a, (X - C (v b))) * derivative (X - C (v a))).eval (v k) =
        ∏ b ∈ Finset.univ.erase a, (v k - v b) := by
    intro a
    rw [Polynomial.eval_mul, Polynomial.eval_prod]
    have hd : (derivative (X - C (v a))).eval (v k) = 1 := by
      simp [Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C]
    rw [hd, mul_one]
    refine Finset.prod_congr rfl fun b _ => by simp
  rw [Polynomial.derivative_prod_finset]
  have hsum : (∑ a : Fin n, (∏ b ∈ Finset.univ.erase a, (X - C (v b))) *
      derivative (X - C (v a))).eval (v k) =
      ∑ a : Fin n, ∏ b ∈ Finset.univ.erase a, (v k - v b) :=
    (map_sum (Polynomial.evalRingHom (v k)) _ _).trans
      (Finset.sum_congr rfl fun a _ => hterm a)
  rw [hsum]
  refine Finset.sum_eq_single k ?_ ?_
  · intro a _ hak
    have hmem : k ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hak.symm, Finset.mem_univ k⟩
    exact Finset.prod_eq_zero hmem (sub_self _)
  · intro hk
    exact absurd (Finset.mem_univ k) hk

private theorem monic_prod_X_sub_C {R : Type*} [CommRing R] {n : ℕ} (v : Fin n → R) :
    (∏ i : Fin n, (X - C (v i))).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C (v i)

private theorem natDegree_prod_X_sub_C {R : Type*} [CommRing R] [Nontrivial R] {n : ℕ}
    (v : Fin n → R) : (∏ i : Fin n, (X - C (v i))).natDegree = n := by
  rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C (v i)]
  simp

/-- **The discriminant of a split polynomial.**  For any `v : Fin n → R`, the signed
discriminant of `∏ i, (X - C (v i))` is the square of the Vandermonde product. -/
theorem signedDiscAux_prod_X_sub_C {R : Type*} [CommRing R] [Nontrivial R] {n : ℕ}
    (v : Fin n → R) :
    signedDiscAux (∏ i : Fin n, (X - C (v i))) =
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (v j - v i)) ^ 2 := by
  set F : R[X] := ∏ i : Fin n, (X - C (v i))
  have hdeg : F.natDegree = n := natDegree_prod_X_sub_C v
  have hres : Polynomial.resultant F (Polynomial.derivative F) F.natDegree
      (Polynomial.derivative F).natDegree =
      ∏ i : Fin n, (Polynomial.derivative F).eval (v i) := by
    have h := Polynomial.resultant_prod_left Finset.univ (fun i : Fin n => X - C (v i))
      (Polynomial.derivative F) (Polynomial.derivative F).natDegree
      (by simp [Polynomial.leadingCoeff_X_sub_C]) le_rfl
    have hF : (∏ i ∈ (Finset.univ : Finset (Fin n)), (X - C (v i))) = F := rfl
    rw [hF] at h
    rw [h]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [Polynomial.natDegree_X_sub_C, Polynomial.resultant_X_sub_C_left, le_rfl]
  unfold signedDiscAux
  by_cases hn : F.natDegree = 0
  · rw [ite_eq_left hn]
    have hn0 : n = 0 := hdeg.symm.trans hn
    subst hn0
    rw [Finset.univ_eq_empty, Finset.prod_empty, one_pow]
  · rw [ite_eq_right hn, hres, hdeg]
    have h2 : ∏ i : Fin n, (Polynomial.derivative F).eval (v i) =
        ∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, (v i - v j) :=
      Finset.prod_congr rfl fun i _ => eval_derivative_prod_X_sub_C v i
    rw [h2, prod_erase_sub v]
    have hsign : (-1 : R) ^ (n * (n - 1) / 2) * (-1 : R) ^ (n * (n - 1) / 2) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]
      simp
    calc (-1 : R) ^ (n * (n - 1) / 2) * ((-1 : R) ^ (n * (n - 1) / 2) *
          (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (v j - v i)) ^ 2)
        = ((-1 : R) ^ (n * (n - 1) / 2) * (-1 : R) ^ (n * (n - 1) / 2)) *
          (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (v j - v i)) ^ 2 := by ring
      _ = (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (v j - v i)) ^ 2 := by rw [hsign, one_mul]

/-! ## 3. The `S ^ 2 - 4 P` formula for a general monic integer polynomial -/

/-- The universal polynomial in the elementary symmetric functions representing
`vanderEven n + vanderOdd n`. -/
noncomputable def symmS (n : ℕ) : MvPolynomial (Fin n) ℤ :=
  Classical.choose (vander_split_symm_poly n)

/-- The universal polynomial in the elementary symmetric functions representing
`vanderEven n * vanderOdd n`. -/
noncomputable def symmP (n : ℕ) : MvPolynomial (Fin n) ℤ :=
  Classical.choose (Classical.choose_spec (vander_split_symm_poly n))

theorem symmS_spec (n : ℕ) :
    (MvPolynomial.esymmAlgHom (Fin n) ℤ n (symmS n)).val = vanderEven n + vanderOdd n :=
  (Classical.choose_spec (Classical.choose_spec (vander_split_symm_poly n))).1

theorem symmP_spec (n : ℕ) :
    (MvPolynomial.esymmAlgHom (Fin n) ℤ n (symmP n)).val = vanderEven n * vanderOdd n :=
  (Classical.choose_spec (Classical.choose_spec (vander_split_symm_poly n))).2.1

theorem vander_split_sq (n : ℕ) :
    (vanderEven n - vanderOdd n) ^ 2 =
      (vanderEven n + vanderOdd n) ^ 2 - 4 * (vanderEven n * vanderOdd n) :=
  (Classical.choose_spec (Classical.choose_spec (vander_split_symm_poly n))).2.2

private theorem exists_fin_of_multiset {α : Type*} {n : ℕ} (s : Multiset α) (hs : s.card = n) :
    ∃ v : Fin n → α, s = Multiset.ofList (List.ofFn v) := by
  obtain ⟨l, hl⟩ := Quotient.exists_rep s
  have hl' : Multiset.ofList l = s := hl
  have hlen : l.length = n := by
    have h1 : (Multiset.ofList l).card = n := by rw [hl']; exact hs
    rwa [Multiset.coe_card] at h1
  obtain rfl : n = l.length := hlen.symm
  exact ⟨l.get, by rw [← hl', List.ofFn_get]⟩

private theorem prod_map_ofFn {α β : Type*} [CommMonoid β] {n : ℕ} (v : Fin n → α) (f : α → β) :
    ((Multiset.ofList (List.ofFn v)).map f).prod = ∏ i : Fin n, f (v i) := by
  rw [Multiset.map_coe, Multiset.prod_coe, List.ofFn_eq_map, List.map_map, ← List.ofFn_eq_map,
    List.prod_ofFn]
  rfl

private theorem natDegree_map_of_monic {R S : Type*} [CommRing R] [CommRing S] [Nontrivial S]
    (φ : R →+* S) {F : R[X]} (hF : F.Monic) : (F.map φ).natDegree = F.natDegree := by
  apply le_antisymm
  · exact Polynomial.natDegree_map_le
  · apply Polynomial.le_natDegree_of_ne_zero
    rw [Polynomial.coeff_map, Polynomial.coeff_natDegree, hF.leadingCoeff, map_one]
    exact one_ne_zero

private theorem map_signedDiscAux {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (hinj : Function.Injective φ) (F : R[X]) :
    φ (signedDiscAux F) = signedDiscAux (F.map φ) := by
  unfold signedDiscAux
  rw [Polynomial.natDegree_map_eq_of_injective hinj F, Polynomial.derivative_map,
    Polynomial.natDegree_map_eq_of_injective hinj (Polynomial.derivative F)]
  by_cases h : F.natDegree = 0
  · rw [ite_eq_left h, ite_eq_left h, map_one]
  · rw [ite_eq_right h, ite_eq_right h, Polynomial.resultant_map_map, map_mul, map_pow, map_neg,
      map_one]

private theorem aeval_aeval {n : ℕ} {R : Type*} [CommRing R] (v : Fin n → R)
    (g : Fin n → MvPolynomial (Fin n) ℤ) (p : MvPolynomial (Fin n) ℤ) :
    MvPolynomial.aeval v (MvPolynomial.aeval g p) =
      MvPolynomial.aeval (fun i => MvPolynomial.aeval v (g i)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X, hp]

private theorem aeval_algebraMap {n : ℕ} {R : Type*} [CommRing R] (w : Fin n → ℤ)
    (p : MvPolynomial (Fin n) ℤ) :
    MvPolynomial.aeval (fun i => algebraMap ℤ R (w i)) p =
      algebraMap ℤ R (MvPolynomial.aeval w p) := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C]; rfl
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X, hp]

private theorem aeval_eq_eval_int {n : ℕ} (w : Fin n → ℤ) (p : MvPolynomial (Fin n) ℤ) :
    MvPolynomial.aeval w p = MvPolynomial.eval w p := rfl

private theorem map_sq_sub_four_mul {R : Type*} [CommRing R] (φ : ℤ →+* R) (a b : ℤ) :
    (φ a) ^ 2 - 4 * (φ b) = φ (a ^ 2 - 4 * b) := by
  rw [map_sub, map_pow, map_mul, map_ofNat]

private theorem aeval_esymm_eq_vieta {R : Type*} [CommRing R] {n : ℕ} (v : Fin n → R)
    (i : Fin n) :
    MvPolynomial.aeval v (MvPolynomial.esymm (Fin n) ℤ ((i : ℕ) + 1)) =
      (-1 : R) ^ ((i : ℕ) + 1) * (∏ j : Fin n, (X - C (v j))).coeff (n - 1 - (i : ℕ)) := by
  rw [MvPolynomial.aeval_esymm_eq_multiset_esymm]
  have hcard : Multiset.card (Finset.univ.val.map v) = n := by simp
  have hk : n - 1 - (i : ℕ) ≤ Multiset.card (Finset.univ.val.map v) := by
    rw [hcard]; omega
  have h := Multiset.prod_X_sub_C_coeff (Finset.univ.val.map v) hk
  rw [hcard] at h
  have hsub : n - (n - 1 - (i : ℕ)) = (i : ℕ) + 1 := by omega
  rw [hsub] at h
  have hprod : ((Finset.univ.val.map v).map (fun t => X - C t)).prod =
      ∏ j : Fin n, (X - C (v j)) := by
    rw [Finset.prod_eq_multiset_prod, Multiset.map_map]
    rfl
  rw [hprod] at h
  have hsign : (-1 : R) ^ ((i : ℕ) + 1) * (-1 : R) ^ ((i : ℕ) + 1) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    simp
  have h2 := congrArg (fun x => (-1 : R) ^ ((i : ℕ) + 1) * x) h
  rw [← mul_assoc, hsign, one_mul] at h2
  exact h2.symm

private theorem aeval_vander_split {R : Type*} [CommRing R] {n : ℕ} (v : Fin n → R)
    (A B : R) (hA : MvPolynomial.aeval v (vanderEven n + vanderOdd n) = A)
    (hB : MvPolynomial.aeval v (vanderEven n * vanderOdd n) = B) :
    (MvPolynomial.aeval v (vanderEven n - vanderOdd n)) ^ 2 = A ^ 2 - 4 * B := by
  rw [← map_pow, vander_split_sq n, map_sub, map_pow, map_mul, map_ofNat, hA, hB]

/-- **Step 2.**  For every monic `F : ℤ[X]`, the signed discriminant is
`S ^ 2 - 4 P` where `S, P` are the universal symmetric polynomials evaluated at the Vieta
vector of `F`. -/
theorem signedDisc_eq_sq_sub_four_mul {F : ℤ[X]} (hF : F.Monic) :
    signedDisc F = (MvPolynomial.eval (vietaVec F) (symmS F.natDegree)) ^ 2 -
      4 * (MvPolynomial.eval (vietaVec F) (symmP F.natDegree)) := by
  set n := F.natDegree
  let FQ : ℚ[X] := F.map (algebraMap ℤ ℚ)
  let L := FQ.SplittingField
  let FL : L[X] := FQ.map (algebraMap ℚ L)
  have hFLsplit : FL.Splits := Polynomial.SplittingField.splits FQ
  have hFLmonic : FL.Monic := (hF.map (algebraMap ℤ ℚ)).map (algebraMap ℚ L)
  have hFLdeg : FL.natDegree = n := by
    rw [natDegree_map_of_monic (algebraMap ℚ L) (hF.map (algebraMap ℤ ℚ)),
        natDegree_map_of_monic (algebraMap ℤ ℚ) hF]
  have hcard : FL.roots.card = n := by
    rw [← hFLsplit.natDegree_eq_card_roots, hFLdeg]
  obtain ⟨v, hv⟩ := exists_fin_of_multiset FL.roots hcard
  have hFLprod : FL = ∏ i : Fin n, (X - C (v i)) := by
    have h1 : FL = (FL.roots.map (fun a => X - C a)).prod := by
      have h2 := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
        hFLsplit.natDegree_eq_card_roots.symm
      rw [hFLmonic.leadingCoeff, map_one, one_mul] at h2
      exact h2.symm
    rw [h1, hv]
    exact prod_map_ofFn v (fun a => X - C a)
  have hcomp : (algebraMap ℚ L).comp (algebraMap ℤ ℚ) = algebraMap ℤ L := RingHom.ext fun _ => rfl
  have hmap : F.map (algebraMap ℤ L) = FL := by
    rw [← hcomp]
    exact (Polynomial.map_map (algebraMap ℤ ℚ) (algebraMap ℚ L) F).symm
  have hinjL : Function.Injective (algebraMap ℤ L) := by
    intro a b h
    have h' : (a : L) = (b : L) := by
      have ha : algebraMap ℤ L a = (a : L) := rfl
      have hb : algebraMap ℤ L b = (b : L) := rfl
      rw [← ha, ← hb]; exact h
    exact Int.cast_injective h'
  have ha : algebraMap ℤ L (signedDisc F) = signedDiscAux FL := by
    unfold signedDisc
    rw [map_signedDiscAux (algebraMap ℤ L) hinjL F, hmap]
  have hb : signedDiscAux FL = (MvPolynomial.aeval v (vanderEven n - vanderOdd n)) ^ 2 := by
    rw [hFLprod, signedDiscAux_prod_X_sub_C v]
    exact congrArg (· ^ 2) (eval_vanderEven_sub_vanderOdd_eq_prod n v).symm
  have hvieta : (fun i : Fin n =>
        MvPolynomial.aeval v (MvPolynomial.esymm (Fin n) ℤ ((i : ℕ) + 1))) =
      (fun i : Fin n => algebraMap ℤ L (vietaVec F i)) := by
    ext i
    have h1 : MvPolynomial.aeval v (MvPolynomial.esymm (Fin n) ℤ ((i : ℕ) + 1)) =
        (-1 : L) ^ ((i : ℕ) + 1) * (∏ j : Fin n, (X - C (v j))).coeff (n - 1 - (i : ℕ)) :=
      aeval_esymm_eq_vieta v i
    have hcoeff : (∏ j : Fin n, (X - C (v j))).coeff (n - 1 - (i : ℕ)) =
        algebraMap ℤ L (F.coeff (n - 1 - (i : ℕ))) := by
      rw [← hFLprod, ← hmap]
      exact Polynomial.coeff_map (algebraMap ℤ L) (n - 1 - (i : ℕ))
    have h3 : (-1 : L) ^ ((i : ℕ) + 1) * algebraMap ℤ L (F.coeff (n - 1 - (i : ℕ))) =
        algebraMap ℤ L (vietaVec F i) := by
      change (-1 : L) ^ ((i : ℕ) + 1) * algebraMap ℤ L (F.coeff (n - 1 - (i : ℕ))) =
        algebraMap ℤ L ((-1 : ℤ) ^ ((i : ℕ) + 1) * F.coeff (n - 1 - (i : ℕ)))
      rw [map_mul, map_pow, map_neg, map_one]
    have h2 : (-1 : L) ^ ((i : ℕ) + 1) * (∏ j : Fin n, (X - C (v j))).coeff (n - 1 - (i : ℕ)) =
        (-1 : L) ^ ((i : ℕ) + 1) * algebraMap ℤ L (F.coeff (n - 1 - (i : ℕ))) := by
      rw [hcoeff]
    exact h1.trans (h2.trans h3)
  have hc : MvPolynomial.aeval v (vanderEven n + vanderOdd n) =
      algebraMap ℤ L (MvPolynomial.eval (vietaVec F) (symmS n)) := by
    have hS : vanderEven n + vanderOdd n =
        MvPolynomial.aeval (fun i : Fin n => MvPolynomial.esymm (Fin n) ℤ ((i : ℕ) + 1))
          (symmS n) := by
      rw [← symmS_spec n, MvPolynomial.esymmAlgHom_apply]
    have hS2 : MvPolynomial.aeval v
        (MvPolynomial.aeval (fun i : Fin n => MvPolynomial.esymm (Fin n) ℤ ((i : ℕ) + 1))
          (symmS n)) =
        MvPolynomial.aeval (fun i : Fin n =>
          MvPolynomial.aeval v (MvPolynomial.esymm (Fin n) ℤ ((i : ℕ) + 1))) (symmS n) :=
      aeval_aeval v _ _
    have hfin : MvPolynomial.aeval (fun i : Fin n => algebraMap ℤ L (vietaVec F i)) (symmS n) =
        algebraMap ℤ L (MvPolynomial.eval (vietaVec F) (symmS n)) := by
      have h := aeval_algebraMap (R := L) (vietaVec F) (symmS n)
      rw [aeval_eq_eval_int] at h
      exact h
    rw [hS, hS2, hvieta]
    exact hfin
  have hd : MvPolynomial.aeval v (vanderEven n * vanderOdd n) =
      algebraMap ℤ L (MvPolynomial.eval (vietaVec F) (symmP n)) := by
    have hP : vanderEven n * vanderOdd n =
        MvPolynomial.aeval (fun i : Fin n => MvPolynomial.esymm (Fin n) ℤ ((i : ℕ) + 1))
          (symmP n) := by
      rw [← symmP_spec n, MvPolynomial.esymmAlgHom_apply]
    have hP2 : MvPolynomial.aeval v
        (MvPolynomial.aeval (fun i : Fin n => MvPolynomial.esymm (Fin n) ℤ ((i : ℕ) + 1))
          (symmP n)) =
        MvPolynomial.aeval (fun i : Fin n =>
          MvPolynomial.aeval v (MvPolynomial.esymm (Fin n) ℤ ((i : ℕ) + 1))) (symmP n) :=
      aeval_aeval v _ _
    have hfin : MvPolynomial.aeval (fun i : Fin n => algebraMap ℤ L (vietaVec F i)) (symmP n) =
        algebraMap ℤ L (MvPolynomial.eval (vietaVec F) (symmP n)) := by
      have h := aeval_algebraMap (R := L) (vietaVec F) (symmP n)
      rw [aeval_eq_eval_int] at h
      exact h
    rw [hP, hP2, hvieta]
    exact hfin
  have hsplit : (MvPolynomial.aeval v (vanderEven n - vanderOdd n)) ^ 2 =
      (algebraMap ℤ L (MvPolynomial.eval (vietaVec F) (symmS n))) ^ 2 -
        4 * (algebraMap ℤ L (MvPolynomial.eval (vietaVec F) (symmP n))) :=
    aeval_vander_split v _ _ hc hd
  apply hinjL
  rw [ha, hb, hsplit, map_sq_sub_four_mul (R := L) (algebraMap ℤ L)]

private theorem signedDisc_eq_sq_sub_four_mul_aux {F : ℤ[X]} (hF : F.Monic) {n : ℕ}
    (hn : F.natDegree = n) :
    signedDisc F = (MvPolynomial.eval (vietaVecAux F n) (symmS n)) ^ 2 -
      4 * (MvPolynomial.eval (vietaVecAux F n) (symmP n)) := by
  subst hn
  exact signedDisc_eq_sq_sub_four_mul hF

/-! ## 4. Universal lift-invariance modulo 8 -/

private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private theorem natDegree_derivative_of_monic {F : ℤ[X]} (hF : F.Monic) (hn : 1 ≤ F.natDegree) :
    (Polynomial.derivative F).natDegree = F.natDegree - 1 := by
  apply le_antisymm (Polynomial.natDegree_derivative_le F)
  apply Polynomial.le_natDegree_of_ne_zero
  rw [Polynomial.coeff_derivative, Nat.sub_add_cancel hn, Polynomial.coeff_natDegree,
    hF.leadingCoeff, one_mul]
  omega

private theorem map_eval_mv {n : ℕ} {R : Type*} [CommRing R] (v : Fin n → ℤ)
    (p : MvPolynomial (Fin n) ℤ) :
    algebraMap ℤ R (MvPolynomial.eval v p) =
      MvPolynomial.aeval (fun i => algebraMap ℤ R (v i)) p := by
  rw [← aeval_eq_eval_int v p]
  exact (aeval_algebraMap (R := R) v p).symm

private theorem signedDiscAux_cast_zmod2 {F : ℤ[X]} (hF : F.Monic) (hn : 1 ≤ F.natDegree) :
    ((signedDiscAux F : ℤ) : ZMod 2) =
      Polynomial.resultant (F.map (Int.castRingHom (ZMod 2)))
        (Polynomial.derivative (F.map (Int.castRingHom (ZMod 2)))) F.natDegree (F.natDegree - 1) := by
  have hdeg : (Polynomial.derivative F).natDegree = F.natDegree - 1 :=
    natDegree_derivative_of_monic hF hn
  have h1 : signedDiscAux F = (-1 : ℤ) ^ (F.natDegree * (F.natDegree - 1) / 2) *
      Polynomial.resultant F (Polynomial.derivative F) F.natDegree (F.natDegree - 1) := by
    unfold signedDiscAux
    rw [ite_eq_right (by intro h; omega : F.natDegree ≠ 0), hdeg]
  have hres : ((Polynomial.resultant F (Polynomial.derivative F) F.natDegree (F.natDegree - 1) : ℤ) :
      ZMod 2) =
      Polynomial.resultant (F.map (Int.castRingHom (ZMod 2)))
        ((Polynomial.derivative F).map (Int.castRingHom (ZMod 2))) F.natDegree (F.natDegree - 1) := by
    change (Int.castRingHom (ZMod 2))
      (Polynomial.resultant F (Polynomial.derivative F) F.natDegree (F.natDegree - 1)) = _
    rw [Polynomial.resultant_map_map]
  rw [h1, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, hres, ← Polynomial.derivative_map]
  have h2 : (-1 : ZMod 2) = 1 := by decide
  rw [h2, one_pow, one_mul]

/-- **Oddness of the signed discriminant.**  If the mod-2 reduction of a monic `F` is
squarefree, then `signedDisc F` is odd. -/
theorem odd_signedDisc_of_squarefree_mod2 {F : ℤ[X]} (hF : F.Monic)
    (hsq : Squarefree (F.map (Int.castRingHom (ZMod 2)))) : Odd (signedDisc F) := by
  by_cases hn0 : F.natDegree = 0
  · have hF1 : F = 1 := Polynomial.eq_one_of_monic_natDegree_zero hF hn0
    unfold signedDisc signedDiscAux
    rw [hF1]
    simp
  · have hn : 1 ≤ F.natDegree := by omega
    let f : (ZMod 2)[X] := F.map (Int.castRingHom (ZMod 2))
    have hcop : IsCoprime f (Polynomial.derivative f) :=
      (PerfectField.separable_iff_squarefree).mpr hsq
    have hne : Polynomial.resultant f (Polynomial.derivative f) ≠ 0 :=
      Polynomial.resultant_ne_zero f (Polynomial.derivative f) hcop
    have hdegf : f.natDegree = F.natDegree := natDegree_map_of_monic _ hF
    have hdle : (Polynomial.derivative f).natDegree ≤ F.natDegree - 1 := by
      have := Polynomial.natDegree_derivative_le f
      omega
    have hne2 : Polynomial.resultant f (Polynomial.derivative f) F.natDegree
        (F.natDegree - 1) ≠ 0 := by
      have hk : F.natDegree - 1 = (Polynomial.derivative f).natDegree +
          (F.natDegree - 1 - (Polynomial.derivative f).natDegree) := by omega
      rw [hk, Polynomial.resultant_add_right_deg _ _ _ _ _ le_rfl]
      have hlc : f.coeff F.natDegree = 1 := by
        rw [← hdegf, Polynomial.coeff_natDegree]
        exact (hF.map (Int.castRingHom (ZMod 2))).leadingCoeff
      rw [hlc, one_pow, one_mul, ← hdegf]
      exact hne
    have hcast : ((signedDisc F : ℤ) : ZMod 2) =
        Polynomial.resultant f (Polynomial.derivative f) F.natDegree (F.natDegree - 1) :=
      signedDiscAux_cast_zmod2 hF hn
    have hone : ((signedDisc F : ℤ) : ZMod 2) = 1 := by
      rw [hcast]
      have h2 : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
      exact h2 _ hne2
    have hmod : signedDisc F ≡ 1 [ZMOD 2] := (ZMod.intCast_eq_intCast_iff _ _ 2).mp hone
    obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hmod
    exact ⟨-k, by omega⟩

/-- **Step 3.**  Universal lift-invariance modulo `8`: two monic integer polynomials of the
same degree with the same squarefree mod-2 reduction have the same signed discriminant
modulo `8`. -/
theorem signedDisc_mod8_lift_invariant {F₁ F₂ : ℤ[X]} (hF₁ : F₁.Monic) (hF₂ : F₂.Monic)
    (hdeg : F₁.natDegree = F₂.natDegree)
    (hmod : F₁.map (Int.castRingHom (ZMod 2)) = F₂.map (Int.castRingHom (ZMod 2)))
    (hsq : Squarefree (F₁.map (Int.castRingHom (ZMod 2)))) :
    (signedDisc F₁ : ZMod 8) = (signedDisc F₂ : ZMod 8) := by
  set n := F₁.natDegree
  have hd1 : signedDisc F₁ = (MvPolynomial.eval (vietaVecAux F₁ n) (symmS n)) ^ 2 -
      4 * (MvPolynomial.eval (vietaVecAux F₁ n) (symmP n)) :=
    signedDisc_eq_sq_sub_four_mul_aux hF₁ rfl
  have hd2 : signedDisc F₂ = (MvPolynomial.eval (vietaVecAux F₂ n) (symmS n)) ^ 2 -
      4 * (MvPolynomial.eval (vietaVecAux F₂ n) (symmP n)) :=
    signedDisc_eq_sq_sub_four_mul_aux hF₂ hdeg.symm
  set S₁ := MvPolynomial.eval (vietaVecAux F₁ n) (symmS n)
  set Q₁ := MvPolynomial.eval (vietaVecAux F₁ n) (symmP n)
  set S₂ := MvPolynomial.eval (vietaVecAux F₂ n) (symmS n)
  set Q₂ := MvPolynomial.eval (vietaVecAux F₂ n) (symmP n)
  have hvv : (fun i : Fin n => algebraMap ℤ (ZMod 2) (vietaVecAux F₁ n i)) =
      (fun i : Fin n => algebraMap ℤ (ZMod 2) (vietaVecAux F₂ n i)) := by
    ext i
    simp only [vietaVecAux, map_mul, map_pow, map_neg, map_one]
    congr 1
    have hc := congrArg (fun G : (ZMod 2)[X] => G.coeff (n - 1 - (i : ℕ))) hmod
    simp only [Polynomial.coeff_map] at hc
    exact hc
  have hS : algebraMap ℤ (ZMod 2) S₁ = algebraMap ℤ (ZMod 2) S₂ := by
    rw [map_eval_mv, map_eval_mv, hvv]
  have hQ : algebraMap ℤ (ZMod 2) Q₁ = algebraMap ℤ (ZMod 2) Q₂ := by
    rw [map_eval_mv, map_eval_mv, hvv]
  have hSmod : S₁ ≡ S₂ [ZMOD 2] := (ZMod.intCast_eq_intCast_iff _ _ 2).mp hS
  have hQmod : Q₁ ≡ Q₂ [ZMOD 2] := (ZMod.intCast_eq_intCast_iff _ _ 2).mp hQ
  have hOdd1 : Odd (signedDisc F₁) := odd_signedDisc_of_squarefree_mod2 hF₁ hsq
  have hS1odd : Odd S₁ := by
    obtain ⟨d, hd⟩ := hOdd1
    have hcast : ((signedDisc F₁ : ℤ) : ZMod 2) = ((S₁ : ℤ) : ZMod 2) ^ 2 := by
      rw [hd1]
      push_cast
      have h4 : (4 : ZMod 2) = 0 := by decide
      rw [h4, zero_mul, sub_zero]
    have h1 : ((signedDisc F₁ : ℤ) : ZMod 2) = 1 := by
      have h2 : (signedDisc F₁ : ℤ) = 2 * d + 1 := hd
      rw [h2]
      push_cast
      have h22 : (2 : ZMod 2) = 0 := by decide
      rw [h22, zero_mul, zero_add]
    have hsq1 : ((S₁ : ℤ) : ZMod 2) ^ 2 = 1 := by rw [← hcast, h1]
    have h3 : ∀ x : ZMod 2, x ^ 2 = 1 → x = 1 := by decide
    have h4 : ((S₁ : ℤ) : ZMod 2) = ((1 : ℤ) : ZMod 2) := by
      rw [h3 _ hsq1]
      decide
    obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp ((ZMod.intCast_eq_intCast_iff _ _ 2).mp h4)
    exact ⟨-k, by omega⟩
  have hS2odd : Odd S₂ := by
    obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hSmod
    obtain ⟨d, hd⟩ := hS1odd
    exact ⟨d + k, by omega⟩
  obtain ⟨a, ha⟩ : ∃ a : ℤ, S₁ - S₂ = 2 * a := by
    obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hSmod
    exact ⟨-k, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ, S₁ + S₂ = 2 * b := by
    obtain ⟨d, hd⟩ := hS1odd
    obtain ⟨e, he⟩ := hS2odd
    exact ⟨d + e + 1, by omega⟩
  obtain ⟨c, hc⟩ : ∃ c : ℤ, a * b = 2 * c := by
    have hab : a + b = S₁ := by omega
    obtain ⟨d, hd⟩ := hS1odd
    rcases Int.even_or_odd a with ⟨u, hu⟩ | ⟨u, hu⟩
    · exact ⟨u * b, by rw [hu]; ring⟩
    · have hb2 : b = 2 * (d - u) := by omega
      exact ⟨(2 * u + 1) * (d - u), by rw [hu, hb2]; ring⟩
  have h8S : (8 : ℤ) ∣ S₁ ^ 2 - S₂ ^ 2 := by
    refine ⟨c, ?_⟩
    calc S₁ ^ 2 - S₂ ^ 2 = (S₁ - S₂) * (S₁ + S₂) := by ring
      _ = (2 * a) * (2 * b) := by rw [ha, hb]
      _ = 4 * (a * b) := by ring
      _ = 4 * (2 * c) := by rw [hc]
      _ = 8 * c := by ring
  have h8Q : (8 : ℤ) ∣ 4 * (Q₁ - Q₂) := by
    obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hQmod
    refine ⟨-k, ?_⟩
    have : Q₁ - Q₂ = -(2 * k) := by omega
    rw [this]
    ring
  have h8 : (8 : ℤ) ∣ signedDisc F₁ - signedDisc F₂ := by
    obtain ⟨u, hu⟩ := h8S
    obtain ⟨v, hv⟩ := h8Q
    refine ⟨u - v, ?_⟩
    rw [hd1, hd2]
    calc (S₁ ^ 2 - 4 * Q₁) - (S₂ ^ 2 - 4 * Q₂)
        = (S₁ ^ 2 - S₂ ^ 2) - 4 * (Q₁ - Q₂) := by ring
      _ = 8 * u - 4 * (Q₁ - Q₂) := by rw [hu]
      _ = 8 * u - 8 * v := by rw [hv]
      _ = 8 * (u - v) := by ring
  obtain ⟨k, hk⟩ := h8
  exact (ZMod.intCast_eq_intCast_iff _ _ 8).mpr (Int.modEq_iff_dvd.mpr ⟨-k, by omega⟩)

/-! ## 5. The irreducible base case via the finite-field Frobenius cycle -/

/-- The Frobenius endomorphism `x ↦ x ^ 2` of a commutative ring in which `2 = 0`. -/
private noncomputable def frob2 (K : Type*) [CommRing K] (h2 : (2 : K) = 0) : K →+* K where
  toFun x := x ^ 2
  map_one' := one_pow 2
  map_mul' x y := by ring
  map_zero' := zero_pow (by decide : 2 ≠ 0)
  map_add' x y := by
    calc (x + y) ^ 2 = x ^ 2 + 2 * (x * y) + y ^ 2 := by ring
      _ = x ^ 2 + y ^ 2 := by rw [h2]; ring

/-- The `j`-th iterate of `frob2`, as a ring homomorphism. -/
private noncomputable def frob2Pow (K : Type*) [CommRing K] (h2 : (2 : K) = 0) :
    ℕ → K →+* K
  | 0 => RingHom.id K
  | j + 1 => (frob2 K h2).comp (frob2Pow K h2 j)

private theorem frob2Pow_apply {K : Type*} [CommRing K] (h2 : (2 : K) = 0) (j : ℕ) (x : K) :
    frob2Pow K h2 j x = x ^ (2 ^ j) := by
  induction j with
  | zero => simp [frob2Pow]
  | succ j ih =>
    simp only [frob2Pow, RingHom.comp_apply, ih]
    change (x ^ (2 ^ j)) ^ 2 = x ^ (2 ^ (j + 1))
    rw [← pow_mul, pow_succ]

private theorem frob2Pow_fixes {K : Type*} [CommRing K] (h2 : (2 : K) = 0) {F : Type*}
    [CommRing F] (ψ : F →+* K) (hψ : ∀ c, frob2 K h2 (ψ c) = ψ c) (j : ℕ) (c : F) :
    frob2Pow K h2 j (ψ c) = ψ c := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [frob2Pow, RingHom.comp_apply, ih, hψ]

private theorem map_aeval_mv {n : ℕ} {K : Type*} [CommRing K] (φ : K →+* K)
    (hφ : ∀ z : ℤ, φ (algebraMap ℤ K z) = algebraMap ℤ K z) (v : Fin n → K)
    (p : MvPolynomial (Fin n) ℤ) :
    φ (MvPolynomial.aeval v p) = MvPolynomial.aeval (fun i => φ (v i)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C, hφ]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X, hp]

private theorem aeval_rename_comp {n : ℕ} {K : Type*} [CommRing K] (v : Fin n → K)
    (τ : Equiv.Perm (Fin n)) (p : MvPolynomial (Fin n) ℤ) :
    MvPolynomial.aeval (fun i => v (τ i)) p = MvPolynomial.aeval v (MvPolynomial.rename τ p) := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.rename_C, MvPolynomial.aeval_C, MvPolynomial.aeval_C]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, MvPolynomial.rename_X, MvPolynomial.aeval_X,
      MvPolynomial.aeval_X, hp]

private theorem sq_cast_zmod8_of_odd {s : ℤ} (hs : Odd s) : (s : ZMod 8) ^ 2 = 1 := by
  obtain ⟨t, ht⟩ := hs
  have h8 : (8 : ZMod 8) = 0 := by decide
  rcases Int.even_or_odd t with ⟨u, hu⟩ | ⟨u, hu⟩
  · have ht' : t = 2 * u := by omega
    rw [ht, ht']
    push_cast
    calc ((2 : ZMod 8) * (2 * (u : ZMod 8)) + 1) ^ 2
        = 8 * (2 * (u : ZMod 8) ^ 2 + (u : ZMod 8)) + 1 := by ring
      _ = 1 := by rw [h8]; ring
  · have ht' : t = 2 * u + 1 := by omega
    rw [ht, ht']
    push_cast
    calc ((2 : ZMod 8) * (2 * (u : ZMod 8) + 1) + 1) ^ 2
        = 8 * (2 * (u : ZMod 8) ^ 2 + 3 * (u : ZMod 8) + 1) + 1 := by ring
      _ = 1 := by rw [h8]; ring

private theorem four_mul_cast_zmod8 (q : ℤ) :
    4 * (q : ZMod 8) = if (q : ZMod 2) = 0 then 0 else 4 := by
  have h8 : (8 : ZMod 8) = 0 := by decide
  have h2z : (2 : ZMod 2) = 0 := by decide
  rcases Int.even_or_odd q with ⟨t, ht⟩ | ⟨t, ht⟩
  · have h0 : (q : ZMod 2) = 0 := by
      have hq : q = 2 * t := by omega
      rw [hq]; push_cast; rw [h2z, zero_mul]
    rw [ite_eq_left h0]
    have hq : q = 2 * t := by omega
    rw [hq]; push_cast
    calc (4 : ZMod 8) * (2 * (t : ZMod 8)) = 8 * (t : ZMod 8) := by ring
      _ = 0 := by rw [h8]; ring
  · have h1 : (q : ZMod 2) = 1 := by
      have hq : q = 2 * t + 1 := by omega
      rw [hq]; push_cast; rw [h2z, zero_mul, zero_add]
    rw [ite_eq_right (by intro h; rw [h] at h1; exact absurd h1 (by decide))]
    have hq : q = 2 * t + 1 := by omega
    rw [hq]; push_cast
    calc (4 : ZMod 8) * (2 * (t : ZMod 8) + 1) = 8 * (t : ZMod 8) + 4 := by ring
      _ = 4 := by rw [h8]; ring

section Frobenius

variable {p : (ZMod 2)[X]}

/-- A `Fintype` structure on `AdjoinRoot p` coming from the power basis. -/
private noncomputable instance instFintypeAdjoinRoot [hp : Fact (Irreducible p)] :
    Fintype (AdjoinRoot p) :=
  Fintype.ofEquiv (Fin p.natDegree → ZMod 2)
    (AdjoinRoot.powerBasis hp.out.ne_zero).basis.equivFun.symm.toEquiv

/-- The cardinality of the field `AdjoinRoot p` for irreducible `p`. -/
private theorem card_adjoinRoot [Fact (Irreducible p)] :
    Fintype.card (AdjoinRoot p) = 2 ^ p.natDegree := by
  have hp : Irreducible p := Fact.out
  rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := AdjoinRoot p), ZMod.card,
    (AdjoinRoot.powerBasis hp.ne_zero).finrank, AdjoinRoot.powerBasis_dim]

private theorem two_eq_zero_adjoinRoot : (2 : AdjoinRoot p) = 0 := by
  have h : (2 : ZMod 2) = 0 := by decide
  have h2 : (2 : AdjoinRoot p) = algebraMap (ZMod 2) (AdjoinRoot p) 2 := by
    rw [map_ofNat]
  rw [h2, h, map_zero]

private theorem frob2_fixes_algebraMap (h2 : (2 : AdjoinRoot p) = 0) (c : ZMod 2) :
    frob2 (AdjoinRoot p) h2 (algebraMap (ZMod 2) (AdjoinRoot p) c) =
      algebraMap (ZMod 2) (AdjoinRoot p) c := by
  change (algebraMap (ZMod 2) (AdjoinRoot p) c) ^ 2 = _
  rw [← map_pow]
  have hc : c ^ 2 = c := by revert c; decide
  rw [hc]

private theorem aeval_root_eq_zero : Polynomial.aeval (AdjoinRoot.root p) p = 0 := by
  rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero]

private theorem frob2Pow_aeval (h2 : (2 : AdjoinRoot p) = 0) (j : ℕ) (x : AdjoinRoot p)
    (q : (ZMod 2)[X]) :
    frob2Pow (AdjoinRoot p) h2 j (Polynomial.aeval x q) =
      Polynomial.aeval (frob2Pow (AdjoinRoot p) h2 j x) q := by
  have hfix : (frob2Pow (AdjoinRoot p) h2 j).comp (algebraMap (ZMod 2) (AdjoinRoot p)) =
      algebraMap (ZMod 2) (AdjoinRoot p) := by
    ext c
    exact frob2Pow_fixes h2 (algebraMap (ZMod 2) (AdjoinRoot p)) (frob2_fixes_algebraMap h2) j c
  change (frob2Pow (AdjoinRoot p) h2 j)
    (Polynomial.eval₂ (algebraMap (ZMod 2) (AdjoinRoot p)) x q) =
    Polynomial.eval₂ (algebraMap (ZMod 2) (AdjoinRoot p)) (frob2Pow (AdjoinRoot p) h2 j x) q
  rw [Polynomial.hom_eval₂, hfix]

private theorem aeval_frob_root (h2 : (2 : AdjoinRoot p) = 0) (j : ℕ) :
    Polynomial.aeval (frob2Pow (AdjoinRoot p) h2 j (AdjoinRoot.root p)) p = 0 := by
  rw [← frob2Pow_aeval h2 j (AdjoinRoot.root p) p, aeval_root_eq_zero, map_zero]

private theorem root_pow_two_pow_ne (hp : Irreducible p) {k : ℕ} (hk0 : 0 < k)
    (hkd : k < p.natDegree) :
    (AdjoinRoot.root p) ^ (2 ^ k) ≠ AdjoinRoot.root p := by
  have : Fact (Irreducible p) := ⟨hp⟩
  let K := AdjoinRoot p
  have h2 : (2 : K) = 0 := two_eq_zero_adjoinRoot
  intro heq
  have hφα : frob2Pow K h2 k (AdjoinRoot.root p) = AdjoinRoot.root p := by
    rw [frob2Pow_apply h2 k (AdjoinRoot.root p), heq]
  have hφid : ∀ x : K, frob2Pow K h2 k x = x := by
    intro x
    obtain ⟨q, hq⟩ := AdjoinRoot.mk_surjective x
    have hx : x = Polynomial.aeval (AdjoinRoot.root p) q := by
      rw [← hq, AdjoinRoot.aeval_eq]
    rw [hx, frob2Pow_aeval h2 k (AdjoinRoot.root p) q, hφα]
  have hall : ∀ x : K, x ^ (2 ^ k) = x := by
    intro x
    rw [← frob2Pow_apply h2 k x, hφid x]
  let q : K[X] := X ^ (2 ^ k) - X
  have hq0 : q ≠ 0 := by
    intro hq
    have hc : q.coeff (2 ^ k) = 0 := by rw [hq]; simp
    have hc1 : q.coeff (2 ^ k) = 1 := by
      have hne : 2 ^ k ≠ 1 := by
        have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) hk0
        omega
      have h1 : (X ^ (2 ^ k) : K[X]).coeff (2 ^ k) = 1 := by
        rw [Polynomial.coeff_X_pow, ite_eq_left rfl]
      have h2' : (X : K[X]).coeff (2 ^ k) = 0 := by
        rw [Polynomial.coeff_X, ite_eq_right (by omega : ¬(1 = 2 ^ k))]
      simp only [q, Polynomial.coeff_sub, h1, h2', sub_zero]
    rw [hc1] at hc
    exact one_ne_zero hc
  have hmem : ∀ x : K, x ∈ q.roots := by
    intro x
    rw [Polynomial.mem_roots hq0, Polynomial.IsRoot.def]
    simp only [q, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X]
    rw [hall x, sub_self]
  have hcard : Fintype.card K ≤ q.roots.card := by
    have hsub : (Finset.univ : Finset K) ⊆ q.roots.toFinset := by
      intro x _
      rw [Multiset.mem_toFinset]
      exact hmem x
    have h1 : Fintype.card K ≤ q.roots.toFinset.card := by
      rw [← Finset.card_univ]
      exact Finset.card_le_card hsub
    have h2' : q.roots.toFinset.card ≤ q.roots.card := Multiset.toFinset_card_le q.roots
    omega
  have hdeg : q.roots.card ≤ 2 ^ k := by
    have h1 := Polynomial.card_roots' q
    have h2' : q.natDegree ≤ 2 ^ k := by
      calc q.natDegree ≤ max (X ^ (2 ^ k) : K[X]).natDegree X.natDegree :=
            Polynomial.natDegree_sub_le _ _
        _ = 2 ^ k := by
            rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_X]
            have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) hk0
            omega
    omega
  have hcardK : Fintype.card K = 2 ^ p.natDegree := card_adjoinRoot
  have hlt : 2 ^ k < 2 ^ p.natDegree := Nat.pow_lt_pow_right (by decide : 1 < 2) hkd
  omega

private theorem root_pow_eq_imp (hp : Irreducible p) {i j : ℕ} (hij : i < j)
    (hjd : j < p.natDegree)
    (h : (AdjoinRoot.root p) ^ (2 ^ i) = (AdjoinRoot.root p) ^ (2 ^ j)) : False := by
  have : Fact (Irreducible p) := ⟨hp⟩
  have hcardK : Fintype.card (AdjoinRoot p) = 2 ^ p.natDegree := card_adjoinRoot
  set k := i + p.natDegree - j
  have hk0 : 0 < k := by omega
  have hkd : k < p.natDegree := by omega
  have h2 : ((AdjoinRoot.root p) ^ (2 ^ i)) ^ (2 ^ (p.natDegree - j)) =
      ((AdjoinRoot.root p) ^ (2 ^ j)) ^ (2 ^ (p.natDegree - j)) := by rw [h]
  rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add] at h2
  have hexp1 : i + (p.natDegree - j) = k := by omega
  have hexp2 : j + (p.natDegree - j) = p.natDegree := by omega
  rw [hexp1, hexp2] at h2
  have hα : (AdjoinRoot.root p) ^ (2 ^ p.natDegree) = AdjoinRoot.root p := by
    rw [← hcardK]; exact FiniteField.pow_card (AdjoinRoot.root p)
  rw [hα] at h2
  exact root_pow_two_pow_ne hp hk0 hkd h2

private theorem injective_roots (hp : Irreducible p) :
    Function.Injective (fun j : Fin p.natDegree => (AdjoinRoot.root p) ^ (2 ^ (j : ℕ))) := by
  intro i j hij
  by_contra hne
  have hval : (i : ℕ) ≠ (j : ℕ) := fun h => hne (Fin.ext h)
  rcases lt_or_gt_of_ne hval with hlt | hgt
  · exact root_pow_eq_imp hp hlt j.isLt hij
  · exact root_pow_eq_imp hp hgt i.isLt hij.symm

/-- The mod-2 irreducible polynomial `p` splits over `AdjoinRoot p` with roots
`α, α ^ 2, …, α ^ (2 ^ (d - 1))`. -/
private theorem map_prod_roots (hp : Irreducible p) (hpm : p.Monic) :
    p.map (algebraMap (ZMod 2) (AdjoinRoot p)) =
      ∏ j : Fin p.natDegree, (X - C ((AdjoinRoot.root p) ^ (2 ^ (j : ℕ)))) := by
  have : Fact (Irreducible p) := ⟨hp⟩
  let K := AdjoinRoot p
  let r : Fin p.natDegree → K := fun j => (AdjoinRoot.root p) ^ (2 ^ (j : ℕ))
  have h2 : (2 : K) = 0 := two_eq_zero_adjoinRoot
  have hr_inj : Function.Injective r := injective_roots hp
  let pK : K[X] := p.map (algebraMap (ZMod 2) K)
  have hpKmonic : pK.Monic := hpm.map (algebraMap (ZMod 2) K)
  have hpKdeg : pK.natDegree = p.natDegree := natDegree_map_of_monic _ hpm
  have hpK0 : pK ≠ 0 := hpKmonic.ne_zero
  have hroot : ∀ j : Fin p.natDegree, r j ∈ pK.roots := by
    intro j
    rw [Polynomial.mem_roots hpK0, Polynomial.IsRoot.def]
    have hev : Polynomial.eval (r j) pK = Polynomial.aeval (r j) p := by
      simp only [pK, Polynomial.eval_map, Polynomial.aeval_def]
    rw [hev]
    have hrj : r j = frob2Pow K h2 (j : ℕ) (AdjoinRoot.root p) := by
      rw [frob2Pow_apply]
    rw [hrj]
    exact aeval_frob_root h2 (j : ℕ)
  have hle : Finset.univ.val.map r ≤ pK.roots := by
    rw [Multiset.le_iff_count]
    intro a
    have hnodup : (Finset.univ.val.map r).Nodup := by
      rw [Multiset.nodup_map_iff_inj_on Finset.univ.nodup]
      intro x _ y _ hxy
      exact hr_inj hxy
    by_cases ha : a ∈ pK.roots
    · have h1 : 1 ≤ pK.roots.count a := Multiset.one_le_count_iff_mem.mpr ha
      have h3 : (Finset.univ.val.map r).count a ≤ 1 :=
        (Multiset.nodup_iff_count_le_one.mp hnodup) a
      omega
    · have h0 : (Finset.univ.val.map r).count a = 0 := by
        rw [Multiset.count_eq_zero]
        intro hm
        obtain ⟨j, _, hj⟩ := Multiset.mem_map.mp hm
        exact ha (hj ▸ hroot j)
      omega
  have hcardle : pK.roots.card ≤ (Finset.univ.val.map r).card := by
    have h1 := Polynomial.card_roots' pK
    have h2' : (Finset.univ.val.map r).card = p.natDegree := by
      rw [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin]
    omega
  have heq : Finset.univ.val.map r = pK.roots := Multiset.eq_of_le_of_card_le hle hcardle
  have hcardroots : pK.roots.card = pK.natDegree := by
    rw [hpKdeg, ← heq, Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin]
  have hprod : pK = (pK.roots.map (fun a => X - C a)).prod := by
    have h3 := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hcardroots
    rw [hpKmonic.leadingCoeff, map_one, one_mul] at h3
    exact h3.symm
  change pK = ∏ j : Fin p.natDegree, (X - C (r j))
  rw [hprod, ← heq, Finset.prod_eq_multiset_prod, Multiset.map_map]
  rfl

private theorem aeval_algebraMap_zmod2 {n : ℕ} {K : Type*} [CommRing K] [Algebra (ZMod 2) K]
    [IsScalarTower ℤ (ZMod 2) K] (w : Fin n → ZMod 2) (p : MvPolynomial (Fin n) ℤ) :
    MvPolynomial.aeval (fun i => algebraMap (ZMod 2) K (w i)) p =
      algebraMap (ZMod 2) K (MvPolynomial.aeval w p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C]
    exact IsScalarTower.algebraMap_apply ℤ (ZMod 2) K a
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X, hp]

end Frobenius

/-! ## 6. The irreducible base case -/

section IrreducibleBase

variable {p : (ZMod 2)[X]}

/-- The Frobenius orbit `α, α ^ 2, α ^ 4, …` of the root of `p` in `AdjoinRoot p`. -/
private noncomputable def frobRoots (p : (ZMod 2)[X]) (d : ℕ) :
    Fin d → AdjoinRoot p := fun j => (AdjoinRoot.root p) ^ (2 ^ (j : ℕ))

private theorem injective_algebraMap_adjoinRoot [Fact (Irreducible p)] :
    Function.Injective (algebraMap (ZMod 2) (AdjoinRoot p)) := by
  have hall : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  intro x y h
  rcases hall x with rfl | rfl <;> rcases hall y with rfl | rfl
  · rfl
  · exfalso
    exact zero_ne_one ((map_zero (algebraMap (ZMod 2) (AdjoinRoot p))).symm.trans
      (h.trans (map_one (algebraMap (ZMod 2) (AdjoinRoot p)))))
  · exfalso
    exact zero_ne_one (((map_one (algebraMap (ZMod 2) (AdjoinRoot p))).symm.trans
      (h.trans (map_zero (algebraMap (ZMod 2) (AdjoinRoot p))))).symm)
  · rfl

private theorem natDegree_pos_of_irreducible (hirr : Irreducible p) : 1 ≤ p.natDegree := by
  by_contra h
  have hd0 : p.natDegree = 0 := by omega
  have hpC : p = C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd0
  have hunit : IsUnit p := by
    rw [hpC]
    refine Polynomial.isUnit_C.mpr (IsUnit.mk0 _ ?_)
    intro hc
    exact hirr.ne_zero (by rw [hpC, hc, map_zero])
  exact hirr.not_isUnit hunit

/-- Frobenius on the orbit is the cyclic shift `i ↦ i + 1` in `Fin d`. -/
private theorem frobRoots_sq [Fact (Irreducible p)] {d : ℕ} [NeZero d] (hd : d = p.natDegree)
    (i : Fin d) : (frobRoots p d i) ^ 2 = frobRoots p d (i + 1) := by
  simp only [frobRoots]
  rw [← pow_mul]
  have hv : ((i + 1 : Fin d) : ℕ) = ((i : ℕ) + 1) % d := by
    rw [Fin.val_add, Fin.val_one']
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  rw [hv]
  by_cases hi : (i : ℕ) + 1 < d
  · rw [Nat.mod_eq_of_lt hi]
    exact congrArg (fun n => (AdjoinRoot.root p) ^ n) (pow_succ 2 (i : ℕ)).symm
  · have hi' : (i : ℕ) + 1 = d := by omega
    rw [hi', Nat.mod_self]
    have hexp : 2 ^ (i : ℕ) * 2 = 2 ^ d := by rw [← pow_succ, hi']
    rw [hexp, pow_zero, pow_one]
    have hcardK : Fintype.card (AdjoinRoot p) = 2 ^ d := by rw [card_adjoinRoot, hd]
    have hα : (AdjoinRoot.root p) ^ (2 ^ d) = AdjoinRoot.root p := by
      rw [← hcardK]; exact FiniteField.pow_card _
    exact hα

/-- The mod-2 signed discriminant of an irreducible polynomial is `1`. -/
private theorem signedDiscAux_irreducible_eq_one (hirr : Irreducible p) (hd1 : 1 ≤ p.natDegree) :
    signedDiscAux p = 1 := by
  have hsq : Squarefree p :=
    (PerfectField.separable_iff_squarefree).mp (PerfectField.separable_of_irreducible hirr)
  unfold signedDiscAux
  rw [ite_eq_right (by omega : p.natDegree ≠ 0)]
  have hcop : IsCoprime p (Polynomial.derivative p) :=
    (PerfectField.separable_iff_squarefree).mpr hsq
  have hne : Polynomial.resultant p (Polynomial.derivative p) p.natDegree
      (Polynomial.derivative p).natDegree ≠ 0 :=
    Polynomial.resultant_ne_zero p (Polynomial.derivative p) hcop
  have h1 : (-1 : ZMod 2) = 1 := by decide
  rw [h1, one_pow, one_mul]
  have h2 : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
  exact h2 _ hne

/-- In `AdjoinRoot p` the sum of the even and odd Vandermonde parts is `1`. -/
private theorem vander_even_add_odd_eq_one (hirr : Irreducible p) (hpm : p.Monic) :
    MvPolynomial.aeval (frobRoots p p.natDegree) (vanderEven p.natDegree) +
      MvPolynomial.aeval (frobRoots p p.natDegree) (vanderOdd p.natDegree) = 1 := by
  have : Fact (Irreducible p) := ⟨hirr⟩
  have h2 : (2 : AdjoinRoot p) = 0 := two_eq_zero_adjoinRoot
  set E := MvPolynomial.aeval (frobRoots p p.natDegree) (vanderEven p.natDegree)
  set O := MvPolynomial.aeval (frobRoots p p.natDegree) (vanderOdd p.natDegree)
  have hneg1 : (-1 : AdjoinRoot p) = 1 := by
    calc (-1 : AdjoinRoot p) = -1 + 2 := by rw [h2]; ring
      _ = 1 := by ring
  have hsub : E - O = E + O := by
    have hy : O + O = 0 := by rw [← two_mul, h2, zero_mul]
    have hneg : -O = O := neg_eq_of_add_eq_zero_left hy
    rw [sub_eq_add_neg, hneg]
  set V := ∏ i : Fin p.natDegree, ∏ j ∈ Finset.Ioi i,
    (frobRoots p p.natDegree j - frobRoots p p.natDegree i)
  have hV : E - O = V := by
    rw [← map_sub]
    exact eval_vanderEven_sub_vanderOdd_eq_prod p.natDegree (frobRoots p p.natDegree)
  have hpK : p.map (algebraMap (ZMod 2) (AdjoinRoot p)) =
      ∏ j : Fin p.natDegree, (X - C (frobRoots p p.natDegree j)) := map_prod_roots hirr hpm
  have hsp : signedDiscAux p = 1 :=
    signedDiscAux_irreducible_eq_one hirr (natDegree_pos_of_irreducible hirr)
  have hV2 : V ^ 2 = 1 := by
    have hva : V ^ 2 =
        signedDiscAux (∏ j : Fin p.natDegree, (X - C (frobRoots p p.natDegree j))) := by
      rw [signedDiscAux_prod_X_sub_C (frobRoots p p.natDegree)]
    rw [hva, ← hpK, ← map_signedDiscAux (algebraMap (ZMod 2) (AdjoinRoot p))
      injective_algebraMap_adjoinRoot p, hsp, map_one]
  have hV1 : V = 1 := by
    have hfac : (V - 1) * (V + 1) = 0 := by
      calc (V - 1) * (V + 1) = V ^ 2 - 1 := by ring
        _ = 0 := by rw [hV2]; ring
    rcases mul_eq_zero.mp hfac with h | h
    · exact sub_eq_zero.mp h
    · have h' : V = -1 := eq_neg_of_add_eq_zero_left h
      rw [h', hneg1]
  rw [← hsub, hV, hV1]

/-- Squaring the even Vandermonde part in `AdjoinRoot p` exchanges it with the odd part exactly
when `p.natDegree` is even. -/
private theorem vander_even_sq [Fact (Irreducible p)] (hd1 : 1 ≤ p.natDegree) :
    MvPolynomial.aeval (frobRoots p p.natDegree) (vanderEven p.natDegree) ^ 2 =
      if p.natDegree % 2 = 0 then
        MvPolynomial.aeval (frobRoots p p.natDegree) (vanderOdd p.natDegree)
      else MvPolynomial.aeval (frobRoots p p.natDegree) (vanderEven p.natDegree) := by
  have : NeZero p.natDegree := ⟨by omega⟩
  have h2 : (2 : AdjoinRoot p) = 0 := two_eq_zero_adjoinRoot
  have hφ : ∀ z : ℤ, frob2 (AdjoinRoot p) h2 (algebraMap ℤ (AdjoinRoot p) z) =
      algebraMap ℤ (AdjoinRoot p) z := by
    intro z
    have hz : algebraMap ℤ (AdjoinRoot p) z =
        algebraMap (ZMod 2) (AdjoinRoot p) ((z : ℤ) : ZMod 2) := by
      rw [map_intCast]; rfl
    rw [hz]
    exact frob2_fixes_algebraMap h2 _
  have hfrE : MvPolynomial.aeval (frobRoots p p.natDegree) (vanderEven p.natDegree) ^ 2 =
      MvPolynomial.aeval (fun i => (frobRoots p p.natDegree i) ^ 2)
        (vanderEven p.natDegree) :=
    map_aeval_mv (frob2 (AdjoinRoot p) h2) hφ (frobRoots p p.natDegree)
      (vanderEven p.natDegree)
  have hfun : (fun i : Fin p.natDegree => (frobRoots p p.natDegree i) ^ 2) =
      (fun i : Fin p.natDegree => frobRoots p p.natDegree (finRotate p.natDegree i)) := by
    ext i
    have hfr : finRotate p.natDegree i = i + 1 := finRotate_apply i
    rw [hfr]
    exact frobRoots_sq rfl i
  have hstep : MvPolynomial.aeval
        (fun i : Fin p.natDegree => (frobRoots p p.natDegree i) ^ 2)
        (vanderEven p.natDegree) =
      MvPolynomial.aeval (frobRoots p p.natDegree)
        (if Equiv.Perm.sign (finRotate p.natDegree) = 1 then vanderEven p.natDegree
          else vanderOdd p.natDegree) :=
    Eq.trans (congrArg (fun f : Fin p.natDegree → AdjoinRoot p =>
        MvPolynomial.aeval f (vanderEven p.natDegree)) hfun)
      (Eq.trans (aeval_rename_comp (frobRoots p p.natDegree) (finRotate p.natDegree)
          (vanderEven p.natDegree))
        (congrArg (MvPolynomial.aeval (frobRoots p p.natDegree))
          (rename_vanderEven p.natDegree (finRotate p.natDegree))))
  rw [hfrE, hstep]
  by_cases hpar : p.natDegree % 2 = 0
  · have hsc : Equiv.Perm.sign (finRotate p.natDegree) = -1 := by
      rw [sign_finRotate]
      obtain ⟨t, ht⟩ : ∃ t, p.natDegree - 1 = 2 * t + 1 := ⟨(p.natDegree - 1) / 2, by omega⟩
      rw [ht]
      simp [pow_add, pow_mul]
    rw [ite_eq_right (by rw [hsc]; decide : Equiv.Perm.sign (finRotate p.natDegree) ≠ 1),
      ite_eq_left hpar]
  · have hsc : Equiv.Perm.sign (finRotate p.natDegree) = 1 := by
      rw [sign_finRotate]
      obtain ⟨t, ht⟩ : ∃ t, p.natDegree - 1 = 2 * t := ⟨(p.natDegree - 1) / 2, by omega⟩
      rw [ht]
      simp [pow_mul]
    rw [ite_eq_left hsc, ite_eq_right hpar]

/-- The product of the two Vandermonde parts in `AdjoinRoot p`. -/
private theorem vander_even_mul_odd [Fact (Irreducible p)] (hirr : Irreducible p) (hpm : p.Monic)
    (hd1 : 1 ≤ p.natDegree) :
    MvPolynomial.aeval (frobRoots p p.natDegree) (vanderEven p.natDegree) *
      MvPolynomial.aeval (frobRoots p p.natDegree) (vanderOdd p.natDegree) =
      if p.natDegree % 2 = 0 then 1 else 0 := by
  have h2 : (2 : AdjoinRoot p) = 0 := two_eq_zero_adjoinRoot
  set E := MvPolynomial.aeval (frobRoots p p.natDegree) (vanderEven p.natDegree)
  set O := MvPolynomial.aeval (frobRoots p p.natDegree) (vanderOdd p.natDegree)
  have hEO : E + O = 1 := vander_even_add_odd_eq_one hirr hpm
  have hE2 : E ^ 2 = if p.natDegree % 2 = 0 then O else E := vander_even_sq hd1
  have hnegE : -E = E := neg_eq_of_add_eq_zero_left (by rw [← two_mul, h2, zero_mul])
  have hO : O = E + 1 := by
    calc O = (E + O) - E := by ring
      _ = 1 - E := by rw [hEO]
      _ = 1 + -E := by rw [sub_eq_add_neg]
      _ = 1 + E := by rw [hnegE]
      _ = E + 1 := by ring
  rw [hO, mul_add, mul_one, ← sq, hE2]
  by_cases hpar : p.natDegree % 2 = 0
  · rw [ite_eq_left hpar, ite_eq_left hpar, add_comm]
    exact hEO
  · rw [ite_eq_right hpar, ite_eq_right hpar, ← two_mul, h2, zero_mul]

/-- The Vandermonde product in `AdjoinRoot p` is the mod-2 value of the universal polynomial
`P_d` evaluated at the Vieta vector of an integer lift of `p`. -/
private theorem vander_mul_odd_eq_vieta [Fact (Irreducible p)] (hirr : Irreducible p)
    (hpm : p.Monic) {P : ℤ[X]} (hPmap : P.map (Int.castRingHom (ZMod 2)) = p) :
    MvPolynomial.aeval (frobRoots p p.natDegree)
        (vanderEven p.natDegree * vanderOdd p.natDegree) =
      algebraMap (ZMod 2) (AdjoinRoot p)
        (MvPolynomial.aeval
          (fun i : Fin p.natDegree =>
            ((vietaVecAux P p.natDegree i : ℤ) : ZMod 2)) (symmP p.natDegree)) := by
  have hpK : p.map (algebraMap (ZMod 2) (AdjoinRoot p)) =
      ∏ j : Fin p.natDegree, (X - C (frobRoots p p.natDegree j)) := map_prod_roots hirr hpm
  have hP1 : vanderEven p.natDegree * vanderOdd p.natDegree =
      MvPolynomial.aeval
        (fun i : Fin p.natDegree => MvPolynomial.esymm (Fin p.natDegree) ℤ ((i : ℕ) + 1))
        (symmP p.natDegree) := by
    rw [← symmP_spec p.natDegree, MvPolynomial.esymmAlgHom_apply]
  have hstep : MvPolynomial.aeval (frobRoots p p.natDegree)
        (vanderEven p.natDegree * vanderOdd p.natDegree) =
      MvPolynomial.aeval
        (fun i : Fin p.natDegree => MvPolynomial.aeval (frobRoots p p.natDegree)
          (MvPolynomial.esymm (Fin p.natDegree) ℤ ((i : ℕ) + 1)))
        (symmP p.natDegree) :=
    Eq.trans (congrArg (MvPolynomial.aeval (frobRoots p p.natDegree)) hP1) (aeval_aeval _ _ _)
  have hvieta : (fun i : Fin p.natDegree => MvPolynomial.aeval (frobRoots p p.natDegree)
        (MvPolynomial.esymm (Fin p.natDegree) ℤ ((i : ℕ) + 1))) =
      (fun i : Fin p.natDegree =>
        algebraMap (ZMod 2) (AdjoinRoot p) ((vietaVecAux P p.natDegree i : ℤ) : ZMod 2)) := by
    ext i
    have h1 : MvPolynomial.aeval (frobRoots p p.natDegree)
        (MvPolynomial.esymm (Fin p.natDegree) ℤ ((i : ℕ) + 1)) =
        (-1 : AdjoinRoot p) ^ ((i : ℕ) + 1) *
          (∏ j : Fin p.natDegree, (X - C (frobRoots p p.natDegree j))).coeff
            (p.natDegree - 1 - (i : ℕ)) :=
      aeval_esymm_eq_vieta (frobRoots p p.natDegree) i
    have h2 : (∏ j : Fin p.natDegree, (X - C (frobRoots p p.natDegree j))).coeff
          (p.natDegree - 1 - (i : ℕ)) =
        algebraMap (ZMod 2) (AdjoinRoot p) (p.coeff (p.natDegree - 1 - (i : ℕ))) :=
      (congrArg (fun q : (AdjoinRoot p)[X] => q.coeff (p.natDegree - 1 - (i : ℕ))) hpK).symm.trans
        (Polynomial.coeff_map (algebraMap (ZMod 2) (AdjoinRoot p)) (p.natDegree - 1 - (i : ℕ)))
    have h3 : (-1 : AdjoinRoot p) ^ ((i : ℕ) + 1) *
          algebraMap (ZMod 2) (AdjoinRoot p) (p.coeff (p.natDegree - 1 - (i : ℕ))) =
        algebraMap (ZMod 2) (AdjoinRoot p)
          ((-1 : ZMod 2) ^ ((i : ℕ) + 1) * p.coeff (p.natDegree - 1 - (i : ℕ))) := by
      rw [map_mul, map_pow, map_neg, map_one]
    have hcoef : p.coeff (p.natDegree - 1 - (i : ℕ)) =
        ((P.coeff (p.natDegree - 1 - (i : ℕ)) : ℤ) : ZMod 2) :=
      (congrArg (fun q : (ZMod 2)[X] => q.coeff (p.natDegree - 1 - (i : ℕ))) hPmap).symm.trans
        (Polynomial.coeff_map (Int.castRingHom (ZMod 2)) (p.natDegree - 1 - (i : ℕ)))
    have h2' : (-1 : AdjoinRoot p) ^ ((i : ℕ) + 1) *
          (∏ j : Fin p.natDegree, (X - C (frobRoots p p.natDegree j))).coeff
            (p.natDegree - 1 - (i : ℕ)) =
        (-1 : AdjoinRoot p) ^ ((i : ℕ) + 1) *
          algebraMap (ZMod 2) (AdjoinRoot p) (p.coeff (p.natDegree - 1 - (i : ℕ))) :=
      congrArg (fun x => (-1 : AdjoinRoot p) ^ ((i : ℕ) + 1) * x) h2
    have h4 : algebraMap (ZMod 2) (AdjoinRoot p)
          ((-1 : ZMod 2) ^ ((i : ℕ) + 1) * p.coeff (p.natDegree - 1 - (i : ℕ))) =
        algebraMap (ZMod 2) (AdjoinRoot p) ((vietaVecAux P p.natDegree i : ℤ) : ZMod 2) := by
      congr 1
      unfold vietaVecAux
      rw [hcoef]
      push_cast
      rfl
    exact h1.trans (h2'.trans (h3.trans h4))
  rw [hstep, hvieta]
  exact aeval_algebraMap_zmod2 _ _

end IrreducibleBase

/-- **Step 4.**  The irreducible base case of the Stickelberger--Swan--Dalén theorem: for a monic
`P : ℤ[X]` whose mod-2 reduction is irreducible of degree `d`, the signed discriminant is
`5` modulo `8` when `d` is even and `1` modulo `8` when `d` is odd. -/
theorem stickelberger_irreducible_mod8 {P : ℤ[X]} (hP : P.Monic)
    (hirr : Irreducible (P.map (Int.castRingHom (ZMod 2)))) :
    (signedDisc P : ZMod 8) =
      if (P.map (Int.castRingHom (ZMod 2))).natDegree % 2 = 0 then 5 else 1 := by
  let p : (ZMod 2)[X] := P.map (Int.castRingHom (ZMod 2))
  change (signedDisc P : ZMod 8) = if p.natDegree % 2 = 0 then 5 else 1
  have hpm : p.Monic := hP.map (Int.castRingHom (ZMod 2))
  have hdP : p.natDegree = P.natDegree := natDegree_map_of_monic _ hP
  have hd1 : 1 ≤ p.natDegree := natDegree_pos_of_irreducible hirr
  have : Fact (Irreducible p) := ⟨hirr⟩
  have hsq : Squarefree p :=
    (PerfectField.separable_iff_squarefree).mp (PerfectField.separable_of_irreducible hirr)
  have hOddP : Odd (signedDisc P) := odd_signedDisc_of_squarefree_mod2 hP hsq
  have hsd2 : ((signedDisc P : ℤ) : ZMod 2) = 1 := by
    obtain ⟨t, ht⟩ := hOddP
    rw [ht]; push_cast
    have h22 : (2 : ZMod 2) = 0 := by decide
    rw [h22, zero_mul, zero_add]
  let S : ℤ := MvPolynomial.eval (vietaVecAux P p.natDegree) (symmS p.natDegree)
  let Q : ℤ := MvPolynomial.eval (vietaVecAux P p.natDegree) (symmP p.natDegree)
  have hvieta : MvPolynomial.aeval (frobRoots p p.natDegree)
        (vanderEven p.natDegree * vanderOdd p.natDegree) =
      algebraMap (ZMod 2) (AdjoinRoot p) ((Q : ℤ) : ZMod 2) := by
    rw [vander_mul_odd_eq_vieta hirr hpm rfl]
    exact congrArg (algebraMap (ZMod 2) (AdjoinRoot p))
      (map_eval_mv (R := ZMod 2) (vietaVecAux P p.natDegree) (symmP p.natDegree)).symm
  have hmul : algebraMap (ZMod 2) (AdjoinRoot p) ((Q : ℤ) : ZMod 2) =
      algebraMap (ZMod 2) (AdjoinRoot p) (if p.natDegree % 2 = 0 then 1 else 0) := by
    rw [← hvieta, map_mul, vander_even_mul_odd hirr hpm hd1]
    by_cases hpar : p.natDegree % 2 = 0
    · rw [ite_eq_left hpar, ite_eq_left hpar, map_one]
    · rw [ite_eq_right hpar, ite_eq_right hpar, map_zero]
  have hQ2 : ((Q : ℤ) : ZMod 2) = if p.natDegree % 2 = 0 then 1 else 0 :=
    injective_algebraMap_adjoinRoot hmul
  have hSP : signedDisc P = S ^ 2 - 4 * Q :=
    signedDisc_eq_sq_sub_four_mul_aux hP hdP.symm
  have hSodd : Odd S := by
    have hcast : ((signedDisc P : ℤ) : ZMod 2) = ((S : ℤ) : ZMod 2) ^ 2 := by
      rw [hSP]
      push_cast
      have h4 : (4 : ZMod 2) = 0 := by decide
      rw [h4, zero_mul, sub_zero]
    have hsq1 : ((S : ℤ) : ZMod 2) ^ 2 = 1 := by rw [← hcast, hsd2]
    have h3 : ∀ x : ZMod 2, x ^ 2 = 1 → x = 1 := by decide
    have h4 : ((S : ℤ) : ZMod 2) = ((1 : ℤ) : ZMod 2) := by
      rw [h3 _ hsq1]
      decide
    obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp ((ZMod.intCast_eq_intCast_iff _ _ 2).mp h4)
    exact ⟨-k, by omega⟩
  have hfin : (signedDisc P : ZMod 8) = 1 - 4 * (Q : ZMod 8) := by
    rw [hSP]
    push_cast
    rw [sq_cast_zmod8_of_odd hSodd]
  rw [hfin, four_mul_cast_zmod8 Q, hQ2]
  by_cases hpar : p.natDegree % 2 = 0
  · rw [ite_eq_left hpar, ite_eq_left hpar]
    decide
  · rw [ite_eq_right hpar, ite_eq_right hpar]
    decide

/-! ## 7. Multiplicativity of the signed discriminant -/

private theorem two_mul_div_two_pred (m : ℕ) : 2 * (m * (m - 1) / 2) = m * (m - 1) :=
  Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self m)

private theorem natDegree_expand {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) :
    (n₁ + n₂) * (n₁ + n₂ - 1) / 2 = n₁ * (n₁ - 1) / 2 + n₂ * (n₂ - 1) / 2 + n₁ * n₂ := by
  obtain ⟨a, rfl⟩ : ∃ a, n₁ = a + 1 := ⟨n₁ - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, n₂ = b + 1 := ⟨n₂ - 1, by omega⟩
  have e1 : a + 1 + (b + 1) - 1 = a + b + 1 := by omega
  have e2 : a + 1 - 1 = a := by omega
  have e3 : b + 1 - 1 = b := by omega
  set M := (a + 1 + (b + 1)) * (a + 1 + (b + 1) - 1)
  set M₁ := (a + 1) * (a + 1 - 1)
  set M₂ := (b + 1) * (b + 1 - 1)
  set P := (a + 1) * (b + 1)
  have hA : 2 * (M / 2) = M := two_mul_div_two_pred _
  have hB : 2 * (M₁ / 2) = M₁ := two_mul_div_two_pred _
  have hC : 2 * (M₂ / 2) = M₂ := two_mul_div_two_pred _
  have hD : M = M₁ + M₂ + 2 * P := by
    simp only [M, M₁, M₂, P, e1, e2, e3]
    ring
  omega

/-- Multiplicativity of the signed discriminant, with the squared resultant as correction term. -/
private theorem signedDiscAux_mul {F₁ F₂ : ℤ[X]} (h₁ : F₁.Monic) (h₂ : F₂.Monic)
    (hn₁ : 1 ≤ F₁.natDegree) (hn₂ : 1 ≤ F₂.natDegree) :
    signedDiscAux (F₁ * F₂) = signedDiscAux F₁ * signedDiscAux F₂ *
      (Polynomial.resultant F₁ F₂) ^ 2 := by
  set n₁ := F₁.natDegree
  set n₂ := F₂.natDegree
  set N := n₁ + n₂
  have hN : (F₁ * F₂).natDegree = N := h₁.natDegree_mul h₂
  have hd₁ : (Polynomial.derivative F₁).natDegree = n₁ - 1 :=
    natDegree_derivative_of_monic h₁ hn₁
  have hd₂ : (Polynomial.derivative F₂).natDegree = n₂ - 1 :=
    natDegree_derivative_of_monic h₂ hn₂
  have hdN : (Polynomial.derivative (F₁ * F₂)).natDegree ≤ N - 1 := by
    rw [Polynomial.derivative_mul]
    have hA : (Polynomial.derivative F₁ * F₂).natDegree ≤ N - 1 := by
      have := Polynomial.natDegree_mul_le (p := Polynomial.derivative F₁) (q := F₂)
      omega
    have hB : (F₁ * Polynomial.derivative F₂).natDegree ≤ N - 1 := by
      have := Polynomial.natDegree_mul_le (p := F₁) (q := Polynomial.derivative F₂)
      omega
    have := Polynomial.natDegree_add_le (Polynomial.derivative F₁ * F₂)
      (F₁ * Polynomial.derivative F₂)
    omega
  have hresN : Polynomial.resultant (F₁ * F₂) (Polynomial.derivative (F₁ * F₂)) N
      (Polynomial.derivative (F₁ * F₂)).natDegree =
      Polynomial.resultant (F₁ * F₂) (Polynomial.derivative (F₁ * F₂)) N (N - 1) := by
    symm
    have hk : N - 1 = (Polynomial.derivative (F₁ * F₂)).natDegree +
        (N - 1 - (Polynomial.derivative (F₁ * F₂)).natDegree) := by omega
    rw [hk, Polynomial.resultant_add_right_deg (F₁ * F₂) (Polynomial.derivative (F₁ * F₂)) N
      ((Polynomial.derivative (F₁ * F₂)).natDegree)
      (N - 1 - (Polynomial.derivative (F₁ * F₂)).natDegree) le_rfl]
    have hmon : (F₁ * F₂).coeff N = 1 := by
      rw [← hN, Polynomial.coeff_natDegree, (h₁.mul h₂).leadingCoeff]
    rw [hmon, one_pow, one_mul]
  have hsd₁ : signedDiscAux F₁ = (-1 : ℤ) ^ (n₁ * (n₁ - 1) / 2) *
      Polynomial.resultant F₁ (Polynomial.derivative F₁) n₁ (n₁ - 1) := by
    unfold signedDiscAux
    rw [ite_eq_right (by omega : n₁ ≠ 0), hd₁]
  have hsd₂ : signedDiscAux F₂ = (-1 : ℤ) ^ (n₂ * (n₂ - 1) / 2) *
      Polynomial.resultant F₂ (Polynomial.derivative F₂) n₂ (n₂ - 1) := by
    unfold signedDiscAux
    rw [ite_eq_right (by omega : n₂ ≠ 0), hd₂]
  have hsdN : signedDiscAux (F₁ * F₂) = (-1 : ℤ) ^ (N * (N - 1) / 2) *
      Polynomial.resultant (F₁ * F₂) (Polynomial.derivative (F₁ * F₂)) N (N - 1) := by
    unfold signedDiscAux
    rw [ite_eq_right (by omega : (F₁ * F₂).natDegree ≠ 0), hN, hresN]
  have hR1 : Polynomial.resultant (F₁ * F₂) (Polynomial.derivative (F₁ * F₂)) N (N - 1) =
      Polynomial.resultant F₁ (Polynomial.derivative (F₁ * F₂)) n₁ (N - 1) *
        Polynomial.resultant F₂ (Polynomial.derivative (F₁ * F₂)) n₂ (N - 1) :=
    Polynomial.resultant_mul_left F₁ F₂ (Polynomial.derivative (F₁ * F₂)) (N - 1) hdN
  have hR2 : Polynomial.resultant F₁ (Polynomial.derivative (F₁ * F₂)) n₁ (N - 1) =
      Polynomial.resultant F₁ (Polynomial.derivative F₁ * F₂) n₁ (N - 1) := by
    have hder : Polynomial.derivative (F₁ * F₂) =
        Polynomial.derivative F₁ * F₂ + F₁ * Polynomial.derivative F₂ :=
      Polynomial.derivative_mul
    rw [hder]
    exact Polynomial.resultant_add_mul_right F₁ (Polynomial.derivative F₁ * F₂)
      (Polynomial.derivative F₂) n₁ (N - 1) (by omega) le_rfl
  have hR3 : Polynomial.resultant F₁ (Polynomial.derivative F₁ * F₂) n₁ (N - 1) =
      Polynomial.resultant F₁ (Polynomial.derivative F₁) n₁ (n₁ - 1) *
        Polynomial.resultant F₁ F₂ n₁ n₂ := by
    have h := Polynomial.resultant_mul_right F₁ (Polynomial.derivative F₁) F₂ n₁ le_rfl
    have hdeg : (Polynomial.derivative F₁).natDegree + F₂.natDegree = N - 1 := by omega
    rw [hdeg, hd₁] at h
    exact h
  have hR4 : Polynomial.resultant F₂ (Polynomial.derivative (F₁ * F₂)) n₂ (N - 1) =
      Polynomial.resultant F₂ (F₁ * Polynomial.derivative F₂) n₂ (N - 1) := by
    have hder : Polynomial.derivative (F₁ * F₂) =
        Polynomial.derivative F₁ * F₂ + F₁ * Polynomial.derivative F₂ :=
      Polynomial.derivative_mul
    rw [hder, add_comm, mul_comm (Polynomial.derivative F₁) F₂]
    exact Polynomial.resultant_add_mul_right F₂ (F₁ * Polynomial.derivative F₂)
      (Polynomial.derivative F₁) n₂ (N - 1) (by omega) le_rfl
  have hR5 : Polynomial.resultant F₂ (F₁ * Polynomial.derivative F₂) n₂ (N - 1) =
      Polynomial.resultant F₂ F₁ n₂ n₁ *
        Polynomial.resultant F₂ (Polynomial.derivative F₂) n₂ (n₂ - 1) := by
    have h := Polynomial.resultant_mul_right F₂ F₁ (Polynomial.derivative F₂) n₂ le_rfl
    have hdeg : F₁.natDegree + (Polynomial.derivative F₂).natDegree = N - 1 := by omega
    rw [hdeg, hd₂] at h
    exact h
  have hcomm : Polynomial.resultant F₂ F₁ n₂ n₁ =
      (-1 : ℤ) ^ (n₂ * n₁) * Polynomial.resultant F₁ F₂ n₁ n₂ :=
    Polynomial.resultant_comm F₂ F₁ n₂ n₁
  have hexp : N * (N - 1) / 2 = n₁ * (n₁ - 1) / 2 + n₂ * (n₂ - 1) / 2 + n₁ * n₂ :=
    natDegree_expand hn₁ hn₂
  have halg : ∀ (a b c : ℕ) (A B D : ℤ), (-1 : ℤ) ^ a * (-1 : ℤ) ^ b * (-1 : ℤ) ^ c *
      (A * B * ((-1 : ℤ) ^ c * B * D)) =
      ((-1 : ℤ) ^ a * A) * ((-1 : ℤ) ^ b * D) * B ^ 2 := by
    intro a b c A B D
    have hsign : (-1 : ℤ) ^ c * (-1 : ℤ) ^ c = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; simp
    calc (-1 : ℤ) ^ a * (-1 : ℤ) ^ b * (-1 : ℤ) ^ c * (A * B * ((-1 : ℤ) ^ c * B * D))
        = (-1 : ℤ) ^ a * (-1 : ℤ) ^ b * ((-1 : ℤ) ^ c * (-1 : ℤ) ^ c) * (A * B * B * D) := by
          ring
      _ = (-1 : ℤ) ^ a * (-1 : ℤ) ^ b * 1 * (A * B * B * D) := by rw [hsign]
      _ = ((-1 : ℤ) ^ a * A) * ((-1 : ℤ) ^ b * D) * B ^ 2 := by ring
  calc signedDiscAux (F₁ * F₂)
      = (-1 : ℤ) ^ (N * (N - 1) / 2) *
          ((Polynomial.resultant F₁ (Polynomial.derivative F₁) n₁ (n₁ - 1) *
            Polynomial.resultant F₁ F₂ n₁ n₂) *
           ((-1 : ℤ) ^ (n₂ * n₁) * Polynomial.resultant F₁ F₂ n₁ n₂ *
            Polynomial.resultant F₂ (Polynomial.derivative F₂) n₂ (n₂ - 1))) := by
        rw [hsdN, hR1, hR2, hR3, hR4, hR5, hcomm]
    _ = ((-1 : ℤ) ^ (n₁ * (n₁ - 1) / 2) *
          Polynomial.resultant F₁ (Polynomial.derivative F₁) n₁ (n₁ - 1)) *
        ((-1 : ℤ) ^ (n₂ * (n₂ - 1) / 2) *
          Polynomial.resultant F₂ (Polynomial.derivative F₂) n₂ (n₂ - 1)) *
        (Polynomial.resultant F₁ F₂ n₁ n₂) ^ 2 := by
        rw [mul_comm n₂ n₁, hexp, pow_add, pow_add]
        exact halg _ _ _ _ _ _
    _ = signedDiscAux F₁ * signedDiscAux F₂ * (Polynomial.resultant F₁ F₂) ^ 2 := by
        rw [hsd₁, hsd₂]

/-! ## 8. The full Stickelberger--Swan--Dalén theorem -/

private theorem eq_one_of_isUnit_zmod2_poly {c : (ZMod 2)[X]} (h : IsUnit c) : c = 1 := by
  obtain ⟨d, hd⟩ := h
  have h1 : c * (↑(d⁻¹ : (ZMod 2)[X]ˣ)) = 1 := by
    rw [← hd]; simp
  have hdeg : c.natDegree = 0 := by
    have hc0 : c ≠ 0 := fun h => by rw [h, zero_mul] at h1; exact zero_ne_one h1
    have hd0 : ((↑(d⁻¹ : (ZMod 2)[X]ˣ) : (ZMod 2)[X])) ≠ 0 := by
      intro h
      rw [h, mul_zero] at h1
      exact zero_ne_one h1
    have h2 := Polynomial.natDegree_mul hc0 hd0
    rw [h1] at h2
    have h0 : (1 : (ZMod 2)[X]).natDegree = 0 := by simp
    rw [h0] at h2
    omega
  have hc : c = C (c.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg
  have hne : c.coeff 0 ≠ 0 := by
    intro h0
    have hcz : c = 0 := by rw [hc, h0, map_zero]
    rw [hcz, zero_mul] at h1
    exact zero_ne_one h1
  have h2 : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
  rw [hc, h2 _ hne, map_one]

private theorem monic_of_irreducible_zmod2 {P : (ZMod 2)[X]} (h : Irreducible P) : P.Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff]
  have hne : P.leadingCoeff ≠ 0 := by
    intro hc
    exact h.ne_zero (Polynomial.leadingCoeff_eq_zero.mp hc)
  have h2 : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
  exact h2 _ hne

private theorem isCoprime_of_ne_irreducible {P Q : (ZMod 2)[X]} (hP : Irreducible P)
    (hQ : Irreducible Q) (hne : P ≠ Q) : IsCoprime P Q := by
  rw [hP.coprime_iff_not_dvd]
  rintro ⟨c, hc⟩
  rcases hQ.isUnit_or_isUnit hc with hu | hu
  · exact hP.not_isUnit hu
  · rw [eq_one_of_isUnit_zmod2_poly hu, mul_one] at hc
    exact hne hc.symm

private theorem natCast_zmod2_eq_zero_iff (m : ℕ) : ((m : ZMod 2) = 0) ↔ m % 2 = 0 := by
  rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h1 : ((k + k : ℕ) : ZMod 2) = 0 := by
      have hk : k + k = 2 * k := by omega
      rw [hk, Nat.cast_mul, Nat.cast_ofNat]
      have h20 : (2 : ZMod 2) = 0 := by decide
      rw [h20, zero_mul]
    have h2 : (k + k) % 2 = 0 := by omega
    exact ⟨fun _ => h2, fun _ => h1⟩
  · have h1 : ((2 * k + 1 : ℕ) : ZMod 2) ≠ 0 := by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      have h20 : (2 : ZMod 2) = 0 := by decide
      rw [h20, zero_mul, zero_add]
      decide
    have h2 : (2 * k + 1) % 2 ≠ 0 := by omega
    exact ⟨fun h => absurd h h1, fun h => absurd h h2⟩

/-- The canonical monic integer lift of a polynomial over `ZMod 2`. -/
private noncomputable def liftZMod2 (p : (ZMod 2)[X]) : ℤ[X] :=
  ∑ k ∈ Finset.range (p.natDegree + 1), C ((p.coeff k).val : ℤ) * X ^ k

private theorem liftZMod2_coeff (p : (ZMod 2)[X]) (k : ℕ) :
    (liftZMod2 p).coeff k = ((p.coeff k).val : ℤ) := by
  unfold liftZMod2
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  by_cases hk : k ≤ p.natDegree
  · rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk
      rw [ite_eq_right (by omega : ¬(k = j)), mul_zero]
    · intro h
      exact absurd (Finset.mem_range.mpr (by omega)) h
  · have h0 : p.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [h0]
    simp only [ZMod.val_zero, Nat.cast_zero]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [ite_eq_right (by omega : ¬(k = j)), mul_zero]

private theorem liftZMod2_map (p : (ZMod 2)[X]) :
    (liftZMod2 p).map (Int.castRingHom (ZMod 2)) = p := by
  ext k
  rw [Polynomial.coeff_map, liftZMod2_coeff]
  change (((p.coeff k).val : ℤ) : ZMod 2) = p.coeff k
  exact ZMod.natCast_zmod_val (p.coeff k)

private theorem liftZMod2_natDegree_le (p : (ZMod 2)[X]) :
    (liftZMod2 p).natDegree ≤ p.natDegree := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [liftZMod2_coeff]
  have h0 : p.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt hk
  rw [h0]
  simp

private theorem liftZMod2_natDegree (p : (ZMod 2)[X]) (hpm : p.Monic) :
    (liftZMod2 p).natDegree = p.natDegree := by
  apply le_antisymm (liftZMod2_natDegree_le p)
  apply Polynomial.le_natDegree_of_ne_zero
  rw [liftZMod2_coeff, Polynomial.coeff_natDegree, hpm.leadingCoeff]
  decide

private theorem liftZMod2_monic (p : (ZMod 2)[X]) (hpm : p.Monic) : (liftZMod2 p).Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, liftZMod2_coeff,
    liftZMod2_natDegree p hpm, Polynomial.coeff_natDegree, hpm.leadingCoeff]
  decide

/-- Multiplicativity of the signed discriminant modulo `8` for mod-2-coprime factors. -/
private theorem signedDisc_mul_mod8 {F₁ F₂ : ℤ[X]} (h₁ : F₁.Monic) (h₂ : F₂.Monic)
    (hn₁ : 1 ≤ F₁.natDegree) (hn₂ : 1 ≤ F₂.natDegree)
    (hcop : IsCoprime (F₁.map (Int.castRingHom (ZMod 2)))
      (F₂.map (Int.castRingHom (ZMod 2)))) :
    (signedDisc (F₁ * F₂) : ZMod 8) = (signedDisc F₁ : ZMod 8) * (signedDisc F₂ : ZMod 8) := by
  have hmul := signedDiscAux_mul h₁ h₂ hn₁ hn₂
  unfold signedDisc
  rw [hmul]
  push_cast
  have hR : ((Polynomial.resultant F₁ F₂ : ℤ) : ZMod 8) ^ 2 = 1 := by
    apply sq_cast_zmod8_of_odd
    have hmap : ((Polynomial.resultant F₁ F₂ : ℤ) : ZMod 2) =
        Polynomial.resultant (F₁.map (Int.castRingHom (ZMod 2)))
          (F₂.map (Int.castRingHom (ZMod 2))) := by
      have hd1 : (F₁.map (Int.castRingHom (ZMod 2))).natDegree = F₁.natDegree :=
        natDegree_map_of_monic _ h₁
      have hd2 : (F₂.map (Int.castRingHom (ZMod 2))).natDegree = F₂.natDegree :=
        natDegree_map_of_monic _ h₂
      have h := Polynomial.resultant_map_map F₁ F₂ F₁.natDegree F₂.natDegree
        (Int.castRingHom (ZMod 2))
      rw [hd1, hd2]
      exact h.symm
    have hne : Polynomial.resultant (F₁.map (Int.castRingHom (ZMod 2)))
        (F₂.map (Int.castRingHom (ZMod 2))) ≠ 0 :=
      Polynomial.resultant_ne_zero _ _ hcop
    have h1 : ((Polynomial.resultant F₁ F₂ : ℤ) : ZMod 2) = 1 := by
      rw [hmap]
      have h2 : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
      exact h2 _ hne
    have h3 : ((Polynomial.resultant F₁ F₂ : ℤ) : ZMod 2) = ((1 : ℤ) : ZMod 2) := by
      rw [h1]; decide
    obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp ((ZMod.intCast_eq_intCast_iff _ _ 2).mp h3)
    exact ⟨-k, by omega⟩
  rw [hR, mul_one]

/-- Multiplicativity of the signed discriminant modulo `8` over a finite product. -/
private theorem signedDisc_prod_mod8 {ι : Type*} [DecidableEq ι] (S : Finset ι) (P : ι → ℤ[X])
    (hmon : ∀ i ∈ S, (P i).Monic) (hdeg : ∀ i ∈ S, 1 ≤ (P i).natDegree)
    (hcop : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      IsCoprime ((P i).map (Int.castRingHom (ZMod 2)))
        ((P j).map (Int.castRingHom (ZMod 2)))) :
    (signedDisc (∏ i ∈ S, P i) : ZMod 8) = ∏ i ∈ S, (signedDisc (P i) : ZMod 8) := by
  induction S using Finset.induction with
  | empty =>
    simp [signedDisc, signedDiscAux]
  | insert a s has ih =>
    rw [Finset.prod_insert has, Finset.prod_insert has]
    by_cases hs : s = ∅
    · subst hs
      simp
    · have hmon' : (∏ i ∈ s, P i).Monic :=
        Polynomial.monic_prod_of_monic _ _ fun i hi => hmon i (Finset.mem_insert_of_mem hi)
      have hdeg' : 1 ≤ (∏ i ∈ s, P i).natDegree := by
        rw [Polynomial.natDegree_prod_of_monic _ _
          fun i hi => hmon i (Finset.mem_insert_of_mem hi)]
        obtain ⟨b, hb⟩ := Finset.nonempty_iff_ne_empty.mpr hs
        have h1 : 1 ≤ (P b).natDegree := hdeg b (Finset.mem_insert_of_mem hb)
        have h2 : (P b).natDegree ≤ ∑ i ∈ s, (P i).natDegree :=
          Finset.single_le_sum (f := fun i => (P i).natDegree) (fun i _ => Nat.zero_le _) hb
        omega
      have hcop' : IsCoprime ((P a).map (Int.castRingHom (ZMod 2)))
          ((∏ i ∈ s, P i).map (Int.castRingHom (ZMod 2))) := by
        rw [Polynomial.map_prod]
        exact IsCoprime.prod_right fun i hi =>
          hcop a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi)
            (fun h => has (h ▸ hi))
      rw [signedDisc_mul_mod8 (hmon a (Finset.mem_insert_self a s)) hmon'
        (hdeg a (Finset.mem_insert_self a s)) hdeg' hcop']
      rw [ih (fun i hi => hmon i (Finset.mem_insert_of_mem hi))
        (fun i hi => hdeg i (Finset.mem_insert_of_mem hi))
        (fun i hi j hj hij => hcop i (Finset.mem_insert_of_mem hi) j
          (Finset.mem_insert_of_mem hj) hij)]

private theorem prod_five_pow {ι : Type*} [DecidableEq ι] (S : Finset ι) (d : ι → ℕ) :
    ∏ i ∈ S, (if d i % 2 = 0 then (5 : ZMod 8) else 1) =
      if (S.filter (fun i => d i % 2 = 0)).card % 2 = 0 then 1 else 5 := by
  induction S using Finset.induction with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.prod_insert has, ih, Finset.filter_insert]
    set m := (s.filter (fun i => d i % 2 = 0)).card
    have hnotmem : a ∉ s.filter (fun i => d i % 2 = 0) :=
      fun h => has (Finset.mem_filter.mp h).1
    by_cases h : d a % 2 = 0
    · rw [ite_eq_left h, ite_eq_left h, Finset.card_insert_of_notMem hnotmem]
      by_cases hc : m % 2 = 0
      · rw [ite_eq_left hc, ite_eq_right (by omega : ¬((m + 1) % 2 = 0))]
        decide
      · rw [ite_eq_right hc, ite_eq_left (by omega : (m + 1) % 2 = 0)]
        decide
    · rw [ite_eq_right h, ite_eq_right h]
      by_cases hc : m % 2 = 0
      · rw [ite_eq_left hc]
        decide
      · rw [ite_eq_right hc]
        decide

private theorem sum_odd_card {ι : Type*} [DecidableEq ι] (S : Finset ι) (d : ι → ℕ) :
    (∑ i ∈ S, (1 + d i)) % 2 = (S.filter (fun i => d i % 2 = 0)).card % 2 := by
  induction S using Finset.induction with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.sum_insert has, Finset.filter_insert]
    by_cases h : d a % 2 = 0
    · rw [ite_eq_left h, Finset.card_insert_of_notMem (by simp [has]), Nat.add_mod, ih]
      omega
    · rw [ite_eq_right h, Nat.add_mod, ih]
      omega

private theorem neg_one_pow_mod (m : ℕ) : (-1 : ℤ) ^ m = (-1 : ℤ) ^ (m % 2) := by
  conv_lhs => rw [← Nat.mod_add_div m 2]
  rw [pow_add, pow_mul]
  have h : (-1 : ℤ) ^ 2 = 1 := by decide
  rw [h, one_pow, mul_one]

private theorem nodup_factors_of_squarefree {f : (ZMod 2)[X]} (hfm : f.Monic)
    (hsq : Squarefree f) : (UniqueFactorizationMonoid.factors f).Nodup := by
  rw [Multiset.nodup_iff_count_le_one]
  intro P
  by_contra hgt
  have h2 : 2 ≤ (UniqueFactorizationMonoid.factors f).count P := by omega
  have hmem : P ∈ UniqueFactorizationMonoid.factors f :=
    Multiset.one_le_count_iff_mem.mp (by omega)
  have hle : Multiset.replicate 2 P ≤ UniqueFactorizationMonoid.factors f := by
    rw [Multiset.le_iff_count]
    intro Q
    by_cases hQP : Q = P
    · subst hQP; simp; omega
    · simp [hQP]
  have hdvd : P * P ∣ (UniqueFactorizationMonoid.factors f).prod := by
    have := Multiset.prod_dvd_prod_of_le hle
    simpa [Multiset.prod_replicate] using this
  have hassoc := UniqueFactorizationMonoid.factors_prod hfm.ne_zero
  obtain ⟨c, hc⟩ := hassoc
  have hc1 : (c : (ZMod 2)[X]) = 1 := eq_one_of_isUnit_zmod2_poly c.isUnit
  have hprod' : (UniqueFactorizationMonoid.factors f).prod = f := by
    calc (UniqueFactorizationMonoid.factors f).prod
        = (UniqueFactorizationMonoid.factors f).prod * ↑c := by rw [hc1, mul_one]
      _ = f := hc
  have hPPdvd : P * P ∣ f := by rw [← hprod']; exact hdvd
  have hirrP : Irreducible P := UniqueFactorizationMonoid.irreducible_of_factor P hmem
  exact hirrP.not_isUnit (hsq P hPPdvd)

private theorem prod_factors_toFinset {f : (ZMod 2)[X]} (hfm : f.Monic)
    (hnodup : (UniqueFactorizationMonoid.factors f).Nodup) :
    ∏ P ∈ (UniqueFactorizationMonoid.factors f).toFinset, P = f := by
  have hassoc := UniqueFactorizationMonoid.factors_prod hfm.ne_zero
  obtain ⟨c, hc⟩ := hassoc
  have hc1 : (c : (ZMod 2)[X]) = 1 := eq_one_of_isUnit_zmod2_poly c.isUnit
  have hprod' : (UniqueFactorizationMonoid.factors f).prod = f := by
    calc (UniqueFactorizationMonoid.factors f).prod
        = (UniqueFactorizationMonoid.factors f).prod * ↑c := by rw [hc1, mul_one]
      _ = f := hc
  rw [Finset.prod_eq_multiset_prod]
  simp only [Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnodup, Multiset.map_id']
  exact hprod'

/-- **Step 5.**  The full unconditional Stickelberger--Swan--Dalén theorem. -/
theorem stickelberger_swan_mod8_unconditional (F : ℤ[X]) (hF : F.Monic)
    (hsq : Squarefree (F.map (Int.castRingHom (ZMod 2)))) :
    (signedDisc F : ZMod 8) =
      if dalenInv (F.map (Int.castRingHom (ZMod 2))) = 0 then 1 else 5 := by
  let f : (ZMod 2)[X] := F.map (Int.castRingHom (ZMod 2))
  have hfm : f.Monic := hF.map (Int.castRingHom (ZMod 2))
  have hfdeg : f.natDegree = F.natDegree := natDegree_map_of_monic _ hF
  have hsqf : Squarefree f := hsq
  by_cases hn0 : F.natDegree = 0
  · have hF1 : F = 1 := Polynomial.eq_one_of_monic_natDegree_zero hF hn0
    have hf1 : f = 1 := by
      change F.map (Int.castRingHom (ZMod 2)) = 1
      rw [hF1, Polynomial.map_one]
    have hsd : signedDisc F = 1 := by
      rw [hF1]; unfold signedDisc signedDiscAux; simp
    have hd : dalenInv f = 0 := by
      rw [hf1]; unfold dalenInv
      rw [UniqueFactorizationMonoid.factors_one]
      simp
    change (signedDisc F : ZMod 8) = if dalenInv f = 0 then 1 else 5
    rw [hsd, hd]
    decide
  · have hn : 1 ≤ F.natDegree := by omega
    set S := (UniqueFactorizationMonoid.factors f).toFinset
    have hnodup : (UniqueFactorizationMonoid.factors f).Nodup :=
      nodup_factors_of_squarefree hfm hsqf
    have hirr : ∀ P ∈ S, Irreducible P := fun P hP =>
      UniqueFactorizationMonoid.irreducible_of_factor P (Multiset.mem_toFinset.mp hP)
    have hSmon : ∀ P ∈ S, P.Monic := fun P hP => monic_of_irreducible_zmod2 (hirr P hP)
    have hSdeg : ∀ P ∈ S, 1 ≤ P.natDegree := fun P hP => natDegree_pos_of_irreducible (hirr P hP)
    have hprod : ∏ P ∈ S, P = f := prod_factors_toFinset hfm hnodup
    let G : ℤ[X] := ∏ P ∈ S, liftZMod2 P
    have hGmon : G.Monic :=
      Polynomial.monic_prod_of_monic _ _ fun P hP => liftZMod2_monic P (hSmon P hP)
    have hGdeg : G.natDegree = f.natDegree := by
      simp only [G]
      rw [Polynomial.natDegree_prod_of_monic _ _ fun P hP => liftZMod2_monic P (hSmon P hP)]
      have h1 : (∑ P ∈ S, (liftZMod2 P).natDegree) = ∑ P ∈ S, P.natDegree :=
        Finset.sum_congr rfl fun P hP => liftZMod2_natDegree P (hSmon P hP)
      rw [h1, ← Polynomial.natDegree_prod_of_monic _ _ hSmon, hprod]
    have hGmap : G.map (Int.castRingHom (ZMod 2)) = f := by
      simp only [G, Polynomial.map_prod, liftZMod2_map]
      exact hprod
    have hcop : ∀ P ∈ S, ∀ Q ∈ S, P ≠ Q →
        IsCoprime ((liftZMod2 P).map (Int.castRingHom (ZMod 2)))
          ((liftZMod2 Q).map (Int.castRingHom (ZMod 2))) := by
      intro P hP Q hQ hne
      rw [liftZMod2_map, liftZMod2_map]
      exact isCoprime_of_ne_irreducible (hirr P hP) (hirr Q hQ) hne
    have h1 : (signedDisc F : ZMod 8) = (signedDisc G : ZMod 8) :=
      signedDisc_mod8_lift_invariant hF hGmon (by omega) (hGmap.symm) hsq
    have h2 : (signedDisc G : ZMod 8) = ∏ P ∈ S, (signedDisc (liftZMod2 P) : ZMod 8) :=
      signedDisc_prod_mod8 S (fun P => liftZMod2 P)
        (fun P hP => liftZMod2_monic P (hSmon P hP))
        (fun P hP => by rw [liftZMod2_natDegree P (hSmon P hP)]; exact hSdeg P hP) hcop
    have h3 : ∏ P ∈ S, (signedDisc (liftZMod2 P) : ZMod 8) =
        ∏ P ∈ S, (if P.natDegree % 2 = 0 then (5 : ZMod 8) else 1) := by
      refine Finset.prod_congr rfl fun P hP => ?_
      have hirrP : Irreducible ((liftZMod2 P).map (Int.castRingHom (ZMod 2))) := by
        rw [liftZMod2_map]; exact hirr P hP
      have h := stickelberger_irreducible_mod8 (liftZMod2_monic P (hSmon P hP)) hirrP
      have hmapdeg : ((liftZMod2 P).map (Int.castRingHom (ZMod 2))).natDegree = P.natDegree := by
        rw [liftZMod2_map]
      rw [hmapdeg] at h
      exact h
    have h4 : ∏ P ∈ S, (if P.natDegree % 2 = 0 then (5 : ZMod 8) else 1) =
        if (S.filter (fun P => P.natDegree % 2 = 0)).card % 2 = 0 then 1 else 5 :=
      prod_five_pow S (fun P => P.natDegree)
    have h5 : dalenInv f = ((S.filter (fun P => P.natDegree % 2 = 0)).card : ZMod 2) := by
      unfold dalenInv
      have hcard : (S.filter (fun P => P.natDegree % 2 = 0)).card =
          ((UniqueFactorizationMonoid.factors f).filter
            (fun P => P.natDegree % 2 = 0)).card := by
        rw [← Multiset.toFinset_filter, Multiset.toFinset_card_of_nodup (hnodup.filter _)]
      rw [hcard]
    change (signedDisc F : ZMod 8) = if dalenInv f = 0 then 1 else 5
    rw [h1, h2, h3, h4]
    by_cases hc : (S.filter (fun P => P.natDegree % 2 = 0)).card % 2 = 0
    · have h5' : dalenInv f = 0 := by
        rw [h5]; exact (natCast_zmod2_eq_zero_iff _).mpr hc
      rw [ite_eq_left hc, ite_eq_left h5']
    · have h5' : dalenInv f ≠ 0 := by
        rw [h5]; exact mt (natCast_zmod2_eq_zero_iff _).mp hc
      rw [ite_eq_right hc, ite_eq_right h5']

/-- **Step 5.**  The Möbius-function form of the Stickelberger--Swan--Dalén theorem. -/
theorem stickelberger_moebius_from_signedDisc_mod8 (F : ℤ[X]) (hF : F.Monic)
    (hsq : Squarefree (F.map (Int.castRingHom (ZMod 2)))) :
    (if (signedDisc F : ZMod 8) = 1 then (1 : ℤ) else -1) =
      UniqueFactorizationMonoid.moebius (F.map (Int.castRingHom (ZMod 2))) *
        (-1 : ℤ) ^ F.natDegree := by
  let f : (ZMod 2)[X] := F.map (Int.castRingHom (ZMod 2))
  have hfm : f.Monic := hF.map (Int.castRingHom (ZMod 2))
  have hfdeg : f.natDegree = F.natDegree := natDegree_map_of_monic _ hF
  have hsqf : Squarefree f := hsq
  set S := (UniqueFactorizationMonoid.factors f).toFinset
  have hnodup : (UniqueFactorizationMonoid.factors f).Nodup :=
    nodup_factors_of_squarefree hfm hsqf
  have hirr : ∀ P ∈ S, Irreducible P := fun P hP =>
    UniqueFactorizationMonoid.irreducible_of_factor P (Multiset.mem_toFinset.mp hP)
  have hSmon : ∀ P ∈ S, P.Monic := fun P hP => monic_of_irreducible_zmod2 (hirr P hP)
  have hprod : ∏ P ∈ S, P = f := prod_factors_toFinset hfm hnodup
  have hdeg : f.natDegree = ∑ P ∈ S, P.natDegree := by
    rw [← hprod, Polynomial.natDegree_prod_of_monic _ _ hSmon]
  have hcard : (UniqueFactorizationMonoid.factors f).card = S.card :=
    (Multiset.toFinset_card_of_nodup hnodup).symm
  have hpar : (S.card + f.natDegree) % 2 =
      (S.filter (fun P => P.natDegree % 2 = 0)).card % 2 := by
    rw [hdeg]
    have h1 : S.card + ∑ P ∈ S, P.natDegree = ∑ P ∈ S, (1 + P.natDegree) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, add_comm]
    rw [h1]
    exact sum_odd_card S (fun P => P.natDegree)
  have hmoeb : UniqueFactorizationMonoid.moebius f =
      (-1 : ℤ) ^ (UniqueFactorizationMonoid.factors f).card := hsqf.moebius_eq
  have hsign : (-1 : ℤ) ^ (S.card + f.natDegree) =
      (-1 : ℤ) ^ ((S.filter (fun P => P.natDegree % 2 = 0)).card) := by
    rw [neg_one_pow_mod (S.card + f.natDegree),
      neg_one_pow_mod ((S.filter (fun P => P.natDegree % 2 = 0)).card), hpar]
  have hsd := stickelberger_swan_mod8_unconditional F hF hsq
  change (if (signedDisc F : ZMod 8) = 1 then (1 : ℤ) else -1) =
    UniqueFactorizationMonoid.moebius f * (-1 : ℤ) ^ F.natDegree
  rw [hmoeb, hcard, ← hfdeg, ← pow_add, hsign]
  by_cases hc : (S.filter (fun P => P.natDegree % 2 = 0)).card % 2 = 0
  · have h5 : dalenInv f = 0 := by
      unfold dalenInv
      have hcardf : (S.filter (fun P => P.natDegree % 2 = 0)).card =
          ((UniqueFactorizationMonoid.factors f).filter
            (fun P => P.natDegree % 2 = 0)).card := by
        rw [← Multiset.toFinset_filter, Multiset.toFinset_card_of_nodup (hnodup.filter _)]
      rw [← hcardf]
      exact (natCast_zmod2_eq_zero_iff _).mpr hc
    have hsd1 : (signedDisc F : ZMod 8) = 1 := by
      rw [hsd]; exact ite_eq_left h5
    rw [ite_eq_left hsd1, neg_one_pow_mod ((S.filter (fun P => P.natDegree % 2 = 0)).card), hc]
    decide
  · have h5 : dalenInv f ≠ 0 := by
      unfold dalenInv
      have hcardf : (S.filter (fun P => P.natDegree % 2 = 0)).card =
          ((UniqueFactorizationMonoid.factors f).filter
            (fun P => P.natDegree % 2 = 0)).card := by
        rw [← Multiset.toFinset_filter, Multiset.toFinset_card_of_nodup (hnodup.filter _)]
      rw [← hcardf]
      exact mt (natCast_zmod2_eq_zero_iff _).mp hc
    have hsd5 : (signedDisc F : ZMod 8) = 5 := by
      rw [hsd]; exact ite_eq_right h5
    have h51 : (5 : ZMod 8) ≠ 1 := by decide
    rw [hsd5, ite_eq_right h51, neg_one_pow_mod ((S.filter (fun P => P.natDegree % 2 = 0)).card)]
    have hmod : (S.filter (fun P => P.natDegree % 2 = 0)).card % 2 = 1 := by omega
    rw [hmod]
    decide

end Conjectures.QuadraticPrimes.F2tFrobeniusMod3VanishingAux.StickelbergerMod8

namespace Conjectures.QuadraticPrimes.F2tFrobeniusMod3VanishingAux.Bridge

open Polynomial Matrix
open Conjectures.QuadraticPrimes.F2tFrobeniusMod3VanishingAux

/-! ### Section 1: Companion matrix, `2 * e2Mat = (trace)^2 - trace(M^2)`, and polynomial helpers -/

private lemma companionMat_eq (F : ℤ[X]) :
    ResultantBridge.companionMat F = EulerTrace.companionMat F := by
  ext i j
  simp only [ResultantBridge.companionMat, ResultantBridge.companionMatAux,
    EulerTrace.companionMat, Matrix.of_apply]
  by_cases h1 : i.1 = j.1 + 1
  · have h2 : j.1 ≠ F.natDegree - 1 := by have := i.2; omega
    simp only [h1, ↓reduceIte]
    simp only [h2, ↓reduceIte]
    ring
  · by_cases h2 : j.1 = F.natDegree - 1
    · simp only [h1, ↓reduceIte]
      simp only [h2, ↓reduceIte]
      ring
    · simp only [h1, ↓reduceIte]
      simp only [h2, ↓reduceIte]
      ring

private lemma trace_aeval_companionMat {F : ℤ[X]} (hF : F.Monic) (h1 : 1 ≤ F.natDegree) (P : ℤ[X]) :
    Matrix.trace (Polynomial.aeval (ResultantBridge.companionMat F) P) =
      ((Polynomial.derivative F * P) %ₘ F).coeff (F.natDegree - 1) := by
  rw [companionMat_eq]
  exact EulerTrace.euler_trace_formula_companion hF h1

private lemma signedDisc13_eq_signedDisc10 {F : ℤ[X]} (hF : F.Monic) (hn : 1 ≤ F.natDegree) :
    StickelbergerMod8.signedDisc F = ResultantBridge.signedDisc F := by
  unfold StickelbergerMod8.signedDisc StickelbergerMod8.signedDiscAux ResultantBridge.signedDisc
  rw [ite_eq_right (by omega)]
  rw [ResultantBridge.polyRes_eq_resultant hF (Polynomial.derivative F)]

private lemma two_mul_e2Mat {d : ℕ} (M : Matrix (Fin d) (Fin d) ℤ) :
    2 * DetMod8.e2Mat M = (Matrix.trace M) ^ 2 - Matrix.trace (M ^ 2) := by
  classical
  let f : Fin d → Fin d → ℤ := fun i j => M i i * M j j - M i j * M j i
  have hf_diag : ∀ i : Fin d, f i i = 0 := fun i => by dsimp [f]; ring
  have hf_symm : ∀ i j : Fin d, f j i = f i j := fun i j => by dsimp [f]; ring
  have htr_diff : (Matrix.trace M) ^ 2 - Matrix.trace (M ^ 2) =
      ∑ p : Fin d × Fin d, f p.1 p.2 := by
    rw [sq, Matrix.trace, Matrix.trace]
    simp only [Matrix.diag_apply, sq, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    dsimp only [f]
    ring
  let ltPairs : Finset (Fin d × Fin d) := Finset.univ.filter (fun p => p.1 < p.2)
  let gtPairs : Finset (Fin d × Fin d) := Finset.univ.filter (fun p => p.2 < p.1)
  have hsum_all : ∑ p : Fin d × Fin d, f p.1 p.2 = 2 * ∑ p ∈ ltPairs, f p.1 p.2 := by
    have hgt : ∑ p ∈ gtPairs, f p.1 p.2 = ∑ p ∈ ltPairs, f p.1 p.2 := by
      refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [gtPairs, ltPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact hp
      · intro p₁ _ p₂ _ h
        simp only [Prod.mk.injEq] at h
        exact Prod.ext h.2 h.1
      · intro p hp
        simp only [gtPairs, ltPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact ⟨(p.2, p.1), hp, rfl⟩
      · intro p _
        exact hf_symm p.2 p.1
    have hdisj : Disjoint ltPairs gtPairs := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [ltPairs, gtPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
      exact lt_asymm hp1 hp2
    have hsplit : ∑ p : Fin d × Fin d, f p.1 p.2 =
        ∑ p ∈ ltPairs ∪ gtPairs, f p.1 p.2 := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) ?_
      intro p _ hnot
      simp only [Finset.mem_union, ltPairs, gtPairs, Finset.mem_filter, Finset.mem_univ,
        true_and, not_or] at hnot
      have heq : p.1 = p.2 := le_antisymm (not_lt.mp hnot.2) (not_lt.mp hnot.1)
      rw [heq, hf_diag]
    rw [hsplit, Finset.sum_union hdisj, hgt, two_mul]
  have hbij : DetMod8.e2Mat M = ∑ p ∈ ltPairs, f p.1 p.2 := by
    unfold DetMod8.e2Mat
    symm
    refine Finset.sum_bij (fun p _ => ({p.1, p.2} : Finset (Fin d))) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [ltPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, Finset.card_pair hp.ne⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [ltPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      have h1 : p₁.1 ∈ ({p₂.1, p₂.2} : Finset (Fin d)) := by rw [← heq]; simp
      have h2 : p₁.2 ∈ ({p₂.1, p₂.2} : Finset (Fin d)) := by rw [← heq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rcases h1 with h1a | h1b <;> rcases h2 with h2a | h2b
      · exact absurd (h1a.trans h2a.symm) hp₁.ne
      · exact Prod.ext h1a h2b
      · exfalso
        rw [h1b, h2a] at hp₁
        exact lt_asymm hp₁ hp₂
      · exact absurd (h1b.trans h2b.symm) hp₁.ne
    · intro s hs
      rw [Finset.mem_powersetCard] at hs
      rcases Finset.card_eq_two.mp hs.2 with ⟨a, b, hab, rfl⟩
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · refine ⟨(a, b), ?_, rfl⟩
        simp only [ltPairs, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hlt
      · refine ⟨(b, a), ?_, Finset.pair_comm b a⟩
        simp only [ltPairs, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hgt
    · intro p hp
      simp only [ltPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      let s : Finset (Fin d) := {p.1, p.2}
      let e : Fin 2 ≃ s :=
        { toFun := fun i => if i = 0 then ⟨p.1, by simp [s]⟩ else ⟨p.2, by simp [s]⟩
          invFun := fun x => if x.1 = p.1 then 0 else 1
          left_inv := fun i => by
            fin_cases i
            · simp
            · simp [hp.ne.symm]
          right_inv := fun x => by
            rcases x with ⟨v, hv⟩
            simp only [s, Finset.mem_insert, Finset.mem_singleton] at hv
            rcases hv with rfl | rfl
            · simp
            · simp [hp.ne.symm] }
      have hdet :
          (M.submatrix (Subtype.val : s → Fin d) (Subtype.val : s → Fin d)).det =
          ((M.submatrix (Subtype.val : s → Fin d) (Subtype.val : s → Fin d)).submatrix e e).det :=
        (Matrix.det_submatrix_equiv_self e _).symm
      rw [hdet, Matrix.det_fin_two]
      simp [e, f]
  rw [htr_diff, hsum_all, hbij]

private lemma coeff_mul_top {R : Type*} [Semiring R] {A B : R[X]} {a b : ℕ}
    (hA : A.natDegree ≤ a) (hB : B.natDegree ≤ b) :
    (A * B).coeff (a + b) = A.coeff a * B.coeff b := by
  rw [Polynomial.coeff_mul]
  rw [Finset.sum_eq_single (a, b)]
  · intro x hx hne
    rw [Finset.mem_antidiagonal] at hx
    rcases lt_or_gt_of_ne (fun h : x.1 = a => hne (Prod.ext h (by omega))) with hlt | hgt
    · have hb : b < x.2 := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hB hb), mul_zero]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hA hgt), zero_mul]
  · intro hnot
    exact absurd (Finset.mem_antidiagonal.mpr (rfl : a + b = a + b)) hnot

private lemma modByMonic_eq_of_sub_dvd {R : Type*} [CommRing R] [Nontrivial R] {A P r : R[X]}
    (hP : P.Monic) (hr : r.natDegree < P.natDegree) (q : R[X]) (heq : A = P * q + r) :
    A %ₘ P = r := by
  have hPq : P * q %ₘ P = 0 := (Polynomial.modByMonic_eq_zero_iff_dvd hP).mpr (dvd_mul_right P q)
  rw [heq, Polynomial.add_modByMonic, hPq, zero_add]
  have hdeg : r.degree < P.degree := by
    by_cases hr0 : r = 0
    · rw [hr0, Polynomial.degree_zero, Polynomial.degree_eq_natDegree hP.ne_zero]
      exact WithBot.bot_lt_coe _
    · rw [Polynomial.degree_eq_natDegree hr0, Polynomial.degree_eq_natDegree hP.ne_zero]
      exact WithBot.coe_lt_coe.mpr hr
  exact (Polynomial.modByMonic_eq_self_iff hP).mpr hdeg

private lemma monic_add_of_lt {R : Type*} [Semiring R] [Nontrivial R] {A B : R[X]}
    (hA : A.Monic) (hlt : B.natDegree < A.natDegree) : (A + B).Monic := by
  refine hA.add_of_left ?_
  by_cases hB : B = 0
  · rw [hB, Polynomial.degree_zero, Polynomial.degree_eq_natDegree hA.ne_zero]
    exact WithBot.bot_lt_coe _
  · rw [Polynomial.degree_eq_natDegree hB, Polynomial.degree_eq_natDegree hA.ne_zero]
    exact WithBot.coe_lt_coe.mpr hlt

private lemma natDegree_lt_add {R : Type*} [Semiring R] {A B : R[X]} {k : ℕ}
    (hA : A.natDegree < k) (hB : B.natDegree < k) :
    (A + B).natDegree < k :=
  lt_of_le_of_lt (Polynomial.natDegree_add_le A B) (max_lt hA hB)

private lemma natDegree_le_add {R : Type*} [Semiring R] {A B : R[X]} {k : ℕ}
    (hA : A.natDegree ≤ k) (hB : B.natDegree ≤ k) :
    (A + B).natDegree ≤ k :=
  le_trans (Polynomial.natDegree_add_le A B) (max_le hA hB)

private lemma zmod2_poly_add_self (A : (ZMod 2)[X]) : A + A = 0 := by
  ext j
  rw [Polynomial.coeff_add, Polynomial.coeff_zero]
  exact CharTwo.add_self_eq_zero _

private lemma zmod2_poly_two_eq_zero : (2 : (ZMod 2)[X]) = 0 := by
  rw [show (2 : (ZMod 2)[X]) = 1 + 1 by ring]
  exact zmod2_poly_add_self 1

private lemma four_mul_neg_one_pow_zmod8 (n : ℕ) : 4 * (-1 : ZMod 8) ^ n = 4 := by
  induction n with
  | zero => decide
  | succ k ih =>
    rw [pow_succ, ← mul_assoc, ih]
    decide

/-! ### Section 2: `signedDisc (G^2 + X) mod 8` for monic `G : ℤ[X]` of degree `n ≥ 2` -/

private lemma signedDisc_frobSq_mod8 {G : ℤ[X]} (hG : G.Monic) (hn : 2 ≤ G.natDegree) :
    let P := G ^ 2 + Polynomial.X
    let Q := G * Polynomial.derivative G
    let n := G.natDegree
    (StickelbergerMod8.signedDisc P : ZMod 8) =
      (-1 : ZMod 8) ^ n *
        (1 + 2 * (n : ZMod 8) + 4 * (((Q ^ 3 %ₘ P).coeff (2 * n - 1) : ℤ) : ZMod 8)) := by
  intro P Q n
  have hG2_monic : (G ^ 2).Monic := hG.pow 2
  have hG2_deg : (G ^ 2).natDegree = 2 * n := Polynomial.natDegree_pow G 2
  have hX_lt : (Polynomial.X : ℤ[X]).natDegree < (G ^ 2).natDegree := by
    rw [Polynomial.natDegree_X, hG2_deg]; omega
  have hP_monic : P.Monic := monic_add_of_lt hG2_monic hX_lt
  have hP_deg : P.natDegree = 2 * n := by
    dsimp only [P]
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hX_lt, hG2_deg]
  have hderivP : Polynomial.derivative P = 1 + 2 * Q := by
    dsimp only [P, Q]
    simp only [Polynomial.derivative_add, Polynomial.derivative_pow, Polynomial.derivative_X,
      Nat.cast_ofNat, map_ofNat]
    ring
  have hdG_deg : (Polynomial.derivative G).natDegree ≤ n - 1 :=
    Polynomial.natDegree_derivative_le G
  have hdG_top : (Polynomial.derivative G).coeff (n - 1) = (n : ℤ) := by
    rw [Polynomial.coeff_derivative]
    have h1 : n - 1 + 1 = n := by omega
    rw [h1, show G.coeff n = 1 from hG.coeff_natDegree, one_mul]
    exact_mod_cast h1
  have hQ_deg : Q.natDegree ≤ 2 * n - 1 := by
    calc Q.natDegree ≤ G.natDegree + (Polynomial.derivative G).natDegree := Polynomial.natDegree_mul_le
      _ ≤ n + (n - 1) := Nat.add_le_add_left hdG_deg n
      _ = 2 * n - 1 := by omega
  have hQ_top : Q.coeff (2 * n - 1) = (n : ℤ) := by
    have hsum : 2 * n - 1 = n + (n - 1) := by omega
    rw [hsum]
    dsimp only [Q]
    rw [coeff_mul_top le_rfl hdG_deg, hG.coeff_natDegree, hdG_top, one_mul]
  have hQ_mod : Q %ₘ P = Q :=
    modByMonic_eq_of_sub_dvd hP_monic (by rw [hP_deg]; omega) 0 (by simp)
  have hQ2_mod : Q ^ 2 %ₘ P = -(Polynomial.X * (Polynomial.derivative G) ^ 2) := by
    refine modByMonic_eq_of_sub_dvd hP_monic ?_ ((Polynomial.derivative G) ^ 2) ?_
    · rw [Polynomial.natDegree_neg, hP_deg]
      have h1 : (Polynomial.X * (Polynomial.derivative G) ^ 2).natDegree ≤
          1 + 2 * (n - 1) := by
        calc (Polynomial.X * (Polynomial.derivative G) ^ 2).natDegree
            ≤ (Polynomial.X : ℤ[X]).natDegree + ((Polynomial.derivative G) ^ 2).natDegree :=
              Polynomial.natDegree_mul_le
          _ ≤ 1 + 2 * (Polynomial.derivative G).natDegree := by
              rw [Polynomial.natDegree_X]
              exact Nat.add_le_add_left Polynomial.natDegree_pow_le 1
          _ ≤ 1 + 2 * (n - 1) := by omega
      omega
    · dsimp only [P, Q]; ring
  have hQ2_top : (Q ^ 2 %ₘ P).coeff (2 * n - 1) = -((n : ℤ) ^ 2) := by
    rw [hQ2_mod, Polynomial.coeff_neg, show 2 * n - 1 = (2 * n - 2) + 1 by omega,
      Polynomial.coeff_X_mul, sq, show 2 * n - 2 = (n - 1) + (n - 1) by omega,
      coeff_mul_top hdG_deg hdG_deg, hdG_top, ← sq]
  set M : Matrix (Fin P.natDegree) (Fin P.natDegree) ℤ :=
    Polynomial.aeval (ResultantBridge.companionMat P) Q
  have hTr1 : Matrix.trace M = (n : ℤ) - 2 * (n : ℤ) ^ 2 := by
    have h := trace_aeval_companionMat hP_monic (by omega) Q
    have hidx : (Polynomial.derivative P * Q %ₘ P).coeff (P.natDegree - 1) =
        (Polynomial.derivative P * Q %ₘ P).coeff (2 * n - 1) := by rw [hP_deg]
    rw [hidx, hderivP] at h
    have hexp : (1 + 2 * Q) * Q = Q + (Q ^ 2 + Q ^ 2) := by ring
    rw [hexp, Polynomial.add_modByMonic, Polynomial.add_modByMonic,
      Polynomial.coeff_add, Polynomial.coeff_add, hQ_mod, hQ_top, hQ2_top] at h
    linarith
  set c₃ : ℤ := (Q ^ 3 %ₘ P).coeff (2 * n - 1)
  have hTr2 : Matrix.trace (M ^ 2) = -((n : ℤ) ^ 2) + 2 * c₃ := by
    have hM2 : M ^ 2 = Polynomial.aeval (ResultantBridge.companionMat P) (Q ^ 2) :=
      (map_pow _ Q 2).symm
    rw [hM2]
    have h := trace_aeval_companionMat hP_monic (by omega) (Q ^ 2)
    have hidx : (Polynomial.derivative P * Q ^ 2 %ₘ P).coeff (P.natDegree - 1) =
        (Polynomial.derivative P * Q ^ 2 %ₘ P).coeff (2 * n - 1) := by rw [hP_deg]
    rw [hidx, hderivP] at h
    have hexp : (1 + 2 * Q) * Q ^ 2 = Q ^ 2 + (Q ^ 3 + Q ^ 3) := by ring
    rw [hexp, Polynomial.add_modByMonic, Polynomial.add_modByMonic,
      Polynomial.coeff_add, Polynomial.coeff_add, hQ2_top] at h
    linarith
  have he2 : DetMod8.e2Mat M =
      (n : ℤ) ^ 2 - 2 * (n : ℤ) ^ 3 + 2 * (n : ℤ) ^ 4 - c₃ := by
    have h2 := two_mul_e2Mat M
    rw [hTr1, hTr2] at h2
    linarith
  have hres : ResultantBridge.polyRes P (Polynomial.derivative P) =
      (1 + (2 : ℤ) • M + (4 : ℤ) • (0 : Matrix (Fin P.natDegree) (Fin P.natDegree) ℤ)).det := by
    unfold ResultantBridge.polyRes
    congr 1
    rw [hderivP, show 1 + 2 * Q = 1 + (Q + Q) by ring, map_add, map_add, map_one,
      smul_zero, add_zero, two_smul]
  have hdet8 : ((ResultantBridge.polyRes P (Polynomial.derivative P) : ℤ) : ZMod 8) =
      1 + 2 * (n : ZMod 8) + 4 * (c₃ : ZMod 8) := by
    rw [hres]
    have h8 := DetMod8.det_one_add_two_X_add_four_Y_mod8 P.natDegree M 0
    rw [h8, Matrix.trace_zero, zero_add, hTr1, he2]
    have hident :
        1 + 2 * ((n : ℤ) - 2 * (n : ℤ) ^ 2) +
          4 * ((n : ℤ) ^ 2 - 2 * (n : ℤ) ^ 3 + 2 * (n : ℤ) ^ 4 - c₃) =
        1 + 2 * (n : ℤ) + 4 * c₃ + 8 * ((n : ℤ) ^ 4 - (n : ℤ) ^ 3 - c₃) := by ring
    rw [hident]
    push_cast
    have hz8 : (8 : ZMod 8) = 0 := by decide
    rw [hz8, zero_mul, add_zero]
  have hsign : (((-1 : ℤ) ^ (P.natDegree * (P.natDegree - 1) / 2) : ℤ) : ZMod 8) = (-1 : ZMod 8) ^ n := by
    rw [hP_deg]
    have hdiv : 2 * n * (2 * n - 1) / 2 = n * (2 * n - 1) := by
      have : 2 * n * (2 * n - 1) = 2 * (n * (2 * n - 1)) := by ring
      omega
    rw [hdiv, Int.cast_pow, Int.cast_neg, Int.cast_one, pow_mul]
    have hodd : ((-1 : ZMod 8) ^ n) ^ (2 * n - 1) = (-1 : ZMod 8) ^ n := by
      have h2n : 2 * n - 1 = 2 * (n - 1) + 1 := by omega
      have hsq : ((-1 : ZMod 8) ^ n) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul, show (-1 : ZMod 8) ^ 2 = 1 by decide, one_pow]
      rw [h2n, pow_succ, pow_mul, hsq, one_pow, one_mul]
    exact hodd
  rw [signedDisc13_eq_signedDisc10 hP_monic (by omega)]
  unfold ResultantBridge.signedDisc
  rw [Int.cast_mul, hsign, hdet8]

/-! ### Section 3: Reduction of `c₃ mod 2` and the 4-point cancellation over `(ZMod 2)[X]` -/

private lemma c3_mod2_eq {F : (ZMod 2)[X]} (hF : F.Monic) (hn : 2 ≤ F.natDegree) :
    let n := F.natDegree
    let P := F ^ 2 + Polynomial.X
    let Q := F * Polynomial.derivative F
    (Q ^ 3 %ₘ P).coeff (2 * n - 1) =
      ((Polynomial.X * (Polynomial.derivative F) ^ 3) %ₘ F).coeff (n - 1) + (n : ZMod 2) := by
  intro n P Q
  have hF2_monic : (F ^ 2).Monic := hF.pow 2
  have hF2_deg : (F ^ 2).natDegree = 2 * n := Polynomial.natDegree_pow F 2
  have hX_lt : (Polynomial.X : (ZMod 2)[X]).natDegree < (F ^ 2).natDegree := by
    rw [Polynomial.natDegree_X, hF2_deg]; omega
  have hP_monic : P.Monic := monic_add_of_lt hF2_monic hX_lt
  have hP_deg : P.natDegree = 2 * n := by
    dsimp only [P]
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hX_lt, hF2_deg]
  have hdF_deg : (Polynomial.derivative F).natDegree ≤ n - 1 :=
    Polynomial.natDegree_derivative_le F
  have hdF_top : (Polynomial.derivative F).coeff (n - 1) = (n : ZMod 2) := by
    rw [Polynomial.coeff_derivative]
    have h1 : n - 1 + 1 = n := by omega
    rw [h1, show F.coeff n = 1 from hF.coeff_natDegree, one_mul, ← Nat.cast_add_one, h1]
  have hQ3_mod : Q ^ 3 %ₘ P = (Polynomial.X * F * (Polynomial.derivative F) ^ 3) %ₘ P := by
    have heq : Q ^ 3 = P * (F * (Polynomial.derivative F) ^ 3) +
        Polynomial.X * F * (Polynomial.derivative F) ^ 3 := by
      have h2 := zmod2_poly_two_eq_zero
      dsimp only [P, Q]
      linear_combination -(Polynomial.X * F * (Polynomial.derivative F) ^ 3) * h2
    have h0 : P * (F * (Polynomial.derivative F) ^ 3) %ₘ P = 0 :=
      (Polynomial.modByMonic_eq_zero_iff_dvd hP_monic).mpr (dvd_mul_right _ _)
    rw [heq, Polynomial.add_modByMonic, h0, zero_add]
  set H : (ZMod 2)[X] := Polynomial.X * (Polynomial.derivative F) ^ 3
  set q : (ZMod 2)[X] := H /ₘ F
  set r : (ZMod 2)[X] := H %ₘ F
  have hdiv : r + F * q = H := Polynomial.modByMonic_add_div H F
  have hr_lt : r.natDegree < n := by
    have hlt := Polynomial.degree_modByMonic_lt H hF
    by_cases hr0 : r = 0
    · rw [hr0, Polynomial.natDegree_zero]; omega
    · rw [Polynomial.degree_eq_natDegree hr0, Polynomial.degree_eq_natDegree hF.ne_zero] at hlt
      exact WithBot.coe_lt_coe.mp hlt
  have hH_deg : H.natDegree ≤ 3 * n - 2 := by
    dsimp only [H]
    calc (Polynomial.X * (Polynomial.derivative F) ^ 3).natDegree
        ≤ (Polynomial.X : (ZMod 2)[X]).natDegree + ((Polynomial.derivative F) ^ 3).natDegree :=
          Polynomial.natDegree_mul_le
      _ ≤ 1 + 3 * (Polynomial.derivative F).natDegree := by
          rw [Polynomial.natDegree_X]
          exact Nat.add_le_add_left Polynomial.natDegree_pow_le 1
      _ ≤ 1 + 3 * (n - 1) := by omega
      _ = 3 * n - 2 := by omega
  have hq_deg : q.natDegree ≤ 2 * n - 2 := by
    by_cases hq0 : q = 0
    · rw [hq0, Polynomial.natDegree_zero]; omega
    · have hFq : F * q = H + r := by
        have h2 := zmod2_poly_add_self r
        linear_combination hdiv - h2
      have hFq_deg : (F * q).natDegree ≤ 3 * n - 2 := by
        rw [hFq]
        exact natDegree_le_add hH_deg (by omega)
      rw [hF.natDegree_mul' hq0] at hFq_deg
      omega
  have hXF_mod : (Polynomial.X * F * (Polynomial.derivative F) ^ 3) %ₘ P =
      r * F + q * Polynomial.X := by
    refine modByMonic_eq_of_sub_dvd hP_monic ?_ q ?_
    · rw [hP_deg]
      have h1 : (r * F).natDegree < 2 * n := by
        calc (r * F).natDegree ≤ r.natDegree + F.natDegree := Polynomial.natDegree_mul_le
          _ < n + n := Nat.add_lt_add_right hr_lt n
          _ = 2 * n := by omega
      have h2 : (q * Polynomial.X).natDegree < 2 * n := by
        calc (q * Polynomial.X).natDegree ≤ q.natDegree + (Polynomial.X : (ZMod 2)[X]).natDegree :=
              Polynomial.natDegree_mul_le
          _ ≤ (2 * n - 2) + 1 := by rw [Polynomial.natDegree_X]; omega
          _ < 2 * n := by omega
      exact natDegree_lt_add h1 h2
    · have h2 := zmod2_poly_two_eq_zero
      have hFH : Polynomial.X * F * (Polynomial.derivative F) ^ 3 = F * H := by ring
      rw [hFH, ← hdiv]
      dsimp only [P]
      linear_combination -(q * Polynomial.X) * h2
  have hq_top : q.coeff (2 * n - 2) = (n : ZMod 2) := by
    have hcoeff := congrArg (fun p : (ZMod 2)[X] => p.coeff (3 * n - 2)) hdiv
    rw [Polynomial.coeff_add] at hcoeff
    have hr0 : r.coeff (3 * n - 2) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hFq : (F * q).coeff (3 * n - 2) = q.coeff (2 * n - 2) := by
      rw [show 3 * n - 2 = n + (2 * n - 2) by omega, coeff_mul_top le_rfl hq_deg,
        hF.coeff_natDegree, one_mul]
    have hH_top : H.coeff (3 * n - 2) = (n : ZMod 2) := by
      dsimp only [H]
      rw [show 3 * n - 2 = (3 * n - 3) + 1 by omega, Polynomial.coeff_X_mul,
        show (Polynomial.derivative F) ^ 3 =
          (Polynomial.derivative F) * ((Polynomial.derivative F) * (Polynomial.derivative F)) by ring,
        show 3 * n - 3 = (n - 1) + ((n - 1) + (n - 1)) by omega]
      have hd2_deg : ((Polynomial.derivative F) * (Polynomial.derivative F)).natDegree ≤
          (n - 1) + (n - 1) :=
        le_trans Polynomial.natDegree_mul_le (Nat.add_le_add hdF_deg hdF_deg)
      rw [coeff_mul_top hdF_deg hd2_deg, coeff_mul_top hdF_deg hdF_deg, hdF_top]
      have hz2 : ∀ x : ZMod 2, x * (x * x) = x := by decide
      exact hz2 (n : ZMod 2)
    rw [hr0, zero_add, hFq, hH_top] at hcoeff
    exact hcoeff
  rw [hQ3_mod, hXF_mod, Polynomial.coeff_add]
  have hrF : (r * F).coeff (2 * n - 1) = r.coeff (n - 1) := by
    rw [show 2 * n - 1 = (n - 1) + n by omega, coeff_mul_top (by omega) le_rfl,
      hF.coeff_natDegree, mul_one]
  have hqX : (q * Polynomial.X).coeff (2 * n - 1) = q.coeff (2 * n - 2) := by
    rw [mul_comm, show 2 * n - 1 = (2 * n - 2) + 1 by omega, Polynomial.coeff_X_mul]
  rw [hrF, hqX, hq_top]


/-! ### Section 4: Integer lift, squarefreeness, degree-1 base case, and main assembly -/

private noncomputable def liftPoly (F : (ZMod 2)[X]) : ℤ[X] :=
  ∑ i ∈ Finset.range (F.natDegree + 1),
    Polynomial.C ((F.coeff i).val : ℤ) * Polynomial.X ^ i

private lemma liftPoly_coeff (F : (ZMod 2)[X]) (j : ℕ) :
    (liftPoly F).coeff j = if j ≤ F.natDegree then ((F.coeff j).val : ℤ) else 0 := by
  unfold liftPoly
  have hsum : (∑ i ∈ Finset.range (F.natDegree + 1),
      Polynomial.C ((F.coeff i).val : ℤ) * Polynomial.X ^ i).coeff j =
      ∑ i ∈ Finset.range (F.natDegree + 1),
        (Polynomial.C ((F.coeff i).val : ℤ) * Polynomial.X ^ i).coeff j :=
    map_sum (Polynomial.lcoeff ℤ j) _ _
  rw [hsum]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  by_cases hj : j ≤ F.natDegree
  · simp only [hj, ↓reduceIte]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hne; simp [Ne.symm hne]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · simp only [hj, ↓reduceIte]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [Finset.mem_range] at hi
    have hne : j ≠ i := by omega
    simp [hne]

private lemma liftPoly_natDegree {F : (ZMod 2)[X]} (hF : F.Monic) :
    (liftPoly F).natDegree = F.natDegree := by
  refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
  · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_
    rw [liftPoly_coeff]
    have hnot : ¬ j ≤ F.natDegree := by omega
    simp [hnot]
  · rw [liftPoly_coeff]
    simp only [le_refl, ↓reduceIte, hF.coeff_natDegree]
    decide

private lemma liftPoly_monic {F : (ZMod 2)[X]} (hF : F.Monic) :
    (liftPoly F).Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, liftPoly_natDegree hF, liftPoly_coeff]
  simp only [le_refl, ↓reduceIte, hF.coeff_natDegree]
  decide

private lemma liftPoly_map (F : (ZMod 2)[X]) :
    (liftPoly F).map (Int.castRingHom (ZMod 2)) = F := by
  ext j
  rw [Polynomial.coeff_map, liftPoly_coeff]
  by_cases hj : j ≤ F.natDegree
  · simp only [hj, ↓reduceIte]
    change (((F.coeff j).val : ℤ) : ZMod 2) = F.coeff j
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  · simp only [hj, ↓reduceIte, map_zero]
    exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm

private lemma squarefree_frobSq (G : (ZMod 2)[X]) :
    Squarefree (G ^ 2 + Polynomial.X) := by
  have hsep : Polynomial.Separable (G ^ 2 + Polynomial.X) := by
    unfold Polynomial.Separable
    have hd : Polynomial.derivative (G ^ 2 + Polynomial.X) = 1 := by
      simp only [Polynomial.derivative_add, Polynomial.derivative_pow, Polynomial.derivative_X,
        Nat.cast_ofNat, map_ofNat]
      rw [zmod2_poly_two_eq_zero, zero_mul, zero_mul, zero_add]
    rw [hd]
    exact isCoprime_one_right
  exact hsep.squarefree


private lemma mu_from_lift_frobSq {F : (ZMod 2)[X]} (hF : F.Monic) (hn : 2 ≤ F.natDegree) :
    let G := liftPoly F
    let P := G ^ 2 + Polynomial.X
    UniqueFactorizationMonoid.moebius (F ^ 2 + Polynomial.X) =
      if (StickelbergerMod8.signedDisc P : ZMod 8) = 1 then 1 else -1 := by
  intro G P
  let n := F.natDegree
  have hG : G.Monic := liftPoly_monic hF
  have hGdeg : G.natDegree = n := liftPoly_natDegree hF
  have hG2_monic : (G ^ 2).Monic := hG.pow 2
  have hG2_deg : (G ^ 2).natDegree = 2 * n := by rw [Polynomial.natDegree_pow, hGdeg]
  have hX_lt : (Polynomial.X : ℤ[X]).natDegree < (G ^ 2).natDegree := by
    rw [Polynomial.natDegree_X, hG2_deg]; omega
  have hP_monic : P.Monic := monic_add_of_lt hG2_monic hX_lt
  have hP_deg : P.natDegree = 2 * n := by
    dsimp only [P]
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hX_lt, hG2_deg]
  have hP_map : P.map (Int.castRingHom (ZMod 2)) = F ^ 2 + Polynomial.X := by
    dsimp only [P, G]
    rw [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, liftPoly_map]
  have h := StickelbergerMod8.stickelberger_moebius_from_signedDisc_mod8 P hP_monic (by
    rw [hP_map]; exact squarefree_frobSq F)
  rw [hP_map, hP_deg, pow_mul, show (-1 : ℤ) ^ 2 = 1 by norm_num, one_pow, mul_one] at h
  exact h.symm


private lemma c3_int_cast_zmod2 {F : (ZMod 2)[X]} (hF : F.Monic) (hn : 2 ≤ F.natDegree) :
    let G := liftPoly F
    let P := G ^ 2 + Polynomial.X
    let Q := G * Polynomial.derivative G
    let n := F.natDegree
    ((((Q ^ 3 %ₘ P).coeff (2 * n - 1) : ℤ) : ZMod 2)) =
      ((Polynomial.X * (Polynomial.derivative F) ^ 3) %ₘ F).coeff (n - 1) + (n : ZMod 2) := by
  intro G P Q n
  have hG : G.Monic := liftPoly_monic hF
  have hGdeg : G.natDegree = n := liftPoly_natDegree hF
  have hG2_monic : (G ^ 2).Monic := hG.pow 2
  have hG2_deg : (G ^ 2).natDegree = 2 * n := by rw [Polynomial.natDegree_pow, hGdeg]
  have hX_lt : (Polynomial.X : ℤ[X]).natDegree < (G ^ 2).natDegree := by
    rw [Polynomial.natDegree_X, hG2_deg]; omega
  have hP_monic : P.Monic := monic_add_of_lt hG2_monic hX_lt
  let φ : ℤ →+* ZMod 2 := Int.castRingHom (ZMod 2)
  have hmap : (((Q ^ 3 %ₘ P).coeff (2 * n - 1) : ℤ) : ZMod 2) =
      ((Q ^ 3).map φ %ₘ P.map φ).coeff (2 * n - 1) := by
    rw [← Polynomial.map_modByMonic φ hP_monic, Polynomial.coeff_map]
    rfl
  have hPmap : P.map φ = F ^ 2 + Polynomial.X := by
    dsimp only [P, G, φ]
    rw [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, liftPoly_map]
  have hQmap : Q.map φ = F * Polynomial.derivative F := by
    dsimp only [Q, G, φ]
    rw [Polynomial.map_mul, ← Polynomial.derivative_map, liftPoly_map]
  rw [hmap, Polynomial.map_pow, hQmap, hPmap]
  exact c3_mod2_eq hF hn


private lemma signedDisc_frobSq_one_or_five {F : (ZMod 2)[X]} (hF : F.Monic) (hn : 2 ≤ F.natDegree) :
    (StickelbergerMod8.signedDisc ((liftPoly F) ^ 2 + Polynomial.X) : ZMod 8) = 1 ∨
    (StickelbergerMod8.signedDisc ((liftPoly F) ^ 2 + Polynomial.X) : ZMod 8) = 5 := by
  have hG := liftPoly_monic hF
  have hGd := liftPoly_natDegree hF
  have hG2m : (liftPoly F ^ 2).Monic := hG.pow 2
  have hG2d : (liftPoly F ^ 2).natDegree = 2 * F.natDegree := by rw [Polynomial.natDegree_pow, hGd]
  have hX_lt' : (Polynomial.X : ℤ[X]).natDegree < (liftPoly F ^ 2).natDegree := by
    rw [Polynomial.natDegree_X, hG2d]; omega
  have hPm : (liftPoly F ^ 2 + Polynomial.X).Monic := monic_add_of_lt hG2m hX_lt'
  have hPmap : ((liftPoly F) ^ 2 + Polynomial.X).map (Int.castRingHom (ZMod 2)) =
      F ^ 2 + Polynomial.X := by
    rw [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, liftPoly_map]
  have hsw := StickelbergerMod8.stickelberger_swan_mod8_unconditional _ hPm (by
    rw [hPmap]; exact squarefree_frobSq F)
  rw [hsw]
  by_cases hdal : StickelbergerMod8.dalenInv (((liftPoly F) ^ 2 + Polynomial.X).map (Int.castRingHom (ZMod 2))) = 0
  · left; exact ite_eq_left hdal
  · right; exact ite_eq_right hdal

theorem mu_frobSq_neg_of_phi_ne {F₁ F₂ : (ZMod 2)[X]}
    (hF₁ : F₁.Monic) (hF₂ : F₂.Monic)
    (hdeg : F₁.natDegree = F₂.natDegree) (hn : 2 ≤ F₁.natDegree)
    (hphi : ((Polynomial.X * (Polynomial.derivative F₁) ^ 3) %ₘ F₁).coeff (F₁.natDegree - 1) ≠
            ((Polynomial.X * (Polynomial.derivative F₂) ^ 3) %ₘ F₂).coeff (F₂.natDegree - 1)) :
    @UniqueFactorizationMonoid.moebius (ZMod 2)[X] _ _ (F₁ ^ 2 + Polynomial.X) =
      - @UniqueFactorizationMonoid.moebius (ZMod 2)[X] _ _ (F₂ ^ 2 + Polynomial.X) := by
  set n := F₁.natDegree
  have hdeg₂ : F₂.natDegree = n := hdeg.symm
  have hmu₁ := mu_from_lift_frobSq hF₁ hn
  have hmu₂ := mu_from_lift_frobSq hF₂ (by omega)
  have h15₁ := signedDisc_frobSq_one_or_five hF₁ hn
  have h15₂ := signedDisc_frobSq_one_or_five hF₂ (by omega)
  let G₁ := liftPoly F₁
  let G₂ := liftPoly F₂
  let P₁ := G₁ ^ 2 + Polynomial.X
  let P₂ := G₂ ^ 2 + Polynomial.X
  let Q₁ := G₁ * Polynomial.derivative G₁
  let Q₂ := G₂ * Polynomial.derivative G₂
  set x₁ : ℤ := (Q₁ ^ 3 %ₘ P₁).coeff (2 * n - 1)
  set x₂ : ℤ := (Q₂ ^ 3 %ₘ P₂).coeff (2 * n - 1)
  have hd₁ : (StickelbergerMod8.signedDisc P₁ : ZMod 8) =
      (-1 : ZMod 8) ^ n * (1 + 2 * (n : ZMod 8)) + 4 * (x₁ : ZMod 8) := by
    have h := signedDisc_frobSq_mod8 (liftPoly_monic hF₁) (by rw [liftPoly_natDegree hF₁]; omega)
    rw [liftPoly_natDegree hF₁] at h
    have h4s : (-1 : ZMod 8) ^ n * 4 = 4 := by rw [mul_comm]; exact four_mul_neg_one_pow_zmod8 n
    calc (StickelbergerMod8.signedDisc P₁ : ZMod 8)
        = (-1 : ZMod 8) ^ n * (1 + 2 * (n : ZMod 8) + 4 * (x₁ : ZMod 8)) := h
      _ = (-1 : ZMod 8) ^ n * (1 + 2 * (n : ZMod 8)) + ((-1 : ZMod 8) ^ n * 4) * (x₁ : ZMod 8) := by ring
      _ = (-1 : ZMod 8) ^ n * (1 + 2 * (n : ZMod 8)) + 4 * (x₁ : ZMod 8) := by rw [h4s]
  have hd₂ : (StickelbergerMod8.signedDisc P₂ : ZMod 8) =
      (-1 : ZMod 8) ^ n * (1 + 2 * (n : ZMod 8)) + 4 * (x₂ : ZMod 8) := by
    have h := signedDisc_frobSq_mod8 (liftPoly_monic hF₂) (by rw [liftPoly_natDegree hF₂, hdeg₂]; omega)
    rw [liftPoly_natDegree hF₂, hdeg₂] at h
    have h4s : (-1 : ZMod 8) ^ n * 4 = 4 := by rw [mul_comm]; exact four_mul_neg_one_pow_zmod8 n
    calc (StickelbergerMod8.signedDisc P₂ : ZMod 8)
        = (-1 : ZMod 8) ^ n * (1 + 2 * (n : ZMod 8) + 4 * (x₂ : ZMod 8)) := h
      _ = (-1 : ZMod 8) ^ n * (1 + 2 * (n : ZMod 8)) + ((-1 : ZMod 8) ^ n * 4) * (x₂ : ZMod 8) := by ring
      _ = (-1 : ZMod 8) ^ n * (1 + 2 * (n : ZMod 8)) + 4 * (x₂ : ZMod 8) := by rw [h4s]
  have hc₁ : (x₁ : ZMod 2) = ((Polynomial.X * (Polynomial.derivative F₁) ^ 3) %ₘ F₁).coeff (n - 1) + (n : ZMod 2) :=
    c3_int_cast_zmod2 hF₁ hn
  have hc₂ : (x₂ : ZMod 2) = ((Polynomial.X * (Polynomial.derivative F₂) ^ 3) %ₘ F₂).coeff (n - 1) + (n : ZMod 2) := by
    have h := c3_int_cast_zmod2 hF₂ (by omega)
    rwa [hdeg₂] at h
  have hx_ne : (x₁ : ZMod 2) ≠ (x₂ : ZMod 2) := by
    rw [hc₁, hc₂]
    intro heq
    have hcancel := add_right_cancel heq
    rw [hdeg₂] at hphi
    exact hphi hcancel
  have hdiff_mod2 : ((x₁ - x₂ : ℤ) : ZMod 2) = 1 := by
    push_cast
    have hz : ∀ a b : ZMod 2, a ≠ b → a - b = 1 := by decide
    exact hz _ _ hx_ne
  have hpar : (x₁ - x₂) % 2 = 1 := by
    have h1 : ((x₁ - x₂ : ℤ) : ZMod 2) = ((1 : ℤ) : ZMod 2) := by simpa using hdiff_mod2
    have h2 : (x₁ - x₂) ≡ (1 : ℤ) [ZMOD 2] := (ZMod.intCast_eq_intCast_iff _ _ 2).mp h1
    exact h2
  obtain ⟨k, hk⟩ : ∃ k : ℤ, x₁ - x₂ = 2 * k + 1 := ⟨(x₁ - x₂) / 2, by omega⟩
  have h4diff : 4 * (x₁ : ZMod 8) - 4 * (x₂ : ZMod 8) = 4 := by
    have h1 : (4 : ZMod 8) * (x₁ : ZMod 8) - 4 * (x₂ : ZMod 8) = 4 * ((x₁ - x₂ : ℤ) : ZMod 8) := by
      push_cast; ring
    rw [h1, hk]
    push_cast
    have h8 : (8 : ZMod 8) = 0 := by decide
    calc (4 : ZMod 8) * (2 * (k : ZMod 8) + 1) = 8 * (k : ZMod 8) + 4 := by ring
      _ = 4 := by rw [h8, zero_mul, zero_add]
  have hd_ne : (StickelbergerMod8.signedDisc P₁ : ZMod 8) ≠ (StickelbergerMod8.signedDisc P₂ : ZMod 8) := by
    intro heq
    have hsub : (StickelbergerMod8.signedDisc P₁ : ZMod 8) - (StickelbergerMod8.signedDisc P₂ : ZMod 8) = 0 :=
      sub_eq_zero.mpr heq
    rw [hd₁, hd₂] at hsub
    have h4zero : (4 : ZMod 8) = 0 := by
      calc (4 : ZMod 8) = 4 * (x₁ : ZMod 8) - 4 * (x₂ : ZMod 8) := h4diff.symm
        _ = ((-1 : ZMod 8) ^ n * (1 + 2 * (n : ZMod 8)) + 4 * (x₁ : ZMod 8)) -
            ((-1 : ZMod 8) ^ n * (1 + 2 * (n : ZMod 8)) + 4 * (x₂ : ZMod 8)) := by ring
        _ = 0 := hsub
    exact (by decide : (4 : ZMod 8) ≠ 0) h4zero
  rw [hmu₁, hmu₂]
  rcases h15₁ with h1 | h1 <;> rcases h15₂ with h2 | h2
  · exact absurd (h1.trans h2.symm) hd_ne
  · rw [h1, h2]; decide
  · rw [h1, h2]; decide
  · exact absurd (h1.trans h2.symm) hd_ne

end Conjectures.QuadraticPrimes.F2tFrobeniusMod3VanishingAux.Bridge



namespace Conjectures.QuadraticPrimes.F2tFrobeniusMod3VanishingAux.CFInvolution

open Polynomial

/-! ### Part 1: Basic `(ZMod 2)[X]` arithmetic and even/odd decomposition -/

private lemma z2_add_self (p : (ZMod 2)[X]) : p + p = 0 := by
  ext j
  rw [Polynomial.coeff_add, Polynomial.coeff_zero]
  exact CharTwo.add_self_eq_zero _

private lemma z2_two : (2 : (ZMod 2)[X]) = 0 := by
  rw [show (2 : (ZMod 2)[X]) = 1 + 1 by ring]
  exact z2_add_self 1

private lemma z2_add_cancel_right (p q : (ZMod 2)[X]) : (q + p) + p = q := by
  rw [add_assoc, z2_add_self, add_zero]

private lemma z2_sq_add (p q : (ZMod 2)[X]) : (p + q) ^ 2 = p ^ 2 + q ^ 2 := by
  have h2 := z2_two
  linear_combination (p * q) * h2

private lemma z2_cube_add (p q : (ZMod 2)[X]) :
    (p + q) ^ 3 = p ^ 3 + p ^ 2 * q + p * q ^ 2 + q ^ 3 := by
  have h2 := z2_two
  linear_combination (p ^ 2 * q + p * q ^ 2) * h2

private lemma z2_deriv_sq (p : (ZMod 2)[X]) : Polynomial.derivative (p ^ 2) = 0 := by
  rw [Polynomial.derivative_pow]
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  rw [show (2 : ZMod 2) = 0 by decide, map_zero, zero_mul, zero_mul]

private lemma z2_monic_of_ne_zero {p : (ZMod 2)[X]} (hp : p ≠ 0) : p.Monic := by
  rw [Polynomial.Monic]
  have hlc : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
  have hz : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
  exact hz p.leadingCoeff hlc

private lemma z2_sq_monomial (k : ℕ) (a : ZMod 2) :
    (Polynomial.monomial k a) ^ 2 = Polynomial.monomial (2 * k) a := by
  rw [sq, Polynomial.monomial_mul_monomial, ← two_mul]
  have ha : ∀ x : ZMod 2, x * x = x := by decide
  rw [ha a]

private lemma z2_coeff_sq_even (p : (ZMod 2)[X]) (i : ℕ) :
    (p ^ 2).coeff (2 * i) = p.coeff i := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [z2_sq_add, Polynomial.coeff_add, Polynomial.coeff_add, ihp, ihq]
  | monomial k a =>
    rw [z2_sq_monomial, Polynomial.coeff_monomial, Polynomial.coeff_monomial]
    by_cases h : k = i
    · subst h; simp
    · have h2 : 2 * k ≠ 2 * i := by omega
      simp [h, h2]

private lemma z2_coeff_sq_odd (p : (ZMod 2)[X]) (i : ℕ) :
    (p ^ 2).coeff (2 * i + 1) = 0 := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [z2_sq_add, Polynomial.coeff_add, ihp, ihq, add_zero]
  | monomial k a =>
    rw [z2_sq_monomial, Polynomial.coeff_monomial]
    have h2 : 2 * k ≠ 2 * i + 1 := by omega
    simp [h2]

private lemma z2_natDegree_add_lt_of_eq {p q : (ZMod 2)[X]}
    (hp : p.Monic) (hq : q.Monic) (hd : p.natDegree = q.natDegree) :
    p + q = 0 ∨ (p + q).natDegree < p.natDegree := by
  by_cases h0 : p + q = 0
  · exact Or.inl h0
  · right
    have hle : (p + q).natDegree ≤ p.natDegree :=
      le_trans (Polynomial.natDegree_add_le p q) (by rw [hd, max_self])
    have hne : (p + q).natDegree ≠ p.natDegree := by
      intro heq
      have hlc : (p + q).coeff (p + q).natDegree ≠ 0 :=
        Polynomial.leadingCoeff_ne_zero.mpr h0
      rw [heq, Polynomial.coeff_add, hp.coeff_natDegree, hd, hq.coeff_natDegree] at hlc
      exact hlc (by decide)
    omega

private lemma monic_add_of_natDegree_lt {A B : (ZMod 2)[X]}
    (hA : A.Monic) (hlt : B = 0 ∨ B.natDegree < A.natDegree) :
    (A + B).Monic ∧ (A + B).natDegree = A.natDegree := by
  rcases hlt with rfl | hlt
  · simp [hA]
  · have hdeg : B.degree < A.degree := by
      by_cases hB : B = 0
      · rw [hB, Polynomial.degree_zero, Polynomial.degree_eq_natDegree hA.ne_zero]
        exact WithBot.bot_lt_coe _
      · rw [Polynomial.degree_eq_natDegree hB, Polynomial.degree_eq_natDegree hA.ne_zero]
        exact WithBot.coe_lt_coe.mpr hlt
    exact ⟨hA.add_of_left hdeg, Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt⟩

private noncomputable def evenPart (F : (ZMod 2)[X]) : (ZMod 2)[X] :=
  ∑ i ∈ Finset.range (F.natDegree / 2 + 1),
    Polynomial.C (F.coeff (2 * i)) * Polynomial.X ^ i

private noncomputable def oddPart (F : (ZMod 2)[X]) : (ZMod 2)[X] :=
  ∑ i ∈ Finset.range (F.natDegree / 2 + 1),
    Polynomial.C (F.coeff (2 * i + 1)) * Polynomial.X ^ i

private lemma evenPart_coeff (F : (ZMod 2)[X]) (i : ℕ) :
    (evenPart F).coeff i = F.coeff (2 * i) := by
  unfold evenPart
  have hsum : (∑ j ∈ Finset.range (F.natDegree / 2 + 1),
      Polynomial.C (F.coeff (2 * j)) * Polynomial.X ^ j).coeff i =
      ∑ j ∈ Finset.range (F.natDegree / 2 + 1),
        (Polynomial.C (F.coeff (2 * j)) * Polynomial.X ^ j).coeff i :=
    map_sum (Polynomial.lcoeff (ZMod 2) i) _ _
  rw [hsum]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  by_cases hi : i < F.natDegree / 2 + 1
  · rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hne; simp [Ne.symm hne]
    · intro hnot; exact absurd (Finset.mem_range.mpr hi) hnot
  · rw [Finset.sum_eq_zero]
    · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
    · intro j hj
      rw [Finset.mem_range] at hj
      have hne : i ≠ j := by omega
      simp [hne]

private lemma oddPart_coeff (F : (ZMod 2)[X]) (i : ℕ) :
    (oddPart F).coeff i = F.coeff (2 * i + 1) := by
  unfold oddPart
  have hsum : (∑ j ∈ Finset.range (F.natDegree / 2 + 1),
      Polynomial.C (F.coeff (2 * j + 1)) * Polynomial.X ^ j).coeff i =
      ∑ j ∈ Finset.range (F.natDegree / 2 + 1),
        (Polynomial.C (F.coeff (2 * j + 1)) * Polynomial.X ^ j).coeff i :=
    map_sum (Polynomial.lcoeff (ZMod 2) i) _ _
  rw [hsum]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  by_cases hi : i < F.natDegree / 2 + 1
  · rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hne; simp [Ne.symm hne]
    · intro hnot; exact absurd (Finset.mem_range.mpr hi) hnot
  · rw [Finset.sum_eq_zero]
    · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
    · intro j hj
      rw [Finset.mem_range] at hj
      have hne : i ≠ j := by omega
      simp [hne]

private lemma evenPart_oddPart_eq (F : (ZMod 2)[X]) :
    (evenPart F) ^ 2 + Polynomial.X * (oddPart F) ^ 2 = F := by
  ext k
  rw [Polynomial.coeff_add]
  rcases Nat.even_or_odd k with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · rw [← two_mul, z2_coeff_sq_even, evenPart_coeff]
    rcases i with _ | i
    · simp
    · rw [show 2 * (i + 1) = (2 * i + 1) + 1 by omega, Polynomial.coeff_X_mul,
        z2_coeff_sq_odd, add_zero]
  · rw [z2_coeff_sq_odd, zero_add, Polynomial.coeff_X_mul, z2_coeff_sq_even, oddPart_coeff]

private lemma evenPart_of_decomp (E O : (ZMod 2)[X]) :
    evenPart (E ^ 2 + Polynomial.X * O ^ 2) = E := by
  ext i
  rw [evenPart_coeff, Polynomial.coeff_add, z2_coeff_sq_even]
  rcases i with _ | i
  · simp
  · rw [show 2 * (i + 1) = (2 * i + 1) + 1 by omega, Polynomial.coeff_X_mul,
      z2_coeff_sq_odd, add_zero]

private lemma oddPart_of_decomp (E O : (ZMod 2)[X]) :
    oddPart (E ^ 2 + Polynomial.X * O ^ 2) = O := by
  ext i
  rw [oddPart_coeff, Polynomial.coeff_add, z2_coeff_sq_odd, zero_add,
    Polynomial.coeff_X_mul, z2_coeff_sq_even]

private lemma evenPart_monic_deg_of_even {F : (ZMod 2)[X]} (hF : F.Monic)
    (hev : F.natDegree % 2 = 0) :
    (evenPart F).Monic ∧ (evenPart F).natDegree = F.natDegree / 2 ∧
      (oddPart F = 0 ∨ (oddPart F).natDegree < F.natDegree / 2) := by
  have hdE : (evenPart F).natDegree = F.natDegree / 2 := by
    refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
    · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_
      rw [evenPart_coeff]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    · rw [evenPart_coeff, show 2 * (F.natDegree / 2) = F.natDegree by omega, hF.coeff_natDegree]
      decide
  have hmE : (evenPart F).Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hdE, evenPart_coeff,
      show 2 * (F.natDegree / 2) = F.natDegree by omega, hF.coeff_natDegree]
  have hO : oddPart F = 0 ∨ (oddPart F).natDegree < F.natDegree / 2 := by
    by_cases h0 : oddPart F = 0
    · exact Or.inl h0
    · right
      by_contra hge
      push Not at hge
      have hlc : (oddPart F).coeff (oddPart F).natDegree ≠ 0 :=
        Polynomial.leadingCoeff_ne_zero.mpr h0
      rw [oddPart_coeff] at hlc
      exact hlc (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega))
  exact ⟨hmE, hdE, hO⟩

private lemma oddPart_monic_deg_of_odd {F : (ZMod 2)[X]} (hF : F.Monic)
    (hodd : F.natDegree % 2 = 1) :
    (oddPart F).Monic ∧ (oddPart F).natDegree = F.natDegree / 2 ∧
      (evenPart F = 0 ∨ (evenPart F).natDegree ≤ F.natDegree / 2) := by
  have hdO : (oddPart F).natDegree = F.natDegree / 2 := by
    refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
    · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_
      rw [oddPart_coeff]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    · rw [oddPart_coeff, show 2 * (F.natDegree / 2) + 1 = F.natDegree by omega, hF.coeff_natDegree]
      decide
  have hmO : (oddPart F).Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hdO, oddPart_coeff,
      show 2 * (F.natDegree / 2) + 1 = F.natDegree by omega, hF.coeff_natDegree]
  have hE : evenPart F = 0 ∨ (evenPart F).natDegree ≤ F.natDegree / 2 := by
    by_cases h0 : evenPart F = 0
    · exact Or.inl h0
    · right
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_
      rw [evenPart_coeff]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  exact ⟨hmO, hdO, hE⟩

/-! ### Part 2: Pure-polynomial top remainder coefficient `res P Q` -/

private noncomputable def res (P Q : (ZMod 2)[X]) : ZMod 2 :=
  (P %ₘ Q).coeff (Q.natDegree - 1)

private lemma coeff_mul_top {A B : (ZMod 2)[X]} {a b : ℕ}
    (hA : A.natDegree ≤ a) (hB : B.natDegree ≤ b) :
    (A * B).coeff (a + b) = A.coeff a * B.coeff b := by
  rw [Polynomial.coeff_mul]
  rw [Finset.sum_eq_single (a, b)]
  · intro x hx hne
    rw [Finset.mem_antidiagonal] at hx
    rcases lt_or_gt_of_ne (fun h : x.1 = a => hne (Prod.ext h (by omega))) with hlt | hgt
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hB (by omega)), mul_zero]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hA hgt), zero_mul]
  · intro hnot
    exact absurd (Finset.mem_antidiagonal.mpr (rfl : a + b = a + b)) hnot

private lemma modByMonic_eq_of_sub_dvd {A Q r : (ZMod 2)[X]}
    (hQ : Q.Monic) (hr : r = 0 ∨ r.natDegree < Q.natDegree) (q : (ZMod 2)[X])
    (heq : A = Q * q + r) : A %ₘ Q = r := by
  have hQq : Q * q %ₘ Q = 0 := (Polynomial.modByMonic_eq_zero_iff_dvd hQ).mpr (dvd_mul_right Q q)
  rw [heq, Polynomial.add_modByMonic, hQq, zero_add]
  have hdeg : r.degree < Q.degree := by
    rcases hr with rfl | hlt
    · rw [Polynomial.degree_zero, Polynomial.degree_eq_natDegree hQ.ne_zero]
      exact WithBot.bot_lt_coe _
    · by_cases hr0 : r = 0
      · rw [hr0, Polynomial.degree_zero, Polynomial.degree_eq_natDegree hQ.ne_zero]
        exact WithBot.bot_lt_coe _
      · rw [Polynomial.degree_eq_natDegree hr0, Polynomial.degree_eq_natDegree hQ.ne_zero]
        exact WithBot.coe_lt_coe.mpr hlt
  exact (Polynomial.modByMonic_eq_self_iff hQ).mpr hdeg

private lemma divByMonic_eq_of_lt {A Q q r : (ZMod 2)[X]}
    (hQ : Q.Monic) (hr : r = 0 ∨ r.natDegree < Q.natDegree)
    (heq : A = Q * q + r) : A /ₘ Q = q := by
  have hmod : A %ₘ Q = r := modByMonic_eq_of_sub_dvd hQ hr q heq
  have hdiv := Polynomial.modByMonic_add_div A Q
  rw [hmod] at hdiv
  have hmul : Q * (A /ₘ Q) = Q * q := by
    linear_combination hdiv + heq
  exact mul_left_cancel₀ hQ.ne_zero hmul

private lemma res_add (P₁ P₂ Q : (ZMod 2)[X]) :
    res (P₁ + P₂) Q = res P₁ Q + res P₂ Q := by
  unfold res
  rw [Polynomial.add_modByMonic, Polynomial.coeff_add]

private lemma res_mul_right_zero {Q : (ZMod 2)[X]} (hQ : Q.Monic) (A : (ZMod 2)[X]) :
    res (Q * A) Q = 0 := by
  unfold res
  rw [(Polynomial.modByMonic_eq_zero_iff_dvd hQ).mpr (dvd_mul_right Q A), Polynomial.coeff_zero]

private lemma res_mul_cancel_left {M P Q : (ZMod 2)[X]} (hM : M.Monic) (hQ : Q.Monic) :
    res (M * P) (M * Q) = res P Q := by
  by_cases hQ0 : Q.natDegree = 0
  · have hQ1 : Q = 1 := Polynomial.eq_one_of_monic_natDegree_zero hQ hQ0
    subst hQ1
    rw [mul_one, res_mul_right_zero hM]
    unfold res
    rw [Polynomial.modByMonic_one, Polynomial.coeff_zero]
  · have hQpos : 1 ≤ Q.natDegree := by omega
    have hMQ : (M * Q).Monic := hM.mul hQ
    have hMQ_deg : (M * Q).natDegree = M.natDegree + Q.natDegree := hM.natDegree_mul hQ
    set r := P %ₘ Q
    set q := P /ₘ Q
    have hdiv : r + Q * q = P := Polynomial.modByMonic_add_div P Q
    have hr_lt : r = 0 ∨ r.natDegree < Q.natDegree := by
      by_cases hr0 : r = 0
      · exact Or.inl hr0
      · right
        have hlt := Polynomial.degree_modByMonic_lt P hQ
        rw [Polynomial.degree_eq_natDegree hr0, Polynomial.degree_eq_natDegree hQ.ne_zero] at hlt
        exact WithBot.coe_lt_coe.mp hlt
    have hMr_lt : M * r = 0 ∨ (M * r).natDegree < (M * Q).natDegree := by
      rcases hr_lt with hr0 | hlt
      · left; rw [hr0, mul_zero]
      · right
        rw [hMQ_deg]
        calc (M * r).natDegree ≤ M.natDegree + r.natDegree := Polynomial.natDegree_mul_le
          _ < M.natDegree + Q.natDegree := by omega
    have hmod : (M * P) %ₘ (M * Q) = M * r := by
      refine modByMonic_eq_of_sub_dvd hMQ hMr_lt q ?_
      linear_combination -M * hdiv
    have hr_le : r.natDegree ≤ Q.natDegree - 1 := by
      rcases hr_lt with hr0 | hlt
      · rw [hr0, Polynomial.natDegree_zero]; omega
      · omega
    unfold res
    rw [hmod, hMQ_deg, show M.natDegree + Q.natDegree - 1 = M.natDegree + (Q.natDegree - 1) by omega,
      coeff_mul_top le_rfl hr_le, hM.coeff_natDegree, one_mul]

private lemma res_eq_zero_of_natDegree_lt {P Q : (ZMod 2)[X]} (hQ : Q.Monic)
    (h : P = 0 ∨ P.natDegree + 1 < Q.natDegree) : res P Q = 0 := by
  rcases h with rfl | hlt
  · unfold res; simp
  · have hmod : P %ₘ Q = P := modByMonic_eq_of_sub_dvd hQ (Or.inr (by omega)) 0 (by simp)
    unfold res
    rw [hmod]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

private lemma res_eq_one_of_natDegree_eq {P Q : (ZMod 2)[X]} (hP : P.Monic) (hQ : Q.Monic)
    (h : P.natDegree + 1 = Q.natDegree) : res P Q = 1 := by
  have hmod : P %ₘ Q = P := modByMonic_eq_of_sub_dvd hQ (Or.inr (by omega)) 0 (by simp)
  unfold res
  rw [hmod, show Q.natDegree - 1 = P.natDegree by omega, hP.coeff_natDegree]

private lemma res_frob_decomp {F H G E₀ E₁ : (ZMod 2)[X]}
    (hF : F.Monic) (hH : H.Monic)
    (hrep : F = H * E₀ ^ 2 + G * E₁ ^ 2)
    (hwr : H * Polynomial.derivative G + Polynomial.derivative H * G = 1) :
    res (Polynomial.X * (Polynomial.derivative F) ^ 3) F =
      res (Polynomial.X * (F ^ 2 * (Polynomial.derivative H) ^ 3 +
          F * (Polynomial.derivative H) ^ 2 * E₁ ^ 2 +
          Polynomial.derivative H * E₁ ^ 4)) (H ^ 3) +
      res (Polynomial.X * E₁ ^ 6) (H ^ 3 * F) := by
  have hF' : Polynomial.derivative F =
      Polynomial.derivative H * E₀ ^ 2 + Polynomial.derivative G * E₁ ^ 2 := by
    rw [hrep, Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_mul,
      z2_deriv_sq E₀, z2_deriv_sq E₁, mul_zero, mul_zero, add_zero, add_zero]
  have hFH' : H * Polynomial.derivative F = F * Polynomial.derivative H + E₁ ^ 2 := by
    have h2 := z2_two
    rw [hF', hrep]
    linear_combination E₁ ^ 2 * hwr - (Polynomial.derivative H * G * E₁ ^ 2) * h2
  have hcube : H ^ 3 * (Polynomial.derivative F) ^ 3 =
      F * (F ^ 2 * (Polynomial.derivative H) ^ 3 +
          F * (Polynomial.derivative H) ^ 2 * E₁ ^ 2 +
          Polynomial.derivative H * E₁ ^ 4) + E₁ ^ 6 := by
    have h1 : (H * Polynomial.derivative F) ^ 3 = (F * Polynomial.derivative H + E₁ ^ 2) ^ 3 :=
      congrArg (· ^ 3) hFH'
    rw [mul_pow, z2_cube_add] at h1
    rw [h1]
    ring
  have hH3 : (H ^ 3).Monic := hH.pow 3
  rw [← res_mul_cancel_left hH3 hF]
  have hmul : H ^ 3 * (Polynomial.X * (Polynomial.derivative F) ^ 3) =
      F * (Polynomial.X * (F ^ 2 * (Polynomial.derivative H) ^ 3 +
          F * (Polynomial.derivative H) ^ 2 * E₁ ^ 2 +
          Polynomial.derivative H * E₁ ^ 4)) + Polynomial.X * E₁ ^ 6 := by
    calc H ^ 3 * (Polynomial.X * (Polynomial.derivative F) ^ 3)
        = Polynomial.X * (H ^ 3 * (Polynomial.derivative F) ^ 3) := by ring
      _ = Polynomial.X * (F * (F ^ 2 * (Polynomial.derivative H) ^ 3 +
            F * (Polynomial.derivative H) ^ 2 * E₁ ^ 2 +
            Polynomial.derivative H * E₁ ^ 4) + E₁ ^ 6) := by rw [hcube]
      _ = _ := by ring
  rw [hmul, res_add]
  congr 1
  rw [mul_comm (H ^ 3) F, res_mul_cancel_left hF hH3]

/-! ### Part 3: Local flip and unified continued-fraction involution `cfFlip` -/

private noncomputable def localFlip (n : ℕ) (Ek Ek1 Hk : (ZMod 2)[X]) :
    (ZMod 2)[X] × (ZMod 2)[X] :=
  let h := Hk.natDegree
  let s := (n - 3 * h) / 2
  if Ek1 = 0 ∨ 3 * Ek1.natDegree + 1 ≤ 3 * h + s then
    (Ek, Ek1 + Polynomial.X ^ ((s - 1) / 3) * Hk)
  else
    let d := Ek1.natDegree - h
    let j := 2 * s - 3 * d - 1
    (Ek + Polynomial.X ^ j * Hk, Ek1)

private def StateInv (n : ℕ) (Ek Ek1 Hk Gk : (ZMod 2)[X]) : Prop :=
  Hk.Monic ∧ Ek.Monic ∧
  2 * Ek.natDegree + Hk.natDegree = n ∧
  3 * Hk.natDegree ≤ n ∧
  Hk * Polynomial.derivative Gk + Polynomial.derivative Hk * Gk = 1 ∧
  ( ((Gk = 0 ∨ Gk.natDegree ≤ Hk.natDegree) ∧ (Ek1 = 0 ∨ Ek1.natDegree < Ek.natDegree)) ∨
    (Hk = 1 ∧ Gk = Polynomial.X ∧ (Ek1 = 0 ∨ Ek1.natDegree < Ek.natDegree)) ∨
    (Hk = Polynomial.X ∧ Gk = 1 ∧ (Ek1 = 0 ∨ Ek1.natDegree ≤ Ek.natDegree)) )

private lemma stateInv_F_monic_deg {n : ℕ} {Ek Ek1 Hk Gk : (ZMod 2)[X]}
    (hinv : StateInv n Ek Ek1 Hk Gk)
    (hstrict : Ek1 = 0 ∨ Ek1.natDegree < Ek.natDegree) :
    (Hk * Ek ^ 2 + Gk * Ek1 ^ 2).Monic ∧
      (Hk * Ek ^ 2 + Gk * Ek1 ^ 2).natDegree = n := by
  rcases hinv with ⟨hHk, hEk, hdeg, _, _, hcases⟩
  have h1m : (Hk * Ek ^ 2).Monic := hHk.mul (hEk.pow 2)
  have h1d : (Hk * Ek ^ 2).natDegree = n := by
    rw [hHk.natDegree_mul (hEk.pow 2), Polynomial.natDegree_pow]; omega
  have hG_le : Gk = 0 ∨ Gk.natDegree ≤ Hk.natDegree + 1 := by
    rcases hcases with ⟨hG, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
    · rcases hG with rfl | hle
      · exact Or.inl rfl
      · exact Or.inr (by omega)
    · right; simp
    · right; simp
  have h2lt : Gk * Ek1 ^ 2 = 0 ∨ (Gk * Ek1 ^ 2).natDegree < (Hk * Ek ^ 2).natDegree := by
    rcases hstrict with rfl | hlt
    · left; simp
    · rcases hG_le with rfl | hGle
      · left; simp
      · right
        rw [h1d]
        calc (Gk * Ek1 ^ 2).natDegree
            ≤ Gk.natDegree + (Ek1 ^ 2).natDegree := Polynomial.natDegree_mul_le
          _ ≤ (Hk.natDegree + 1) + 2 * Ek1.natDegree := by
              have := Polynomial.natDegree_pow_le (p := Ek1) (n := 2)
              omega
          _ < n := by omega
  have hres := monic_add_of_natDegree_lt h1m h2lt
  exact ⟨hres.1, hres.2.trans h1d⟩

private lemma localFlip_props {n : ℕ} (hn3 : n % 3 = 2) {Ek Ek1 Hk Gk : (ZMod 2)[X]}
    (hinv : StateInv n Ek Ek1 Hk Gk)
    (hstop : Ek1 = 0 ∨ 3 * (Hk * (Ek /ₘ Ek1) ^ 2 + Gk).natDegree > n) :
    let p := localFlip n Ek Ek1 Hk
    let F := Hk * Ek ^ 2 + Gk * Ek1 ^ 2
    let F' := Hk * p.1 ^ 2 + Gk * p.2 ^ 2
    p.1.Monic ∧ p.1.natDegree = Ek.natDegree ∧
    (p.2 = 0 ∨ p.2.natDegree < Ek.natDegree) ∧
    (p.2 = 0 ∨ 3 * (Hk * (p.1 /ₘ p.2) ^ 2 + Gk).natDegree > n) ∧
    localFlip n p.1 p.2 Hk = (Ek, Ek1) ∧
    res (Polynomial.X * (Polynomial.derivative F') ^ 3) F' =
      res (Polynomial.X * (Polynomial.derivative F) ^ 3) F + 1 := by
  have ⟨hHk, hEk, hdeg, h3h, hwr, hcases⟩ := hinv
  set h := Hk.natDegree
  set s := (n - 3 * h) / 2
  have h2s : 2 * s = n - 3 * h := by omega
  have hs1 : s % 3 = 1 := by omega
  have hs_pos : 1 ≤ s := by omega
  have hEk_deg : Ek.natDegree = h + s := by omega
  have hG_deg : Gk = 0 ∨ Gk.natDegree ≤ Hk.natDegree + 1 := by
    rcases hcases with ⟨hG, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
    · rcases hG with rfl | hle
      · exact Or.inl rfl
      · exact Or.inr (by omega)
    · right; simp
    · right; simp
  -- Step A: Show Ek1 = 0 ∨ Ek1.natDegree < Ek.natDegree, AND if Ek1 ≠ 0, 3 * Ek1.natDegree ≤ 3 * h + 2 * s - 1
  have hstep_natDeg : ∀ {A B : (ZMod 2)[X]}, A.Monic → A.natDegree = Ek.natDegree →
      B ≠ 0 → (B.natDegree < A.natDegree ∨ (Hk = Polynomial.X ∧ Gk = 1 ∧ B.natDegree ≤ A.natDegree)) →
      (Hk * (A /ₘ B) ^ 2 + Gk).natDegree = h + 2 * (A.natDegree - B.natDegree) := by
    intro A B hA hAd hB0 hBle
    have hBm : B.Monic := z2_monic_of_ne_zero hB0
    set Q := A /ₘ B
    have hAB_le : B.natDegree ≤ A.natDegree := by
      rcases hBle with hlt | ⟨_, _, hle⟩ <;> omega
    have hQ_ne : Q ≠ 0 := by
      intro hQ0
      have hdiv := Polynomial.modByMonic_add_div A B
      rw [show A /ₘ B = Q from rfl, hQ0, mul_zero, add_zero] at hdiv
      have hlt := Polynomial.degree_modByMonic_lt A hBm
      rw [hdiv, Polynomial.degree_eq_natDegree hA.ne_zero, Polynomial.degree_eq_natDegree hB0] at hlt
      have : A.natDegree < B.natDegree := WithBot.coe_lt_coe.mp hlt
      omega
    have hQm : Q.Monic := z2_monic_of_ne_zero hQ_ne
    have hQ_deg : Q.natDegree = A.natDegree - B.natDegree := by
      have hdiv := Polynomial.modByMonic_add_div A B
      have hR_lt : A %ₘ B = 0 ∨ (A %ₘ B).natDegree < B.natDegree := by
        by_cases hr0 : A %ₘ B = 0
        · exact Or.inl hr0
        · right
          have hlt := Polynomial.degree_modByMonic_lt A hBm
          rw [Polynomial.degree_eq_natDegree hr0, Polynomial.degree_eq_natDegree hB0] at hlt
          exact WithBot.coe_lt_coe.mp hlt
      have hBQ_m : (B * Q).Monic := hBm.mul hQm
      have hBQ_d : (B * Q).natDegree = B.natDegree + Q.natDegree := hBm.natDegree_mul hQm
      have hlt' : A %ₘ B = 0 ∨ (A %ₘ B).natDegree < (B * Q).natDegree := by
        rcases hR_lt with hr0 | hlt
        · exact Or.inl hr0
        · right; omega
      have hsum := (monic_add_of_natDegree_lt hBQ_m hlt').2
      rw [add_comm, hdiv] at hsum
      omega
    have hHQ2_m : (Hk * Q ^ 2).Monic := hHk.mul (hQm.pow 2)
    have hHQ2_d : (Hk * Q ^ 2).natDegree = h + 2 * Q.natDegree := by
      rw [hHk.natDegree_mul (hQm.pow 2), Polynomial.natDegree_pow]
    have hGlt : Gk = 0 ∨ Gk.natDegree < (Hk * Q ^ 2).natDegree := by
      rcases hcases with ⟨hG, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
      · rcases hG with rfl | hle
        · exact Or.inl rfl
        · right
          rcases hBle with hlt | ⟨hHX, hG1, _⟩
          · omega
          · rw [hG1, Polynomial.natDegree_one, hHQ2_d]
            change 0 < Hk.natDegree + 2 * Q.natDegree
            rw [hHX, Polynomial.natDegree_X]
            omega
      · right
        have hlt : B.natDegree < A.natDegree := by
          rcases hBle with hlt | ⟨hHX, _, _⟩
          · exact hlt
          · have : (1 : (ZMod 2)[X]).natDegree = (Polynomial.X : (ZMod 2)[X]).natDegree :=
              congrArg Polynomial.natDegree hHX
            simp at this
        simp only [Polynomial.natDegree_X, hHQ2_d, h, Polynomial.natDegree_one]
        omega
      · right
        simp only [Polynomial.natDegree_one, hHQ2_d, h, Polynomial.natDegree_X]
        omega
    have hres := (monic_add_of_natDegree_lt hHQ2_m hGlt).2
    rw [hres, hHQ2_d, hQ_deg]
  have hEk1_strict : Ek1 = 0 ∨ Ek1.natDegree < Ek.natDegree := by
    rcases hcases with ⟨_, hlt⟩ | ⟨_, _, hlt⟩ | ⟨hHX, hG1, hle⟩
    · exact hlt
    · exact hlt
    · rcases hle with rfl | hle
      · exact Or.inl rfl
      · by_cases h0 : Ek1 = 0
        · exact Or.inl h0
        · right
          by_contra hge
          have heq : Ek1.natDegree = Ek.natDegree := by omega
          rcases hstop with h0' | hgt
          · exact h0 h0'
          · have hnd := hstep_natDeg hEk rfl h0 (Or.inr ⟨hHX, hG1, hle⟩)
            rw [hnd, heq, Nat.sub_self, mul_zero, add_zero] at hgt
            omega
  have hEk1_bound : Ek1 = 0 ∨ 3 * Ek1.natDegree < 3 * h + 2 * s := by
    rcases hstop with h0 | hgt
    · exact Or.inl h0
    · by_cases h0 : Ek1 = 0
      · exact Or.inl h0
      · right
        have hlt : Ek1.natDegree < Ek.natDegree := by
          rcases hEk1_strict with h0' | hlt
          · exact absurd h0' h0
          · exact hlt
        have hnd := hstep_natDeg hEk rfl h0 (Or.inl hlt)
        rw [hnd] at hgt
        omega
  -- Helper: check the stopping condition for any Ek', Ek1' with Ek'.natDegree = Ek.natDegree
  -- and Ek1' = 0 ∨ 3 * Ek1'.natDegree < 3 * h + 2 * s
  have hmk_stop : ∀ {A B : (ZMod 2)[X]}, A.Monic → A.natDegree = Ek.natDegree →
      (B = 0 ∨ 3 * B.natDegree < 3 * h + 2 * s) →
      (B = 0 ∨ B.natDegree < A.natDegree) ∧
      (B = 0 ∨ 3 * (Hk * (A /ₘ B) ^ 2 + Gk).natDegree > n) := by
    intro A B hA hAd hBbd
    have hBlt : B = 0 ∨ B.natDegree < A.natDegree := by
      rcases hBbd with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr (by omega)
    refine ⟨hBlt, ?_⟩
    rcases hBbd with rfl | hlt
    · exact Or.inl rfl
    · by_cases h0 : B = 0
      · exact Or.inl h0
      · right
        have hnd := hstep_natDeg hA hAd h0 (Or.inl (by rcases hBlt with h0' | h1; exact absurd h0' h0; exact h1))
        rw [hnd]
        omega
  -- Now split into Case 1 and Case 2 of localFlip!
  set F := Hk * Ek ^ 2 + Gk * Ek1 ^ 2
  have hFm_d := stateInv_F_monic_deg hinv hEk1_strict
  have hFm : F.Monic := hFm_d.1
  have hFd : F.natDegree = n := hFm_d.2
  have hH3m : (Hk ^ 3).Monic := hHk.pow 3
  have hH3Fm : (Hk ^ 3 * F).Monic := hH3m.mul hFm
  have hH3Fd : (Hk ^ 3 * F).natDegree = 6 * h + 2 * s := by
    rw [hH3m.natDegree_mul hFm, Polynomial.natDegree_pow, hFd]; omega
  by_cases hc1 : Ek1 = 0 ∨ 3 * Ek1.natDegree + 1 ≤ 3 * h + s
  · -- CASE 1: Ek' = Ek, Ek1' = Ek1 + X^t * Hk
    set t := (s - 1) / 3
    have h3t : 3 * t + 1 = s := by omega
    set P := Polynomial.X ^ t * Hk
    have hPm : P.Monic := (Polynomial.monic_X_pow t).mul hHk
    have hPd : P.natDegree = h + t := by
      rw [(Polynomial.monic_X_pow t).natDegree_mul hHk, Polynomial.natDegree_X_pow]; omega
    set Ek1' := Ek1 + P
    set F' := Hk * Ek ^ 2 + Gk * Ek1' ^ 2
    have hlf1 : localFlip n Ek Ek1 Hk = (Ek, Ek1') := by
      unfold localFlip
      change (if Ek1 = 0 ∨ 3 * Ek1.natDegree + 1 ≤ 3 * h + s then (Ek, Ek1') else _) = (Ek, Ek1')
      rw [ite_eq_left hc1]
    have hEk1_le : Ek1 = 0 ∨ Ek1.natDegree ≤ h + t := by
      rcases hc1 with rfl | hle
      · exact Or.inl rfl
      · exact Or.inr (by omega)
    -- Either (Ek1 = 0 ∨ deg Ek1 < h + t) and (Ek1' monic deg h + t),
    -- OR (Ek1 monic deg h + t) and (Ek1' = 0 ∨ deg Ek1' < h + t)!
    have hswap : ((Ek1 = 0 ∨ Ek1.natDegree < h + t) ∧ Ek1'.Monic ∧ Ek1'.natDegree = h + t) ∨
        (Ek1.Monic ∧ Ek1.natDegree = h + t ∧ (Ek1' = 0 ∨ Ek1'.natDegree < h + t)) := by
      rcases hEk1_le with rfl | hle
      · left; exact ⟨Or.inl rfl, by simp [Ek1', hPm], by simp [Ek1', hPd]⟩
      · by_cases h0 : Ek1 = 0
        · left; exact ⟨Or.inl h0, by simp [Ek1', h0, hPm], by simp [Ek1', h0, hPd]⟩
        · by_cases heq : Ek1.natDegree = h + t
          · right
            have hE1m : Ek1.Monic := z2_monic_of_ne_zero h0
            have hlt' := z2_natDegree_add_lt_of_eq hE1m hPm (by rw [heq, hPd])
            rw [heq] at hlt'
            exact ⟨hE1m, heq, hlt'⟩
          · left
            have hlt : Ek1.natDegree < P.natDegree := by omega
            have hm' := monic_add_of_natDegree_lt hPm (Or.inr hlt)
            rw [add_comm] at hm'
            exact ⟨Or.inr (by omega), hm'.1, hm'.2.trans hPd⟩
    have hc1' : Ek1' = 0 ∨ 3 * Ek1'.natDegree + 1 ≤ 3 * h + s := by
      rcases hswap with ⟨_, _, hd'⟩ | ⟨_, _, hlt'⟩
      · right; omega
      · rcases hlt' with h0' | hlt'
        · exact Or.inl h0'
        · right; omega
    have hbd' : Ek1' = 0 ∨ 3 * Ek1'.natDegree < 3 * h + 2 * s := by
      rcases hc1' with h0' | hle'
      · exact Or.inl h0'
      · right; omega
    have hst' := hmk_stop hEk rfl hbd'
    have hinv' : StateInv n Ek Ek1' Hk Gk := by
      refine ⟨hHk, hEk, hdeg, h3h, hwr, ?_⟩
      rcases hcases with ⟨hG, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
      · exact Or.inl ⟨hG, hst'.1⟩
      · exact Or.inr (Or.inl ⟨rfl, rfl, hst'.1⟩)
      · exact Or.inr (Or.inr ⟨rfl, rfl, by rcases hst'.1 with h0 | h1; exact Or.inl h0; exact Or.inr h1.le⟩)
    have hF'm_d := stateInv_F_monic_deg hinv' hst'.1
    have hF'm : F'.Monic := hF'm_d.1
    have hF'd : F'.natDegree = n := hF'm_d.2
    have hH3F'm : (Hk ^ 3 * F').Monic := hH3m.mul hF'm
    have hH3F'd : (Hk ^ 3 * F').natDegree = 6 * h + 2 * s := by
      rw [hH3m.natDegree_mul hF'm, Polynomial.natDegree_pow, hF'd]; omega
    dsimp only
    rw [hlf1]
    dsimp only
    refine ⟨hEk, rfl, hst'.1, hst'.2, ?_, ?_⟩
    · unfold localFlip
      change (if Ek1' = 0 ∨ 3 * Ek1'.natDegree + 1 ≤ 3 * h + s then (Ek, Ek1' + P) else _) = (Ek, Ek1)
      rw [ite_eq_left hc1']
      ext <;> simp [Ek1', z2_add_cancel_right]
    · -- Prove res (X * F'^3) F' = res (X * F^3) F + 1!
      rw [res_frob_decomp hF'm hHk (rfl : F' = Hk * Ek ^ 2 + Gk * Ek1' ^ 2) hwr,
        res_frob_decomp hFm hHk (rfl : F = Hk * Ek ^ 2 + Gk * Ek1 ^ 2) hwr]
      -- Step 1: Show the Hk^3-modulus terms are EQUAL (difference is a multiple of Hk^3)!
      have hH3_eq :
          res (Polynomial.X * (F' ^ 2 * (Polynomial.derivative Hk) ^ 3 +
            F' * (Polynomial.derivative Hk) ^ 2 * Ek1' ^ 2 +
            Polynomial.derivative Hk * Ek1' ^ 4)) (Hk ^ 3) =
          res (Polynomial.X * (F ^ 2 * (Polynomial.derivative Hk) ^ 3 +
            F * (Polynomial.derivative Hk) ^ 2 * Ek1 ^ 2 +
            Polynomial.derivative Hk * Ek1 ^ 4)) (Hk ^ 3) := by
        have hF'_eq : F' = F + Polynomial.X ^ (2 * t) * Gk * Hk ^ 2 := by
          dsimp only [F', F, Ek1', P]
          rw [z2_sq_add, mul_pow, ← pow_mul, mul_comm t 2]
          ring
        have hE1'_sq : Ek1' ^ 2 = Ek1 ^ 2 + Polynomial.X ^ (2 * t) * Hk ^ 2 := by
          dsimp only [Ek1', P]
          rw [z2_sq_add, mul_pow, ← pow_mul, mul_comm t 2]
        have hdiff_dvd :
            Polynomial.X * (F' ^ 2 * (Polynomial.derivative Hk) ^ 3 +
              F' * (Polynomial.derivative Hk) ^ 2 * Ek1' ^ 2 +
              Polynomial.derivative Hk * Ek1' ^ 4) +
            Polynomial.X * (F ^ 2 * (Polynomial.derivative Hk) ^ 3 +
              F * (Polynomial.derivative Hk) ^ 2 * Ek1 ^ 2 +
              Polynomial.derivative Hk * Ek1 ^ 4) =
            Hk ^ 3 * (Polynomial.X * (
              Polynomial.X ^ (4 * t) * Gk ^ 2 * Hk * (Polynomial.derivative Hk) ^ 3 +
              (Polynomial.X ^ (2 * t) * Ek ^ 2 + Polynomial.X ^ (4 * t) * Gk * Hk) *
                (Polynomial.derivative Hk) ^ 2 +
              Polynomial.X ^ (4 * t) * Hk * Polynomial.derivative Hk)) := by
          have h2 := z2_two
          rw [hF'_eq, hE1'_sq]
          have hsq4 : (Ek1 ^ 2 + Polynomial.X ^ (2 * t) * Hk ^ 2) ^ 2 =
              Ek1 ^ 4 + Polynomial.X ^ (4 * t) * Hk ^ 4 := by
            rw [z2_sq_add]; ring
          have hF'2 : (F + Polynomial.X ^ (2 * t) * Gk * Hk ^ 2) ^ 2 =
              F ^ 2 + Polynomial.X ^ (4 * t) * Gk ^ 2 * Hk ^ 4 := by
            rw [z2_sq_add]; ring
          have h4t : (Ek1 ^ 2 + Polynomial.X ^ (2 * t) * Hk ^ 2) ^ 4 =
              (Ek1 ^ 2 + Polynomial.X ^ (2 * t) * Hk ^ 2) ^ 2 *
                (Ek1 ^ 2 + Polynomial.X ^ (2 * t) * Hk ^ 2) ^ 2 := by ring
          -- Note Ek1'^4 = (Ek1'^2)^2!
          have hE4 : Ek1' ^ 4 = Ek1 ^ 4 + Polynomial.X ^ (4 * t) * Hk ^ 4 := by
            rw [show Ek1' ^ 4 = (Ek1' ^ 2) ^ 2 by ring, hE1'_sq, z2_sq_add]; ring
          have hFG : F + Gk * Ek1 ^ 2 = Hk * Ek ^ 2 := by
            dsimp only [F]; rw [z2_add_cancel_right]
          rw [hF'2, show (Ek1 + P) ^ 4 = Ek1' ^ 4 from rfl, hE4]
          linear_combination
            Polynomial.X * Polynomial.X ^ (2 * t) * Hk ^ 2 * (Polynomial.derivative Hk) ^ 2 * hFG +
            Polynomial.X * (F ^ 2 * (Polynomial.derivative Hk) ^ 3 +
              F * (Polynomial.derivative Hk) ^ 2 * Ek1 ^ 2 +
              Polynomial.derivative Hk * Ek1 ^ 4) * h2
        have hzero : res (Polynomial.X * (F' ^ 2 * (Polynomial.derivative Hk) ^ 3 +
              F' * (Polynomial.derivative Hk) ^ 2 * Ek1' ^ 2 +
              Polynomial.derivative Hk * Ek1' ^ 4)) (Hk ^ 3) +
            res (Polynomial.X * (F ^ 2 * (Polynomial.derivative Hk) ^ 3 +
              F * (Polynomial.derivative Hk) ^ 2 * Ek1 ^ 2 +
              Polynomial.derivative Hk * Ek1 ^ 4)) (Hk ^ 3) = 0 := by
          rw [← res_add, hdiff_dvd, res_mul_right_zero hH3m]
        have hz2 : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide
        exact hz2 _ _ hzero
      -- Step 2: Evaluate res (X * E^6) (Hk^3 * F) for Ek1 and Ek1'!
      have hres_lt : ∀ {E G₀ : (ZMod 2)[X]}, G₀.Monic → G₀.natDegree = 6 * h + 2 * s →
          (E = 0 ∨ E.natDegree < h + t) → res (Polynomial.X * E ^ 6) G₀ = 0 := by
        intro E G₀ hG₀m hG₀d hElt
        refine res_eq_zero_of_natDegree_lt hG₀m ?_
        rcases hElt with rfl | hlt
        · left; simp
        · by_cases hE0 : E = 0
          · left; simp [hE0]
          · right
            have h1 : (Polynomial.X * E ^ 6).natDegree ≤ 1 + 6 * E.natDegree := by
              calc (Polynomial.X * E ^ 6).natDegree
                  ≤ (Polynomial.X : (ZMod 2)[X]).natDegree + (E ^ 6).natDegree := Polynomial.natDegree_mul_le
                _ ≤ 1 + 6 * E.natDegree := by
                    rw [Polynomial.natDegree_X]
                    exact Nat.add_le_add_left Polynomial.natDegree_pow_le 1
            omega
      have hres_eq : ∀ {E G₀ : (ZMod 2)[X]}, E.Monic → E.natDegree = h + t →
          G₀.Monic → G₀.natDegree = 6 * h + 2 * s → res (Polynomial.X * E ^ 6) G₀ = 1 := by
        intro E G₀ hEm hEd hG₀m hG₀d
        have hm : (Polynomial.X * E ^ 6).Monic := Polynomial.monic_X.mul (hEm.pow 6)
        have hd : (Polynomial.X * E ^ 6).natDegree = 1 + 6 * (h + t) := by
          rw [Polynomial.monic_X.natDegree_mul (hEm.pow 6), Polynomial.natDegree_X,
            Polynomial.natDegree_pow, hEd]
        exact res_eq_one_of_natDegree_eq hm hG₀m (by omega)
      rw [hH3_eq]
      rcases hswap with ⟨hlt, hm', hd'⟩ | ⟨hm, hd, hlt'⟩
      · rw [hres_lt hH3Fm hH3Fd hlt, hres_eq hm' hd' hH3F'm hH3F'd]; ring
      · rw [hres_eq hm hd hH3Fm hH3Fd, hres_lt hH3F'm hH3F'd hlt']
        have hz : ∀ x : ZMod 2, x + 0 = x + 1 + 1 := by decide
        exact hz _
  · -- CASE 2: Ek1 ≠ 0, 3 * h + s < 3 * Ek1.natDegree + 1, Ek' = Ek + X^j * Hk, Ek1' = Ek1
    push Not at hc1
    have hEk1_ne : Ek1 ≠ 0 := hc1.1
    have hEk1_m : Ek1.Monic := z2_monic_of_ne_zero hEk1_ne
    have hEk1_lo : 3 * h + s ≤ 3 * Ek1.natDegree := by omega
    have hEk1_hi : 3 * Ek1.natDegree < 3 * h + 2 * s := by
      rcases hEk1_bound with h0 | hlt
      · exact absurd h0 hEk1_ne
      · exact hlt
    set d := Ek1.natDegree - h
    have hd_eq : Ek1.natDegree = h + d := by omega
    have h3d_lo : s ≤ 3 * d := by omega
    have h3d_hi : 3 * d + 1 ≤ 2 * s := by omega
    set j := 2 * s - 3 * d - 1
    have hj_lt : j < s := by omega
    set P := Polynomial.X ^ j * Hk
    have hPm : P.Monic := (Polynomial.monic_X_pow j).mul hHk
    have hPd : P.natDegree = h + j := by
      rw [(Polynomial.monic_X_pow j).natDegree_mul hHk, Polynomial.natDegree_X_pow]; omega
    set Ek' := Ek + P
    set F' := Hk * Ek' ^ 2 + Gk * Ek1 ^ 2
    have hc2_not : ¬ (Ek1 = 0 ∨ 3 * Ek1.natDegree + 1 ≤ 3 * h + s) := by
      rintro (h0 | hle)
      · exact hEk1_ne h0
      · omega
    have hlf2 : localFlip n Ek Ek1 Hk = (Ek', Ek1) := by
      unfold localFlip
      change (if Ek1 = 0 ∨ 3 * Ek1.natDegree + 1 ≤ 3 * h + s then _ else (Ek', Ek1)) = (Ek', Ek1)
      rw [ite_eq_right hc2_not]
    have hEk'_md := monic_add_of_natDegree_lt hEk (Or.inr (by rw [hPd, hEk_deg]; omega : P.natDegree < Ek.natDegree))
    have hEk'm : Ek'.Monic := hEk'_md.1
    have hEk'd : Ek'.natDegree = Ek.natDegree := hEk'_md.2
    have hst' := hmk_stop hEk'm hEk'd hEk1_bound
    have hinv' : StateInv n Ek' Ek1 Hk Gk := by
      refine ⟨hHk, hEk'm, by omega, h3h, hwr, ?_⟩
      rcases hcases with ⟨hG, hlt⟩ | ⟨rfl, rfl, hlt⟩ | ⟨rfl, rfl, hle⟩
      · exact Or.inl ⟨hG, hst'.1⟩
      · exact Or.inr (Or.inl ⟨rfl, rfl, hst'.1⟩)
      · exact Or.inr (Or.inr ⟨rfl, rfl, by rcases hst'.1 with h0 | h1; exact Or.inl h0; exact Or.inr h1.le⟩)
    have hF'm_d := stateInv_F_monic_deg hinv' hst'.1
    have hF'm : F'.Monic := hF'm_d.1
    have hF'd : F'.natDegree = n := hF'm_d.2
    dsimp only
    rw [hlf2]
    dsimp only
    refine ⟨hEk'm, hEk'd, hEk1_strict, hst'.2, ?_, ?_⟩
    · unfold localFlip
      change (if Ek1 = 0 ∨ 3 * Ek1.natDegree + 1 ≤ 3 * h + s then _ else (Ek' + P, Ek1)) = (Ek, Ek1)
      rw [ite_eq_right hc2_not]
      ext <;> simp [Ek', z2_add_cancel_right]
    · -- Prove res (X * F'^3) F' = res (X * F^3) F + 1!
      rw [res_frob_decomp hF'm hHk (rfl : F' = Hk * Ek' ^ 2 + Gk * Ek1 ^ 2) hwr,
        res_frob_decomp hFm hHk (rfl : F = Hk * Ek ^ 2 + Gk * Ek1 ^ 2) hwr]
      have hF'_eq : F' = F + Polynomial.X ^ (2 * j) * Hk ^ 3 := by
        dsimp only [F', F, Ek', P]
        rw [z2_sq_add, mul_pow, ← pow_mul, mul_comm j 2]
        ring
      -- Step 1: Hk^3-modulus terms are EQUAL!
      have hH3_eq :
          res (Polynomial.X * (F' ^ 2 * (Polynomial.derivative Hk) ^ 3 +
            F' * (Polynomial.derivative Hk) ^ 2 * Ek1 ^ 2 +
            Polynomial.derivative Hk * Ek1 ^ 4)) (Hk ^ 3) =
          res (Polynomial.X * (F ^ 2 * (Polynomial.derivative Hk) ^ 3 +
            F * (Polynomial.derivative Hk) ^ 2 * Ek1 ^ 2 +
            Polynomial.derivative Hk * Ek1 ^ 4)) (Hk ^ 3) := by
        have hdiff_dvd :
            Polynomial.X * (F' ^ 2 * (Polynomial.derivative Hk) ^ 3 +
              F' * (Polynomial.derivative Hk) ^ 2 * Ek1 ^ 2 +
              Polynomial.derivative Hk * Ek1 ^ 4) +
            Polynomial.X * (F ^ 2 * (Polynomial.derivative Hk) ^ 3 +
              F * (Polynomial.derivative Hk) ^ 2 * Ek1 ^ 2 +
              Polynomial.derivative Hk * Ek1 ^ 4) =
            Hk ^ 3 * (Polynomial.X * (
              Polynomial.X ^ (4 * j) * Hk ^ 3 * (Polynomial.derivative Hk) ^ 3 +
              Polynomial.X ^ (2 * j) * (Polynomial.derivative Hk) ^ 2 * Ek1 ^ 2)) := by
          have h2 := z2_two
          rw [hF'_eq]
          have hF'2 : (F + Polynomial.X ^ (2 * j) * Hk ^ 3) ^ 2 =
              F ^ 2 + Polynomial.X ^ (4 * j) * Hk ^ 6 := by
            rw [z2_sq_add]; ring
          rw [hF'2]
          linear_combination
            Polynomial.X * (F ^ 2 * (Polynomial.derivative Hk) ^ 3 +
              F * (Polynomial.derivative Hk) ^ 2 * Ek1 ^ 2 +
              Polynomial.derivative Hk * Ek1 ^ 4) * h2
        have hzero : res (Polynomial.X * (F' ^ 2 * (Polynomial.derivative Hk) ^ 3 +
              F' * (Polynomial.derivative Hk) ^ 2 * Ek1 ^ 2 +
              Polynomial.derivative Hk * Ek1 ^ 4)) (Hk ^ 3) +
            res (Polynomial.X * (F ^ 2 * (Polynomial.derivative Hk) ^ 3 +
              F * (Polynomial.derivative Hk) ^ 2 * Ek1 ^ 2 +
              Polynomial.derivative Hk * Ek1 ^ 4)) (Hk ^ 3) = 0 := by
          rw [← res_add, hdiff_dvd, res_mul_right_zero hH3m]
        have hz2 : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide
        exact hz2 _ _ hzero
      -- Step 2: Sum of the two (Hk^3 * F) and (Hk^3 * F') terms equals 1!
      have htail_sum :
          res (Polynomial.X * Ek1 ^ 6) (Hk ^ 3 * F') +
          res (Polynomial.X * Ek1 ^ 6) (Hk ^ 3 * F) = 1 := by
        have h1 : res (Polynomial.X * Ek1 ^ 6) (Hk ^ 3 * F') =
            res (F * (Polynomial.X * Ek1 ^ 6)) (Hk ^ 3 * (F * F')) := by
          rw [show Hk ^ 3 * (F * F') = F * (Hk ^ 3 * F') by ring]
          exact (res_mul_cancel_left hFm (hH3m.mul hF'm)).symm
        have h2 : res (Polynomial.X * Ek1 ^ 6) (Hk ^ 3 * F) =
            res (F' * (Polynomial.X * Ek1 ^ 6)) (Hk ^ 3 * (F * F')) := by
          rw [show Hk ^ 3 * (F * F') = F' * (Hk ^ 3 * F) by ring]
          exact (res_mul_cancel_left hF'm (hH3m.mul hFm)).symm
        rw [h1, h2, ← res_add]
        have hnum : F * (Polynomial.X * Ek1 ^ 6) + F' * (Polynomial.X * Ek1 ^ 6) =
            Hk ^ 3 * (Polynomial.X ^ (2 * j + 1) * Ek1 ^ 6) := by
          have hz := z2_two
          rw [hF'_eq]
          linear_combination (F * Polynomial.X * Ek1 ^ 6) * hz
        rw [hnum, res_mul_cancel_left hH3m (hFm.mul hF'm)]
        have hnum_m : (Polynomial.X ^ (2 * j + 1) * Ek1 ^ 6).Monic :=
          (Polynomial.monic_X_pow (2 * j + 1)).mul (hEk1_m.pow 6)
        have hnum_d : (Polynomial.X ^ (2 * j + 1) * Ek1 ^ 6).natDegree = 2 * n - 1 := by
          rw [(Polynomial.monic_X_pow (2 * j + 1)).natDegree_mul (hEk1_m.pow 6),
            Polynomial.natDegree_X_pow, Polynomial.natDegree_pow]
          omega
        have hden_m : (F * F').Monic := hFm.mul hF'm
        have hden_d : (F * F').natDegree = 2 * n := by
          rw [hFm.natDegree_mul hF'm, hFd, hF'd]; omega
        exact res_eq_one_of_natDegree_eq hnum_m hden_m (by omega)
      rw [hH3_eq]
      have hz : ∀ a b c : ZMod 2, b + c = 1 → a + b = a + c + 1 := by decide
      exact hz _ _ _ htail_sum

private noncomputable def cfMeasure (p : (ZMod 2)[X]) : ℕ :=
  if p = 0 then 0 else p.natDegree + 1

private lemma cfMeasure_modByMonic_lt (Ek Ek1 : (ZMod 2)[X]) (h0 : Ek1 ≠ 0) :
    cfMeasure (Ek %ₘ Ek1) < cfMeasure Ek1 := by
  have hEk1m : Ek1.Monic := z2_monic_of_ne_zero h0
  unfold cfMeasure
  simp only [h0, ↓reduceIte]
  by_cases hr0 : Ek %ₘ Ek1 = 0
  · simp [hr0]
  · simp only [hr0, ↓reduceIte]
    have hlt := Polynomial.degree_modByMonic_lt Ek hEk1m
    rw [Polynomial.degree_eq_natDegree hr0, Polynomial.degree_eq_natDegree h0] at hlt
    have hlt' : (Ek %ₘ Ek1).natDegree < Ek1.natDegree := WithBot.coe_lt_coe.mp hlt
    omega

private noncomputable def cfFlip (n : ℕ) (Ek Ek1 Hk Gk : (ZMod 2)[X]) :
    (ZMod 2)[X] × (ZMod 2)[X] :=
  if h0 : Ek1 = 0 then localFlip n Ek Ek1 Hk
  else
    let Q := Ek /ₘ Ek1
    let R := Ek %ₘ Ek1
    let Hn := Hk * Q ^ 2 + Gk
    if 3 * Hn.natDegree > n then localFlip n Ek Ek1 Hk
    else
      let resPair := cfFlip n Ek1 R Hn Hk
      (resPair.1 * Q + resPair.2, resPair.1)
termination_by cfMeasure Ek1
decreasing_by exact cfMeasure_modByMonic_lt Ek Ek1 h0

private lemma cfFlip_props {n : ℕ} (hn3 : n % 3 = 2) :
    ∀ (m : ℕ) (Ek Ek1 Hk Gk : (ZMod 2)[X]),
      cfMeasure Ek1 = m → StateInv n Ek Ek1 Hk Gk →
      let p := cfFlip n Ek Ek1 Hk Gk
      let F := Hk * Ek ^ 2 + Gk * Ek1 ^ 2
      let F' := Hk * p.1 ^ 2 + Gk * p.2 ^ 2
      p.1.Monic ∧ p.1.natDegree = Ek.natDegree ∧
      (p.2 = 0 ∨ p.2.natDegree < Ek.natDegree ∨
        (Hk = Polynomial.X ∧ Gk = 1 ∧ p.2.Monic ∧ p.2.natDegree = Ek.natDegree)) ∧
      cfFlip n p.1 p.2 Hk Gk = (Ek, Ek1) ∧
      res (Polynomial.X * (Polynomial.derivative F') ^ 3) F' =
        res (Polynomial.X * (Polynomial.derivative F) ^ 3) F + 1 := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro Ek Ek1 Hk Gk hm hinv
    by_cases h0 : Ek1 = 0
    · -- Base case: Ek1 = 0
      have hlp := localFlip_props hn3 hinv (Or.inl h0)
      set p := localFlip n Ek Ek1 Hk
      have hcf1 : cfFlip n Ek Ek1 Hk Gk = p := by
        rw [cfFlip]; simp [h0, p]
      have hcf2 : cfFlip n p.1 p.2 Hk Gk = localFlip n p.1 p.2 Hk := by
        rw [cfFlip]
        by_cases hp2 : p.2 = 0
        · simp [hp2]
        · simp only [hp2]
          have hgt : 3 * (Hk * (p.1 /ₘ p.2) ^ 2 + Gk).natDegree > n := by
            rcases hlp.2.2.2.1 with hp2' | hgt
            · exact absurd hp2' hp2
            · exact hgt
          simp [hgt]
      dsimp only
      rw [hcf1, hcf2, hlp.2.2.2.2.1]
      exact ⟨hlp.1, hlp.2.1,
        by rcases hlp.2.2.1 with h | h; exact Or.inl h; exact Or.inr (Or.inl h),
        rfl, hlp.2.2.2.2.2⟩
    · set Q := Ek /ₘ Ek1
      set R := Ek %ₘ Ek1
      set Hn := Hk * Q ^ 2 + Gk
      by_cases hgt : 3 * Hn.natDegree > n
      · -- Base case: stopped because 3 * Hn.natDegree > n
        have hlp := localFlip_props hn3 hinv (Or.inr hgt)
        set p := localFlip n Ek Ek1 Hk
        have hcf1 : cfFlip n Ek Ek1 Hk Gk = p := by
          rw [cfFlip]; simp [h0, Q, Hn, hgt, p]
        have hcf2 : cfFlip n p.1 p.2 Hk Gk = localFlip n p.1 p.2 Hk := by
          rw [cfFlip]
          by_cases hp2 : p.2 = 0
          · simp [hp2]
          · simp only [hp2]
            have hgt' : 3 * (Hk * (p.1 /ₘ p.2) ^ 2 + Gk).natDegree > n := by
              rcases hlp.2.2.2.1 with hp2' | hgt'
              · exact absurd hp2' hp2
              · exact hgt'
            simp [hgt']
        dsimp only
        rw [hcf1, hcf2, hlp.2.2.2.2.1]
        exact ⟨hlp.1, hlp.2.1,
          by rcases hlp.2.2.1 with h | h; exact Or.inl h; exact Or.inr (Or.inl h),
          rfl, hlp.2.2.2.2.2⟩
      · -- Recursive case: Ek1 ≠ 0 and 3 * Hn.natDegree ≤ n
        have h3Hn : 3 * Hn.natDegree ≤ n := by omega
        have ⟨hHk, hEk, hdeg, h3h, hwr, hcases⟩ := hinv
        have hEk1m : Ek1.Monic := z2_monic_of_ne_zero h0
        have hEk1_le : Ek1.natDegree ≤ Ek.natDegree := by
          rcases hcases with ⟨_, hlt⟩ | ⟨_, _, hlt⟩ | ⟨_, _, hle⟩
          · rcases hlt with h0' | h1; exact absurd h0' h0; exact h1.le
          · rcases hlt with h0' | h1; exact absurd h0' h0; exact h1.le
          · rcases hle with h0' | h1; exact absurd h0' h0; exact h1
        have hdiv : R + Ek1 * Q = Ek := Polynomial.modByMonic_add_div Ek Ek1
        have hR_lt : R = 0 ∨ R.natDegree < Ek1.natDegree := by
          by_cases hr0 : R = 0
          · exact Or.inl hr0
          · right
            have hlt := Polynomial.degree_modByMonic_lt Ek hEk1m
            rw [Polynomial.degree_eq_natDegree hr0, Polynomial.degree_eq_natDegree h0] at hlt
            exact WithBot.coe_lt_coe.mp hlt
        have hQ_ne : Q ≠ 0 := by
          intro hQ0
          rw [hQ0, mul_zero, add_zero] at hdiv
          rcases hR_lt with hr0 | hlt
          · exact hEk.ne_zero (hdiv.symm.trans hr0)
          · rw [hdiv] at hlt; omega
        have hQm : Q.Monic := z2_monic_of_ne_zero hQ_ne
        have hQ_deg : Q.natDegree = Ek.natDegree - Ek1.natDegree := by
          have hEQ_m : (Ek1 * Q).Monic := hEk1m.mul hQm
          have hEQ_d : (Ek1 * Q).natDegree = Ek1.natDegree + Q.natDegree := hEk1m.natDegree_mul hQm
          have hlt' : R = 0 ∨ R.natDegree < (Ek1 * Q).natDegree := by
            rcases hR_lt with hr0 | hlt
            · exact Or.inl hr0
            · right; omega
          have hsum := (monic_add_of_natDegree_lt hEQ_m hlt').2
          rw [add_comm, hdiv] at hsum
          omega
        have hHQ2_m : (Hk * Q ^ 2).Monic := hHk.mul (hQm.pow 2)
        have hHQ2_d : (Hk * Q ^ 2).natDegree = Hk.natDegree + 2 * Q.natDegree := by
          rw [hHk.natDegree_mul (hQm.pow 2), Polynomial.natDegree_pow]
        have hGlt : Gk = 0 ∨ Gk.natDegree < (Hk * Q ^ 2).natDegree := by
          rcases hcases with ⟨hG, hlt⟩ | ⟨rfl, rfl, hlt⟩ | ⟨rfl, rfl, _⟩
          · rcases hG with rfl | hle
            · exact Or.inl rfl
            · right
              have hlt1 : Ek1.natDegree < Ek.natDegree := by
                rcases hlt with h0' | h1; exact absurd h0' h0; exact h1
              omega
          · right
            have hlt1 : Ek1.natDegree < Ek.natDegree := by
              rcases hlt with h0' | h1; exact absurd h0' h0; exact h1
            simp only [Polynomial.natDegree_X, hHQ2_d, Polynomial.natDegree_one]
            omega
          · right
            simp only [Polynomial.natDegree_one, hHQ2_d, Polynomial.natDegree_X]
            omega
        have hHnm_d := monic_add_of_natDegree_lt hHQ2_m hGlt
        have hHnm : Hn.Monic := hHnm_d.1
        have hHnd : Hn.natDegree = Hk.natDegree + 2 * Q.natDegree := hHnm_d.2.trans hHQ2_d
        have hwr_next : Hn * Polynomial.derivative Hk + Polynomial.derivative Hn * Hk = 1 := by
          have hderiv_Hn : Polynomial.derivative Hn =
              Polynomial.derivative Hk * Q ^ 2 + Polynomial.derivative Gk := by
            dsimp only [Hn]
            rw [Polynomial.derivative_add, Polynomial.derivative_mul, z2_deriv_sq Q,
              mul_zero, add_zero]
          have h2 := z2_two
          dsimp only [Hn]
          rw [hderiv_Hn]
          linear_combination hwr + (Hk * Polynomial.derivative Hk * Q ^ 2) * h2
        have hinv_next : StateInv n Ek1 R Hn Hk := by
          refine ⟨hHnm, hEk1m, by omega, h3Hn, hwr_next, ?_⟩
          exact Or.inl ⟨Or.inr (by omega), hR_lt⟩
        have hmeas_lt : cfMeasure R < m := by
          rw [← hm]; exact cfMeasure_modByMonic_lt Ek Ek1 h0
        have hrec := ih (cfMeasure R) hmeas_lt Ek1 R Hn Hk rfl hinv_next
        set rpair := cfFlip n Ek1 R Hn Hk
        have hcf1 : cfFlip n Ek Ek1 Hk Gk = (rpair.1 * Q + rpair.2, rpair.1) := by
          rw [cfFlip]; simp [h0, Q, R, Hn, hgt, rpair]
        have hr1m : rpair.1.Monic := hrec.1
        have hr1d : rpair.1.natDegree = Ek1.natDegree := hrec.2.1
        have hr2_lt : rpair.2 = 0 ∨ rpair.2.natDegree < rpair.1.natDegree := by
          rcases hrec.2.2.1 with h | h | ⟨hHX, hG1, _, _⟩
          · exact Or.inl h
          · exact Or.inr (by omega)
          · -- Cannot happen for Regular state unless Hn = X ∧ Hk = 1, impossible since Hn.natDegree ≥ 2 when Hk = 1!
            have hHn_ge : Hk.natDegree = 0 → 2 ≤ Hn.natDegree := by
              intro hHk0
              rcases hcases with ⟨_, hlt⟩ | ⟨_, _, hlt⟩ | ⟨hHX', _, _⟩
              · rcases hlt with h0' | h1; exact absurd h0' h0; omega
              · rcases hlt with h0' | h1; exact absurd h0' h0; omega
              · rw [hHX', Polynomial.natDegree_X] at hHk0; omega
            have h00 : Hk.natDegree = 0 := by rw [hG1, Polynomial.natDegree_one]
            have h11 : Hn.natDegree = 1 := by rw [hHX, Polynomial.natDegree_X]
            have := hHn_ge h00
            omega
        set Ek' := rpair.1 * Q + rpair.2
        set Ek1' := rpair.1
        have hr1Q_m : (rpair.1 * Q).Monic := hr1m.mul hQm
        have hr1Q_d : (rpair.1 * Q).natDegree = Ek.natDegree := by
          rw [hr1m.natDegree_mul hQm, hr1d, hQ_deg]; omega
        have hr2_lt_Q : rpair.2 = 0 ∨ rpair.2.natDegree < (rpair.1 * Q).natDegree := by
          rcases hr2_lt with h | h
          · exact Or.inl h
          · right; omega
        have hEk'_md := monic_add_of_natDegree_lt hr1Q_m hr2_lt_Q
        have hEk'm : Ek'.Monic := hEk'_md.1
        have hEk'd : Ek'.natDegree = Ek.natDegree := hEk'_md.2.trans hr1Q_d
        have hEk1'_ne : Ek1' ≠ 0 := hr1m.ne_zero
        have hQ' : Ek' /ₘ Ek1' = Q :=
          divByMonic_eq_of_lt hr1m hr2_lt (rfl : Ek' = rpair.1 * Q + rpair.2)
        have hR' : Ek' %ₘ Ek1' = rpair.2 :=
          modByMonic_eq_of_sub_dvd hr1m hr2_lt Q (rfl : Ek' = rpair.1 * Q + rpair.2)
        have hcf2 : cfFlip n Ek' Ek1' Hk Gk = (Ek, Ek1) := by
          rw [cfFlip]
          simp only [hEk1'_ne, hQ', hR']
          change (if 3 * Hn.natDegree > n then localFlip n Ek' Ek1' Hk
            else let resPair := cfFlip n Ek1' rpair.2 Hn Hk; (resPair.1 * Q + resPair.2, resPair.1)) = (Ek, Ek1)
          simp only [hgt, ↓reduceIte]
          rw [hrec.2.2.2.1]
          ext <;> simp [← hdiv, add_comm]
        have hF_eq : Hk * Ek ^ 2 + Gk * Ek1 ^ 2 = Hn * Ek1 ^ 2 + Hk * R ^ 2 := by
          dsimp only [Hn]
          rw [← hdiv, z2_sq_add, mul_pow]
          ring
        have hF'_eq : Hk * Ek' ^ 2 + Gk * Ek1' ^ 2 = Hn * rpair.1 ^ 2 + Hk * rpair.2 ^ 2 := by
          dsimp only [Hn, Ek', Ek1']
          rw [z2_sq_add, mul_pow]
          ring
        dsimp only
        rw [hcf1]
        dsimp only
        refine ⟨hEk'm, hEk'd, ?_, hcf2, ?_⟩
        · rcases hcases with ⟨_, hlt⟩ | ⟨_, _, hlt⟩ | ⟨hHX, hG1, hle⟩
          · rcases hlt with h0' | h1
            · exact absurd h0' h0
            · exact Or.inr (Or.inl (by omega))
          · rcases hlt with h0' | h1
            · exact absurd h0' h0
            · exact Or.inr (Or.inl (by omega))
          · by_cases heq : Ek1.natDegree = Ek.natDegree
            · exact Or.inr (Or.inr ⟨hHX, hG1, hr1m, by omega⟩)
            · rcases hle with h0' | h1
              · exact absurd h0' h0
              · exact Or.inr (Or.inl (by omega))
        · rw [hF_eq, hF'_eq]
          exact hrec.2.2.2.2

/-! ### Part 4: Top-level involution on `Fin n → ZMod 2` and vanishing theorem -/

private noncomputable def polyOf (n : ℕ) (c : Fin n → ZMod 2) : (ZMod 2)[X] :=
  Polynomial.X ^ n + ∑ i : Fin n, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)

private lemma polyOf_coeff (n : ℕ) (c : Fin n → ZMod 2) (k : ℕ) :
    (polyOf n c).coeff k =
      if hk : k < n then c ⟨k, hk⟩ else if k = n then 1 else 0 := by
  unfold polyOf
  rw [Polynomial.coeff_add, Polynomial.coeff_X_pow]
  have hsum : (∑ i : Fin n, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)).coeff k =
      ∑ i : Fin n, (Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)).coeff k :=
    map_sum (Polynomial.lcoeff (ZMod 2) k) _ _
  rw [hsum]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  by_cases hk : k < n
  · simp only [hk, ↓reduceDIte]
    have hne : k ≠ n := by omega
    rw [ite_eq_right hne, zero_add]
    rw [Finset.sum_eq_single ⟨k, hk⟩]
    · simp
    · intro i _ hne'
      have : k ≠ (i : ℕ) := fun h => hne' (Fin.ext h.symm)
      simp [this]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  · simp only [hk, ↓reduceDIte]
    have hzero : (∑ i : Fin n, if k = (i : ℕ) then c i else 0) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      have : k ≠ (i : ℕ) := by have := i.isLt; omega
      simp [this]
    rw [hzero, add_zero]

private lemma polyOf_monic_deg (n : ℕ) (c : Fin n → ZMod 2) :
    (polyOf n c).Monic ∧ (polyOf n c).natDegree = n := by
  have hd : (polyOf n c).natDegree = n := by
    refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
    · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_
      rw [polyOf_coeff]
      have h1 : ¬ j < n := by omega
      have h2 : j ≠ n := by omega
      simp [h1, h2]
    · rw [polyOf_coeff]
      simp
  have hm : (polyOf n c).Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hd, polyOf_coeff]
    simp
  exact ⟨hm, hd⟩

private noncomputable def coeffsOf (n : ℕ) (F : (ZMod 2)[X]) : Fin n → ZMod 2 :=
  fun i => F.coeff (i : ℕ)

private lemma polyOf_coeffsOf {n : ℕ} {F : (ZMod 2)[X]}
    (hF : F.Monic) (hd : F.natDegree = n) : polyOf n (coeffsOf n F) = F := by
  ext k
  rw [polyOf_coeff]
  by_cases hk : k < n
  · simp [hk, coeffsOf]
  · simp only [hk, ↓reduceDIte]
    by_cases heq : k = n
    · subst heq; simp [← hd, hF.coeff_natDegree]
    · simp only [heq, ↓reduceIte]
      exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm

private lemma coeffsOf_polyOf (n : ℕ) (c : Fin n → ZMod 2) :
    coeffsOf n (polyOf n c) = c := by
  ext i
  simp [coeffsOf, polyOf_coeff, i.isLt]

private noncomputable def polyInvolution (n : ℕ) (F : (ZMod 2)[X]) : (ZMod 2)[X] :=
  if n % 2 = 0 then
    let p := cfFlip n (evenPart F) (oddPart F) 1 Polynomial.X
    p.1 ^ 2 + Polynomial.X * p.2 ^ 2
  else
    let p := cfFlip n (oddPart F) (evenPart F) Polynomial.X 1
    Polynomial.X * p.1 ^ 2 + p.2 ^ 2

private lemma polyInvolution_props {n : ℕ} (hn3 : n % 3 = 2) {F : (ZMod 2)[X]}
    (hF : F.Monic) (hd : F.natDegree = n) :
    let F' := polyInvolution n F
    F'.Monic ∧ F'.natDegree = n ∧
    polyInvolution n F' = F ∧
    res (Polynomial.X * (Polynomial.derivative F') ^ 3) F' =
      res (Polynomial.X * (Polynomial.derivative F) ^ 3) F + 1 := by
  have hn2 : 2 ≤ n := by omega
  by_cases hev : n % 2 = 0
  · have hEO := evenPart_monic_deg_of_even hF (by omega)
    have hinv : StateInv n (evenPart F) (oddPart F) 1 Polynomial.X := by
      refine ⟨Polynomial.monic_one, hEO.1, ?_, ?_, ?_, Or.inr (Or.inl ⟨rfl, rfl, by rw [hEO.2.1]; exact hEO.2.2⟩)⟩
      · rw [Polynomial.natDegree_one, hEO.2.1, hd]; omega
      · rw [Polynomial.natDegree_one]; omega
      · simp
    have hcf := cfFlip_props hn3 (cfMeasure (oddPart F)) (evenPart F) (oddPart F) 1 Polynomial.X rfl hinv
    set p := cfFlip n (evenPart F) (oddPart F) 1 Polynomial.X
    set F' := p.1 ^ 2 + Polynomial.X * p.2 ^ 2
    have hF_rep : 1 * (evenPart F) ^ 2 + Polynomial.X * (oddPart F) ^ 2 = F := by
      rw [one_mul]; exact evenPart_oddPart_eq F
    have hF'_rep : 1 * p.1 ^ 2 + Polynomial.X * p.2 ^ 2 = F' := by rw [one_mul]
    have hp2_lt : p.2 = 0 ∨ p.2.natDegree < (evenPart F).natDegree := by
      rcases hcf.2.2.1 with h | h | ⟨h1X, _, _, _⟩
      · exact Or.inl h
      · exact Or.inr h
      · have := congrArg Polynomial.natDegree h1X; simp at this
    have hF'm_d : F'.Monic ∧ F'.natDegree = n := by
      rw [← hF'_rep]
      have hinv' : StateInv n p.1 p.2 1 Polynomial.X := by
        refine ⟨Polynomial.monic_one, hcf.1, by rw [hcf.2.1]; exact hinv.2.2.1,
          hinv.2.2.2.1, hinv.2.2.2.2.1, Or.inr (Or.inl ⟨rfl, rfl, by rwa [hcf.2.1]⟩)⟩
      exact stateInv_F_monic_deg hinv' (by rwa [hcf.2.1])
    have hevF' : evenPart F' = p.1 := evenPart_of_decomp p.1 p.2
    have hoddF' : oddPart F' = p.2 := oddPart_of_decomp p.1 p.2
    have hPI : polyInvolution n F = F' := by simp [polyInvolution, hev, p, F']
    have hPI2 : polyInvolution n F' = F := by
      simp only [polyInvolution, hev, ↓reduceIte, hevF', hoddF']
      rw [hcf.2.2.2.1]
      exact evenPart_oddPart_eq F
    rw [hPI]
    refine ⟨hF'm_d.1, hF'm_d.2, hPI2, ?_⟩
    have hres := hcf.2.2.2.2
    rw [hF_rep, hF'_rep] at hres
    exact hres
  · have hodd : n % 2 = 1 := by omega
    have hn5 : 5 ≤ n := by omega
    have hOE := oddPart_monic_deg_of_odd hF (by omega)
    have hinv : StateInv n (oddPart F) (evenPart F) Polynomial.X 1 := by
      refine ⟨Polynomial.monic_X, hOE.1, ?_, ?_, ?_, Or.inr (Or.inr ⟨rfl, rfl, by rw [hOE.2.1]; exact hOE.2.2⟩)⟩
      · rw [Polynomial.natDegree_X, hOE.2.1, hd]; omega
      · rw [Polynomial.natDegree_X]; omega
      · simp
    have hcf := cfFlip_props hn3 (cfMeasure (evenPart F)) (oddPart F) (evenPart F) Polynomial.X 1 rfl hinv
    set p := cfFlip n (oddPart F) (evenPart F) Polynomial.X 1
    set F' := Polynomial.X * p.1 ^ 2 + p.2 ^ 2
    have hF_rep : Polynomial.X * (oddPart F) ^ 2 + 1 * (evenPart F) ^ 2 = F := by
      rw [one_mul, add_comm]; exact evenPart_oddPart_eq F
    have hF'_rep : Polynomial.X * p.1 ^ 2 + 1 * p.2 ^ 2 = F' := by rw [one_mul]
    have hF'm_d : F'.Monic ∧ F'.natDegree = n := by
      have h1m : (Polynomial.X * p.1 ^ 2).Monic := Polynomial.monic_X.mul (hcf.1.pow 2)
      have h1d : (Polynomial.X * p.1 ^ 2).natDegree = n := by
        rw [Polynomial.monic_X.natDegree_mul (hcf.1.pow 2), Polynomial.natDegree_X,
          Polynomial.natDegree_pow, hcf.2.1, hOE.2.1, hd]; omega
      have h2lt : p.2 ^ 2 = 0 ∨ (p.2 ^ 2).natDegree < (Polynomial.X * p.1 ^ 2).natDegree := by
        rcases hcf.2.2.1 with h0 | hlt | ⟨_, _, _, heq⟩
        · left; simp [h0]
        · right
          have := Polynomial.natDegree_pow_le (p := p.2) (n := 2)
          rw [h1d, hOE.2.1, hd] at *; omega
        · right
          have := Polynomial.natDegree_pow_le (p := p.2) (n := 2)
          rw [h1d, hOE.2.1, hd] at *; omega
      have hmd := monic_add_of_natDegree_lt h1m h2lt
      exact ⟨hmd.1, hmd.2.trans h1d⟩
    have hevF' : evenPart F' = p.2 := by
      rw [show F' = p.2 ^ 2 + Polynomial.X * p.1 ^ 2 by ring]
      exact evenPart_of_decomp p.2 p.1
    have hoddF' : oddPart F' = p.1 := by
      rw [show F' = p.2 ^ 2 + Polynomial.X * p.1 ^ 2 by ring]
      exact oddPart_of_decomp p.2 p.1
    have hPI : polyInvolution n F = F' := by simp [polyInvolution, hev, p, F']
    have hPI2 : polyInvolution n F' = F := by
      simp only [polyInvolution, hev, ↓reduceIte, hoddF', hevF']
      rw [hcf.2.2.2.1, add_comm]
      exact evenPart_oddPart_eq F
    rw [hPI]
    refine ⟨hF'm_d.1, hF'm_d.2, hPI2, ?_⟩
    have hres := hcf.2.2.2.2
    rw [hF_rep, hF'_rep] at hres
    exact hres

theorem phi_involution_sum_zero (n : ℕ) (hn : n % 3 = 2)
    (f : (ZMod 2)[X] → ℤ)
    (hflip : ∀ F₁ F₂ : (ZMod 2)[X], F₁.Monic → F₂.Monic →
      F₁.natDegree = n → F₂.natDegree = n →
      ((Polynomial.X * (Polynomial.derivative F₁) ^ 3) %ₘ F₁).coeff (n - 1) ≠
      ((Polynomial.X * (Polynomial.derivative F₂) ^ 3) %ₘ F₂).coeff (n - 1) →
      f F₁ = - f F₂) :
    ∑ c : Fin n → ZMod 2, f (polyOf n c) = 0 := by
  let ι : (Fin n → ZMod 2) → (Fin n → ZMod 2) :=
    fun c => coeffsOf n (polyInvolution n (polyOf n c))
  have hι_poly : ∀ c, polyOf n (ι c) = polyInvolution n (polyOf n c) := by
    intro c
    have hmd := polyOf_monic_deg n c
    have hp := polyInvolution_props hn hmd.1 hmd.2
    exact polyOf_coeffsOf hp.1 hp.2.1
  have hι_inv : Function.Involutive ι := by
    intro c
    have hmd := polyOf_monic_deg n c
    have hp := polyInvolution_props hn hmd.1 hmd.2
    dsimp only [ι]
    rw [hι_poly, hp.2.2.1, coeffsOf_polyOf]
  have hι_neg : ∀ c, f (polyOf n (ι c)) = - f (polyOf n c) := by
    intro c
    have hmd := polyOf_monic_deg n c
    have hp := polyInvolution_props hn hmd.1 hmd.2
    rw [hι_poly]
    refine hflip (polyInvolution n (polyOf n c)) (polyOf n c) hp.1 hmd.1 hp.2.1 hmd.2 ?_
    have hres := hp.2.2.2
    unfold res at hres
    rw [hp.2.1, hmd.2] at hres
    intro heq
    rw [heq] at hres
    have h01 : ∀ x : ZMod 2, x ≠ x + 1 := by decide
    exact h01 _ hres
  have hsum_eq : ∑ c : Fin n → ZMod 2, f (polyOf n (ι c)) =
      ∑ c : Fin n → ZMod 2, f (polyOf n c) :=
    Fintype.sum_equiv hι_inv.toPerm _ _ (fun _ => rfl)
  have hsum_neg : ∑ c : Fin n → ZMod 2, f (polyOf n (ι c)) =
      - ∑ c : Fin n → ZMod 2, f (polyOf n c) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun c _ => hι_neg c
  linarith

end Conjectures.QuadraticPrimes.F2tFrobeniusMod3VanishingAux.CFInvolution

theorem Conjectures.QuadraticPrimes.F2tFrobeniusMod3Vanishing : (∀ n : ℕ, n % 3 = 2 →
  let polyOf : (Fin n → ZMod 2) → Polynomial (ZMod 2) := fun c =>
    Polynomial.X ^ n + ∑ i : Fin n, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
  ∑ c : Fin n → ZMod 2,
    @UniqueFactorizationMonoid.moebius (Polynomial (ZMod 2)) _ _
      ((polyOf c) ^ 2 + Polynomial.X) = (0 : ℤ)) := by
  intro n hn
  exact Conjectures.QuadraticPrimes.F2tFrobeniusMod3VanishingAux.CFInvolution.phi_involution_sum_zero n hn
    (fun F => @UniqueFactorizationMonoid.moebius (Polynomial (ZMod 2)) _ _ (F ^ 2 + Polynomial.X))
    (fun F₁ F₂ hF₁ hF₂ hd₁ hd₂ hphi =>
      Conjectures.QuadraticPrimes.F2tFrobeniusMod3VanishingAux.Bridge.mu_frobSq_neg_of_phi_ne
        hF₁ hF₂ (hd₁.trans hd₂.symm) (by omega) (by rwa [hd₁, hd₂]))
