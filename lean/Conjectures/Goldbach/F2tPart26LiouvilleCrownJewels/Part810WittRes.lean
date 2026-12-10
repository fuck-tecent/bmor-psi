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
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.UniqueFactorizationDomain.Moebius
import Mathlib.RingTheory.Polynomial.UniqueFactorization

-- Copyright (c) 2026 CappuChira. MIT License.
-- Adapted from Char2Chowla (Part8WittHenselMod8 + Part10StickelbergerResultantBridge) for the Goldbach proof bundle.

section Merged_Part8WittHenselMod8

namespace Char2Chowla.Part8

open Polynomial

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

theorem hensel_mod8_shift_degree_arith (d k g : ℕ) (hd : 1 ≤ d) (hk : 1 ≤ k) (hkg : k ≤ g) :
    (2 * d + k - g - 1) + (2 * k - 1) - 2 * d ≤ 2 * k - 2 := by omega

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

theorem unsigned_infinity_phase_mod4_odd {m : ℕ} (hm : Odd m) :
    (1 + 2 * (m : ℤ)) % 4 = 3 := by
  obtain ⟨t, rfl⟩ := hm
  have : 1 + 2 * ((2 * t + 1 : ℕ) : ℤ) = 4 * (t : ℤ) + 3 := by
    push_cast
    ring
  rw [this]
  omega

def e2Mat {d : ℕ} (X : Matrix (Fin d) (Fin d) ℤ) : ℤ :=
  ∑ s ∈ Finset.univ.powersetCard 2,
    (X.submatrix (Subtype.val : s → Fin d) (Subtype.val : s → Fin d)).det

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

def blockLT {d : ℕ} (A C : Matrix (Fin d) (Fin d) (ZMod 2)) :
    Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) (ZMod 2) := Matrix.fromBlocks A 0 C A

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

end Char2Chowla.Part8

end Merged_Part8WittHenselMod8

section Merged_Part10StickelbergerResultantBridge

namespace Char2Chowla.Part10

open Polynomial Matrix

def companionMatAux {R : Type*} [CommRing R] (F : R[X]) (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => if i.1 = j.1 + 1 then 1 else if j.1 = n - 1 then -F.coeff i.1 else 0

def companionMat {R : Type*} [CommRing R] (F : R[X]) :
    Matrix (Fin F.natDegree) (Fin F.natDegree) R :=
  companionMatAux F F.natDegree

noncomputable def polyRes {R : Type*} [CommRing R] (F G : R[X]) : R :=
  Matrix.det (Polynomial.aeval (companionMat F) G)

noncomputable def signedDisc (F : Polynomial ℤ) : ℤ :=
  (-1 : ℤ) ^ (F.natDegree * (F.natDegree - 1) / 2) * polyRes F (Polynomial.derivative F)

theorem companionMatAux_apply {R : Type*} [CommRing R] (F : R[X]) (n : ℕ) (i j : Fin n) :
    companionMatAux F n i j =
      if i.1 = j.1 + 1 then 1 else if j.1 = n - 1 then -F.coeff i.1 else 0 := rfl

theorem charmatrix_apply {R : Type*} [CommRing R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R)
    (i j : Fin n) :
    Matrix.charmatrix A i j = (if i = j then X else 0) - C (A i j) := by
  simp only [Matrix.charmatrix, Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
    RingHom.mapMatrix_apply, Matrix.map_apply]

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
    · 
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
    · 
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

theorem companionMat_charpoly_eq {R : Type*} [CommRing R] [Nontrivial R] {F : R[X]}
    (hF : F.Monic) : (companionMat F).charpoly = F :=
  charpoly_companionMatAux F.natDegree F hF rfl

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

theorem map_aeval_matrix {R S : Type*} [CommRing R] [CommRing S] {n : Type*}
    [Fintype n] [DecidableEq n] (φ : R →+* S) (A : Matrix n n R) (G : R[X]) :
    (Polynomial.aeval A G).map φ = Polynomial.aeval (A.map φ) (G.map φ) := by
  have h : (algebraMap S (Matrix n n S)).comp φ =
      (matrixMapRingHom (n := n) φ).comp (algebraMap R (Matrix n n R)) :=
    RingHom.ext fun r => (map_scalar_matrix φ r).symm
  exact Polynomial.map_aeval_eq_aeval_map h G A

theorem polyRes_mul_right {R : Type*} [CommRing R] (F G₁ G₂ : R[X]) :
    polyRes F (G₁ * G₂) = polyRes F G₁ * polyRes F G₂ := by
  unfold polyRes
  rw [map_mul, Matrix.det_mul]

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

theorem aeval_companionMat_self {R : Type*} [CommRing R] [Nontrivial R] {F : R[X]} (hF : F.Monic) :
    Polynomial.aeval (companionMat F) F = 0 := by
  have h := Matrix.aeval_self_charpoly (companionMat F)
  rwa [companionMat_charpoly_eq hF] at h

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

theorem polyRes_eq_resultant_of_splits {K : Type*} [Field K] {F G : K[X]} (hF : F.Monic)
    (hG : G.Splits) :
    polyRes F G = Polynomial.resultant F G F.natDegree G.natDegree := by
  rw [polyRes_of_splits hF hG, Polynomial.resultant_comm F G F.natDegree G.natDegree,
    Polynomial.resultant_eq_prod_eval G F F.natDegree le_rfl hG]
  ring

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

theorem polyRes_eq_resultant {R : Type*} [CommRing R] [IsDomain R] {F : R[X]} (hF : F.Monic)
    (G : R[X]) : polyRes F G = Polynomial.resultant F G F.natDegree G.natDegree := by
  let K := FractionRing R
  have hinj : Function.Injective (algebraMap R K) := FaithfulSMul.algebraMap_injective R K
  apply hinj
  rw [polyRes_cast_eq (algebraMap R K) hF G, ← Polynomial.resultant_map_map,
    ← Polynomial.natDegree_map_eq_of_injective hinj F,
    ← Polynomial.natDegree_map_eq_of_injective hinj G]
  exact polyRes_eq_resultant_field (hF.map (algebraMap R K)) (G.map (algebraMap R K))

theorem polyRes_mul_left {R : Type*} [CommRing R] [IsDomain R] {F₁ F₂ : R[X]} (hF₁ : F₁.Monic)
    (hF₂ : F₂.Monic) (G : R[X]) :
    polyRes (F₁ * F₂) G = polyRes F₁ G * polyRes F₂ G := by
  rw [polyRes_eq_resultant (hF₁.mul hF₂) G, polyRes_eq_resultant hF₁ G,
    polyRes_eq_resultant hF₂ G,
    ← Polynomial.resultant_mul_left F₁ F₂ G G.natDegree le_rfl,
    Polynomial.natDegree_mul hF₁.ne_zero hF₂.ne_zero]

theorem polyRes_swap_monic {R : Type*} [CommRing R] [IsDomain R] {F G : R[X]} (hF : F.Monic)
    (hG : G.Monic) : polyRes F G = (-1 : R) ^ (F.natDegree * G.natDegree) * polyRes G F := by
  rw [polyRes_eq_resultant hF G, polyRes_eq_resultant hG F, Polynomial.resultant_comm]

theorem polyRes_swap_even_deg {R : Type*} [CommRing R] [IsDomain R] {F G : R[X]} (hF : F.Monic)
    (hG : G.Monic) (hEven : Even F.natDegree) : polyRes F G = polyRes G F := by
  rw [polyRes_swap_monic hF hG]
  have hEven' : Even (F.natDegree * G.natDegree) := hEven.mul_right G.natDegree
  rw [hEven'.neg_one_pow, one_mul]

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

private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

noncomputable def dalenInv (f : (ZMod 2)[X]) : ZMod 2 :=
  ((UniqueFactorizationMonoid.factors f).filter (fun P => P.natDegree % 2 = 0)).card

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

end Char2Chowla.Part10

end Merged_Part10StickelbergerResultantBridge
