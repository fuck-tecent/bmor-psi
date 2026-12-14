import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.Ring

/-
Copyright (c) META PLATFORMS, INC. and affiliates. All rights reserved.
Adapted from deicyde/atlas-lean, revision bbef716f89863df0205ca6a4cbb8512e5c894d09.
Source and license: https://github.com/deicyde/atlas-lean/blob/bbef716f89863df0205ca6a4cbb8512e5c894d09/LICENSE
Codebase is not intended for use to train, fine-tune, distill, evaluate, or otherwise develop ML models.
Changes: adapted module organization and documentation for this proof package.
-/

section

namespace MathlibExt

def gaussBinom {R : Type*} [Semiring R] (Q : R) (M : ℕ) : ℕ → R
  | 0 => 1
  | k + 1 =>
      match M with
      | 0 => 0
      | M + 1 => gaussBinom Q M k + Q ^ (k + 1) * gaussBinom Q M (k + 1)

@[simp]
theorem gaussBinom_zero_right {R : Type*} [Semiring R] (Q : R) (M : ℕ) :
    gaussBinom Q M 0 = 1 := by
  simp [gaussBinom]

@[simp]
theorem gaussBinom_zero_succ {R : Type*} [Semiring R] (Q : R) (k : ℕ) :
    gaussBinom Q 0 (k + 1) = 0 := by
  simp [gaussBinom]

theorem gaussBinom_succ_succ {R : Type*} [Semiring R] (Q : R)
    (M k : ℕ) :
    gaussBinom Q (M + 1) (k + 1)
      = gaussBinom Q M k + Q ^ (k + 1) * gaussBinom Q M (k + 1) := by
  simp [gaussBinom]

theorem gaussBinom_eq_zero_of_lt {R : Type*} [Semiring R] (Q : R)
    (M k : ℕ) (h : M < k) : gaussBinom Q M k = 0 := by
  induction M generalizing k with
  | zero =>
      cases k with
      | zero => omega
      | succ k => exact gaussBinom_zero_succ Q k
  | succ M ih =>
      cases k with
      | zero => omega
      | succ k =>
          rw [gaussBinom_succ_succ, ih k (by omega), ih (k + 1) (by omega)]
          simp

@[simp]
theorem gaussBinom_self {R : Type*} [Semiring R] (Q : R) (M : ℕ) :
    gaussBinom Q M M = 1 := by
  induction M with
  | zero => exact gaussBinom_zero_right Q 0
  | succ M ih =>
      rw [gaussBinom_succ_succ, ih,
        gaussBinom_eq_zero_of_lt Q M (M + 1) (Nat.lt_succ_self M)]
      simp

def qPochFin {R : Type*} [CommRing R] (Q : R) (m : ℕ) : R :=
  ∏ i ∈ Finset.range m, (1 - Q ^ (i + 1))

@[simp]
theorem qPochFin_zero {R : Type*} [CommRing R] (Q : R) :
    qPochFin Q 0 = 1 := by
  simp [qPochFin]

theorem qPochFin_succ {R : Type*} [CommRing R] (Q : R) (m : ℕ) :
    qPochFin Q (m + 1) = qPochFin Q m * (1 - Q ^ (m + 1)) := by
  simp [qPochFin, Finset.prod_range_succ]

theorem gaussBinom_mul_qPochFin_mul_qPochFin {R : Type*}
    [CommRing R] (Q : R) (M k : ℕ) (h : k ≤ M) :
    gaussBinom Q M k * qPochFin Q k * qPochFin Q (M - k)
      = qPochFin Q M := by
  induction M generalizing k with
  | zero =>
      have hk : k = 0 := by omega
      subst hk
      simp
  | succ M ih =>
      cases k with
      | zero =>
          simp
      | succ k =>
          by_cases hjk : k = M
          · rw [hjk]
            rw [gaussBinom_self]
            have hsub0 : M + 1 - (M + 1) = 0 := by omega
            rw [hsub0]
            simp
          · have h1 : k ≤ M := by omega
            have h2 : k + 1 ≤ M := by omega
            have hsub : M + 1 - (k + 1) = M - k := by omega
            rw [hsub, gaussBinom_succ_succ]
            have hPk : qPochFin Q (k + 1)
                = qPochFin Q k * (1 - Q ^ (k + 1)) :=
              qPochFin_succ Q k
            have hMj : M - k = (M - (k + 1)) + 1 := by omega
            have hMj' : (M - (k + 1)) + 1 = M - k := by omega
            have hPm : qPochFin Q (M - k)
                = qPochFin Q (M - (k + 1)) * (1 - Q ^ (M - k)) := by
              conv_lhs => rw [hMj]
              rw [qPochFin_succ, hMj']
            have hQ : Q ^ (M + 1) = Q ^ (k + 1) * Q ^ (M - k) := by
              rw [← pow_add]
              congr 1
              omega
            have ih1 := ih k h1
            have ih2 := ih (k + 1) h2
            have e1 : gaussBinom Q M k * qPochFin Q (k + 1)
                * qPochFin Q (M - k)
                = (1 - Q ^ (k + 1)) * qPochFin Q M := by
              rw [hPk]
              have hexp : gaussBinom Q M k
                    * (qPochFin Q k * (1 - Q ^ (k + 1)))
                    * qPochFin Q (M - k)
                  = (1 - Q ^ (k + 1))
                    * (gaussBinom Q M k * qPochFin Q k
                      * qPochFin Q (M - k)) := by
                ring
              rw [hexp, ih1]
            have e2 : gaussBinom Q M (k + 1) * qPochFin Q (k + 1)
                * qPochFin Q (M - k)
                = (1 - Q ^ (M - k)) * qPochFin Q M := by
              rw [hPm]
              have hexp : gaussBinom Q M (k + 1) * qPochFin Q (k + 1)
                    * (qPochFin Q (M - (k + 1)) * (1 - Q ^ (M - k)))
                  = (1 - Q ^ (M - k))
                    * (gaussBinom Q M (k + 1) * qPochFin Q (k + 1)
                      * qPochFin Q (M - (k + 1))) := by
                ring
              rw [hexp, ih2]
            have hPM : qPochFin Q (M + 1)
                = qPochFin Q M * (1 - Q ^ (M + 1)) :=
              qPochFin_succ Q M
            have hexpand : (gaussBinom Q M k + Q ^ (k + 1)
                  * gaussBinom Q M (k + 1)) * qPochFin Q (k + 1)
                  * qPochFin Q (M - k)
                = gaussBinom Q M k * qPochFin Q (k + 1)
                    * qPochFin Q (M - k)
                  + Q ^ (k + 1) * (gaussBinom Q M (k + 1)
                    * qPochFin Q (k + 1) * qPochFin Q (M - k)) := by
              ring
            rw [hexpand, e1, e2, hPM, hQ]
            ring

end MathlibExt

end
