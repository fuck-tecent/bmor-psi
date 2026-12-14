import Mathlib
import Conjectures.Goldbach.OaiDec12B13AlgebraicindependentPiPrimelogs

open Finset MvPolynomial

namespace Sesame7.Twists

theorem phase (a : ℤ) (p d : ℕ) (hd : 0 < d) :
    Complex.exp (↑(2 * Real.pi * ((a:ℝ) * p / d)) * Complex.I) ^ d = 1 := by
  rw [← Complex.exp_nat_mul, ← Complex.exp_int_mul_two_pi_mul_I (a * (p : ℤ))]
  congr 1
  push_cast
  have hd' : (d:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  field_simp

/-- Specialize all the prime logarithms simultaneously. The coefficients
are allowed to be arbitrary complex algebraic numbers. -/
theorem specialize (n : ℕ) (P : Finset ℕ)
    (hP : ∀ i ∈ P, Nat.Prime i ∧ Nat.Prime (n-i)) (z : ℕ → ℂ)
    (hz : ∀ i, z i ∈ algebraicClosure ℚ ℂ)
    (h : ∑ i ∈ P, z i * (Real.log i:ℂ) * (Real.log (n-i:ℕ):ℂ) = 0)
    (w : ℕ → ℂ) : ∑ i ∈ P, z i * w i * w (n-i) = 0 := by
  classical
  let K := algebraicClosure ℚ ℂ
  let Y : ℕ → MvPolynomial Nat.Primes K :=
    fun i => if hi : Nat.Prime i then X ⟨i, hi⟩ else 0
  let c : ℕ → K := fun i => ⟨z i, hz i⟩
  let A := ∑ i ∈ P, C (c i) * Y i * Y (n-i)
  have ev (v : ℕ → ℂ) :
      aeval (fun p : Nat.Primes => v p.val) A = ∑ i ∈ P, z i * v i * v (n-i) := by
    unfold A
    rw [map_sum]
    refine sum_congr rfl fun i hi => ?_
    simp only [map_mul, aeval_C, Y, dite_eq_left (hP i hi).1, dite_eq_left (hP i hi).2]
    have ex (p : Nat.Primes) : aeval (fun p : Nat.Primes => v p.val)
        (X p : MvPolynomial Nat.Primes K) = v p.val :=
      MvPolynomial.aeval_X (R := ↥K) (fun p : Nat.Primes => v p.val) p
    exact congrArg₂ (· * ·)
      (congrArg₂ (· * ·) (show algebraMap K ℂ (c i) = z i from rfl) (ex ⟨i,(hP i hi).1⟩))
      (ex ⟨n-i,(hP i hi).2⟩)
  have ind : AlgebraicIndependent K (fun p : Nat.Primes => (Real.log (p.val : ℝ) : ℂ)) :=
    (AlgebraicIndependent.option_iff.mp
      Conjectures.Goldbach.OaiDec12B13AlgebraicindependentPiPrimelogs).1
  have zero : A = 0 := by
    apply ind
    rw [map_zero]
    exact (ev (fun i => (Real.log (i:ℝ) : ℂ))).trans h
  rw [← ev w, zero, map_zero]

end Sesame7.Twists
