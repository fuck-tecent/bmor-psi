import Conjectures.PlanarJacobian.BlueWindowInverseBound.LowerSlope

noncomputable section
namespace BlueWindowClass.C80

open DegreeWindow DegreeWindow.Chain LaurentAudit Polynomial AddMonoidAlgebra BlueWindowClass.Chain

variable {k : Type*} [Field k] [CharZero k] [IsAlgClosed k]

/-! ### Part 1: L1 Helpers and Degree-(5, 7) Integral Reduction -/

section Deg5Algebra

omit [CharZero k] [IsAlgClosed k] in
theorem L1_single_mul_coeff (m : ℤ) (a : k) (f : L1 k) (n : ℤ) :
    (single m a * f).coeff n = a * f.coeff (n - m) := by
  rw [AddMonoidAlgebra.coeff_mul, AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]
  rw [Finsupp.sum_eq_single (n - m)]
  · rw [ite_eq_left (by ring)]
  · intro j _ hne; rw [ite_eq_right (by omega)]
  · intro _; simp

omit [CharZero k] [IsAlgClosed k] in
theorem L1_coeff_sub (f g : L1 k) (n : ℤ) :
    (f - g).coeff n = f.coeff n - g.coeff n := by
  rw [sub_eq_add_neg, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_neg,
    Finsupp.add_apply, Finsupp.neg_apply, sub_eq_add_neg]

omit [CharZero k] [IsAlgClosed k] in
theorem L1_coeff_add (f g : L1 k) (n : ℤ) :
    (f + g).coeff n = f.coeff n + g.coeff n := by
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]

omit [CharZero k] [IsAlgClosed k] in
theorem L1_coeff_smul (r : k) (f : L1 k) (n : ℤ) :
    (r • f).coeff n = r * f.coeff n := by
  rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul]

omit [CharZero k] [IsAlgClosed k] in
theorem L1_coeff_neg (f : L1 k) (n : ℤ) :
    (-f).coeff n = -(f.coeff n) := by
  rw [AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply]

omit [CharZero k] [IsAlgClosed k] in
theorem L1_coeff_single_eq (m n : ℤ) (a : k) :
    (single m a : L1 k).coeff n = if m = n then a else 0 := by
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

omit [CharZero k] [IsAlgClosed k] in
theorem L1_coeff_zero_eq (n : ℤ) : (0 : L1 k).coeff n = 0 := by
  simp

omit [CharZero k] [IsAlgClosed k] in
theorem L1_mul_lower_bound {f g : L1 k} {lo1 lo2 : ℤ}
    (hf : ∀ n : ℤ, n < lo1 → f.coeff n = 0) (hg : ∀ n : ℤ, n < lo2 → g.coeff n = 0) :
    ∀ n : ℤ, n < lo1 + lo2 → (f * g).coeff n = 0 := by
  intro n hn
  rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum]
  apply Finset.sum_eq_zero
  intro i hi
  rw [Finsupp.sum]
  apply Finset.sum_eq_zero
  intro j hj
  have hi' : lo1 ≤ i := by
    by_contra hlt; exact Finsupp.mem_support_iff.mp hi (hf i (by omega))
  have hj' : lo2 ≤ j := by
    by_contra hlt; exact Finsupp.mem_support_iff.mp hj (hg j (by omega))
  rw [ite_eq_right (by omega)]

omit [CharZero k] [IsAlgClosed k] in
theorem L1_mul_upper_bound {f g : L1 k} {hi1 hi2 : ℤ}
    (hf : ∀ n : ℤ, hi1 < n → f.coeff n = 0) (hg : ∀ n : ℤ, hi2 < n → g.coeff n = 0) :
    (∀ n : ℤ, hi1 + hi2 < n → (f * g).coeff n = 0) ∧
    (f * g).coeff (hi1 + hi2) = f.coeff hi1 * g.coeff hi2 := by
  constructor
  · intro n hn
    rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum]
    apply Finset.sum_eq_zero
    intro i hi
    rw [Finsupp.sum]
    apply Finset.sum_eq_zero
    intro j hj
    have hi' : i ≤ hi1 := by
      by_contra hgt; exact Finsupp.mem_support_iff.mp hi (hf i (by omega))
    have hj' : j ≤ hi2 := by
      by_contra hgt; exact Finsupp.mem_support_iff.mp hj (hg j (by omega))
    rw [ite_eq_right (by omega)]
  · rw [AddMonoidAlgebra.coeff_mul]
    rw [Finsupp.sum_eq_single hi1]
    · rw [Finsupp.sum_eq_single hi2]
      · simp
      · intro j _ hne; rw [ite_eq_right (by omega)]
      · intro _; simp
    · intro i hi hne
      rw [Finsupp.sum]
      apply Finset.sum_eq_zero
      intro j hj
      have hi' : i ≤ hi1 := by
        by_contra hgt; exact hi (hf i (by omega))
      have hj' : j ≤ hi2 := by
        by_contra hgt; exact Finsupp.mem_support_iff.mp hj (hg j (by omega))
      rw [ite_eq_right (by omega)]
    · intro _; simp

omit [CharZero k] [IsAlgClosed k] in
theorem L1_dY_upper_bound {f : L1 k} {hi : ℤ}
    (hf : ∀ n : ℤ, hi < n → f.coeff n = 0) :
    (∀ n : ℤ, hi - 1 < n → (dY f).coeff n = 0) ∧
    (dY f).coeff (hi - 1) = (hi : k) * f.coeff hi := by
  constructor
  · intro n hn
    rw [dY_coeff, hf (n + 1) (by omega), mul_zero]
  · rw [dY_coeff, show hi - 1 + 1 = hi by ring]

omit [IsAlgClosed k] in
theorem L1_cancel_nat57 {m : ℕ} {x : L1 k} (hm : 0 < m) (h : (m : L1 k) * x = 0) : x = 0 := by
  have hm_ne : (m : k) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hsm : (m : k) • x = 0 := by rw [L1_smul_eq_single_mul, L1_single_zero_nat]; exact h
  have := congrArg (fun y : L1 k => ((m : k)⁻¹) • y) hsm
  simpa [smul_smul, inv_mul_cancel₀ hm_ne] using this

theorem L1jac_sub_C_mul_self (P Q : (L1 k)[X]) (c : k) :
    L1jac P (Q - C (single (0 : ℤ) c) * P) = L1jac P Q := by
  simp only [L1jac, derivative_mul, derivative_C, zero_mul, zero_add,
    map_sub, dYP_mul, dYP_C, dY_single_zero, map_zero, zero_mul, zero_add]
  ring

/-- Bundled solution of the degree-(5, 7) top-weight Jacobian equations with `c5 = 0`. -/
structure Deg5Sol (a3 a2 a1 a0 r6 r5 r4 r3 r2 r1 r0 : L1 k)
    (c6 c4 c3 c2 c1 c0 : k) : Prop where
  hr6 : r6 = single 0 c6
  hr5 : r5 = ((7 : k) / 5) • a3
  hr4 : r4 = ((7 : k) / 5) • a2 + ((6 : k) / 5 * c6) • a3 + single 0 c4
  hr3 : r3 = ((7 : k) / 5) • a1 + ((6 : k) / 5 * c6) • a2 + ((7 : k) / 25) • (a3 * a3) + single 0 c3
  hr2 : r2 = ((7 : k) / 5) • a0 + ((6 : k) / 5 * c6) • a1 + ((14 : k) / 25) • (a2 * a3) +
       ((3 : k) / 25 * c6) • (a3 * a3) + ((4 : k) / 5 * c4) • a3 + single 0 c2
  hr1 : r1 = ((6 : k) / 5 * c6) • a0 + ((14 : k) / 25) • (a1 * a3) + ((7 : k) / 25) • (a2 * a2) -
       ((7 : k) / 125) • (a3 * a3 * a3) + ((6 : k) / 25 * c6) • (a2 * a3) +
       ((4 : k) / 5 * c4) • a2 + ((3 : k) / 5 * c3) • a3 + single 0 c1
  hr0 : r0 = ((14 : k) / 25) • (a0 * a3) + ((14 : k) / 25) • (a1 * a2) -
       ((21 : k) / 125) • (a2 * (a3 * a3)) + ((6 : k) / 25 * c6) • (a1 * a3) +
       ((3 : k) / 25 * c6) • (a2 * a2) - ((4 : k) / 125 * c6) • (a3 * a3 * a3) +
       ((4 : k) / 5 * c4) • a1 - ((2 : k) / 25 * c4) • (a3 * a3) +
       ((3 : k) / 5 * c3) • a2 + ((2 : k) / 5 * c2) • a3 + single 0 c0

theorem deg5_jac_expand (a3 a2 a1 a0 q6 q5 q4 q3 q2 q1 q0 : L1 k) :
    L1jac (X ^ 5 + C a3 * X ^ 3 + C a2 * X ^ 2 + C a1 * X + C a0)
      (X ^ 7 + C q6 * X ^ 6 + C q5 * X ^ 5 + C q4 * X ^ 4 + C q3 * X ^ 3 +
       C q2 * X ^ 2 + C q1 * X + C q0) =
      C ((5 : k) • dY q6) * X ^ 10 +
      C ((5 : k) • dY q5 - (7 : k) • dY a3) * X ^ 9 +
      C ((5 : k) • dY q4 + (3 : k) • (a3 * dY q6) - (6 : k) • (dY a3 * q6) - (7 : k) • dY a2) * X ^ 8 +
      C ((5 : k) • dY q3 + (3 : k) • (a3 * dY q5) + (2 : k) • (a2 * dY q6) -
         (5 : k) • (dY a3 * q5) - (6 : k) • (dY a2 * q6) - (7 : k) • dY a1) * X ^ 7 +
      C ((5 : k) • dY q2 + (3 : k) • (a3 * dY q4) + (2 : k) • (a2 * dY q5) + a1 * dY q6 -
         (4 : k) • (dY a3 * q4) - (5 : k) • (dY a2 * q5) - (6 : k) • (dY a1 * q6) - (7 : k) • dY a0) * X ^ 6 +
      C ((5 : k) • dY q1 + (3 : k) • (a3 * dY q3) + (2 : k) • (a2 * dY q4) + a1 * dY q5 -
         (3 : k) • (dY a3 * q3) - (4 : k) • (dY a2 * q4) - (5 : k) • (dY a1 * q5) - (6 : k) • (dY a0 * q6)) * X ^ 5 +
      C ((5 : k) • dY q0 + (3 : k) • (a3 * dY q2) + (2 : k) • (a2 * dY q3) + a1 * dY q4 -
         (2 : k) • (dY a3 * q2) - (3 : k) • (dY a2 * q3) - (4 : k) • (dY a1 * q4) - (5 : k) • (dY a0 * q5)) * X ^ 4 +
      C ((3 : k) • (a3 * dY q1) + (2 : k) • (a2 * dY q2) + a1 * dY q3 -
         dY a3 * q1 - (2 : k) • (dY a2 * q2) - (3 : k) • (dY a1 * q3) - (4 : k) • (dY a0 * q4)) * X ^ 3 +
      C ((3 : k) • (a3 * dY q0) + (2 : k) • (a2 * dY q1) + a1 * dY q2 -
         dY a2 * q1 - (2 : k) • (dY a1 * q2) - (3 : k) • (dY a0 * q3)) * X ^ 2 +
      C ((2 : k) • (a2 * dY q0) + a1 * dY q1 - dY a1 * q1 - (2 : k) • (dY a0 * q2)) * X +
      C (a1 * dY q0 - dY a0 * q1) := by
  set P : (L1 k)[X] := X ^ 5 + C a3 * X ^ 3 + C a2 * X ^ 2 + C a1 * X + C a0
  set Q : (L1 k)[X] := X ^ 7 + C q6 * X ^ 6 + C q5 * X ^ 5 + C q4 * X ^ 4 +
    C q3 * X ^ 3 + C q2 * X ^ 2 + C q1 * X + C q0
  have hP' : P.derivative = (5 : (L1 k)[X]) * X ^ 4 + (3 : (L1 k)[X]) * C a3 * X ^ 2 +
      (2 : (L1 k)[X]) * C a2 * X + C a1 := by
    simp only [P, derivative_add, derivative_mul, derivative_C, derivative_pow, derivative_X,
      zero_mul, zero_add, add_zero, mul_one, Nat.cast_ofNat, map_ofNat]
    ring
  have hPy : dYP P = C (dY a3) * X ^ 3 + C (dY a2) * X ^ 2 + C (dY a1) * X + C (dY a0) := by
    simp only [P, map_add, dYP_mul, dYP_C, dYP_pow, dYP_X, mul_zero, zero_add, add_zero]
  have hQ' : Q.derivative = (7 : (L1 k)[X]) * X ^ 6 + (6 : (L1 k)[X]) * C q6 * X ^ 5 +
      (5 : (L1 k)[X]) * C q5 * X ^ 4 + (4 : (L1 k)[X]) * C q4 * X ^ 3 +
      (3 : (L1 k)[X]) * C q3 * X ^ 2 + (2 : (L1 k)[X]) * C q2 * X + C q1 := by
    simp only [Q, derivative_add, derivative_mul, derivative_C, derivative_pow, derivative_X,
      zero_mul, zero_add, add_zero, mul_one, Nat.cast_ofNat, map_ofNat]
    ring
  have hQy : dYP Q = C (dY q6) * X ^ 6 + C (dY q5) * X ^ 5 + C (dY q4) * X ^ 4 +
      C (dY q3) * X ^ 3 + C (dY q2) * X ^ 2 + C (dY q1) * X + C (dY q0) := by
    simp only [Q, map_add, dYP_mul, dYP_C, dYP_pow, dYP_X, mul_zero, zero_add, add_zero]
  rw [L1jac, hP', hPy, hQ', hQy]
  simp only [L1_smul_eq_single_mul, map_add, map_sub, map_mul,
    show (single (0 : ℤ) (7 : k) : L1 k) = 7 from L1_single_zero_nat 7,
    show (single (0 : ℤ) (6 : k) : L1 k) = 6 from L1_single_zero_nat 6,
    show (single (0 : ℤ) (5 : k) : L1 k) = 5 from L1_single_zero_nat 5,
    show (single (0 : ℤ) (4 : k) : L1 k) = 4 from L1_single_zero_nat 4,
    show (single (0 : ℤ) (3 : k) : L1 k) = 3 from L1_single_zero_nat 3,
    show (single (0 : ℤ) (2 : k) : L1 k) = 2 from L1_single_zero_nat 2,
    map_ofNat]
  ring

omit [IsAlgClosed k] in
theorem deg5_alg_q3 {R : Type*} [CommRing R] [Algebra k R]
    (a3 da3 da2 da1 dq3 : R) (c6 : k)
    (h : (5 : k) • dq3 + (3 : k) • (a3 * (((7 : k) / 5) • da3)) -
         (5 : k) • (da3 * (((7 : k) / 5) • a3)) - (6 : k) • (da2 * algebraMap k R c6) -
         (7 : k) • da1 = 0) :
    (125 : R) * (dq3 - (((7 : k) / 5) • da1 + ((6 : k) / 5 * c6) • da2 +
      ((7 : k) / 25) • (da3 * a3 + a3 * da3))) = 0 := by
  let u : R := algebraMap k R ((125 : k)⁻¹)
  have hu : (125 : R) * u = 1 := by
    rw [← map_ofNat (algebraMap k R) 125, ← map_mul, mul_inv_cancel₀ (by norm_num), map_one]
  have h5 : ∀ m : ℕ, algebraMap k R ((m : k) / 5) = ((25 * m : ℕ) : R) * u := fun m => by
    have : (m : k) / 5 = ((25 * m : ℕ) : k) * (125 : k)⁻¹ := by push_cast; ring
    rw [this, map_mul, map_natCast]
  have h25 : ∀ m : ℕ, algebraMap k R ((m : k) / 25) = ((5 * m : ℕ) : R) * u := fun m => by
    have : (m : k) / 25 = ((5 * m : ℕ) : k) * (125 : k)⁻¹ := by push_cast; ring
    rw [this, map_mul, map_natCast]
  have h75 : algebraMap k R ((7 : k) / 5) = 175 * u := by simpa using h5 7
  have h65 : algebraMap k R ((6 : k) / 5) = 150 * u := by simpa using h5 6
  have h725 : algebraMap k R ((7 : k) / 25) = 35 * u := by simpa using h25 7
  simp only [Algebra.smul_def, map_mul, map_ofNat, h75, h65, h725] at h ⊢
  set C6 := algebraMap k R c6
  linear_combination 25 * h - (175 * da1 + 150 * C6 * da2) * hu

omit [IsAlgClosed k] in
theorem deg5_alg_q2 {R : Type*} [CommRing R] [Algebra k R]
    (a3 a2 da3 da2 da1 da0 dq2 : R) (c6 c4 : k)
    (h : (5 : k) • dq2 +
         (3 : k) • (a3 * (((7 : k) / 5) • da2 + ((6 : k) / 5 * c6) • da3)) +
         (2 : k) • (a2 * (((7 : k) / 5) • da3)) -
         (4 : k) • (da3 * (((7 : k) / 5) • a2 + ((6 : k) / 5 * c6) • a3 + algebraMap k R c4)) -
         (5 : k) • (da2 * (((7 : k) / 5) • a3)) -
         (6 : k) • (da1 * algebraMap k R c6) - (7 : k) • da0 = 0) :
    (125 : R) * (dq2 - (((7 : k) / 5) • da0 + ((6 : k) / 5 * c6) • da1 +
      ((14 : k) / 25) • (da2 * a3 + a2 * da3) +
      ((3 : k) / 25 * c6) • (da3 * a3 + a3 * da3) +
      ((4 : k) / 5 * c4) • da3)) = 0 := by
  let u : R := algebraMap k R ((125 : k)⁻¹)
  have hu : (125 : R) * u = 1 := by
    rw [← map_ofNat (algebraMap k R) 125, ← map_mul, mul_inv_cancel₀ (by norm_num), map_one]
  have h5 : ∀ m : ℕ, algebraMap k R ((m : k) / 5) = ((25 * m : ℕ) : R) * u := fun m => by
    have : (m : k) / 5 = ((25 * m : ℕ) : k) * (125 : k)⁻¹ := by push_cast; ring
    rw [this, map_mul, map_natCast]
  have h25 : ∀ m : ℕ, algebraMap k R ((m : k) / 25) = ((5 * m : ℕ) : R) * u := fun m => by
    have : (m : k) / 25 = ((5 * m : ℕ) : k) * (125 : k)⁻¹ := by push_cast; ring
    rw [this, map_mul, map_natCast]
  have h75 : algebraMap k R ((7 : k) / 5) = 175 * u := by simpa using h5 7
  have h65 : algebraMap k R ((6 : k) / 5) = 150 * u := by simpa using h5 6
  have h45 : algebraMap k R ((4 : k) / 5) = 100 * u := by simpa using h5 4
  have h1425 : algebraMap k R ((14 : k) / 25) = 70 * u := by simpa using h25 14
  have h325 : algebraMap k R ((3 : k) / 25) = 15 * u := by simpa using h25 3
  simp only [Algebra.smul_def, map_mul, map_ofNat, h75, h65, h45, h1425, h325] at h ⊢
  set C6 := algebraMap k R c6; set C4 := algebraMap k R c4
  linear_combination 25 * h - (100 * C4 * da3 + 150 * C6 * da1 + 175 * da0) * hu

omit [IsAlgClosed k] in
theorem deg5_alg_q1 {R : Type*} [CommRing R] [Algebra k R]
    (a3 a2 a1 da3 da2 da1 da0 dq1 : R) (c6 c4 c3 : k)
    (h : (5 : k) • dq1 +
         (3 : k) • (a3 * (((7 : k) / 5) • da1 + ((6 : k) / 5 * c6) • da2 +
           ((7 : k) / 25) • (da3 * a3 + a3 * da3))) +
         (2 : k) • (a2 * (((7 : k) / 5) • da2 + ((6 : k) / 5 * c6) • da3)) +
         a1 * (((7 : k) / 5) • da3) -
         (3 : k) • (da3 * (((7 : k) / 5) • a1 + ((6 : k) / 5 * c6) • a2 +
           ((7 : k) / 25) • (a3 * a3) + algebraMap k R c3)) -
         (4 : k) • (da2 * (((7 : k) / 5) • a2 + ((6 : k) / 5 * c6) • a3 + algebraMap k R c4)) -
         (5 : k) • (da1 * (((7 : k) / 5) • a3)) -
         (6 : k) • (da0 * algebraMap k R c6) = 0) :
    (125 : R) * (dq1 - (((6 : k) / 5 * c6) • da0 +
      ((14 : k) / 25) • (da1 * a3 + a1 * da3) +
      ((7 : k) / 25) • (da2 * a2 + a2 * da2) -
      ((7 : k) / 125) • ((da3 * a3 + a3 * da3) * a3 + a3 * a3 * da3) +
      ((6 : k) / 25 * c6) • (da2 * a3 + a2 * da3) +
      ((4 : k) / 5 * c4) • da2 +
      ((3 : k) / 5 * c3) • da3)) = 0 := by
  let u : R := algebraMap k R ((125 : k)⁻¹)
  have hu : (125 : R) * u = 1 := by
    rw [← map_ofNat (algebraMap k R) 125, ← map_mul, mul_inv_cancel₀ (by norm_num), map_one]
  have h5 : ∀ m : ℕ, algebraMap k R ((m : k) / 5) = ((25 * m : ℕ) : R) * u := fun m => by
    have : (m : k) / 5 = ((25 * m : ℕ) : k) * (125 : k)⁻¹ := by push_cast; ring
    rw [this, map_mul, map_natCast]
  have h25 : ∀ m : ℕ, algebraMap k R ((m : k) / 25) = ((5 * m : ℕ) : R) * u := fun m => by
    have : (m : k) / 25 = ((5 * m : ℕ) : k) * (125 : k)⁻¹ := by push_cast; ring
    rw [this, map_mul, map_natCast]
  have h125 : ∀ m : ℕ, algebraMap k R ((m : k) / 125) = (m : R) * u := fun m => by
    have : (m : k) / 125 = (m : k) * (125 : k)⁻¹ := by ring
    rw [this, map_mul, map_natCast]
  have h75 : algebraMap k R ((7 : k) / 5) = 175 * u := by simpa using h5 7
  have h65 : algebraMap k R ((6 : k) / 5) = 150 * u := by simpa using h5 6
  have h45 : algebraMap k R ((4 : k) / 5) = 100 * u := by simpa using h5 4
  have h35 : algebraMap k R ((3 : k) / 5) = 75 * u := by simpa using h5 3
  have h1425 : algebraMap k R ((14 : k) / 25) = 70 * u := by simpa using h25 14
  have h725 : algebraMap k R ((7 : k) / 25) = 35 * u := by simpa using h25 7
  have h625 : algebraMap k R ((6 : k) / 25) = 30 * u := by simpa using h25 6
  have h7125 : algebraMap k R ((7 : k) / 125) = 7 * u := by simpa using h125 7
  simp only [Algebra.smul_def, map_mul, map_ofNat, h75, h65, h45, h35, h1425, h725, h625, h7125] at h ⊢
  set C6 := algebraMap k R c6; set C4 := algebraMap k R c4; set C3 := algebraMap k R c3
  linear_combination 25 * h - (75 * C3 * da3 + 100 * C4 * da2 + 150 * C6 * da0) * hu

omit [IsAlgClosed k] in
theorem deg5_alg_q0 {R : Type*} [CommRing R] [Algebra k R]
    (a3 a2 a1 a0 da3 da2 da1 da0 dq0 : R) (c6 c4 c3 c2 : k)
    (h : (5 : k) • dq0 +
         (3 : k) • (a3 * (((7 : k) / 5) • da0 + ((6 : k) / 5 * c6) • da1 +
           ((14 : k) / 25) • (da2 * a3 + a2 * da3) +
           ((3 : k) / 25 * c6) • (da3 * a3 + a3 * da3) +
           ((4 : k) / 5 * c4) • da3)) +
         (2 : k) • (a2 * (((7 : k) / 5) • da1 + ((6 : k) / 5 * c6) • da2 +
           ((7 : k) / 25) • (da3 * a3 + a3 * da3))) +
         a1 * (((7 : k) / 5) • da2 + ((6 : k) / 5 * c6) • da3) -
         (2 : k) • (da3 * (((7 : k) / 5) • a0 + ((6 : k) / 5 * c6) • a1 +
           ((14 : k) / 25) • (a2 * a3) + ((3 : k) / 25 * c6) • (a3 * a3) +
           ((4 : k) / 5 * c4) • a3 + algebraMap k R c2)) -
         (3 : k) • (da2 * (((7 : k) / 5) • a1 + ((6 : k) / 5 * c6) • a2 +
           ((7 : k) / 25) • (a3 * a3) + algebraMap k R c3)) -
         (4 : k) • (da1 * (((7 : k) / 5) • a2 + ((6 : k) / 5 * c6) • a3 + algebraMap k R c4)) -
         (5 : k) • (da0 * (((7 : k) / 5) • a3)) = 0) :
    (125 : R) * (dq0 - (((14 : k) / 25) • (da0 * a3 + a0 * da3) +
      ((14 : k) / 25) • (da1 * a2 + a1 * da2) -
      ((21 : k) / 125) • (da2 * (a3 * a3) + a2 * (da3 * a3 + a3 * da3)) +
      ((6 : k) / 25 * c6) • (da1 * a3 + a1 * da3) +
      ((3 : k) / 25 * c6) • (da2 * a2 + a2 * da2) -
      ((4 : k) / 125 * c6) • ((da3 * a3 + a3 * da3) * a3 + a3 * a3 * da3) +
      ((4 : k) / 5 * c4) • da1 -
      ((2 : k) / 25 * c4) • (da3 * a3 + a3 * da3) +
      ((3 : k) / 5 * c3) • da2 +
      ((2 : k) / 5 * c2) • da3)) = 0 := by
  let u : R := algebraMap k R ((125 : k)⁻¹)
  have hu : (125 : R) * u = 1 := by
    rw [← map_ofNat (algebraMap k R) 125, ← map_mul, mul_inv_cancel₀ (by norm_num), map_one]
  have h5 : ∀ m : ℕ, algebraMap k R ((m : k) / 5) = ((25 * m : ℕ) : R) * u := fun m => by
    have : (m : k) / 5 = ((25 * m : ℕ) : k) * (125 : k)⁻¹ := by push_cast; ring
    rw [this, map_mul, map_natCast]
  have h25 : ∀ m : ℕ, algebraMap k R ((m : k) / 25) = ((5 * m : ℕ) : R) * u := fun m => by
    have : (m : k) / 25 = ((5 * m : ℕ) : k) * (125 : k)⁻¹ := by push_cast; ring
    rw [this, map_mul, map_natCast]
  have h125 : ∀ m : ℕ, algebraMap k R ((m : k) / 125) = (m : R) * u := fun m => by
    have : (m : k) / 125 = (m : k) * (125 : k)⁻¹ := by ring
    rw [this, map_mul, map_natCast]
  have h75 : algebraMap k R ((7 : k) / 5) = 175 * u := by simpa using h5 7
  have h65 : algebraMap k R ((6 : k) / 5) = 150 * u := by simpa using h5 6
  have h45 : algebraMap k R ((4 : k) / 5) = 100 * u := by simpa using h5 4
  have h35 : algebraMap k R ((3 : k) / 5) = 75 * u := by simpa using h5 3
  have h25' : algebraMap k R ((2 : k) / 5) = 50 * u := by simpa using h5 2
  have h1425 : algebraMap k R ((14 : k) / 25) = 70 * u := by simpa using h25 14
  have h725 : algebraMap k R ((7 : k) / 25) = 35 * u := by simpa using h25 7
  have h625 : algebraMap k R ((6 : k) / 25) = 30 * u := by simpa using h25 6
  have h325 : algebraMap k R ((3 : k) / 25) = 15 * u := by simpa using h25 3
  have h225 : algebraMap k R ((2 : k) / 25) = 10 * u := by simpa using h25 2
  have h21125 : algebraMap k R ((21 : k) / 125) = 21 * u := by simpa using h125 21
  have h4125 : algebraMap k R ((4 : k) / 125) = 4 * u := by simpa using h125 4
  simp only [Algebra.smul_def, map_mul, map_ofNat, h75, h65, h45, h35, h25', h1425, h725, h625,
    h325, h225, h21125, h4125] at h ⊢
  set C6 := algebraMap k R c6; set C4 := algebraMap k R c4
  set C3 := algebraMap k R c3; set C2 := algebraMap k R c2
  linear_combination 25 * h - (50 * C2 * da3 + 75 * C3 * da2 + 100 * C4 * da1) * hu

set_option maxHeartbeats 5000000 in
/-- Solves `q6..q0` in terms of `a3..a0` and constants `c6, c4, c3, c2, c1, c0` after shifting
`Q` by `-C (single 0 c5) * P` to eliminate `c5`. -/
theorem deg5_solve_all {a3 a2 a1 a0 q6 q5 q4 q3 q2 q1 q0 : L1 k}
    (h10 : (L1jac (X ^ 5 + C a3 * X ^ 3 + C a2 * X ^ 2 + C a1 * X + C a0)
      (X ^ 7 + C q6 * X ^ 6 + C q5 * X ^ 5 + C q4 * X ^ 4 + C q3 * X ^ 3 +
       C q2 * X ^ 2 + C q1 * X + C q0)).coeff 10 = 0)
    (h9 : (L1jac (X ^ 5 + C a3 * X ^ 3 + C a2 * X ^ 2 + C a1 * X + C a0)
      (X ^ 7 + C q6 * X ^ 6 + C q5 * X ^ 5 + C q4 * X ^ 4 + C q3 * X ^ 3 +
       C q2 * X ^ 2 + C q1 * X + C q0)).coeff 9 = 0)
    (h8 : (L1jac (X ^ 5 + C a3 * X ^ 3 + C a2 * X ^ 2 + C a1 * X + C a0)
      (X ^ 7 + C q6 * X ^ 6 + C q5 * X ^ 5 + C q4 * X ^ 4 + C q3 * X ^ 3 +
       C q2 * X ^ 2 + C q1 * X + C q0)).coeff 8 = 0)
    (h7 : (L1jac (X ^ 5 + C a3 * X ^ 3 + C a2 * X ^ 2 + C a1 * X + C a0)
      (X ^ 7 + C q6 * X ^ 6 + C q5 * X ^ 5 + C q4 * X ^ 4 + C q3 * X ^ 3 +
       C q2 * X ^ 2 + C q1 * X + C q0)).coeff 7 = 0)
    (h6 : (L1jac (X ^ 5 + C a3 * X ^ 3 + C a2 * X ^ 2 + C a1 * X + C a0)
      (X ^ 7 + C q6 * X ^ 6 + C q5 * X ^ 5 + C q4 * X ^ 4 + C q3 * X ^ 3 +
       C q2 * X ^ 2 + C q1 * X + C q0)).coeff 6 = 0)
    (h5 : (L1jac (X ^ 5 + C a3 * X ^ 3 + C a2 * X ^ 2 + C a1 * X + C a0)
      (X ^ 7 + C q6 * X ^ 6 + C q5 * X ^ 5 + C q4 * X ^ 4 + C q3 * X ^ 3 +
       C q2 * X ^ 2 + C q1 * X + C q0)).coeff 5 = 0)
    (h4 : (L1jac (X ^ 5 + C a3 * X ^ 3 + C a2 * X ^ 2 + C a1 * X + C a0)
      (X ^ 7 + C q6 * X ^ 6 + C q5 * X ^ 5 + C q4 * X ^ 4 + C q3 * X ^ 3 +
       C q2 * X ^ 2 + C q1 * X + C q0)).coeff 4 = 0) :
    ∃ r6 r5 r4 r3 r2 r1 r0 : L1 k, ∃ c6 c4 c3 c2 c1 c0 : k,
      L1jac (X ^ 5 + C a3 * X ^ 3 + C a2 * X ^ 2 + C a1 * X + C a0)
        (X ^ 7 + C r6 * X ^ 6 + C r5 * X ^ 5 + C r4 * X ^ 4 + C r3 * X ^ 3 +
         C r2 * X ^ 2 + C r1 * X + C r0) =
      L1jac (X ^ 5 + C a3 * X ^ 3 + C a2 * X ^ 2 + C a1 * X + C a0)
        (X ^ 7 + C q6 * X ^ 6 + C q5 * X ^ 5 + C q4 * X ^ 4 + C q3 * X ^ 3 +
         C q2 * X ^ 2 + C q1 * X + C q0) ∧
      Deg5Sol a3 a2 a1 a0 r6 r5 r4 r3 r2 r1 r0 c6 c4 c3 c2 c1 c0 := by
  have hJ0 := deg5_jac_expand a3 a2 a1 a0 q6 q5 q4 q3 q2 q1 q0
  have he10 : (5 : k) • dY q6 = 0 := by
    have h := congrArg (fun F => F.coeff 10) hJ0; rw [h10] at h
    simp only [Polynomial.coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C,
      Nat.reduceEqDiff, ↓reduceIte, add_zero, zero_add] at h
    exact h.symm
  have hdq6 : dY q6 = 0 := by
    apply L1_cancel_nat57 (m := 5) (by decide)
    rwa [← L1_single_zero_nat 5, ← L1_smul_eq_single_mul, Nat.cast_ofNat]
  obtain ⟨c6, hc6⟩ := (dY_eq_zero_iff _).mp hdq6
  have he9 : (5 : k) • dY q5 - (7 : k) • dY a3 = 0 := by
    have h := congrArg (fun F => F.coeff 9) hJ0; rw [h9] at h
    simp only [Polynomial.coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C,
      Nat.reduceEqDiff, ↓reduceIte, add_zero, zero_add] at h
    exact h.symm
  have hdq5 : dY (q5 - ((7 : k) / 5) • a3) = 0 := by
    apply L1_cancel_nat57 (m := 5) (by decide)
    rw [← L1_single_zero_nat 5, ← L1_smul_eq_single_mul, Nat.cast_ofNat,
      map_sub, map_smul, smul_sub, smul_smul, show (5 : k) * ((7 : k) / 5) = 7 by norm_num]
    exact he9
  obtain ⟨c5, hc5⟩ := (dY_eq_zero_iff _).mp hdq5
  let r6 : L1 k := q6
  let r5 : L1 k := q5 - single 0 c5
  let r4 : L1 k := q4
  let r3 : L1 k := q3 - single 0 c5 * a3
  let r2 : L1 k := q2 - single 0 c5 * a2
  let r1 : L1 k := q1 - single 0 c5 * a1
  let r0 : L1 k := q0 - single 0 c5 * a0
  have hQsub :
      (X ^ 7 + C q6 * X ^ 6 + C q5 * X ^ 5 + C q4 * X ^ 4 + C q3 * X ^ 3 +
       C q2 * X ^ 2 + C q1 * X + C q0) -
      C (single (0 : ℤ) c5) * (X ^ 5 + C a3 * X ^ 3 + C a2 * X ^ 2 + C a1 * X + C a0) =
      X ^ 7 + C r6 * X ^ 6 + C r5 * X ^ 5 + C r4 * X ^ 4 + C r3 * X ^ 3 +
      C r2 * X ^ 2 + C r1 * X + C r0 := by
    simp only [r6, r5, r4, r3, r2, r1, r0, map_sub, map_mul]
    ring
  have hJeq :
      L1jac (X ^ 5 + C a3 * X ^ 3 + C a2 * X ^ 2 + C a1 * X + C a0)
        (X ^ 7 + C r6 * X ^ 6 + C r5 * X ^ 5 + C r4 * X ^ 4 + C r3 * X ^ 3 +
         C r2 * X ^ 2 + C r1 * X + C r0) =
      L1jac (X ^ 5 + C a3 * X ^ 3 + C a2 * X ^ 2 + C a1 * X + C a0)
        (X ^ 7 + C q6 * X ^ 6 + C q5 * X ^ 5 + C q4 * X ^ 4 + C q3 * X ^ 3 +
         C q2 * X ^ 2 + C q1 * X + C q0) := by
    rw [← hQsub, L1jac_sub_C_mul_self]
  have hr6 : r6 = single 0 c6 := hc6
  have hr5 : r5 = ((7 : k) / 5) • a3 := by dsimp only [r5]; linear_combination hc5
  have hdr6 : dY r6 = 0 := by rw [hr6, dY_single_zero]
  have hdr5 : dY r5 = ((7 : k) / 5) • dY a3 := by rw [hr5, map_smul]
  have hJ := hJeq.symm.trans (deg5_jac_expand a3 a2 a1 a0 r6 r5 r4 r3 r2 r1 r0)
  have halg : ∀ s : k, (single (0 : ℤ) s : L1 k) = algebraMap k (L1 k) s := fun _ => rfl
  have he8 : (5 : k) • dY r4 - (6 : k) • (dY a3 * r6) - (7 : k) • dY a2 = 0 := by
    have h := congrArg (fun F => F.coeff 8) hJ; rw [h8] at h
    simp only [Polynomial.coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C,
      Nat.reduceEqDiff, ↓reduceIte, add_zero, zero_add] at h
    rw [hdr6, mul_zero, smul_zero, add_zero] at h
    exact h.symm
  have hdr4 : dY (r4 - (((7 : k) / 5) • a2 + ((6 : k) / 5 * c6) • a3)) = 0 := by
    apply L1_cancel_nat57 (m := 5) (by decide)
    rw [← L1_single_zero_nat 5, ← L1_smul_eq_single_mul, Nat.cast_ofNat]
    simp only [map_sub, map_add, map_smul, smul_sub, smul_add, smul_smul]
    rw [show (5 : k) * ((7 : k) / 5) = 7 by norm_num,
      show (5 : k) * ((6 : k) / 5 * c6) = 6 * c6 by ring]
    rw [hr6, mul_comm (dY a3), ← L1_smul_eq_single_mul, smul_smul] at he8
    linear_combination he8
  obtain ⟨c4, hc4⟩ := (dY_eq_zero_iff _).mp hdr4
  have hr4 : r4 = ((7 : k) / 5) • a2 + ((6 : k) / 5 * c6) • a3 + single 0 c4 :=
    eq_add_of_sub_eq' (by simpa [add_comm] using hc4)
  have hdr4_val : dY r4 = ((7 : k) / 5) • dY a2 + ((6 : k) / 5 * c6) • dY a3 := by
    rw [hr4, map_add, map_add, map_smul, map_smul, dY_single_zero, add_zero]
  have he7 : (5 : k) • dY r3 + (3 : k) • (a3 * dY r5) - (5 : k) • (dY a3 * r5) -
      (6 : k) • (dY a2 * r6) - (7 : k) • dY a1 = 0 := by
    have h := congrArg (fun F => F.coeff 7) hJ; rw [h7] at h
    simp only [Polynomial.coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C,
      Nat.reduceEqDiff, ↓reduceIte, add_zero, zero_add] at h
    rw [hdr6, mul_zero, smul_zero, add_zero] at h
    exact h.symm
  have hdr3 : dY (r3 - (((7 : k) / 5) • a1 + ((6 : k) / 5 * c6) • a2 + ((7 : k) / 25) • (a3 * a3))) = 0 := by
    rw [hdr5, hr5, hr6, halg] at he7
    have h125 := deg5_alg_q3 a3 (dY a3) (dY a2) (dY a1) (dY r3) c6 he7
    apply L1_cancel_nat57 (m := 125) (by decide)
    simpa only [map_sub, map_add, map_smul, dY_mul, Nat.cast_ofNat] using h125
  obtain ⟨c3, hc3⟩ := (dY_eq_zero_iff _).mp hdr3
  have hr3 : r3 = ((7 : k) / 5) • a1 + ((6 : k) / 5 * c6) • a2 + ((7 : k) / 25) • (a3 * a3) + single 0 c3 :=
    eq_add_of_sub_eq' (by simpa [add_comm] using hc3)
  have hdr3_val : dY r3 = ((7 : k) / 5) • dY a1 + ((6 : k) / 5 * c6) • dY a2 +
      ((7 : k) / 25) • (dY a3 * a3 + a3 * dY a3) := by
    rw [hr3, map_add, map_add, map_add, map_smul, map_smul, map_smul, dY_mul, dY_single_zero, add_zero]
  have he6 : (5 : k) • dY r2 + (3 : k) • (a3 * dY r4) + (2 : k) • (a2 * dY r5) -
      (4 : k) • (dY a3 * r4) - (5 : k) • (dY a2 * r5) - (6 : k) • (dY a1 * r6) - (7 : k) • dY a0 = 0 := by
    have h := congrArg (fun F => F.coeff 6) hJ; rw [h6] at h
    simp only [Polynomial.coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C,
      Nat.reduceEqDiff, ↓reduceIte, add_zero, zero_add] at h
    rw [hdr6, mul_zero, add_zero] at h
    exact h.symm
  have hdr2 : dY (r2 - (((7 : k) / 5) • a0 + ((6 : k) / 5 * c6) • a1 + ((14 : k) / 25) • (a2 * a3) +
      ((3 : k) / 25 * c6) • (a3 * a3) + ((4 : k) / 5 * c4) • a3)) = 0 := by
    rw [hdr4_val, hdr5, hr4, hr5, hr6, halg, halg] at he6
    have h125 := deg5_alg_q2 a3 a2 (dY a3) (dY a2) (dY a1) (dY a0) (dY r2) c6 c4 he6
    apply L1_cancel_nat57 (m := 125) (by decide)
    simpa only [map_sub, map_add, map_smul, dY_mul, Nat.cast_ofNat] using h125
  obtain ⟨c2, hc2⟩ := (dY_eq_zero_iff _).mp hdr2
  have hr2 : r2 = ((7 : k) / 5) • a0 + ((6 : k) / 5 * c6) • a1 + ((14 : k) / 25) • (a2 * a3) +
      ((3 : k) / 25 * c6) • (a3 * a3) + ((4 : k) / 5 * c4) • a3 + single 0 c2 :=
    eq_add_of_sub_eq' (by simpa [add_comm] using hc2)
  have hdr2_val : dY r2 = ((7 : k) / 5) • dY a0 + ((6 : k) / 5 * c6) • dY a1 +
      ((14 : k) / 25) • (dY a2 * a3 + a2 * dY a3) +
      ((3 : k) / 25 * c6) • (dY a3 * a3 + a3 * dY a3) + ((4 : k) / 5 * c4) • dY a3 := by
    rw [hr2]; simp only [map_add, map_smul, dY_mul, dY_single_zero, add_zero]
  have he5 : (5 : k) • dY r1 + (3 : k) • (a3 * dY r3) + (2 : k) • (a2 * dY r4) + a1 * dY r5 -
      (3 : k) • (dY a3 * r3) - (4 : k) • (dY a2 * r4) - (5 : k) • (dY a1 * r5) - (6 : k) • (dY a0 * r6) = 0 := by
    have h := congrArg (fun F => F.coeff 5) hJ; rw [h5] at h
    simp only [Polynomial.coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C,
      Nat.reduceEqDiff, ↓reduceIte, add_zero, zero_add] at h
    exact h.symm
  have hdr1 : dY (r1 - (((6 : k) / 5 * c6) • a0 + ((14 : k) / 25) • (a1 * a3) + ((7 : k) / 25) • (a2 * a2) -
      ((7 : k) / 125) • (a3 * a3 * a3) + ((6 : k) / 25 * c6) • (a2 * a3) +
      ((4 : k) / 5 * c4) • a2 + ((3 : k) / 5 * c3) • a3)) = 0 := by
    rw [hdr3_val, hdr4_val, hdr5, hr3, hr4, hr5, hr6, halg, halg, halg] at he5
    have h125 := deg5_alg_q1 a3 a2 a1 (dY a3) (dY a2) (dY a1) (dY a0) (dY r1) c6 c4 c3 he5
    apply L1_cancel_nat57 (m := 125) (by decide)
    simpa only [map_sub, map_add, map_smul, dY_mul, Nat.cast_ofNat] using h125
  obtain ⟨c1, hc1⟩ := (dY_eq_zero_iff _).mp hdr1
  have hr1 : r1 = ((6 : k) / 5 * c6) • a0 + ((14 : k) / 25) • (a1 * a3) + ((7 : k) / 25) • (a2 * a2) -
      ((7 : k) / 125) • (a3 * a3 * a3) + ((6 : k) / 25 * c6) • (a2 * a3) +
      ((4 : k) / 5 * c4) • a2 + ((3 : k) / 5 * c3) • a3 + single 0 c1 :=
    eq_add_of_sub_eq' (by simpa [add_comm] using hc1)
  have he4 : (5 : k) • dY r0 + (3 : k) • (a3 * dY r2) + (2 : k) • (a2 * dY r3) + a1 * dY r4 -
      (2 : k) • (dY a3 * r2) - (3 : k) • (dY a2 * r3) - (4 : k) • (dY a1 * r4) - (5 : k) • (dY a0 * r5) = 0 := by
    have h := congrArg (fun F => F.coeff 4) hJ; rw [h4] at h
    simp only [Polynomial.coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C,
      Nat.reduceEqDiff, ↓reduceIte, add_zero, zero_add] at h
    exact h.symm
  have hdr0 : dY (r0 - (((14 : k) / 25) • (a0 * a3) + ((14 : k) / 25) • (a1 * a2) -
      ((21 : k) / 125) • (a2 * (a3 * a3)) + ((6 : k) / 25 * c6) • (a1 * a3) +
      ((3 : k) / 25 * c6) • (a2 * a2) - ((4 : k) / 125 * c6) • (a3 * a3 * a3) +
      ((4 : k) / 5 * c4) • a1 - ((2 : k) / 25 * c4) • (a3 * a3) +
      ((3 : k) / 5 * c3) • a2 + ((2 : k) / 5 * c2) • a3)) = 0 := by
    rw [hdr2_val, hdr3_val, hdr4_val, hr2, hr3, hr4, hr5, halg, halg, halg] at he4
    have h125 := deg5_alg_q0 a3 a2 a1 a0 (dY a3) (dY a2) (dY a1) (dY a0) (dY r0) c6 c4 c3 c2 he4
    apply L1_cancel_nat57 (m := 125) (by decide)
    simpa only [map_sub, map_add, map_smul, dY_mul, Nat.cast_ofNat] using h125
  obtain ⟨c0, hc0⟩ := (dY_eq_zero_iff _).mp hdr0
  have hr0 : r0 = ((14 : k) / 25) • (a0 * a3) + ((14 : k) / 25) • (a1 * a2) -
      ((21 : k) / 125) • (a2 * (a3 * a3)) + ((6 : k) / 25 * c6) • (a1 * a3) +
      ((3 : k) / 25 * c6) • (a2 * a2) - ((4 : k) / 125 * c6) • (a3 * a3 * a3) +
      ((4 : k) / 5 * c4) • a1 - ((2 : k) / 25 * c4) • (a3 * a3) +
      ((3 : k) / 5 * c3) • a2 + ((2 : k) / 5 * c2) • a3 + single 0 c0 :=
    eq_add_of_sub_eq' (by simpa [add_comm] using hc0)
  exact ⟨r6, r5, r4, r3, r2, r1, r0, c6, c4, c3, c2, c1, c0, hJeq,
    ⟨hr6, hr5, hr4, hr3, hr2, hr1, hr0⟩⟩

end Deg5Algebra

/-! ### Part 2: Step 1 — No Positive Y-Degrees in a3, a2, a1, a0 -/

section Step1PositiveDeg

def scale60HomZ : ℤ →+ ℤ where
  toFun n := 60 * n
  map_zero' := by simp
  map_add' a b := by ring

def scale60 : L1 k →+* L1 k :=
  mapDomainRingHom k scale60HomZ

omit [CharZero k] [IsAlgClosed k] in
theorem scale60_single (n : ℤ) (a : k) :
    scale60 (single n a : L1 k) = single (60 * n) a :=
  mapDomain_single

omit [CharZero k] [IsAlgClosed k] in
theorem scale60_coeff (f : L1 k) (n : ℤ) :
    (scale60 f).coeff n = if 60 ∣ n then f.coeff (n / 60) else 0 := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add p q hp hq =>
    rw [map_add, L1_coeff_add, L1_coeff_add, hp, hq]
    split <;> simp
  | single m a =>
    rw [scale60_single, L1_coeff_single_eq, L1_coeff_single_eq]
    by_cases h : 60 * m = n
    · subst h
      rw [ite_eq_left rfl, ite_eq_left ⟨m, rfl⟩, Int.mul_ediv_cancel_left m (by decide), ite_eq_left rfl]
    · rw [ite_eq_right h]
      split
      · next hd =>
        obtain ⟨r, rfl⟩ := hd
        rw [Int.mul_ediv_cancel_left r (by decide), ite_eq_right (by omega)]
      · rfl

omit [CharZero k] [IsAlgClosed k] in
theorem scale60_smul (r : k) (f : L1 k) :
    scale60 (r • f) = r • scale60 f := by
  rw [L1_smul_eq_single_mul, L1_smul_eq_single_mul, map_mul, scale60_single, mul_zero]

omit [CharZero k] [IsAlgClosed k] in
theorem scale60_dY (f : L1 k) :
    dY (scale60 f) = single (59 : ℤ) (60 : k) * scale60 (dY f) := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, mul_add, hp, hq]
  | single m a =>
    rw [scale60_single, dY_single, dY_single, scale60_single, L1_single_mul_single]
    congr 1
    · ring
    · push_cast; ring

theorem L1jac_scale60 (P Q : (L1 k)[X]) :
    L1jac (P.map scale60) (Q.map scale60) =
      C (single (59 : ℤ) (60 : k)) * (L1jac P Q).map scale60 := by
  have hd : ∀ F : (L1 k)[X],
      (F.map scale60).derivative = F.derivative.map scale60 ∧
      dYP (F.map scale60) = C (single (59 : ℤ) (60 : k)) * (dYP F).map scale60 := by
    intro F
    constructor
    · exact Polynomial.derivative_map (p := F) (f := scale60)
    · ext i
      rw [dYP_coeff, Polynomial.coeff_map, scale60_dY, coeff_C_mul, Polynomial.coeff_map, dYP_coeff]
  rw [L1jac, (hd P).1, (hd Q).1, (hd P).2, (hd Q).2, L1jac, Polynomial.map_sub,
    Polynomial.map_mul, Polynomial.map_mul]
  ring

omit [IsAlgClosed k] in
theorem step1_poly_zero {a0 a1 a2 a3 : k}
    (hf1 : 50 * a0 * a2 + 25 * a1 ^ 2 - 15 * a1 * a3 ^ 2 - 15 * a2 ^ 2 * a3 + 2 * a3 ^ 4 = 0)
    (hf2 : 50 * a0 * a1 - 15 * a0 * a3 ^ 2 - 30 * a1 * a2 * a3 - 5 * a2 ^ 3 + 8 * a2 * a3 ^ 3 = 0)
    (hf3 : 125 * a0 ^ 2 - 20 * a0 * a2 * a3 - 10 * a1 ^ 2 * a3 - 75 * a1 * a2 ^ 2 +
      a1 * a3 ^ 3 + 21 * a2 ^ 2 * a3 ^ 2 = 0)
    (hf4 : 20 * a0 * a1 * a3 - 25 * a0 * a2 ^ 2 + 5 * a0 * a3 ^ 3 +
      70 * a1 ^ 2 * a2 - 21 * a1 * a2 * a3 ^ 2 = 0) :
    a3 = 0 ∧ a2 = 0 ∧ a1 = 0 ∧ a0 = 0 := by
  by_cases ha2 : a2 = 0
  · subst ha2
    have h1 : (5 * a1 - 2 * a3 ^ 2) * (5 * a1 - a3 ^ 2) = 0 := by linear_combination hf1
    rcases mul_eq_zero.mp h1 with h1a | h1b
    · have ha1 : a1 = (2 : k) / 5 * a3 ^ 2 := by linear_combination h1a / 5
      have ha03 : a0 * a3 ^ 2 = 0 := by
        have : 5 * (a0 * a3 ^ 2) = 0 := by linear_combination hf2 - 50 * a0 * ha1
        exact (mul_eq_zero.mp this).resolve_left (by norm_num)
      have hsq : 125 * a0 ^ 2 = (6 : k) / 5 * a3 ^ 5 := by
        linear_combination hf3 + (10 * a1 * a3 + 3 * a3 ^ 3) * ha1
      have hmul2 : (6 : k) / 5 * a3 ^ 7 = 0 := by
        calc (6 : k) / 5 * a3 ^ 7 = a3 ^ 2 * ((6 : k) / 5 * a3 ^ 5) := by ring
          _ = a3 ^ 2 * (125 * a0 ^ 2) := by rw [← hsq]
          _ = 125 * a0 * (a0 * a3 ^ 2) := by ring
          _ = 0 := by rw [ha03, mul_zero]
      have ha30 : a3 = 0 := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hmul2).resolve_left (by norm_num))
      subst ha30
      have ha10 : a1 = 0 := by simpa using ha1
      subst ha10
      have ha00 : a0 = 0 := by
        have : 125 * a0 ^ 2 = 0 := by simpa using hf3
        exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp this).resolve_left (by norm_num))
      exact ⟨rfl, rfl, rfl, ha00⟩
    · have ha1 : a1 = (1 : k) / 5 * a3 ^ 2 := by linear_combination h1b / 5
      have ha03 : a0 * a3 ^ 2 = 0 := by
        have : (-5 : k) * (a0 * a3 ^ 2) = 0 := by linear_combination hf2 - 50 * a0 * ha1
        exact (mul_eq_zero.mp this).resolve_left (by norm_num)
      have hsq : 125 * a0 ^ 2 = (1 : k) / 5 * a3 ^ 5 := by
        linear_combination hf3 + (10 * a1 * a3 + a3 ^ 3) * ha1
      have hmul2 : (1 : k) / 5 * a3 ^ 7 = 0 := by
        calc (1 : k) / 5 * a3 ^ 7 = a3 ^ 2 * ((1 : k) / 5 * a3 ^ 5) := by ring
          _ = a3 ^ 2 * (125 * a0 ^ 2) := by rw [← hsq]
          _ = 125 * a0 * (a0 * a3 ^ 2) := by ring
          _ = 0 := by rw [ha03, mul_zero]
      have ha30 : a3 = 0 := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hmul2).resolve_left (by norm_num))
      subst ha30
      have ha10 : a1 = 0 := by simpa using ha1
      subst ha10
      have ha00 : a0 = 0 := by
        have : 125 * a0 ^ 2 = 0 := by simpa using hf3
        exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp this).resolve_left (by norm_num))
      exact ⟨rfl, rfl, rfl, ha00⟩
  · exfalso
    set u : k := a2 ^ 2
    set v : k := a3 ^ 3
    have hu_ne : u ≠ 0 := pow_ne_zero 2 ha2
    have hg2 : -250 * a1 ^ 3 + 225 * a1 ^ 2 * a3 ^ 2 + (-150 * u * a3 - 65 * a3 ^ 4) * a1 -
        50 * u ^ 2 + 35 * u * v + 6 * v ^ 2 = 0 := by
      dsimp only [u, v]
      linear_combination 10 * a2 * hf2 - (10 * a1 - 3 * a3 ^ 2) * hf1
    have hg4 : -100 * a1 ^ 3 * a3 + (825 * u + 35 * v) * a1 ^ 2 +
        (-225 * u * a3 ^ 2 + 7 * a3 ^ 5) * a1 - 75 * u ^ 2 * a3 + 25 * u * a3 ^ 4 - 2 * a3 ^ 7 = 0 := by
      dsimp only [u, v]
      linear_combination 10 * a2 * hf4 - (4 * a1 * a3 - 5 * a2 ^ 2 + a3 ^ 3) * hf1
    have hg3 : 625 * a1 ^ 4 - 750 * a1 ^ 3 * a3 ^ 2 + (-750 * u * a3 + 325 * a3 ^ 4) * a1 ^ 2 +
        (-1500 * u ^ 2 + 350 * u * v - 60 * v ^ 2) * a1 + 525 * u ^ 2 * a3 ^ 2 -
        44 * u * a3 ^ 5 + 4 * a3 ^ 8 = 0 := by
      dsimp only [u, v]
      linear_combination 20 * a2 ^ 2 * hf3 -
        (50 * a0 * a2 - (25 * a1 ^ 2 - 15 * a1 * a3 ^ 2 - 15 * a2 ^ 2 * a3 + 2 * a3 ^ 4) -
          8 * a2 ^ 2 * a3) * hf1
    have hq1 : (375 * u - 25 * v) * a1 ^ 2 + (-75 * u * a3 ^ 2 + 15 * a3 ^ 5) * a1 -
        25 * u ^ 2 * a3 + 5 * u * a3 ^ 4 - 2 * a3 ^ 7 = 0 := by
      have : -11 * ((375 * u - 25 * v) * a1 ^ 2 + (-75 * u * a3 ^ 2 + 15 * a3 ^ 5) * a1 -
          25 * u ^ 2 * a3 + 5 * u * a3 ^ 4 - 2 * a3 ^ 7) = 0 := by
        dsimp only [u, v]; linear_combination 2 * a3 * hg2 - 5 * hg4
      exact (mul_eq_zero.mp this).resolve_left (by norm_num)
    have ha3_ne : a3 ≠ 0 := by
      intro ha30
      have hv0 : v = 0 := by dsimp only [v]; rw [ha30]; ring
      rw [ha30, hv0] at hq1 hg2
      have h1 : (375 * u) * a1 ^ 2 = 0 := by linear_combination hq1
      have ha10 : a1 = 0 := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h1).resolve_left (mul_ne_zero (by norm_num) hu_ne))
      rw [ha10] at hg2
      have h2 : (-50 : k) * u ^ 2 = 0 := by linear_combination hg2
      exact hu_ne (eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h2).resolve_left (by norm_num)))
    have hv_ne : v ≠ 0 := pow_ne_zero 3 ha3_ne
    have h15_ne : 15 * u - v ≠ 0 := by
      intro h15
      have hv_eq : a3 ^ 3 = 15 * u := by linear_combination -h15
      have hq1' : 50 * u * a3 * (3 * a1 * a3 - 8 * u) = 0 := by
        have hdiff : a3 ^ 3 - 15 * u = 0 := by linear_combination hv_eq
        dsimp only [v] at hq1
        linear_combination hq1 - (-25 * a1 ^ 2 + 15 * a1 * a3 ^ 2 - 25 * u * a3 - 2 * a3 ^ 4) * hdiff
      have ha1_eq : 3 * a1 * a3 = 8 * u := by
        have hnz : 50 * u * a3 ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hu_ne) ha3_ne
        linear_combination (mul_eq_zero.mp hq1').resolve_left hnz
      have hg2_val : (44125 : k) * u ^ 3 = 0 := by
        have h27 : 27 * a3 ^ 3 * (-250 * a1 ^ 3 + 225 * a1 ^ 2 * a3 ^ 2 + (-150 * u * a3 - 65 * a3 ^ 4) * a1 -
            50 * u ^ 2 + 35 * u * v + 6 * v ^ 2) = 0 := by rw [hg2, mul_zero]
        have hstep1 : -250 * (3 * a1 * a3) ^ 3 + 675 * (3 * a1 * a3) ^ 2 * (a3 ^ 3) +
            9 * (3 * a1 * a3) * (-150 * u * (a3 ^ 3) - 65 * (a3 ^ 3) ^ 2) +
            27 * (a3 ^ 3) * (-50 * u ^ 2 + 35 * u * (a3 ^ 3) + 6 * (a3 ^ 3) ^ 2) = 0 := by
          dsimp only [v] at h27; linear_combination h27
        rw [ha1_eq, hv_eq] at hstep1
        linear_combination hstep1
      exact hu_ne (eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hg2_val).resolve_left (by norm_num)))
    have hq2 : (-4500 * u * a3 - 25 * a3 ^ 4) * a1 ^ 2 +
        (-6500 * u ^ 2 + 2200 * u * v + 15 * v ^ 2) * a1 +
        2250 * u ^ 2 * a3 ^ 2 - 281 * u * a3 ^ 5 - 2 * a3 ^ 8 = 0 := by
      dsimp only [u, v]
      linear_combination 4 * hg3 + (10 * a1 - 3 * a3 ^ 2) * hg2
    set D1 : k := 25 * (150 * u ^ 2 - 40 * u * v - v ^ 2)
    set N1 : k := a3 ^ 2 * (1125 * u ^ 2 - 215 * u * v - 4 * v ^ 2)
    have hL1 : D1 * a1 - N1 = 0 := by
      have : -26 * u * (D1 * a1 - N1) = 0 := by
        dsimp only [D1, N1, u, v]
        linear_combination a3 * (180 * a2 ^ 2 + a3 ^ 3) * hq1 + (15 * a2 ^ 2 - a3 ^ 3) * hq2
      exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero (by norm_num) hu_ne)
    have hg2_1 : (2625 * u * a3 ^ 2 - 75 * a3 ^ 5) * a1 ^ 2 +
        (-2500 * u ^ 2 * a3 - 775 * u * a3 ^ 4 + 45 * a3 ^ 7) * a1 +
        (-750 * u ^ 3 + 575 * u ^ 2 * v + 55 * u * v ^ 2 - 6 * v ^ 3) = 0 := by
      dsimp only [u, v]
      linear_combination (15 * a2 ^ 2 - a3 ^ 3) * hg2 + 10 * a1 * hq1
    have hL2 : -50 * u * a3 * (750 * u ^ 2 + 25 * u * v + 7 * v ^ 2) * a1 -
        10 * u * (1125 * u ^ 3 - 1200 * u ^ 2 * v + 35 * u * v ^ 2 - 8 * v ^ 3) = 0 := by
      dsimp only [u, v]
      linear_combination (15 * a2 ^ 2 - a3 ^ 3) * hg2_1 - 3 * a3 ^ 2 * (35 * a2 ^ 2 - a3 ^ 3) * hq1
    have hP5 : 937500 * u ^ 5 - 1046875 * u ^ 4 * v + 172500 * u ^ 3 * v ^ 2 +
        6150 * u ^ 2 * v ^ 3 - 120 * u * v ^ 4 - 6 * v ^ 5 = 0 := by
      have hR1 : -25 * a3 * (15 * u - v) * (937500 * u ^ 5 - 1046875 * u ^ 4 * v +
          172500 * u ^ 3 * v ^ 2 + 6150 * u ^ 2 * v ^ 3 - 120 * u * v ^ 4 - 6 * v ^ 5) = 0 := by
        have hsub : (375 * u - 25 * v) * N1 ^ 2 + (-75 * u * a3 ^ 2 + 15 * a3 ^ 5) * N1 * D1 +
            (-25 * u ^ 2 * a3 + 5 * u * a3 ^ 4 - 2 * a3 ^ 7) * D1 ^ 2 = 0 := by
          linear_combination D1 ^ 2 * hq1 -
            ((375 * u - 25 * v) * (D1 * a1 + N1) + (-75 * u * a3 ^ 2 + 15 * a3 ^ 5) * D1) * hL1
        dsimp only [D1, N1, v] at hsub ⊢
        linear_combination hsub
      exact (mul_eq_zero.mp hR1).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num) ha3_ne) h15_ne)
    have hP4 : 9375 * u ^ 4 - 2500 * u ^ 3 * v + 1250 * u ^ 2 * v ^ 2 - 2 * v ^ 4 = 0 := by
      have hR2 : -300 * u * (15 * u - v) * (9375 * u ^ 4 - 2500 * u ^ 3 * v +
          1250 * u ^ 2 * v ^ 2 - 2 * v ^ 4) = 0 := by
        have hsub : D1 * (-10 * u * (1125 * u ^ 3 - 1200 * u ^ 2 * v + 35 * u * v ^ 2 - 8 * v ^ 3)) +
            N1 * (-50 * u * a3 * (750 * u ^ 2 + 25 * u * v + 7 * v ^ 2)) = 0 := by
          linear_combination D1 * hL2 + 50 * u * a3 * (750 * u ^ 2 + 25 * u * v + 7 * v ^ 2) * hL1
        dsimp only [D1, N1, v] at hsub ⊢
        linear_combination hsub
      exact (mul_eq_zero.mp hR2).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num) hu_ne) h15_ne)
    have hv8 : (99890288 : k) * v ^ 8 = 0 := by
      linear_combination
        (-306269062500 * u ^ 4 + 344790490625 * u ^ 3 * v - 59945606875 * u ^ 2 * v ^ 2 -
          960199275 * u * v ^ 3 - 34870444 * v ^ 4) * hP4 +
        (3062690625 * u ^ 3 - 844617875 * u ^ 2 * v + 420564425 * u * v ^ 2 - 5024900 * v ^ 3) * hP5
    exact hv_ne (eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hv8).resolve_left (by norm_num)))

/-- Top-weight step: if `a3, a2, a1, a0` satisfy upper bounds `(2M, 3M, 4M, 5M)` (`M > 0`),
and `J_3[8M-1] = J_2[9M-1] = J_1[10M-1] = J_0[11M-1] = 0`, then all four top coefficients vanish. -/
theorem deg5_top_weight_zero {a3 a2 a1 a0 r6 r5 r4 r3 r2 r1 r0 : L1 k}
    {c6 c4 c3 c2 c1 c0 : k} {M : ℕ} (hM : 0 < M)
    (ha3_hi : ∀ n : ℤ, (2 * (M : ℤ)) < n → a3.coeff n = 0)
    (ha2_hi : ∀ n : ℤ, (3 * (M : ℤ)) < n → a2.coeff n = 0)
    (ha1_hi : ∀ n : ℤ, (4 * (M : ℤ)) < n → a1.coeff n = 0)
    (ha0_hi : ∀ n : ℤ, (5 * (M : ℤ)) < n → a0.coeff n = 0)
    (hsol : Deg5Sol a3 a2 a1 a0 r6 r5 r4 r3 r2 r1 r0 c6 c4 c3 c2 c1 c0)
    (hJ3 : ((L1jac (X ^ 5 + C a3 * X ^ 3 + C a2 * X ^ 2 + C a1 * X + C a0)
      (X ^ 7 + C r6 * X ^ 6 + C r5 * X ^ 5 + C r4 * X ^ 4 + C r3 * X ^ 3 +
       C r2 * X ^ 2 + C r1 * X + C r0)).coeff 3).coeff (8 * (M : ℤ) - 1) = 0)
    (hJ2 : ((L1jac (X ^ 5 + C a3 * X ^ 3 + C a2 * X ^ 2 + C a1 * X + C a0)
      (X ^ 7 + C r6 * X ^ 6 + C r5 * X ^ 5 + C r4 * X ^ 4 + C r3 * X ^ 3 +
       C r2 * X ^ 2 + C r1 * X + C r0)).coeff 2).coeff (9 * (M : ℤ) - 1) = 0)
    (hJ1 : ((L1jac (X ^ 5 + C a3 * X ^ 3 + C a2 * X ^ 2 + C a1 * X + C a0)
      (X ^ 7 + C r6 * X ^ 6 + C r5 * X ^ 5 + C r4 * X ^ 4 + C r3 * X ^ 3 +
       C r2 * X ^ 2 + C r1 * X + C r0)).coeff 1).coeff (10 * (M : ℤ) - 1) = 0)
    (hJ0 : ((L1jac (X ^ 5 + C a3 * X ^ 3 + C a2 * X ^ 2 + C a1 * X + C a0)
      (X ^ 7 + C r6 * X ^ 6 + C r5 * X ^ 5 + C r4 * X ^ 4 + C r3 * X ^ 3 +
       C r2 * X ^ 2 + C r1 * X + C r0)).coeff 0).coeff (11 * (M : ℤ) - 1) = 0) :
    a3.coeff (2 * (M : ℤ)) = 0 ∧ a2.coeff (3 * (M : ℤ)) = 0 ∧
      a1.coeff (4 * (M : ℤ)) = 0 ∧ a0.coeff (5 * (M : ℤ)) = 0 := by
  set m : ℤ := (M : ℤ)
  have hm_pos : (0 : ℤ) < m := Nat.cast_pos.mpr hM
  have hm_ne : (m : k) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
  set A3 : k := a3.coeff (2 * m)
  set A2 : k := a2.coeff (3 * m)
  set A1 : k := a1.coeff (4 * m)
  set A0 : k := a0.coeff (5 * m)
  have ha33 := L1_mul_upper_bound ha3_hi ha3_hi
  have ha33_hi : ∀ n : ℤ, 4 * m < n → (a3 * a3).coeff n = 0 := fun n hn => ha33.1 n (by omega)
  have ha33_top : (a3 * a3).coeff (4 * m) = A3 * A3 := by
    have := ha33.2; rw [show 2 * m + 2 * m = 4 * m by ring] at this; exact this
  have ha23 := L1_mul_upper_bound ha2_hi ha3_hi
  have ha23_hi : ∀ n : ℤ, 5 * m < n → (a2 * a3).coeff n = 0 := fun n hn => ha23.1 n (by omega)
  have ha23_top : (a2 * a3).coeff (5 * m) = A2 * A3 := by
    have := ha23.2; rw [show 3 * m + 2 * m = 5 * m by ring] at this; exact this
  have ha13 := L1_mul_upper_bound ha1_hi ha3_hi
  have ha13_hi : ∀ n : ℤ, 6 * m < n → (a1 * a3).coeff n = 0 := fun n hn => ha13.1 n (by omega)
  have ha13_top : (a1 * a3).coeff (6 * m) = A1 * A3 := by
    have := ha13.2; rw [show 4 * m + 2 * m = 6 * m by ring] at this; exact this
  have ha22 := L1_mul_upper_bound ha2_hi ha2_hi
  have ha22_hi : ∀ n : ℤ, 6 * m < n → (a2 * a2).coeff n = 0 := fun n hn => ha22.1 n (by omega)
  have ha22_top : (a2 * a2).coeff (6 * m) = A2 * A2 := by
    have := ha22.2; rw [show 3 * m + 3 * m = 6 * m by ring] at this; exact this
  have ha333 := L1_mul_upper_bound ha33_hi ha3_hi
  have ha333_hi : ∀ n : ℤ, 6 * m < n → (a3 * a3 * a3).coeff n = 0 := fun n hn => ha333.1 n (by omega)
  have ha333_top : (a3 * a3 * a3).coeff (6 * m) = A3 * A3 * A3 := by
    have := ha333.2; rw [show 4 * m + 2 * m = 6 * m by ring, ha33_top] at this; exact this
  have ha03 := L1_mul_upper_bound ha0_hi ha3_hi
  have ha03_hi : ∀ n : ℤ, 7 * m < n → (a0 * a3).coeff n = 0 := fun n hn => ha03.1 n (by omega)
  have ha03_top : (a0 * a3).coeff (7 * m) = A0 * A3 := by
    have := ha03.2; rw [show 5 * m + 2 * m = 7 * m by ring] at this; exact this
  have ha12 := L1_mul_upper_bound ha1_hi ha2_hi
  have ha12_hi : ∀ n : ℤ, 7 * m < n → (a1 * a2).coeff n = 0 := fun n hn => ha12.1 n (by omega)
  have ha12_top : (a1 * a2).coeff (7 * m) = A1 * A2 := by
    have := ha12.2; rw [show 4 * m + 3 * m = 7 * m by ring] at this; exact this
  have ha233 := L1_mul_upper_bound ha2_hi ha33_hi
  have ha233_hi : ∀ n : ℤ, 7 * m < n → (a2 * (a3 * a3)).coeff n = 0 := fun n hn => ha233.1 n (by omega)
  have ha233_top : (a2 * (a3 * a3)).coeff (7 * m) = A2 * (A3 * A3) := by
    have := ha233.2; rw [show 3 * m + 4 * m = 7 * m by ring, ha33_top] at this; exact this
  have hr4_hi : ∀ n : ℤ, 3 * m < n → r4.coeff n = 0 := fun n hn => by
    rw [hsol.hr4, L1_coeff_add, L1_coeff_add, L1_coeff_smul, L1_coeff_smul, L1_coeff_single_eq,
      ha2_hi n hn, ha3_hi n (by omega), ite_eq_right (by omega)]; ring
  have hr4_top : r4.coeff (3 * m) = ((7 : k) / 5) * A2 := by
    rw [hsol.hr4, L1_coeff_add, L1_coeff_add, L1_coeff_smul, L1_coeff_smul, L1_coeff_single_eq,
      ha3_hi (3 * m) (by omega), ite_eq_right (by omega)]; ring
  have hr3_hi : ∀ n : ℤ, 4 * m < n → r3.coeff n = 0 := fun n hn => by
    rw [hsol.hr3, L1_coeff_add, L1_coeff_add, L1_coeff_add, L1_coeff_smul, L1_coeff_smul, L1_coeff_smul,
      L1_coeff_single_eq, ha1_hi n hn, ha2_hi n (by omega), ha33_hi n hn, ite_eq_right (by omega)]; ring
  have hr3_top : r3.coeff (4 * m) = ((7 : k) / 5) * A1 + ((7 : k) / 25) * (A3 * A3) := by
    rw [hsol.hr3, L1_coeff_add, L1_coeff_add, L1_coeff_add, L1_coeff_smul, L1_coeff_smul, L1_coeff_smul,
      L1_coeff_single_eq, ha2_hi (4 * m) (by omega), ha33_top, ite_eq_right (by omega)]; ring
  have hr2_hi : ∀ n : ℤ, 5 * m < n → r2.coeff n = 0 := fun n hn => by
    rw [hsol.hr2]
    simp only [L1_coeff_add, L1_coeff_smul, L1_coeff_single_eq,
      ha0_hi n hn, ha1_hi n (by omega), ha23_hi n hn, ha33_hi n (by omega), ha3_hi n (by omega),
      ite_eq_right (by omega : (0 : ℤ) ≠ n)]
    ring
  have hr2_top : r2.coeff (5 * m) = ((7 : k) / 5) * A0 + ((14 : k) / 25) * (A2 * A3) := by
    rw [hsol.hr2]
    simp only [L1_coeff_add, L1_coeff_smul, L1_coeff_single_eq,
      ha1_hi (5 * m) (by omega), ha23_top, ha33_hi (5 * m) (by omega), ha3_hi (5 * m) (by omega),
      ite_eq_right (by omega : (0 : ℤ) ≠ 5 * m)]
    ring
  have hr1_hi : ∀ n : ℤ, 6 * m < n → r1.coeff n = 0 := fun n hn => by
    rw [hsol.hr1]
    simp only [L1_coeff_add, L1_coeff_sub, L1_coeff_smul, L1_coeff_single_eq,
      ha0_hi n (by omega), ha13_hi n hn, ha22_hi n hn, ha333_hi n hn, ha23_hi n (by omega),
      ha2_hi n (by omega), ha3_hi n (by omega), ite_eq_right (by omega : (0 : ℤ) ≠ n)]
    ring
  have hr1_top : r1.coeff (6 * m) =
      ((14 : k) / 25) * (A1 * A3) + ((7 : k) / 25) * (A2 * A2) - ((7 : k) / 125) * (A3 * A3 * A3) := by
    rw [hsol.hr1]
    simp only [L1_coeff_add, L1_coeff_sub, L1_coeff_smul, L1_coeff_single_eq,
      ha0_hi (6 * m) (by omega), ha13_top, ha22_top, ha333_top, ha23_hi (6 * m) (by omega),
      ha2_hi (6 * m) (by omega), ha3_hi (6 * m) (by omega), ite_eq_right (by omega : (0 : ℤ) ≠ 6 * m)]
    ring
  have hr0_hi : ∀ n : ℤ, 7 * m < n → r0.coeff n = 0 := fun n hn => by
    rw [hsol.hr0]
    simp only [L1_coeff_add, L1_coeff_sub, L1_coeff_smul, L1_coeff_single_eq,
      ha03_hi n hn, ha12_hi n hn, ha233_hi n hn, ha13_hi n (by omega), ha22_hi n (by omega),
      ha333_hi n (by omega), ha1_hi n (by omega), ha33_hi n (by omega), ha2_hi n (by omega),
      ha3_hi n (by omega), ite_eq_right (by omega : (0 : ℤ) ≠ n)]
    ring
  have hr0_top : r0.coeff (7 * m) =
      ((14 : k) / 25) * (A0 * A3) + ((14 : k) / 25) * (A1 * A2) - ((21 : k) / 125) * (A2 * (A3 * A3)) := by
    rw [hsol.hr0]
    simp only [L1_coeff_add, L1_coeff_sub, L1_coeff_smul, L1_coeff_single_eq,
      ha03_top, ha12_top, ha233_top, ha13_hi (7 * m) (by omega), ha22_hi (7 * m) (by omega),
      ha333_hi (7 * m) (by omega), ha1_hi (7 * m) (by omega), ha33_hi (7 * m) (by omega),
      ha2_hi (7 * m) (by omega), ha3_hi (7 * m) (by omega), ite_eq_right (by omega : (0 : ℤ) ≠ 7 * m)]
    ring
  have hda3 := L1_dY_upper_bound ha3_hi
  have hda2 := L1_dY_upper_bound ha2_hi
  have hda1 := L1_dY_upper_bound ha1_hi
  have hda0 := L1_dY_upper_bound ha0_hi
  have hdr3 := L1_dY_upper_bound hr3_hi
  have hdr2 := L1_dY_upper_bound hr2_hi
  have hdr1 := L1_dY_upper_bound hr1_hi
  have hdr0 := L1_dY_upper_bound hr0_hi
  have hJexp := deg5_jac_expand a3 a2 a1 a0 r6 r5 r4 r3 r2 r1 r0
  have hJ3_eq : ((L1jac (X ^ 5 + C a3 * X ^ 3 + C a2 * X ^ 2 + C a1 * X + C a0)
      (X ^ 7 + C r6 * X ^ 6 + C r5 * X ^ 5 + C r4 * X ^ 4 + C r3 * X ^ 3 +
       C r2 * X ^ 2 + C r1 * X + C r0)).coeff 3) =
      (3 : k) • (a3 * dY r1) + (2 : k) • (a2 * dY r2) + a1 * dY r3 -
      dY a3 * r1 - (2 : k) • (dY a2 * r2) - (3 : k) • (dY a1 * r3) - (4 : k) • (dY a0 * r4) := by
    have h := congrArg (fun F => F.coeff 3) hJexp
    simpa only [Polynomial.coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C,
      Nat.reduceEqDiff, ↓reduceIte, add_zero, zero_add] using h
  have hJ2_eq : ((L1jac (X ^ 5 + C a3 * X ^ 3 + C a2 * X ^ 2 + C a1 * X + C a0)
      (X ^ 7 + C r6 * X ^ 6 + C r5 * X ^ 5 + C r4 * X ^ 4 + C r3 * X ^ 3 +
       C r2 * X ^ 2 + C r1 * X + C r0)).coeff 2) =
      (3 : k) • (a3 * dY r0) + (2 : k) • (a2 * dY r1) + a1 * dY r2 -
      dY a2 * r1 - (2 : k) • (dY a1 * r2) - (3 : k) • (dY a0 * r3) := by
    have h := congrArg (fun F => F.coeff 2) hJexp
    simpa only [Polynomial.coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C,
      Nat.reduceEqDiff, ↓reduceIte, add_zero, zero_add] using h
  have hJ1_eq : ((L1jac (X ^ 5 + C a3 * X ^ 3 + C a2 * X ^ 2 + C a1 * X + C a0)
      (X ^ 7 + C r6 * X ^ 6 + C r5 * X ^ 5 + C r4 * X ^ 4 + C r3 * X ^ 3 +
       C r2 * X ^ 2 + C r1 * X + C r0)).coeff 1) =
      (2 : k) • (a2 * dY r0) + a1 * dY r1 - dY a1 * r1 - (2 : k) • (dY a0 * r2) := by
    have h := congrArg (fun F => F.coeff 1) hJexp
    simpa only [Polynomial.coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C,
      Nat.reduceEqDiff, ↓reduceIte, add_zero, zero_add] using h
  have hJ0_eq : ((L1jac (X ^ 5 + C a3 * X ^ 3 + C a2 * X ^ 2 + C a1 * X + C a0)
      (X ^ 7 + C r6 * X ^ 6 + C r5 * X ^ 5 + C r4 * X ^ 4 + C r3 * X ^ 3 +
       C r2 * X ^ 2 + C r1 * X + C r0)).coeff 0) =
      a1 * dY r0 - dY a0 * r1 := by
    have h := congrArg (fun F => F.coeff 0) hJexp
    simpa only [Polynomial.coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C,
      Nat.reduceEqDiff, ↓reduceIte, add_zero, zero_add] using h
  have hf1 : 50 * A0 * A2 + 25 * A1 ^ 2 - 15 * A1 * A3 ^ 2 - 15 * A2 ^ 2 * A3 + 2 * A3 ^ 4 = 0 := by
    rw [hJ3_eq] at hJ3
    simp only [L1_coeff_add, L1_coeff_sub, L1_coeff_smul] at hJ3
    have t1 := (L1_mul_upper_bound ha3_hi hdr1.1).2
    have t2 := (L1_mul_upper_bound ha2_hi hdr2.1).2
    have t3 := (L1_mul_upper_bound ha1_hi hdr3.1).2
    have t4 := (L1_mul_upper_bound hda3.1 hr1_hi).2
    have t5 := (L1_mul_upper_bound hda2.1 hr2_hi).2
    have t6 := (L1_mul_upper_bound hda1.1 hr3_hi).2
    have t7 := (L1_mul_upper_bound hda0.1 hr4_hi).2
    rw [show 2 * m + (6 * m - 1) = 8 * m - 1 by ring] at t1
    rw [show 3 * m + (5 * m - 1) = 8 * m - 1 by ring] at t2
    rw [show 4 * m + (4 * m - 1) = 8 * m - 1 by ring] at t3
    rw [show (2 * m - 1) + 6 * m = 8 * m - 1 by ring] at t4
    rw [show (3 * m - 1) + 5 * m = 8 * m - 1 by ring] at t5
    rw [show (4 * m - 1) + 4 * m = 8 * m - 1 by ring] at t6
    rw [show (5 * m - 1) + 3 * m = 8 * m - 1 by ring] at t7
    rw [t1, t2, t3, t4, t5, t6, t7, hda3.2, hda2.2, hda1.2, hda0.2, hdr3.2, hdr2.2, hdr1.2,
      hr4_top, hr3_top, hr2_top, hr1_top] at hJ3
    have hmul : (m : k) * (-56 / 125 * (50 * A0 * A2 + 25 * A1 ^ 2 - 15 * A1 * A3 ^ 2 -
        15 * A2 ^ 2 * A3 + 2 * A3 ^ 4)) = 0 := by
      push_cast at hJ3; linear_combination hJ3
    have hmul2 := (mul_eq_zero.mp hmul).resolve_left hm_ne
    exact (mul_eq_zero.mp hmul2).resolve_left (by norm_num)
  have hf2 : 50 * A0 * A1 - 15 * A0 * A3 ^ 2 - 30 * A1 * A2 * A3 - 5 * A2 ^ 3 + 8 * A2 * A3 ^ 3 = 0 := by
    rw [hJ2_eq] at hJ2
    simp only [L1_coeff_add, L1_coeff_sub, L1_coeff_smul] at hJ2
    have t1 := (L1_mul_upper_bound ha3_hi hdr0.1).2
    have t2 := (L1_mul_upper_bound ha2_hi hdr1.1).2
    have t3 := (L1_mul_upper_bound ha1_hi hdr2.1).2
    have t4 := (L1_mul_upper_bound hda2.1 hr1_hi).2
    have t5 := (L1_mul_upper_bound hda1.1 hr2_hi).2
    have t6 := (L1_mul_upper_bound hda0.1 hr3_hi).2
    rw [show 2 * m + (7 * m - 1) = 9 * m - 1 by ring] at t1
    rw [show 3 * m + (6 * m - 1) = 9 * m - 1 by ring] at t2
    rw [show 4 * m + (5 * m - 1) = 9 * m - 1 by ring] at t3
    rw [show (3 * m - 1) + 6 * m = 9 * m - 1 by ring] at t4
    rw [show (4 * m - 1) + 5 * m = 9 * m - 1 by ring] at t5
    rw [show (5 * m - 1) + 4 * m = 9 * m - 1 by ring] at t6
    rw [t1, t2, t3, t4, t5, t6, hda2.2, hda1.2, hda0.2, hdr2.2, hdr1.2, hdr0.2,
      hr3_top, hr2_top, hr1_top, hr0_top] at hJ2
    have hmul : (m : k) * (-63 / 125 * (50 * A0 * A1 - 15 * A0 * A3 ^ 2 - 30 * A1 * A2 * A3 -
        5 * A2 ^ 3 + 8 * A2 * A3 ^ 3)) = 0 := by
      push_cast at hJ2; linear_combination hJ2
    have hmul2 := (mul_eq_zero.mp hmul).resolve_left hm_ne
    exact (mul_eq_zero.mp hmul2).resolve_left (by norm_num)
  have hf3 : 125 * A0 ^ 2 - 20 * A0 * A2 * A3 - 10 * A1 ^ 2 * A3 - 75 * A1 * A2 ^ 2 +
      A1 * A3 ^ 3 + 21 * A2 ^ 2 * A3 ^ 2 = 0 := by
    rw [hJ1_eq] at hJ1
    simp only [L1_coeff_add, L1_coeff_sub, L1_coeff_smul] at hJ1
    have t1 := (L1_mul_upper_bound ha2_hi hdr0.1).2
    have t2 := (L1_mul_upper_bound ha1_hi hdr1.1).2
    have t3 := (L1_mul_upper_bound hda1.1 hr1_hi).2
    have t4 := (L1_mul_upper_bound hda0.1 hr2_hi).2
    rw [show 3 * m + (7 * m - 1) = 10 * m - 1 by ring] at t1
    rw [show 4 * m + (6 * m - 1) = 10 * m - 1 by ring] at t2
    rw [show (4 * m - 1) + 6 * m = 10 * m - 1 by ring] at t3
    rw [show (5 * m - 1) + 5 * m = 10 * m - 1 by ring] at t4
    rw [t1, t2, t3, t4, hda1.2, hda0.2, hdr1.2, hdr0.2, hr2_top, hr1_top, hr0_top] at hJ1
    have hmul : (m : k) * (-14 / 125 * (125 * A0 ^ 2 - 20 * A0 * A2 * A3 - 10 * A1 ^ 2 * A3 -
        75 * A1 * A2 ^ 2 + A1 * A3 ^ 3 + 21 * A2 ^ 2 * A3 ^ 2)) = 0 := by
      push_cast at hJ1; linear_combination hJ1
    have hmul2 := (mul_eq_zero.mp hmul).resolve_left hm_ne
    exact (mul_eq_zero.mp hmul2).resolve_left (by norm_num)
  have hf4 : 20 * A0 * A1 * A3 - 25 * A0 * A2 ^ 2 + 5 * A0 * A3 ^ 3 +
      70 * A1 ^ 2 * A2 - 21 * A1 * A2 * A3 ^ 2 = 0 := by
    rw [hJ0_eq] at hJ0
    simp only [L1_coeff_sub] at hJ0
    have t1 := (L1_mul_upper_bound ha1_hi hdr0.1).2
    have t2 := (L1_mul_upper_bound hda0.1 hr1_hi).2
    rw [show 4 * m + (7 * m - 1) = 11 * m - 1 by ring] at t1
    rw [show (5 * m - 1) + 6 * m = 11 * m - 1 by ring] at t2
    rw [t1, t2, hda0.2, hdr0.2, hr1_top, hr0_top] at hJ0
    have hmul : (m : k) * (7 / 125 * (20 * A0 * A1 * A3 - 25 * A0 * A2 ^ 2 + 5 * A0 * A3 ^ 3 +
        70 * A1 ^ 2 * A2 - 21 * A1 * A2 * A3 ^ 2)) = 0 := by
      push_cast at hJ0; linear_combination hJ0
    have hmul2 := (mul_eq_zero.mp hmul).resolve_left hm_ne
    exact (mul_eq_zero.mp hmul2).resolve_left (by norm_num)
  exact step1_poly_zero hf1 hf2 hf3 hf4

/-- Deduces `∀ n > 0, a_i.coeff n = 0` for `i = 3, 2, 1, 0` via `scale60`. -/
theorem deg5_no_positive_deg {a3 a2 a1 a0 r6 r5 r4 r3 r2 r1 r0 h : L1 k}
    {c6 c4 c3 c2 c1 c0 c' : k}
    (hh_hi : ∀ n : ℤ, 1 < n → h.coeff n = 0)
    (hsol : Deg5Sol a3 a2 a1 a0 r6 r5 r4 r3 r2 r1 r0 c6 c4 c3 c2 c1 c0)
    (hjac : L1jac (X ^ 5 + C a3 * X ^ 3 + C a2 * X ^ 2 + C a1 * X + C a0)
      (X ^ 7 + C r6 * X ^ 6 + C r5 * X ^ 5 + C r4 * X ^ 4 + C r3 * X ^ 3 +
       C r2 * X ^ 2 + C r1 * X + C r0) =
      C (single (-6 : ℤ) c') * X - C (single (-3 : ℤ) c' * h)) :
    (∀ n : ℤ, 0 < n → a3.coeff n = 0) ∧
    (∀ n : ℤ, 0 < n → a2.coeff n = 0) ∧
    (∀ n : ℤ, 0 < n → a1.coeff n = 0) ∧
    (∀ n : ℤ, 0 < n → a0.coeff n = 0) := by
  classical
  let posMax : L1 k → ℕ := fun f => f.coeff.support.sup fun n => n.toNat
  have hposMax_le : ∀ (f : L1 k) (n : ℤ), (posMax f : ℤ) < n → f.coeff n = 0 := by
    intro f n hn
    by_contra hne
    have hmem : n ∈ f.coeff.support := Finsupp.mem_support_iff.mpr hne
    have hle : n.toNat ≤ posMax f := Finset.le_sup (f := fun z : ℤ => z.toNat) hmem
    omega
  have hposMax_att : ∀ (f : L1 k), 0 < posMax f → f.coeff (posMax f : ℤ) ≠ 0 := by
    intro f hpos
    have hne_s : f.coeff.support.Nonempty := by
      by_contra hE
      rw [Finset.not_nonempty_iff_eq_empty] at hE
      have : posMax f = 0 := by simp [posMax, hE]
      omega
    obtain ⟨n0, hn0_mem, hn0_eq⟩ := Finset.exists_mem_eq_sup f.coeff.support hne_s (fun n : ℤ => n.toNat)
    have hpos' : 0 < n0.toNat := by dsimp only [posMax] at hpos; rw [hn0_eq] at hpos; exact hpos
    have hn0_eq' : (posMax f : ℤ) = n0 := by dsimp only [posMax]; rw [hn0_eq]; omega
    rw [hn0_eq']
    exact Finsupp.mem_support_iff.mp hn0_mem
  let d3 : ℕ := posMax a3
  let d2 : ℕ := posMax a2
  let d1 : ℕ := posMax a1
  let d0 : ℕ := posMax a0
  let M : ℕ := max (max (30 * d3) (20 * d2)) (max (15 * d1) (12 * d0))
  by_cases hM0 : M = 0
  · have hd3 : d3 = 0 := by dsimp only [M] at hM0; omega
    have hd2 : d2 = 0 := by dsimp only [M] at hM0; omega
    have hd1 : d1 = 0 := by dsimp only [M] at hM0; omega
    have hd0 : d0 = 0 := by dsimp only [M] at hM0; omega
    exact ⟨fun n hn => hposMax_le a3 n (by omega),
      fun n hn => hposMax_le a2 n (by omega),
      fun n hn => hposMax_le a1 n (by omega),
      fun n hn => hposMax_le a0 n (by omega)⟩
  · exfalso
    have hM_pos : 0 < M := Nat.pos_of_ne_zero hM0
    set sP : (L1 k)[X] := (X ^ 5 + C a3 * X ^ 3 + C a2 * X ^ 2 + C a1 * X + C a0).map scale60
    set sQ : (L1 k)[X] := (X ^ 7 + C r6 * X ^ 6 + C r5 * X ^ 5 + C r4 * X ^ 4 + C r3 * X ^ 3 +
      C r2 * X ^ 2 + C r1 * X + C r0).map scale60
    have hsP : sP = X ^ 5 + C (scale60 a3) * X ^ 3 + C (scale60 a2) * X ^ 2 +
        C (scale60 a1) * X + C (scale60 a0) := by simp [sP]
    have hsQ : sQ = X ^ 7 + C (scale60 r6) * X ^ 6 + C (scale60 r5) * X ^ 5 +
        C (scale60 r4) * X ^ 4 + C (scale60 r3) * X ^ 3 + C (scale60 r2) * X ^ 2 +
        C (scale60 r1) * X + C (scale60 r0) := by simp [sQ]
    have hsJac : L1jac sP sQ = C (single (59 : ℤ) (60 : k)) *
        (C (single (-360 : ℤ) c') * X - C (single (-180 : ℤ) c' * scale60 h)) := by
      rw [L1jac_scale60, hjac]
      simp only [Polynomial.map_sub, Polynomial.map_mul, map_C, map_X, map_mul, scale60_single]
      norm_num
    have hsa3_hi : ∀ n : ℤ, 2 * (M : ℤ) < n → (scale60 a3).coeff n = 0 := fun n hn => by
      rw [scale60_coeff]; split_ifs with hd
      · obtain ⟨t, rfl⟩ := hd
        rw [Int.mul_ediv_cancel_left t (by decide)]
        apply hposMax_le a3 t
        have : 30 * d3 ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
        omega
      · rfl
    have hsa2_hi : ∀ n : ℤ, 3 * (M : ℤ) < n → (scale60 a2).coeff n = 0 := fun n hn => by
      rw [scale60_coeff]; split_ifs with hd
      · obtain ⟨t, rfl⟩ := hd
        rw [Int.mul_ediv_cancel_left t (by decide)]
        apply hposMax_le a2 t
        have : 20 * d2 ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
        omega
      · rfl
    have hsa1_hi : ∀ n : ℤ, 4 * (M : ℤ) < n → (scale60 a1).coeff n = 0 := fun n hn => by
      rw [scale60_coeff]; split_ifs with hd
      · obtain ⟨t, rfl⟩ := hd
        rw [Int.mul_ediv_cancel_left t (by decide)]
        apply hposMax_le a1 t
        have : 15 * d1 ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
        omega
      · rfl
    have hsa0_hi : ∀ n : ℤ, 5 * (M : ℤ) < n → (scale60 a0).coeff n = 0 := fun n hn => by
      rw [scale60_coeff]; split_ifs with hd
      · obtain ⟨t, rfl⟩ := hd
        rw [Int.mul_ediv_cancel_left t (by decide)]
        apply hposMax_le a0 t
        have : 12 * d0 ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
        omega
      · rfl
    have hsJ3 : ((L1jac sP sQ).coeff 3).coeff (8 * (M : ℤ) - 1) = 0 := by
      rw [hsJac, mul_sub, ← mul_assoc, ← map_mul, ← map_mul, Polynomial.coeff_sub,
        coeff_C_mul_X, coeff_C, if_neg (by decide), if_neg (by decide), sub_self, L1_coeff_zero_eq]
    have hsJ2 : ((L1jac sP sQ).coeff 2).coeff (9 * (M : ℤ) - 1) = 0 := by
      rw [hsJac, mul_sub, ← mul_assoc, ← map_mul, ← map_mul, Polynomial.coeff_sub,
        coeff_C_mul_X, coeff_C, if_neg (by decide), if_neg (by decide), sub_self, L1_coeff_zero_eq]
    have hsJ1 : ((L1jac sP sQ).coeff 1).coeff (10 * (M : ℤ) - 1) = 0 := by
      rw [hsJac, mul_sub, ← mul_assoc, ← map_mul, ← map_mul, Polynomial.coeff_sub,
        coeff_C_mul_X, coeff_C, if_pos rfl, if_neg (by decide), sub_zero,
        L1_single_mul_single, L1_coeff_single_eq, ite_eq_right (by omega)]
    have hsJ0 : ((L1jac sP sQ).coeff 0).coeff (11 * (M : ℤ) - 1) = 0 := by
      rw [hsJac, mul_sub, ← mul_assoc, ← map_mul, ← map_mul, Polynomial.coeff_sub,
        coeff_C_mul_X, coeff_C, if_neg (by decide), if_pos rfl, zero_sub,
        L1_coeff_neg, ← mul_assoc, L1_single_mul_single, L1_single_mul_coeff, scale60_coeff]
      split_ifs with hd
      · obtain ⟨t, ht⟩ := hd
        rw [ht, Int.mul_ediv_cancel_left t (by decide), hh_hi t (by omega), mul_zero, neg_zero]
      · simp
    have hssol : Deg5Sol (scale60 a3) (scale60 a2) (scale60 a1) (scale60 a0)
        (scale60 r6) (scale60 r5) (scale60 r4) (scale60 r3) (scale60 r2) (scale60 r1) (scale60 r0)
        c6 c4 c3 c2 c1 c0 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hsol.hr6, scale60_single, mul_zero]
      · rw [hsol.hr5, scale60_smul]
      · rw [hsol.hr4]; simp only [map_add, scale60_smul, scale60_single, mul_zero]
      · rw [hsol.hr3]; simp only [map_add, map_mul, scale60_smul, scale60_single, mul_zero]
      · rw [hsol.hr2]; simp only [map_add, map_mul, scale60_smul, scale60_single, mul_zero]
      · rw [hsol.hr1]; simp only [map_add, map_sub, map_mul, scale60_smul, scale60_single, mul_zero]
      · rw [hsol.hr0]; simp only [map_add, map_sub, map_mul, scale60_smul, scale60_single, mul_zero]
    rw [hsP, hsQ] at hsJ3 hsJ2 hsJ1 hsJ0
    obtain ⟨hz3, hz2, hz1, hz0⟩ := deg5_top_weight_zero hM_pos hsa3_hi hsa2_hi hsa1_hi hsa0_hi
      hssol hsJ3 hsJ2 hsJ1 hsJ0
    have hM_cases : M = 30 * d3 ∨ M = 20 * d2 ∨ M = 15 * d1 ∨ M = 12 * d0 := by
      dsimp only [M]; omega
    rcases hM_cases with h | h | h | h
    · have h2M : 2 * (M : ℤ) = 60 * (d3 : ℤ) := by omega
      rw [h2M, scale60_coeff, if_pos ⟨(d3 : ℤ), rfl⟩, Int.mul_ediv_cancel_left _ (by decide)] at hz3
      exact hposMax_att a3 (by omega) hz3
    · have h3M : 3 * (M : ℤ) = 60 * (d2 : ℤ) := by omega
      rw [h3M, scale60_coeff, if_pos ⟨(d2 : ℤ), rfl⟩, Int.mul_ediv_cancel_left _ (by decide)] at hz2
      exact hposMax_att a2 (by omega) hz2
    · have h4M : 4 * (M : ℤ) = 60 * (d1 : ℤ) := by omega
      rw [h4M, scale60_coeff, if_pos ⟨(d1 : ℤ), rfl⟩, Int.mul_ediv_cancel_left _ (by decide)] at hz1
      exact hposMax_att a1 (by omega) hz1
    · have h5M : 5 * (M : ℤ) = 60 * (d0 : ℤ) := by omega
      rw [h5M, scale60_coeff, if_pos ⟨(d0 : ℤ), rfl⟩, Int.mul_ediv_cancel_left _ (by decide)] at hz0
      exact hposMax_att a0 (by omega) hz0

end Step1PositiveDeg

end BlueWindowClass.C80
