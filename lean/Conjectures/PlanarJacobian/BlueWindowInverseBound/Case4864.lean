import Conjectures.PlanarJacobian.BlueWindowInverseBound.LowerSlope

noncomputable section
namespace BlueWindowClass

open DegreeWindow DegreeWindow.Chain LaurentAudit Polynomial AddMonoidAlgebra BlueWindowClass.Chain

variable {k : Type*} [Field k] [CharZero k] [IsAlgClosed k]

section L1LowerBoundHelpers

omit [CharZero k] [IsAlgClosed k] in
private theorem L1_single_mul_coeff (m : ℤ) (a : k) (f : L1 k) (n : ℤ) :
    (single m a * f).coeff n = a * f.coeff (n - m) := by
  rw [AddMonoidAlgebra.coeff_mul, AddMonoidAlgebra.coeff_single,
    Finsupp.sum_single_index (by simp)]
  rw [Finsupp.sum_eq_single (n - m)]
  · rw [ite_eq_left (by ring)]
  · intro j _ hne; rw [ite_eq_right (by omega)]
  · intro _; simp

omit [CharZero k] [IsAlgClosed k] in
private theorem L1_coeff_zero_add {f g : L1 k} {lo : ℤ}
    (hf : ∀ n : ℤ, n < lo → f.coeff n = 0) (hg : ∀ n : ℤ, n < lo → g.coeff n = 0) :
    ∀ n : ℤ, n < lo → (f + g).coeff n = 0 := by
  intro n hn
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hf n hn, hg n hn, add_zero]

omit [CharZero k] [IsAlgClosed k] in
private theorem L1_coeff_zero_sub {f g : L1 k} {lo : ℤ}
    (hf : ∀ n : ℤ, n < lo → f.coeff n = 0) (hg : ∀ n : ℤ, n < lo → g.coeff n = 0) :
    ∀ n : ℤ, n < lo → (f - g).coeff n = 0 := by
  intro n hn
  rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, hf n hn, hg n hn, sub_zero]

omit [CharZero k] [IsAlgClosed k] in
private theorem L1_coeff_zero_smul {f : L1 k} {lo : ℤ} (r : k)
    (hf : ∀ n : ℤ, n < lo → f.coeff n = 0) :
    ∀ n : ℤ, n < lo → (r • f).coeff n = 0 := by
  intro n hn
  rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, hf n hn, smul_zero]

omit [CharZero k] [IsAlgClosed k] in
private theorem L1_coeff_zero_single {m : ℤ} {a : k} {lo : ℤ} (hm : lo ≤ m) :
    ∀ n : ℤ, n < lo → (single m a : L1 k).coeff n = 0 := by
  intro n hn
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, ite_eq_right (by omega)]

omit [CharZero k] [IsAlgClosed k] in
private theorem L1_coeff_zero_single_mul {f : L1 k} {m lo : ℤ} (a : k)
    (hf : ∀ n : ℤ, n < lo → f.coeff n = 0) :
    ∀ n : ℤ, n < m + lo → (single m a * f).coeff n = 0 := by
  intro n hn
  rw [L1_single_mul_coeff, hf (n - m) (by omega), mul_zero]

omit [CharZero k] [IsAlgClosed k] in
private theorem L1_coeff_zero_mul {f g : L1 k} {a b : ℤ}
    (hf : ∀ n : ℤ, n < a → f.coeff n = 0) (hg : ∀ n : ℤ, n < b → g.coeff n = 0) :
    ∀ n : ℤ, n < a + b → (f * g).coeff n = 0 := by
  intro n hn
  rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum]
  apply Finset.sum_eq_zero
  intro i hi
  rw [Finsupp.sum]
  apply Finset.sum_eq_zero
  intro j hj
  have hi_ge : a ≤ i := by
    by_contra hlt
    exact Finsupp.mem_support_iff.mp hi (hf i (by omega))
  have hj_ge : b ≤ j := by
    by_contra hlt
    exact Finsupp.mem_support_iff.mp hj (hg j (by omega))
  rw [ite_eq_right (by omega)]

omit [CharZero k] [IsAlgClosed k] in
private theorem L1_mul_coeff_bot {f g : L1 k} {a b : ℤ}
    (hf : ∀ n : ℤ, n < a → f.coeff n = 0) (hg : ∀ n : ℤ, n < b → g.coeff n = 0) :
    (f * g).coeff (a + b) = f.coeff a * g.coeff b := by
  rw [AddMonoidAlgebra.coeff_mul]
  rw [Finsupp.sum_eq_single a]
  · rw [Finsupp.sum_eq_single b]
    · simp
    · intro j _ hjb; rw [ite_eq_right (by omega)]
    · intro _; simp
  · intro i hi hia
    have hi_ge : a ≤ i := by
      by_contra hlt
      exact hi (hf i (by omega))
    rw [Finsupp.sum]
    apply Finset.sum_eq_zero
    intro j hj
    have hj_ge : b ≤ j := by
      by_contra hlt
      exact Finsupp.mem_support_iff.mp hj (hg j (by omega))
    rw [ite_eq_right (by omega)]
  · intro _
    simp

omit [CharZero k] [IsAlgClosed k] in
private theorem L1_mul_coeff_bot_succ {f g : L1 k} {a b : ℤ}
    (hf : ∀ n : ℤ, n < a → f.coeff n = 0) (hg : ∀ n : ℤ, n < b → g.coeff n = 0) :
    (f * g).coeff (a + b + 1) = f.coeff a * g.coeff (b + 1) + f.coeff (a + 1) * g.coeff b := by
  classical
  rw [AddMonoidAlgebra.coeff_mul]
  have hinner : ∀ (i : ℤ) (c : k),
      g.coeff.sum (fun j d => if i + j = a + b + 1 then c * d else 0) =
      c * g.coeff (a + b + 1 - i) := by
    intro i c
    rw [Finsupp.sum_eq_single (a + b + 1 - i)]
    · rw [ite_eq_left (by ring)]
    · intro j _ hne; rw [ite_eq_right (by omega)]
    · intro _; simp
  simp_rw [hinner]
  have hsum : f.coeff.sum (fun i c => c * g.coeff (a + b + 1 - i)) =
      ∑ i ∈ ({a, a + 1} : Finset ℤ), f.coeff i * g.coeff (a + b + 1 - i) := by
    rw [Finsupp.sum]
    calc ∑ i ∈ f.coeff.support, f.coeff i * g.coeff (a + b + 1 - i)
        = ∑ i ∈ ({a, a + 1} ∪ f.coeff.support : Finset ℤ), f.coeff i * g.coeff (a + b + 1 - i) := by
            apply Finset.sum_subset Finset.subset_union_right
            intro i _ hnot
            have h0 : f.coeff i = 0 := Finsupp.notMem_support_iff.mp hnot
            rw [h0, zero_mul]
      _ = ∑ i ∈ ({a, a + 1} : Finset ℤ), f.coeff i * g.coeff (a + b + 1 - i) := by
            symm; apply Finset.sum_subset Finset.subset_union_left
            intro i hi hnot
            have hi_mem : i ∈ f.coeff.support := (Finset.mem_union.mp hi).resolve_left hnot
            have hi_ge : a ≤ i := by
              by_contra hlt; exact Finsupp.mem_support_iff.mp hi_mem (hf i (by omega))
            have hne1 : i ≠ a := fun h => hnot (by simp [h])
            have hne2 : i ≠ a + 1 := fun h => hnot (by simp [h])
            have hg0 : g.coeff (a + b + 1 - i) = 0 := hg _ (by omega)
            rw [hg0, mul_zero]
  rw [hsum, Finset.sum_pair (by omega : a ≠ a + 1)]
  congr 1
  · congr 1; ring
  · congr 1; ring

omit [CharZero k] [IsAlgClosed k] in
private theorem embedY_injective : Function.Injective (embedY (k := k)) := by
  intro p q h
  ext n
  have hc := congrArg (fun f : L1 k => f.coeff (n : ℤ)) h
  rw [embedY_coeff, embedY_coeff] at hc
  simpa using hc

omit [IsAlgClosed k] in
private theorem L1_cancel_nat_smul {m : ℕ} {x : L1 k} (hm : 0 < m) (h : (m : k) • x = 0) :
    x = 0 := by
  have hm_ne : (m : k) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have h1 := congrArg (fun y : L1 k => ((m : k)⁻¹) • y) h
  simpa [smul_smul, inv_mul_cancel₀ hm_ne] using h1

end L1LowerBoundHelpers

section Deg34Algebra

private theorem deg3_jac_expand (a1 a0 q3 q2 q1 q0 : L1 k) :
    L1jac (X ^ 3 + C a1 * X + C a0)
      (X ^ 4 + C q3 * X ^ 3 + C q2 * X ^ 2 + C q1 * X + C q0) =
      C ((3 : k) • dY q3) * X ^ 5 +
      C ((3 : k) • dY q2 - (4 : k) • dY a1) * X ^ 4 +
      C ((3 : k) • dY q1 + a1 * dY q3 - (3 : k) • (dY a1 * q3) - (4 : k) • dY a0) * X ^ 3 +
      C ((3 : k) • dY q0 + a1 * dY q2 - (2 : k) • (dY a1 * q2) - (3 : k) • (dY a0 * q3)) * X ^ 2 +
      C (a1 * dY q1 - dY a1 * q1 - (2 : k) • (dY a0 * q2)) * X +
      C (a1 * dY q0 - dY a0 * q1) := by
  set P : (L1 k)[X] := X ^ 3 + C a1 * X + C a0
  set Q : (L1 k)[X] := X ^ 4 + C q3 * X ^ 3 + C q2 * X ^ 2 + C q1 * X + C q0
  have hP' : P.derivative = (3 : (L1 k)[X]) * X ^ 2 + C a1 := by
    simp only [P, derivative_add, derivative_pow, derivative_mul, derivative_C, derivative_X,
      zero_mul, zero_add, add_zero, mul_one, Nat.cast_ofNat, map_ofNat]
  have hPy : dYP P = C (dY a1) * X + C (dY a0) := by
    simp only [P, map_add, dYP_pow, dYP_mul, dYP_C, dYP_X, mul_zero, zero_add, add_zero]
  have hQ' : Q.derivative = (4 : (L1 k)[X]) * X ^ 3 + (3 : (L1 k)[X]) * C q3 * X ^ 2 +
      (2 : (L1 k)[X]) * C q2 * X + C q1 := by
    simp only [Q, derivative_add, derivative_mul, derivative_C, derivative_pow, derivative_X,
      zero_mul, zero_add, add_zero, mul_one, Nat.cast_ofNat, map_ofNat]
    ring
  have hQy : dYP Q = C (dY q3) * X ^ 3 + C (dY q2) * X ^ 2 + C (dY q1) * X + C (dY q0) := by
    simp only [Q, map_add, dYP_mul, dYP_C, dYP_pow, dYP_X, mul_zero, zero_add, add_zero]
  rw [L1jac, hP', hPy, hQ', hQy]
  simp only [L1_smul_eq_single_mul, map_add, map_sub, map_mul,
    show (single (0 : ℤ) (4 : k) : L1 k) = 4 from L1_single_zero_nat 4,
    show (single (0 : ℤ) (3 : k) : L1 k) = 3 from L1_single_zero_nat 3,
    show (single (0 : ℤ) (2 : k) : L1 k) = 2 from L1_single_zero_nat 2,
    map_ofNat]
  ring

omit [IsAlgClosed k] in
private theorem cancel_nine_alg {R : Type*} [CommRing R] [Algebra k R] {x y : R}
    (h : (9 : R) * x = (9 : R) * y) : x = y := by
  have hu : algebraMap k R ((9 : k)⁻¹) * (9 : R) = 1 := by
    rw [← map_ofNat (algebraMap k R) 9, ← map_mul, inv_mul_cancel₀ (by norm_num), map_one]
  calc x = algebraMap k R ((9 : k)⁻¹) * ((9 : R) * x) := by
        rw [← mul_assoc, hu, one_mul]
    _ = algebraMap k R ((9 : k)⁻¹) * ((9 : R) * y) := by rw [h]
    _ = y := by rw [← mul_assoc, hu, one_mul]

omit [IsAlgClosed k] in
private theorem deg3_alg_q0 {R : Type*} [CommRing R] [Algebra k R]
    (a1 da1 dq0 : R) (c2 : k)
    (he2 : (3 : k) • dq0 + a1 * (((4 : k) / 3) • da1) -
      (2 : k) • (da1 * (((4 : k) / 3) • a1 + algebraMap k R c2)) = 0) :
    (9 : k) • (dq0 - (((2 : k) / 9) • (da1 * a1 + a1 * da1) + ((2 : k) / 3 * c2) • da1)) = 0 := by
  let u : R := algebraMap k R ((9 : k)⁻¹)
  have hu : (9 : R) * u = 1 := by
    rw [← map_ofNat (algebraMap k R) 9, ← map_mul, mul_inv_cancel₀ (by norm_num), map_one]
  have h43 : algebraMap k R ((4 : k) / 3) = 12 * u := by
    have : (4 : k) / 3 = (12 : k) * (9 : k)⁻¹ := by norm_num
    rw [this, map_mul, map_ofNat]
  have h29 : algebraMap k R ((2 : k) / 9) = 2 * u := by
    have : (2 : k) / 9 = (2 : k) * (9 : k)⁻¹ := by norm_num
    rw [this, map_mul, map_ofNat]
  have h23 : algebraMap k R ((2 : k) / 3) = 6 * u := by
    have : (2 : k) / 3 = (6 : k) * (9 : k)⁻¹ := by norm_num
    rw [this, map_mul, map_ofNat]
  simp only [Algebra.smul_def, map_mul, map_ofNat, h43, h29, h23] at he2 ⊢
  set C2 := algebraMap k R c2
  linear_combination 3 * he2 - (6 * C2 * da1) * hu

omit [IsAlgClosed k] in
private theorem deg3_alg_e1 {R : Type*} [CommRing R] [Algebra k R]
    (a1 a0 da1 da0 : R) (c2 c1 : k) :
    (6 : k) • (a1 * (((4 : k) / 3) • da0) - da1 * (((4 : k) / 3) • a0 + algebraMap k R c1) -
      (2 : k) • (da0 * (((4 : k) / 3) • a1 + algebraMap k R c2))) +
    (((2 : k) • da1) * ((4 : k) • a0 + algebraMap k R (3 * c1)) +
      ((2 : k) • a1 + algebraMap k R (3 * c2)) * ((4 : k) • da0)) = 0 := by
  apply cancel_nine_alg (k := k)
  let u : R := algebraMap k R ((9 : k)⁻¹)
  have hu : (9 : R) * u = 1 := by
    rw [← map_ofNat (algebraMap k R) 9, ← map_mul, mul_inv_cancel₀ (by norm_num), map_one]
  have h43 : algebraMap k R ((4 : k) / 3) = 12 * u := by
    have : (4 : k) / 3 = (12 : k) * (9 : k)⁻¹ := by norm_num
    rw [this, map_mul, map_ofNat]
  simp only [Algebra.smul_def, map_mul, map_ofNat, h43]
  set C2 := algebraMap k R c2
  set C1 := algebraMap k R c1
  linear_combination (-72 * (a0 * da1 + a1 * da0)) * hu

omit [IsAlgClosed k] in
private theorem deg3_alg_e0 {R : Type*} [CommRing R] [Algebra k R]
    (a1 a0 da1 da0 : R) (c2 c1 : k) :
    (216 : k) • (a1 * (((2 : k) / 9) • (da1 * a1 + a1 * da1) + ((2 : k) / 3 * c2) • da1) -
      da0 * (((4 : k) / 3) • a0 + algebraMap k R c1)) =
    (4 : k) • (((((2 : k) • da1) * ((2 : k) • a1 + algebraMap k R (3 * c2)) +
      ((2 : k) • a1 + algebraMap k R (3 * c2)) * ((2 : k) • da1)) *
      ((2 : k) • a1 + algebraMap k R (3 * c2)) +
      ((2 : k) • a1 + algebraMap k R (3 * c2)) *
      ((2 : k) • a1 + algebraMap k R (3 * c2)) * ((2 : k) • da1))) -
    (18 * c2) • (((2 : k) • da1) * ((2 : k) • a1 + algebraMap k R (3 * c2)) +
      ((2 : k) • a1 + algebraMap k R (3 * c2)) * ((2 : k) • da1)) -
    (9 : k) • (((4 : k) • da0) * ((4 : k) • a0 + algebraMap k R (3 * c1)) +
      ((4 : k) • a0 + algebraMap k R (3 * c1)) * ((4 : k) • da0)) := by
  apply cancel_nine_alg (k := k)
  let u : R := algebraMap k R ((9 : k)⁻¹)
  have hu : (9 : R) * u = 1 := by
    rw [← map_ofNat (algebraMap k R) 9, ← map_mul, mul_inv_cancel₀ (by norm_num), map_one]
  have h43 : algebraMap k R ((4 : k) / 3) = 12 * u := by
    have : (4 : k) / 3 = (12 : k) * (9 : k)⁻¹ := by norm_num
    rw [this, map_mul, map_ofNat]
  have h29 : algebraMap k R ((2 : k) / 9) = 2 * u := by
    have : (2 : k) / 9 = (2 : k) * (9 : k)⁻¹ := by norm_num
    rw [this, map_mul, map_ofNat]
  have h23 : algebraMap k R ((2 : k) / 3) = 6 * u := by
    have : (2 : k) / 3 = (6 : k) * (9 : k)⁻¹ := by norm_num
    rw [this, map_mul, map_ofNat]
  simp only [Algebra.smul_def, map_mul, map_ofNat, h43, h29, h23]
  set C2 := algebraMap k R c2
  set C1 := algebraMap k R c1
  linear_combination (216 * (4 * a1 ^ 2 * da1 + 6 * a1 * C2 * da1 - 12 * a0 * da0)) * hu

omit [IsAlgClosed k] in
private theorem deg34_certificates {m0 m1 m2 n0 n1 n2 n3 h4 h3 : k}
    (hm0 : m0 ≠ 0) (hm2 : m2 ≠ 0) (hn0 : n0 ≠ 0)
    (heq_h4 : 30 * m0 * n0 * h4 = 4 * m0 ^ 3 - 9 * n0 ^ 2)
    (heq_h3 : 6 * m0 * n0 * h3 = 2 * m0 ^ 2 * m1 - 3 * n0 * n1)
    (hmn1 : m0 * n1 + m1 * n0 = 0)
    (hmn2 : m0 * n2 + m1 * n1 + m2 * n0 = 0)
    (hmn4 : m1 * n3 + m2 * n2 = 0)
    (hP3 : 4 * h4 ^ 3 + 2 * m0 * h4 + n0 = 0)
    (hQ4 : 18 * h4 ^ 4 + 12 * m0 * h4 ^ 2 + 6 * n0 * h4 + m0 ^ 2 = 0)
    (hP2 : 12 * h4 ^ 2 * h3 + 2 * m0 * h3 + 2 * m1 * h4 + n1 = 0) : False := by
  set a : k := m0 ^ 3
  set b : k := n0 ^ 2
  have hb : b ≠ 0 := pow_ne_zero 2 hn0
  set fA : k := 8 * a + 27 * b
  set fB : k := 8 * a ^ 2 + 144 * a * b - 27 * b ^ 2
  set fC : k := 32 * a ^ 2 + 336 * a * b - 243 * b ^ 2
  set fD : k := 32 * a ^ 3 + 324 * a ^ 2 * b - 324 * a * b ^ 2 + 243 * b ^ 3
  have hP3_fac : 4 * (fA * fB) = 0 := by
    have h1 : 4 * (30 * m0 * n0 * h4) ^ 3 + 2 * m0 * (30 * m0 * n0) ^ 2 * (30 * m0 * n0 * h4) +
        n0 * (30 * m0 * n0) ^ 3 = (30 * m0 * n0) ^ 3 * (4 * h4 ^ 3 + 2 * m0 * h4 + n0) := by ring
    rw [heq_h4, hP3, mul_zero] at h1
    dsimp only [fA, fB, a, b]
    linear_combination h1
  have hQ4_fac : 18 * (fB * fC) = 0 := by
    have h1 : 18 * (30 * m0 * n0 * h4) ^ 4 + 12 * m0 * (30 * m0 * n0) ^ 2 * (30 * m0 * n0 * h4) ^ 2 +
        6 * n0 * (30 * m0 * n0) ^ 3 * (30 * m0 * n0 * h4) + m0 ^ 2 * (30 * m0 * n0) ^ 4 =
        (30 * m0 * n0) ^ 4 * (18 * h4 ^ 4 + 12 * m0 * h4 ^ 2 + 6 * n0 * h4 + m0 ^ 2) := by ring
    rw [heq_h4, hQ4, mul_zero] at h1
    dsimp only [fB, fC, a, b]
    linear_combination h1
  have hfB : fB = 0 := by
    by_contra hfB_ne
    have hfA : fA = 0 := by
      have := (mul_eq_zero.mp hP3_fac).resolve_left (by norm_num : (4 : k) ≠ 0)
      exact (mul_eq_zero.mp this).resolve_right hfB_ne
    have hfC : fC = 0 := by
      have := (mul_eq_zero.mp hQ4_fac).resolve_left (by norm_num : (18 : k) ≠ 0)
      exact (mul_eq_zero.mp this).resolve_left hfB_ne
    have hcert1 : (8 * a + 57 * b) * fA - 2 * fC = 2025 * b ^ 2 := by
      dsimp only [fA, fC]; ring
    rw [hfA, hfC, mul_zero, mul_zero, sub_self] at hcert1
    have h2025 : (2025 : k) * b ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hb)
    exact h2025 hcert1.symm
  have h6m_h3 : 6 * m0 ^ 2 * n0 * h3 = m1 * (2 * m0 ^ 3 + 3 * n0 ^ 2) := by
    linear_combination m0 * heq_h3 - 3 * n0 * hmn1
  have hP2_fac : 12 * (m1 * fD) = 0 := by
    have h1 : 12 * (30 * m0 * n0 * h4) ^ 2 * (6 * m0 ^ 2 * n0 * h3) +
        2 * m0 * (30 * m0 * n0) ^ 2 * (6 * m0 ^ 2 * n0 * h3) +
        2 * m1 * (30 * m0 * n0 * h4) * (30 * m0 * n0) * (6 * m0 ^ 2 * n0) +
        (m0 * n1) * (30 * m0 * n0) ^ 2 * (6 * m0 * n0) =
        (30 * m0 * n0) ^ 2 * (6 * m0 ^ 2 * n0) *
          (12 * h4 ^ 2 * h3 + 2 * m0 * h3 + 2 * m1 * h4 + n1) := by ring
    have hmn1' : m0 * n1 = -(m1 * n0) := by linear_combination hmn1
    rw [heq_h4, h6m_h3, hmn1', hP2, mul_zero] at h1
    dsimp only [fD, a, b]
    linear_combination h1
  have hfD_ne : fD ≠ 0 := by
    intro hfD
    have hcert2 : (-512 * a ^ 2 - 5256 * a * b + 4023 * b ^ 2) * fB +
        (128 * a + 2322 * b) * fD = 455625 * b ^ 4 := by
      dsimp only [fB, fD]; ring
    rw [hfB, hfD, mul_zero, mul_zero, add_zero] at hcert2
    have h455 : (455625 : k) * b ^ 4 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 4 hb)
    exact h455 hcert2.symm
  have hm1 : m1 = 0 := by
    have := (mul_eq_zero.mp hP2_fac).resolve_left (by norm_num : (12 : k) ≠ 0)
    exact (mul_eq_zero.mp this).resolve_right hfD_ne
  rw [hm1, zero_mul, add_zero] at hmn1
  have hn1 : n1 = 0 := (mul_eq_zero.mp hmn1).resolve_left hm0
  rw [hm1, zero_mul, zero_add] at hmn4
  have hn2 : n2 = 0 := (mul_eq_zero.mp hmn4).resolve_left hm2
  rw [hn2, hm1, mul_zero, zero_mul, add_zero, zero_add] at hmn2
  exact mul_ne_zero hm2 hn0 hmn2

private theorem deg34_solve_MN {p2 p1 p0 q3 q2 q1 q0 : L1 k} {c' : k}
    (hp2_lo : ∀ n : ℤ, n < 5 → p2.coeff n = 0)
    (hp2_hi : ∀ n : ℤ, 10 < n → p2.coeff n = 0)
    (hp2_top : p2.coeff 10 ≠ 0)
    (hp1_lo : ∀ n : ℤ, n < 1 → p1.coeff n = 0)
    (hp0_lo : ∀ n : ℤ, n < 0 → p0.coeff n = 0)
    (hjac : L1jac
      (C (single 9 1) * X ^ 3 + C p2 * X ^ 2 + C p1 * X + C p0)
      (C (single 12 1) * X ^ 4 + C q3 * X ^ 3 + C q2 * X ^ 2 + C q1 * X + C q0) =
      C (single 0 c') * X) :
    ∃ (h a1 a0 q2z q1' q0' : L1 k) (c3 c2 c1 c0 s0 : k),
      (∀ n : ℤ, n < -4 → h.coeff n = 0) ∧
      (∀ n : ℤ, 1 < n → h.coeff n = 0) ∧
      h.coeff 1 ≠ 0 ∧
      (∀ n : ℤ, n < -2 → a1.coeff n = 0) ∧
      (∀ n : ℤ, n < -3 → a0.coeff n = 0) ∧
      q2z = ((4 : k) / 3) • a1 + single 0 c2 ∧
      q1' = ((4 : k) / 3) • a0 + single 0 c1 ∧
      q0' = ((2 : k) / 9) • (a1 * a1) + ((2 : k) / 3 * c2) • a1 + single 0 c0 ∧
      ((2 : k) • a1 + single 0 (3 * c2)) * ((4 : k) • a0 + single 0 (3 * c1)) =
        single (-5) ((6 : k) * c' / 5) + single 0 s0 ∧
      dY ((4 : k) • (((2 : k) • a1 + single 0 (3 * c2)) * ((2 : k) • a1 + single 0 (3 * c2)) *
          ((2 : k) • a1 + single 0 (3 * c2))) -
        (18 * c2) • (((2 : k) • a1 + single 0 (3 * c2)) * ((2 : k) • a1 + single 0 (3 * c2))) -
        (9 : k) • (((4 : k) • a0 + single 0 (3 * c1)) * ((4 : k) • a0 + single 0 (3 * c1)))) =
        single (-3) (-216 * c') * h ∧
      single 9 1 * (h * h * h) + single 3 1 * (a1 * h) + a0 = p0 ∧
      single 12 1 * (h * h * (h * h)) + single 6 1 * (q2z * (h * h)) +
        single 3 1 * (q1' * h) + q0' = q0 - single 0 c3 * p0 := by
  let P_L : (L1 k)[X] := C (single 9 1) * X ^ 3 + C p2 * X ^ 2 + C p1 * X + C p0
  let Q_L : (L1 k)[X] := C (single 12 1) * X ^ 4 + C q3 * X ^ 3 + C q2 * X ^ 2 + C q1 * X + C q0
  let h : L1 k := single (-9) ((1 : k) / 3) * p2
  have hh_lo : ∀ n : ℤ, n < -4 → h.coeff n = 0 := by
    intro n hn
    exact L1_coeff_zero_single_mul ((1 : k) / 3) hp2_lo n (by omega)
  have hh_hi : ∀ n : ℤ, 1 < n → h.coeff n = 0 := by
    intro n hn
    dsimp only [h]
    rw [L1_single_mul_coeff, hp2_hi (n - (-9)) (by omega), mul_zero]
  have hh_top : h.coeff 1 ≠ 0 := by
    dsimp only [h]
    rw [L1_single_mul_coeff, show (1 : ℤ) - (-9) = 10 by decide]
    exact mul_ne_zero (by norm_num) hp2_top
  have hp2_eq : p2 = (3 : k) • (single 9 1 * h) := by
    dsimp only [h]
    rw [L1_smul_eq_single_mul, ← mul_assoc, ← mul_assoc, L1_single_mul_single, L1_single_mul_single]
    have h1 : (0 : ℤ) + 9 + -9 = 0 := by decide
    have h2 : (3 : k) * 1 * ((1 : k) / 3) = 1 := by norm_num
    rw [h1, h2]
    exact (one_mul p2).symm
  let lin : (L1 k)[X] := C (single (-3) 1) * X + C (-h)
  let P_Z : (L1 k)[X] := P_L.comp lin
  let Q_Z : (L1 k)[X] := Q_L.comp lin
  have hjacZ : L1jac P_Z Q_Z = C (single (-6) c') * X + C (single (-3) (-c') * h) := by
    dsimp only [P_Z, Q_Z, lin]
    rw [L1jac_comp_linear, hjac, mul_comp, C_comp, X_comp]
    have h1 : single (-3) (1 : k) * (single 0 c' * single (-3) 1) = single (-6) c' := by
      rw [L1_single_mul_single, L1_single_mul_single]; congr 1; ring
    have h2 : single (-3) (1 : k) * (single 0 c' * (-h)) = single (-3) (-c') * h := by
      rw [mul_neg, mul_neg, ← mul_assoc, L1_single_mul_single, ← neg_mul, ← single_neg]
      simp
    have hC1 : C (single (-3) (1 : k)) * (C (single 0 c') * (C (single (-3) 1) * X + C (-h))) =
        C (single (-3) (1 : k) * (single 0 c' * single (-3) 1)) * X +
        C (single (-3) (1 : k) * (single 0 c' * (-h))) := by
      simp only [map_mul]; ring
    rw [hC1, h1, h2]
  let a1 : L1 k := -(3 : k) • (single 6 1 * (h * h)) + single (-3) 1 * p1
  let a0 : L1 k := (2 : k) • (single 9 1 * (h * h * h)) - p1 * h + p0
  have hPZ_eq : P_Z = X ^ 3 + C a1 * X + C a0 := by
    let u : (L1 k)[X] := C (single 3 (1 : k))
    let v : (L1 k)[X] := C (single (-3) (1 : k))
    have huv : u * v = 1 := by
      dsimp only [u, v]
      rw [← map_mul, L1_single_mul_single]
      norm_num
    have hu2 : C (single 6 (1 : k)) = u ^ 2 := by
      dsimp only [u]; rw [← map_pow, pow_two, L1_single_mul_single]; norm_num
    have hu3 : C (single 9 (1 : k)) = u ^ 3 := by
      dsimp only [u]; rw [← map_pow, pow_succ, pow_two, L1_single_mul_single, L1_single_mul_single]; norm_num
    have hlin_u : u * lin = X - u * C h := by
      dsimp only [lin]
      rw [mul_add, ← mul_assoc, huv, one_mul, map_neg]
      ring
    have hneg3 : (single (0 : ℤ) (-3 : k) : L1 k) = -3 := by
      rw [single_neg, show (single (0 : ℤ) (3 : k) : L1 k) = 3 from L1_single_zero_nat 3]
    dsimp only [P_Z, P_L, a1, a0]
    rw [hp2_eq]
    simp only [add_comp, mul_comp, C_comp, pow_comp, X_comp]
    simp only [L1_smul_eq_single_mul,
      show (single (0 : ℤ) (3 : k) : L1 k) = 3 from L1_single_zero_nat 3,
      show (single (0 : ℤ) (2 : k) : L1 k) = 2 from L1_single_zero_nat 2,
      hneg3, map_add, map_sub, map_neg, map_mul, map_ofNat]
    rw [hu3, hu2]
    have hterm3 : u ^ 3 * lin ^ 3 = (X - u * C h) ^ 3 := by
      rw [← mul_pow, hlin_u]
    have hterm2 : 3 * (u ^ 3 * C h) * lin ^ 2 = 3 * u * C h * (X - u * C h) ^ 2 := by
      calc 3 * (u ^ 3 * C h) * lin ^ 2 = 3 * u * C h * (u * lin) ^ 2 := by ring
        _ = 3 * u * C h * (X - u * C h) ^ 2 := by rw [hlin_u]
    have hlin_eq : lin = v * X - C h := by dsimp only [lin, v]; rw [map_neg, sub_eq_add_neg]
    have hv_eq : C (single (-3) (1 : k)) = v := rfl
    rw [hterm3, hterm2, hlin_eq, hv_eq]
    ring
  have ha1_lo : ∀ n : ℤ, n < -2 → a1.coeff n = 0 := by
    dsimp only [a1]
    apply L1_coeff_zero_add
    · exact fun n hn => L1_coeff_zero_smul (-3)
        (L1_coeff_zero_single_mul 1 (L1_coeff_zero_mul hh_lo hh_lo)) n (by omega)
    · exact fun n hn => L1_coeff_zero_single_mul 1 hp1_lo n (by omega)
  have ha0_lo : ∀ n : ℤ, n < -3 → a0.coeff n = 0 := by
    dsimp only [a0]
    apply L1_coeff_zero_add
    · apply L1_coeff_zero_sub
      · exact fun n hn => L1_coeff_zero_smul 2
          (L1_coeff_zero_single_mul 1 (L1_coeff_zero_mul (L1_coeff_zero_mul hh_lo hh_lo) hh_lo)) n (by omega)
      · exact fun n hn => L1_coeff_zero_mul hp1_lo hh_lo n (by omega)
    · exact fun n hn => hp0_lo n (by omega)
  -- Express Q_Z as a monic degree-4 polynomial
  let q3z : L1 k := Q_Z.coeff 3
  let q2z : L1 k := Q_Z.coeff 2
  let q1z : L1 k := Q_Z.coeff 1
  let q0z : L1 k := Q_Z.coeff 0
  have hQZ_eq : Q_Z = X ^ 4 + C q3z * X ^ 3 + C q2z * X ^ 2 + C q1z * X + C q0z := by
    have hdeg_lin : lin.natDegree ≤ 1 := by dsimp only [lin]; compute_degree!
    have hQZ_deg : Q_Z.natDegree ≤ 4 := by
      dsimp only [Q_Z, Q_L]
      simp only [add_comp, mul_comp, C_comp, pow_comp, X_comp]
      have h1 : (lin ^ 4).natDegree ≤ 4 := (natDegree_pow_le).trans (by omega)
      have h2 : (lin ^ 3).natDegree ≤ 3 := (natDegree_pow_le).trans (by omega)
      have h3 : (lin ^ 2).natDegree ≤ 2 := (natDegree_pow_le).trans (by omega)
      refine (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le
        ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le
          ((natDegree_C_mul_le _ _).trans h1)
          ((natDegree_C_mul_le _ _).trans (h2.trans (by omega)))))
          ((natDegree_C_mul_le _ _).trans (h3.trans (by omega)))))
        ((natDegree_C_mul_le _ _).trans (hdeg_lin.trans (by omega)))))
        (by simp))
    have hQZ_c4 : Q_Z.coeff 4 = 1 := by
      have h4pow : (single (-3) (1 : k)) ^ 4 = single (-12) 1 := by
        rw [pow_succ, pow_succ, pow_two, L1_single_mul_single, L1_single_mul_single,
          L1_single_mul_single]; norm_num
      have hs12 : single 12 (1 : k) * single (-12) 1 = 1 := by
        rw [L1_single_mul_single]; norm_num
      have hlin4 : (lin ^ 4).coeff 4 = single (-12) 1 := by
        have : lin ^ 4 = C (single (-12) 1) * X ^ 4 +
            (C ((4 : k) • (single (-9) 1 * (-h))) * X ^ 3 +
             C ((6 : k) • (single (-6) 1 * ((-h) ^ 2))) * X ^ 2 +
             C ((4 : k) • (single (-3) 1 * ((-h) ^ 3))) * X + C ((-h) ^ 4)) := by
          dsimp only [lin]
          have h3p : (single (-3) (1 : k)) ^ 3 = single (-9) 1 := by
            rw [pow_succ, pow_two, L1_single_mul_single, L1_single_mul_single]; norm_num
          have h2p : (single (-3) (1 : k)) ^ 2 = single (-6) 1 := by
            rw [pow_two, L1_single_mul_single]; norm_num
          simp only [L1_smul_eq_single_mul,
            show (single (0 : ℤ) (4 : k) : L1 k) = 4 from L1_single_zero_nat 4,
            show (single (0 : ℤ) (6 : k) : L1 k) = 6 from L1_single_zero_nat 6,
            map_mul, map_pow, map_ofNat]
          rw [← h4pow, ← h3p, ← h2p, map_pow, map_pow, map_pow]
          ring
        rw [this, Polynomial.coeff_add, coeff_C_mul_X_pow, ite_eq_left rfl]
        have hlt : (C ((4 : k) • (single (-9) 1 * (-h))) * X ^ 3 +
             C ((6 : k) • (single (-6) 1 * ((-h) ^ 2))) * X ^ 2 +
             C ((4 : k) • (single (-3) 1 * ((-h) ^ 3))) * X + C ((-h) ^ 4)).natDegree < 4 := by
          have : (C ((4 : k) • (single (-9) 1 * (-h))) * X ^ 3 +
             C ((6 : k) • (single (-6) 1 * ((-h) ^ 2))) * X ^ 2 +
             C ((4 : k) • (single (-3) 1 * ((-h) ^ 3))) * X + C ((-h) ^ 4)).natDegree ≤ 3 := by
            compute_degree!
          omega
        rw [coeff_eq_zero_of_natDegree_lt hlt, add_zero]
      dsimp only [Q_Z, Q_L]
      simp only [add_comp, mul_comp, C_comp, pow_comp, X_comp, Polynomial.coeff_add, coeff_C_mul]
      have h3lt : (lin ^ 3).natDegree < 4 := ((natDegree_pow_le).trans (by omega : 3 * lin.natDegree ≤ 3)).trans_lt (by decide)
      have h2lt : (lin ^ 2).natDegree < 4 := ((natDegree_pow_le).trans (by omega : 2 * lin.natDegree ≤ 2)).trans_lt (by decide)
      have h1lt : lin.natDegree < 4 := hdeg_lin.trans_lt (by decide)
      rw [hlin4, hs12, coeff_eq_zero_of_natDegree_lt h3lt, coeff_eq_zero_of_natDegree_lt h2lt,
        coeff_eq_zero_of_natDegree_lt h1lt, coeff_C]
      simp
    ext i
    by_cases hi : i ≤ 4
    · interval_cases i <;> simp [q3z, q2z, q1z, q0z, hQZ_c4, coeff_X]
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      have hR : (X ^ 4 + C q3z * X ^ 3 + C q2z * X ^ 2 + C q1z * X + C q0z).natDegree ≤ 4 := by
        compute_degree!
      rw [coeff_eq_zero_of_natDegree_lt (by omega)]
  -- Step A: Eliminate q3z from [X^5] = 0
  have hJexp0 := deg3_jac_expand a1 a0 q3z q2z q1z q0z
  rw [← hPZ_eq, ← hQZ_eq, hjacZ] at hJexp0
  have hdq3 : dY q3z = 0 := by
    apply L1_cancel_nat_smul (m := 3) (by decide)
    have h := congrArg (fun F => F.coeff 5) hJexp0
    simp only [Polynomial.coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C,
      Nat.reduceEqDiff, ↓reduceIte, add_zero] at h
    exact h.symm
  obtain ⟨c3, hc3⟩ := (dY_eq_zero_iff q3z).mp hdq3
  -- Replace Q_Z by Q_Z' = Q_Z - C (single 0 c3) * P_Z so X^3 coeff is 0
  let q1' : L1 k := q1z - single 0 c3 * a1
  let q0' : L1 k := q0z - single 0 c3 * a0
  let Q_Z' : (L1 k)[X] := X ^ 4 + C (0 : L1 k) * X ^ 3 + C q2z * X ^ 2 + C q1' * X + C q0'
  have hQZ'_def : Q_Z' = Q_Z - C (single 0 c3) * P_Z := by
    rw [hQZ_eq, hPZ_eq, hc3]
    dsimp only [Q_Z', q1', q0']
    simp only [map_zero, zero_mul, map_sub, map_mul]
    ring
  have hjacZ' : L1jac P_Z Q_Z' = C (single (-6) c') * X + C (single (-3) (-c') * h) := by
    rw [hQZ'_def]
    have hsub : L1jac P_Z (Q_Z - C (single 0 c3) * P_Z) = L1jac P_Z Q_Z := by
      simp only [L1jac, derivative_mul, derivative_C, zero_mul, zero_add,
        map_sub, dYP_mul, dYP_C, dY_single_zero, map_zero, zero_mul, zero_add]
      ring
    rw [hsub, hjacZ]
  have hJexp := deg3_jac_expand a1 a0 0 q2z q1' q0'
  rw [← hPZ_eq, show (X ^ 4 + C (0 : L1 k) * X ^ 3 + C q2z * X ^ 2 + C q1' * X + C q0') = Q_Z' from rfl,
    hjacZ'] at hJexp
  have halg : ∀ r : k, (single (0 : ℤ) r : L1 k) = algebraMap k (L1 k) r := fun _ => rfl
  -- Step B: Solve [X^4], [X^3], [X^2] = 0 for q2z, q1', q0'
  have he4 : (3 : k) • dY q2z - (4 : k) • dY a1 = 0 := by
    have h := congrArg (fun F => F.coeff 4) hJexp
    simp only [Polynomial.coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C,
      Nat.reduceEqDiff, ↓reduceIte, add_zero, zero_add] at h
    exact h.symm
  have hdq2 : dY (q2z - ((4 : k) / 3) • a1) = 0 := by
    apply L1_cancel_nat_smul (m := 3) (by decide)
    rw [map_sub, map_smul, smul_sub, smul_smul]; norm_num; exact he4
  obtain ⟨c2, hc2⟩ := (dY_eq_zero_iff _).mp hdq2
  have hq2_eq : q2z = ((4 : k) / 3) • a1 + single 0 c2 :=
    eq_add_of_sub_eq' (by simpa [add_comm] using hc2)
  have hdq2_val : dY q2z = ((4 : k) / 3) • dY a1 := by
    rw [hq2_eq, map_add, map_smul, dY_single_zero, add_zero]
  have he3 : (3 : k) • dY q1' - (4 : k) • dY a0 = 0 := by
    have h := congrArg (fun F => F.coeff 3) hJexp
    simp only [Polynomial.coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C,
      Nat.reduceEqDiff, ↓reduceIte, add_zero, zero_add, map_zero, mul_zero, zero_mul,
      smul_zero, sub_zero] at h
    exact h.symm
  have hdq1 : dY (q1' - ((4 : k) / 3) • a0) = 0 := by
    apply L1_cancel_nat_smul (m := 3) (by decide)
    rw [map_sub, map_smul, smul_sub, smul_smul]; norm_num; exact he3
  obtain ⟨c1, hc1⟩ := (dY_eq_zero_iff _).mp hdq1
  have hq1_eq : q1' = ((4 : k) / 3) • a0 + single 0 c1 :=
    eq_add_of_sub_eq' (by simpa [add_comm] using hc1)
  have hdq1_val : dY q1' = ((4 : k) / 3) • dY a0 := by
    rw [hq1_eq, map_add, map_smul, dY_single_zero, add_zero]
  have he2 : (3 : k) • dY q0' + a1 * dY q2z - (2 : k) • (dY a1 * q2z) = 0 := by
    have h := congrArg (fun F => F.coeff 2) hJexp
    simp only [Polynomial.coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C,
      Nat.reduceEqDiff, ↓reduceIte, add_zero, zero_add, map_zero, mul_zero, zero_mul,
      smul_zero, sub_zero] at h
    exact h.symm
  have hdq0 : dY (q0' - (((2 : k) / 9) • (a1 * a1) + ((2 : k) / 3 * c2) • a1)) = 0 := by
    rw [hdq2_val, hq2_eq, halg] at he2
    have h9z := deg3_alg_q0 a1 (dY a1) (dY q0') c2 he2
    apply L1_cancel_nat_smul (m := 9) (by decide)
    simpa only [map_sub, map_add, map_smul, dY_mul, Nat.cast_ofNat] using h9z
  obtain ⟨c0, hc0⟩ := (dY_eq_zero_iff _).mp hdq0
  have hq0_eq : q0' = ((2 : k) / 9) • (a1 * a1) + ((2 : k) / 3 * c2) • a1 + single 0 c0 :=
    eq_add_of_sub_eq' (by simpa [add_comm] using hc0)
  have hdq0_val : dY q0' = ((2 : k) / 9) • (dY a1 * a1 + a1 * dY a1) + ((2 : k) / 3 * c2) • dY a1 := by
    rw [hq0_eq, map_add, map_add, map_smul, map_smul, dY_mul, dY_single_zero, add_zero]
  -- Step C: Extract [X^1] and [X^0] equations
  have he1 : a1 * dY q1' - dY a1 * q1' - (2 : k) • (dY a0 * q2z) = single (-6) c' := by
    have h := congrArg (fun F => F.coeff 1) hJexp
    simp only [Polynomial.coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C,
      Nat.reduceEqDiff, ↓reduceIte, add_zero, zero_add] at h
    exact h.symm
  have he0 : a1 * dY q0' - dY a0 * q1' = single (-3) (-c') * h := by
    have h := congrArg (fun F => F.coeff 0) hJexp
    simp only [Polynomial.coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C,
      Nat.reduceEqDiff, ↓reduceIte, add_zero, zero_add] at h
    exact h.symm
  -- Step D: Define M_L, N_L and integrate M_L * N_L
  let M_L : L1 k := (2 : k) • a1 + single 0 (3 * c2)
  let N_L : L1 k := (4 : k) • a0 + single 0 (3 * c1)
  have hdMN : dY (M_L * N_L) = single (-6) (-(6 * c')) := by
    have h1 := deg3_alg_e1 a1 a0 (dY a1) (dY a0) c2 c1
    simp only [← halg] at h1
    rw [← hdq1_val, ← hq1_eq, ← hq2_eq, he1] at h1
    have h2 : dY (M_L * N_L) = ((2 : k) • dY a1) * ((4 : k) • a0 + single 0 (3 * c1)) +
        ((2 : k) • a1 + single 0 (3 * c2)) * ((4 : k) • dY a0) := by
      dsimp only [M_L, N_L]
      rw [dY_mul, map_add, map_add, map_smul, map_smul, dY_single_zero, dY_single_zero, add_zero, add_zero]
    rw [← h2] at h1
    have h3 : (6 : k) • (single (-6) c' : L1 k) = single (-6) (6 * c') := by
      rw [smul_single, smul_eq_mul]
    rw [h3] at h1
    rw [eq_neg_of_add_eq_zero_right h1, single_neg]
  have hdMN' : dY (M_L * N_L) = single (-(((5 : ℕ) : ℤ) + 1)) (-(6 * c')) := by
    rw [show -(((5 : ℕ) : ℤ) + 1) = -6 by decide]; exact hdMN
  obtain ⟨s0, hMN_eq⟩ := dY_eq_single_neg (m := 5) (by decide) hdMN'
  have hMN_form : M_L * N_L = single (-5) ((6 : k) * c' / 5) + single 0 s0 := by
    have hsimp : -(-(6 * c')) / ((5 : ℕ) : k) = (6 : k) * c' / 5 := by push_cast; ring
    simpa [hsimp] using hMN_eq
  let J0 : L1 k := (4 : k) • (M_L * M_L * M_L) - (18 * c2) • (M_L * M_L) - (9 : k) • (N_L * N_L)
  have hdJ0 : dY J0 = single (-3) (-216 * c') * h := by
    have h1 := deg3_alg_e0 a1 a0 (dY a1) (dY a0) c2 c1
    simp only [← halg] at h1
    rw [← hdq0_val, ← hq1_eq, he0] at h1
    have h2 : dY J0 = (4 : k) • ((((2 : k) • dY a1) * M_L + M_L * ((2 : k) • dY a1)) * M_L +
        M_L * M_L * ((2 : k) • dY a1)) -
        (18 * c2) • (((2 : k) • dY a1) * M_L + M_L * ((2 : k) • dY a1)) -
        (9 : k) • (((4 : k) • dY a0) * N_L + N_L * ((4 : k) • dY a0)) := by
      dsimp only [J0, M_L, N_L]
      simp only [map_sub, map_smul, dY_mul, map_add, dY_single_zero, add_zero]
    rw [h2, ← h1, ← smul_mul_assoc, smul_single, smul_eq_mul]
    congr 2; ring
  have hlin_eval : lin.eval (single 3 1 * h) = 0 := by
    dsimp only [lin]
    simp only [eval_add, eval_mul, eval_C, eval_X]
    rw [← mul_assoc, L1_single_mul_single]
    norm_num
  have hPZ_eval : single 9 1 * (h * h * h) + single 3 1 * (a1 * h) + a0 = p0 := by
    have h1 : P_Z.eval (single 3 1 * h) = p0 := by
      dsimp only [P_Z]
      rw [eval_comp, hlin_eval]
      simp [P_L]
    rw [hPZ_eq] at h1
    simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X] at h1
    have hp3 : (single 3 (1 : k) * h) ^ 3 = single 9 1 * (h * h * h) := by
      rw [mul_pow, single_pow, show (3 : ℕ) • (3 : ℤ) = 9 by decide, one_pow]; ring
    rw [hp3] at h1
    linear_combination h1
  have hQZ'_eval : single 12 1 * (h * h * (h * h)) + single 6 1 * (q2z * (h * h)) +
      single 3 1 * (q1' * h) + q0' = q0 - single 0 c3 * p0 := by
    have h1 : Q_Z'.eval (single 3 1 * h) = q0 - single 0 c3 * p0 := by
      rw [hQZ'_def]
      simp only [eval_sub, eval_mul, eval_C]
      dsimp only [Q_Z, P_Z]
      rw [eval_comp, eval_comp, hlin_eval]
      simp [Q_L, P_L]
    dsimp only [Q_Z'] at h1
    simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, zero_mul, add_zero] at h1
    have hp4 : (single 3 (1 : k) * h) ^ 4 = single 12 1 * (h * h * (h * h)) := by
      rw [mul_pow, single_pow, show (4 : ℕ) • (3 : ℤ) = 12 by decide, one_pow]; ring
    have hp2 : (single 3 (1 : k) * h) ^ 2 = single 6 1 * (h * h) := by
      rw [mul_pow, single_pow, show (2 : ℕ) • (3 : ℤ) = 6 by decide, one_pow]; ring
    rw [hp4, hp2] at h1
    linear_combination h1
  exact ⟨h, a1, a0, q2z, q1', q0', c3, c2, c1, c0, s0, hh_lo, hh_hi, hh_top, ha1_lo, ha0_lo,
    hq2_eq, hq1_eq, hq0_eq, hMN_form, hdJ0, hPZ_eval, hQZ'_eval⟩

private theorem deg34_L1_contra {p2 p1 p0 q3 q2 q1 q0 : L1 k} {c' : k}
    (hc' : c' ≠ 0)
    (hp2_lo : ∀ n : ℤ, n < 5 → p2.coeff n = 0)
    (hp2_hi : ∀ n : ℤ, 10 < n → p2.coeff n = 0)
    (hp2_top : p2.coeff 10 ≠ 0)
    (hp1_lo : ∀ n : ℤ, n < 1 → p1.coeff n = 0)
    (hp0_lo : ∀ n : ℤ, n < 0 → p0.coeff n = 0)
    (hq0_lo : ∀ n : ℤ, n < 0 → q0.coeff n = 0)
    (hjac : L1jac
      (C (single 9 1) * X ^ 3 + C p2 * X ^ 2 + C p1 * X + C p0)
      (C (single 12 1) * X ^ 4 + C q3 * X ^ 3 + C q2 * X ^ 2 + C q1 * X + C q0) =
      C (single 0 c') * X) : False := by
  obtain ⟨h, a1, a0, q2z, q1', q0', c3, c2, c1, c0, s0, hh_lo, hh_hi, hh_top, ha1_lo, ha0_lo,
    hq2_eq, hq1_eq, hq0_eq, hMN_form, hdJ0, hPZ_eval, hQZ'_eval⟩ :=
    deg34_solve_MN hp2_lo hp2_hi hp2_top hp1_lo hp0_lo hjac
  let s5 : k := (6 : k) * c' / 5
  have hs5_ne : s5 ≠ 0 := div_ne_zero (mul_ne_zero (by norm_num) hc') (by norm_num)
  let M_L : L1 k := (2 : k) • a1 + single 0 (3 * c2)
  let N_L : L1 k := (4 : k) • a0 + single 0 (3 * c1)
  change M_L * N_L = single (-5) s5 + single 0 s0 at hMN_form
  let J0 : L1 k := (4 : k) • (M_L * M_L * M_L) - (18 * c2) • (M_L * M_L) - (9 : k) • (N_L * N_L)
  change dY J0 = single (-3) (-216 * c') * h at hdJ0
  -- Step E: Polynomial lift M, N in k[X]
  have hML_lo : ∀ n : ℤ, n < -2 → M_L.coeff n = 0 :=
    L1_coeff_zero_add (L1_coeff_zero_smul 2 ha1_lo) (L1_coeff_zero_single (by decide))
  have hNL_lo : ∀ n : ℤ, n < -3 → N_L.coeff n = 0 :=
    L1_coeff_zero_add (L1_coeff_zero_smul 4 ha0_lo) (L1_coeff_zero_single (by decide))
  obtain ⟨M, hM_emb, hM_coeff⟩ := L1_to_poly_of_lower_bound (f := M_L) (lo := -2)
    (fun n hn => by by_contra hlt; exact Finsupp.mem_support_iff.mp hn (hML_lo n (by omega)))
  obtain ⟨N, hN_emb, hN_coeff⟩ := L1_to_poly_of_lower_bound (f := N_L) (lo := -3)
    (fun n hn => by by_contra hlt; exact Finsupp.mem_support_iff.mp hn (hNL_lo n (by omega)))
  have hMN_poly : M * N = C s5 + C s0 * X ^ 5 := by
    apply embedY_injective
    rw [map_mul, hM_emb, hN_emb, map_add, map_mul, map_pow]
    have h1 : single (-(-2 : ℤ)) (1 : k) * M_L * (single (-(-3 : ℤ)) 1 * N_L) =
        single 5 1 * (M_L * N_L) := by
      calc single (-(-2 : ℤ)) (1 : k) * M_L * (single (-(-3 : ℤ)) 1 * N_L)
          = (single 2 (1 : k) * single 3 1) * (M_L * N_L) := by ring
        _ = single 5 1 * (M_L * N_L) := by rw [L1_single_mul_single]; norm_num
    rw [h1, hMN_form, mul_add, L1_single_mul_single, L1_single_mul_single]
    have hC5 : embedY (C s5 : k[X]) = single 0 s5 := by
      rw [← monomial_zero_left, embedY_monomial]; simp
    have hC0 : embedY (C s0 : k[X]) = single 0 s0 := by
      rw [← monomial_zero_left, embedY_monomial]; simp
    have hX : embedY (X : k[X]) = single 1 1 := by
      rw [← monomial_one_one_eq_X, embedY_monomial]; simp
    rw [hC5, hC0, hX, single_pow, L1_single_mul_single]
    norm_num
  have hM_ne : M ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hMN_poly
    have hc := congrArg (fun p : k[X] => p.coeff 0) hMN_poly
    simp [coeff_X_pow] at hc; exact hs5_ne hc.symm
  have hN_ne : N ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hMN_poly
    have hc := congrArg (fun p : k[X] => p.coeff 0) hMN_poly
    simp [coeff_X_pow] at hc; exact hs5_ne hc.symm
  -- Step F: Define Kpoly and force (deg M, deg N) = (2, 3)
  let Kpoly : k[X] := C 4 * M ^ 3 - C (18 * c2) * X ^ 2 * M ^ 2 - C 9 * N ^ 2
  have hK_emb : embedY Kpoly = single 6 1 * J0 := by
    dsimp only [Kpoly, J0]
    have hM2 : embedY M = single 2 1 * M_L := by simpa using hM_emb
    have hN3 : embedY N = single 3 1 * N_L := by simpa using hN_emb
    have hC : ∀ r : k, embedY (C r : k[X]) = single 0 r := fun r => by
      rw [← monomial_zero_left, embedY_monomial]; simp
    have hX : embedY (X : k[X]) = single 1 1 := by
      rw [← monomial_one_one_eq_X, embedY_monomial]; simp
    have ht1 : embedY (C (4 : k) * M ^ 3) = single 6 1 * ((4 : k) • (M_L * M_L * M_L)) := by
      rw [map_mul, map_pow, hC, hM2, L1_smul_eq_single_mul, mul_pow, single_pow,
        show (3 : ℕ) • (2 : ℤ) = 6 by decide, one_pow]
      calc single 0 (4 : k) * (single 6 1 * M_L ^ 3)
          = (single 0 (4 : k) * single 6 1) * (M_L * M_L * M_L) := by ring
        _ = (single 6 1 * single 0 4) * (M_L * M_L * M_L) := by
              rw [L1_single_mul_single, L1_single_mul_single]; norm_num
        _ = single 6 1 * (single 0 4 * (M_L * M_L * M_L)) := by ring
    have ht2 : embedY (C (18 * c2) * X ^ 2 * M ^ 2) = single 6 1 * ((18 * c2) • (M_L * M_L)) := by
      rw [map_mul, map_mul, map_pow, map_pow, hC, hX, hM2, L1_smul_eq_single_mul,
        mul_pow, single_pow, single_pow, show (2 : ℕ) • (1 : ℤ) = 2 by decide,
        show (2 : ℕ) • (2 : ℤ) = 4 by decide, one_pow]
      calc single 0 (18 * c2) * single 2 1 * (single 4 1 * M_L ^ 2)
          = (single 0 (18 * c2) * single 2 1 * single 4 1) * (M_L * M_L) := by ring
        _ = (single 6 1 * single 0 (18 * c2)) * (M_L * M_L) := by
              rw [L1_single_mul_single, L1_single_mul_single, L1_single_mul_single]
              congr 1; ring
        _ = single 6 1 * (single 0 (18 * c2) * (M_L * M_L)) := by ring
    have ht3 : embedY (C (9 : k) * N ^ 2) = single 6 1 * ((9 : k) • (N_L * N_L)) := by
      rw [map_mul, map_pow, hC, hN3, L1_smul_eq_single_mul, mul_pow, single_pow,
        show (2 : ℕ) • (3 : ℤ) = 6 by decide, one_pow]
      calc single 0 (9 : k) * (single 6 1 * N_L ^ 2)
          = (single 0 (9 : k) * single 6 1) * (N_L * N_L) := by ring
        _ = (single 6 1 * single 0 9) * (N_L * N_L) := by
              rw [L1_single_mul_single, L1_single_mul_single]; norm_num
        _ = single 6 1 * (single 0 9 * (N_L * N_L)) := by ring
    rw [map_sub, map_sub, ht1, ht2, ht3, mul_sub, mul_sub]
  have hK_coeff : ∀ r : ℕ, Kpoly.coeff r = J0.coeff ((r : ℤ) - 6) := by
    intro r
    have hc := congrArg (fun f : L1 k => f.coeff (r : ℤ)) hK_emb
    rw [embedY_coeff, ite_eq_left (by omega), Int.toNat_natCast, L1_single_mul_coeff, one_mul] at hc
    exact hc
  have hK_deg_le6 : ∀ r : ℕ, 6 < r → Kpoly.coeff r = 0 := by
    intro r hr
    rw [hK_coeff]
    have hd := congrArg (fun f : L1 k => f.coeff ((r : ℤ) - 7)) hdJ0
    rw [dY_coeff, show (r : ℤ) - 7 + 1 = (r : ℤ) - 6 by ring, L1_single_mul_coeff,
      hh_hi ((r : ℤ) - 7 - (-3)) (by omega), mul_zero] at hd
    exact (mul_eq_zero.mp hd).resolve_left (Int.cast_ne_zero.mpr (by omega))
  have hK_c5_ne : Kpoly.coeff 5 ≠ 0 := by
    rw [hK_coeff]
    have hd := congrArg (fun f : L1 k => f.coeff (-2)) hdJ0
    rw [dY_coeff, show (-2 : ℤ) + 1 = -1 by decide, L1_single_mul_coeff,
      show (-2 : ℤ) - (-3) = 1 by decide] at hd
    have hne : ((-1 : ℤ) : k) * J0.coeff (-1) ≠ 0 := by
      rw [hd]; exact mul_ne_zero (mul_ne_zero (by norm_num) hc') hh_top
    intro h0
    rw [show ((5 : ℕ) : ℤ) - 6 = -1 by decide] at h0
    rw [h0, mul_zero] at hne
    exact hne rfl
  have hs0_ne : s0 ≠ 0 := by
    intro hs0
    rw [hs0, map_zero, zero_mul, add_zero] at hMN_poly
    have hdeg_sum : M.natDegree + N.natDegree = 0 := by
      rw [← natDegree_mul hM_ne hN_ne, hMN_poly, natDegree_C]
    have hMd0 : M.natDegree = 0 := by omega
    have hNd0 : N.natDegree = 0 := by omega
    have hK_le2 : Kpoly.natDegree ≤ 2 := by
      dsimp only [Kpoly]
      have h1 : (C (4 : k) * M ^ 3).natDegree ≤ 0 :=
        (natDegree_C_mul_le _ _).trans ((natDegree_pow_le).trans (by omega))
      have h2 : (C (18 * c2) * X ^ 2 * M ^ 2).natDegree ≤ 2 := by
        rw [mul_assoc]
        refine (natDegree_C_mul_le _ _).trans ((natDegree_mul_le).trans ?_)
        have := natDegree_X_pow_le (R := k) 2
        have : (M ^ 2).natDegree ≤ 0 := (natDegree_pow_le).trans (by omega)
        omega
      have h3 : (C (9 : k) * N ^ 2).natDegree ≤ 0 :=
        (natDegree_C_mul_le _ _).trans ((natDegree_pow_le).trans (by omega))
      exact (natDegree_sub_le _ _).trans (max_le ((natDegree_sub_le _ _).trans (max_le (by omega) h2)) (by omega))
    exact hK_c5_ne (coeff_eq_zero_of_natDegree_lt (by omega))
  have hdeg_sum : M.natDegree + N.natDegree = 5 := by
    rw [← natDegree_mul hM_ne hN_ne, hMN_poly]
    have h1 : (C s0 * X ^ 5).natDegree = 5 := by
      rw [natDegree_C_mul hs0_ne, natDegree_X_pow]
    have h2 : (C s5 : k[X]).natDegree < (C s0 * X ^ 5).natDegree := by
      rw [natDegree_C, h1]; decide
    rw [add_comm, natDegree_add_eq_left_of_natDegree_lt h2, h1]
  have hM_deg2 : M.natDegree = 2 := by
    by_contra hne2
    by_cases hge3 : 3 ≤ M.natDegree
    · have hc0 := hK_deg_le6 (3 * M.natDegree) (by omega)
      dsimp only [Kpoly] at hc0
      rw [Polynomial.coeff_sub, Polynomial.coeff_sub] at hc0
      have hmid0 : (C (18 * c2) * X ^ 2 * M ^ 2).coeff (3 * M.natDegree) = 0 := by
        apply coeff_eq_zero_of_natDegree_lt
        rw [mul_assoc]
        have h1 : (C (18 * c2) * (X ^ 2 * M ^ 2)).natDegree ≤ (X ^ 2 * M ^ 2).natDegree :=
          natDegree_C_mul_le _ _
        have h2 : (X ^ 2 * M ^ 2).natDegree ≤ (X ^ 2 : k[X]).natDegree + (M ^ 2).natDegree :=
          natDegree_mul_le
        have h3 : (X ^ 2 : k[X]).natDegree ≤ 2 := natDegree_X_pow_le 2
        have h4 : (M ^ 2).natDegree ≤ 2 * M.natDegree := natDegree_pow_le
        omega
      have hlast0 : (C (9 : k) * N ^ 2).coeff (3 * M.natDegree) = 0 := by
        apply coeff_eq_zero_of_natDegree_lt
        have h1 : (C (9 : k) * N ^ 2).natDegree ≤ (N ^ 2).natDegree := natDegree_C_mul_le _ _
        have h2 : (N ^ 2).natDegree ≤ 2 * N.natDegree := natDegree_pow_le
        omega
      rw [hmid0, hlast0, sub_zero, sub_zero, coeff_C_mul] at hc0
      have hlead : (M ^ 3).coeff (3 * M.natDegree) = M.leadingCoeff ^ 3 := by
        have hd : (M ^ 3).natDegree = 3 * M.natDegree := natDegree_pow _ _
        rw [← hd, coeff_natDegree, leadingCoeff_pow]
      rw [hlead] at hc0
      exact mul_ne_zero (by norm_num : (4 : k) ≠ 0) (pow_ne_zero 3 (leadingCoeff_ne_zero.mpr hM_ne)) hc0
    · have hN_ge4 : 4 ≤ N.natDegree := by omega
      have hc0 := hK_deg_le6 (2 * N.natDegree) (by omega)
      dsimp only [Kpoly] at hc0
      rw [Polynomial.coeff_sub, Polynomial.coeff_sub] at hc0
      have hfirst0 : (C (4 : k) * M ^ 3).coeff (2 * N.natDegree) = 0 := by
        apply coeff_eq_zero_of_natDegree_lt
        have h1 : (C (4 : k) * M ^ 3).natDegree ≤ (M ^ 3).natDegree := natDegree_C_mul_le _ _
        have h2 : (M ^ 3).natDegree ≤ 3 * M.natDegree := natDegree_pow_le
        omega
      have hmid0 : (C (18 * c2) * X ^ 2 * M ^ 2).coeff (2 * N.natDegree) = 0 := by
        apply coeff_eq_zero_of_natDegree_lt
        rw [mul_assoc]
        have h1 : (C (18 * c2) * (X ^ 2 * M ^ 2)).natDegree ≤ (X ^ 2 * M ^ 2).natDegree :=
          natDegree_C_mul_le _ _
        have h2 : (X ^ 2 * M ^ 2).natDegree ≤ (X ^ 2 : k[X]).natDegree + (M ^ 2).natDegree :=
          natDegree_mul_le
        have h3 : (X ^ 2 : k[X]).natDegree ≤ 2 := natDegree_X_pow_le 2
        have h4 : (M ^ 2).natDegree ≤ 2 * M.natDegree := natDegree_pow_le
        omega
      rw [hfirst0, hmid0, sub_zero, zero_sub, neg_eq_zero, coeff_C_mul] at hc0
      have hlead : (N ^ 2).coeff (2 * N.natDegree) = N.leadingCoeff ^ 2 := by
        have hd : (N ^ 2).natDegree = 2 * N.natDegree := natDegree_pow _ _
        rw [← hd, coeff_natDegree, leadingCoeff_pow]
      rw [hlead] at hc0
      exact mul_ne_zero (by norm_num : (9 : k) ≠ 0) (pow_ne_zero 2 (leadingCoeff_ne_zero.mpr hN_ne)) hc0
  have hN_deg3 : N.natDegree = 3 := by omega
  -- Step G: Extract m0, m1, m2, n0, n1, n2, n3 and polynomial relations
  let m0 : k := M.coeff 0
  let m1 : k := M.coeff 1
  let m2 : k := M.coeff 2
  let n0 : k := N.coeff 0
  let n1 : k := N.coeff 1
  let n2 : k := N.coeff 2
  let n3 : k := N.coeff 3
  have hm2_ne : m2 ≠ 0 := by
    dsimp only [m2]; rw [← hM_deg2]; exact leadingCoeff_ne_zero.mpr hM_ne
  have hM_exp : M = C m0 + C m1 * X + C m2 * X ^ 2 := by
    ext i
    by_cases hi : i ≤ 2
    · interval_cases i <;> simp [m0, m1, m2, coeff_X]
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      have hR : (C m0 + C m1 * X + C m2 * X ^ 2).natDegree ≤ 2 := by compute_degree!
      rw [coeff_eq_zero_of_natDegree_lt (by omega)]
  have hN_exp : N = C n0 + C n1 * X + C n2 * X ^ 2 + C n3 * X ^ 3 := by
    ext i
    by_cases hi : i ≤ 3
    · interval_cases i <;> simp [n0, n1, n2, n3, coeff_X]
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      have hR : (C n0 + C n1 * X + C n2 * X ^ 2 + C n3 * X ^ 3).natDegree ≤ 3 := by compute_degree!
      rw [coeff_eq_zero_of_natDegree_lt (by omega)]
  have hMN_expand : M * N = C (m0 * n0) + C (m0 * n1 + m1 * n0) * X +
      C (m0 * n2 + m1 * n1 + m2 * n0) * X ^ 2 + C (m0 * n3 + m1 * n2 + m2 * n1) * X ^ 3 +
      C (m1 * n3 + m2 * n2) * X ^ 4 + C (m2 * n3) * X ^ 5 := by
    rw [hM_exp, hN_exp]; simp only [map_add, map_mul]; ring
  rw [hMN_expand] at hMN_poly
  have hmn0 : m0 * n0 = s5 := by
    have h := congrArg (fun p : k[X] => p.coeff 0) hMN_poly
    simp only [Polynomial.coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C,
      Nat.reduceEqDiff, ↓reduceIte, add_zero] at h
    exact h
  have hmn1 : m0 * n1 + m1 * n0 = 0 := by
    have h := congrArg (fun p : k[X] => p.coeff 1) hMN_poly
    simp only [Polynomial.coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C,
      Nat.reduceEqDiff, ↓reduceIte, add_zero, zero_add] at h
    exact h
  have hmn2 : m0 * n2 + m1 * n1 + m2 * n0 = 0 := by
    have h := congrArg (fun p : k[X] => p.coeff 2) hMN_poly
    simp only [Polynomial.coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C,
      Nat.reduceEqDiff, ↓reduceIte, add_zero, zero_add] at h
    exact h
  have hmn4 : m1 * n3 + m2 * n2 = 0 := by
    have h := congrArg (fun p : k[X] => p.coeff 4) hMN_poly
    simp only [Polynomial.coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C,
      Nat.reduceEqDiff, ↓reduceIte, add_zero, zero_add] at h
    exact h
  have hm0_ne : m0 ≠ 0 := fun h0 => hs5_ne (by rw [← hmn0, h0, zero_mul])
  have hn0_ne : n0 ≠ 0 := fun h0 => hs5_ne (by rw [← hmn0, h0, mul_zero])
  -- Relate c' to m0 * n0
  have hc'_eq : 6 * c' = 5 * (m0 * n0) := by
    rw [hmn0]; dsimp only [s5]; field_simp
  -- Extract h4 = h.coeff (-4) and h3 = h.coeff (-3) from hdJ0 at -7 and -6
  let h4 : k := h.coeff (-4)
  let h3 : k := h.coeff (-3)
  have hK0 : Kpoly.coeff 0 = 4 * m0 ^ 3 - 9 * n0 ^ 2 := by
    rw [coeff_zero_eq_eval_zero]
    dsimp only [Kpoly, m0, n0]
    simp only [eval_sub, eval_mul, eval_pow, eval_C, eval_X, coeff_zero_eq_eval_zero]
    ring
  have hK1 : Kpoly.coeff 1 = 12 * m0 ^ 2 * m1 - 18 * n0 * n1 := by
    have hderiv0 : ∀ p : k[X], p.derivative.eval 0 = p.coeff 1 := fun p => by
      rw [← coeff_zero_eq_eval_zero, coeff_derivative]; simp
    rw [← hderiv0 Kpoly]
    dsimp only [Kpoly]
    simp only [derivative_sub, derivative_mul, derivative_pow, derivative_C, derivative_X,
      zero_mul, zero_add, mul_one, eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X,
      hderiv0, ← coeff_zero_eq_eval_zero]
    dsimp only [m0, m1, n0, n1]
    ring
  have heq_h4 : 30 * m0 * n0 * h4 = 4 * m0 ^ 3 - 9 * n0 ^ 2 := by
    have hd := congrArg (fun f : L1 k => f.coeff (-7)) hdJ0
    rw [dY_coeff, show (-7 : ℤ) + 1 = -6 by decide, L1_single_mul_coeff,
      show (-7 : ℤ) - (-3) = -4 by decide] at hd
    have hj6 : J0.coeff (-6) = Kpoly.coeff 0 := by
      rw [hK_coeff]; norm_num
    rw [hj6, hK0] at hd
    push_cast at hd
    have h6 : (-6 : k) * (4 * m0 ^ 3 - 9 * n0 ^ 2) = (-6 : k) * (30 * m0 * n0 * h4) := by
      dsimp only [h4]; linear_combination hd - 36 * h4 * hc'_eq
    exact (mul_left_cancel₀ (by norm_num : (-6 : k) ≠ 0) h6).symm
  have heq_h3 : 6 * m0 * n0 * h3 = 2 * m0 ^ 2 * m1 - 3 * n0 * n1 := by
    have hd := congrArg (fun f : L1 k => f.coeff (-6)) hdJ0
    rw [dY_coeff, show (-6 : ℤ) + 1 = -5 by decide, L1_single_mul_coeff,
      show (-6 : ℤ) - (-3) = -3 by decide] at hd
    have hj5 : J0.coeff (-5) = Kpoly.coeff 1 := by
      rw [hK_coeff]; norm_num
    rw [hj5, hK1] at hd
    push_cast at hd
    have h30 : (-30 : k) * (2 * m0 ^ 2 * m1 - 3 * n0 * n1) = (-30 : k) * (6 * m0 * n0 * h3) := by
      dsimp only [h3]; linear_combination hd - 36 * h3 * hc'_eq
    exact (mul_left_cancel₀ (by norm_num : (-30 : k) ≠ 0) h30).symm
  -- Step H: Relate low coefficients of a1, a0, q2z, q1', q0' to m0, m1, n0, n1
  have ha1_m2 : 2 * a1.coeff (-2) = m0 := by
    have hc := hM_coeff 0
    rw [show (-2 : ℤ) + (0 : ℕ) = -2 by decide] at hc
    change m0 = ((2 : k) • a1 + single 0 (3 * c2)).coeff (-2) at hc
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_smul,
      Finsupp.smul_apply, smul_eq_mul, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
      ite_eq_right (by decide), add_zero] at hc
    exact hc.symm
  have ha1_m1 : 2 * a1.coeff (-1) = m1 := by
    have hc := hM_coeff 1
    rw [show (-2 : ℤ) + (1 : ℕ) = -1 by decide] at hc
    change m1 = ((2 : k) • a1 + single 0 (3 * c2)).coeff (-1) at hc
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_smul,
      Finsupp.smul_apply, smul_eq_mul, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
      ite_eq_right (by decide), add_zero] at hc
    exact hc.symm
  have ha0_m3 : 4 * a0.coeff (-3) = n0 := by
    have hc := hN_coeff 0
    rw [show (-3 : ℤ) + (0 : ℕ) = -3 by decide] at hc
    change n0 = ((4 : k) • a0 + single 0 (3 * c1)).coeff (-3) at hc
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_smul,
      Finsupp.smul_apply, smul_eq_mul, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
      ite_eq_right (by decide), add_zero] at hc
    exact hc.symm
  have ha0_m2 : 4 * a0.coeff (-2) = n1 := by
    have hc := hN_coeff 1
    rw [show (-3 : ℤ) + (1 : ℕ) = -2 by decide] at hc
    change n1 = ((4 : k) • a0 + single 0 (3 * c1)).coeff (-2) at hc
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_smul,
      Finsupp.smul_apply, smul_eq_mul, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
      ite_eq_right (by decide), add_zero] at hc
    exact hc.symm
  -- Step I: Extract coefficients at -3, -2 (from hPZ_eval) and -4 (from hQZ'_eval)
  have hh2_lo : ∀ n : ℤ, n < -8 → (h * h).coeff n = 0 :=
    L1_coeff_zero_mul hh_lo hh_lo
  have hh2_m8 : (h * h).coeff (-8) = h4 * h4 :=
    L1_mul_coeff_bot hh_lo hh_lo
  have hh2_m7 : (h * h).coeff (-7) = 2 * h4 * h3 := by
    have := L1_mul_coeff_bot_succ hh_lo hh_lo
    rw [show (-4 : ℤ) + (-4) + 1 = -7 by decide, show (-4 : ℤ) + 1 = -3 by decide] at this
    dsimp only [h4, h3]; linear_combination this
  have hh3_m12 : (h * h * h).coeff (-12) = h4 ^ 3 := by
    have := L1_mul_coeff_bot hh2_lo hh_lo
    rw [show (-8 : ℤ) + (-4) = -12 by decide, hh2_m8] at this
    dsimp only [h4]; linear_combination this
  have hh3_m11 : (h * h * h).coeff (-11) = 3 * h4 ^ 2 * h3 := by
    have := L1_mul_coeff_bot_succ hh2_lo hh_lo
    rw [show (-8 : ℤ) + (-4) + 1 = -11 by decide, show (-8 : ℤ) + 1 = -7 by decide,
      show (-4 : ℤ) + 1 = -3 by decide, hh2_m8, hh2_m7] at this
    dsimp only [h4, h3]; linear_combination this
  have hh4_m16 : (h * h * (h * h)).coeff (-16) = h4 ^ 4 := by
    have := L1_mul_coeff_bot hh2_lo hh2_lo
    rw [show (-8 : ℤ) + (-8) = -16 by decide, hh2_m8] at this
    linear_combination this
  have hP3 : 4 * h4 ^ 3 + 2 * m0 * h4 + n0 = 0 := by
    have hc := congrArg (fun f : L1 k => f.coeff (-3)) hPZ_eval
    rw [hp0_lo (-3) (by decide), AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      AddMonoidAlgebra.coeff_add, Finsupp.add_apply, L1_single_mul_coeff, L1_single_mul_coeff,
      one_mul, one_mul, show (-3 : ℤ) - 9 = -12 by decide, show (-3 : ℤ) - 3 = -6 by decide,
      hh3_m12, show (-6 : ℤ) = -2 + -4 by decide, L1_mul_coeff_bot ha1_lo hh_lo] at hc
    dsimp only [h4] at hc ⊢
    linear_combination 4 * hc - 2 * h4 * ha1_m2 - ha0_m3
  have hP2 : 12 * h4 ^ 2 * h3 + 2 * m0 * h3 + 2 * m1 * h4 + n1 = 0 := by
    have hc := congrArg (fun f : L1 k => f.coeff (-2)) hPZ_eval
    rw [hp0_lo (-2) (by decide), AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      AddMonoidAlgebra.coeff_add, Finsupp.add_apply, L1_single_mul_coeff, L1_single_mul_coeff,
      one_mul, one_mul, show (-2 : ℤ) - 9 = -11 by decide, show (-2 : ℤ) - 3 = -5 by decide,
      hh3_m11] at hc
    have ha1h := L1_mul_coeff_bot_succ ha1_lo hh_lo
    rw [show (-2 : ℤ) + (-4) + 1 = -5 by decide, show (-2 : ℤ) + 1 = -1 by decide,
      show (-4 : ℤ) + 1 = -3 by decide] at ha1h
    rw [ha1h] at hc
    dsimp only [h4, h3] at hc ⊢
    linear_combination 4 * hc - 2 * h3 * ha1_m2 - 2 * h4 * ha1_m1 - ha0_m2
  have hq2_lo : ∀ n : ℤ, n < -2 → q2z.coeff n = 0 := by
    rw [hq2_eq]
    exact L1_coeff_zero_add (L1_coeff_zero_smul _ ha1_lo) (L1_coeff_zero_single (by decide))
  have hq1_lo : ∀ n : ℤ, n < -3 → q1'.coeff n = 0 := by
    rw [hq1_eq]
    exact L1_coeff_zero_add (L1_coeff_zero_smul _ ha0_lo) (L1_coeff_zero_single (by decide))
  have hq2_m2 : 3 * q2z.coeff (-2) = 2 * m0 := by
    rw [hq2_eq, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_smul,
      Finsupp.smul_apply, smul_eq_mul, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
      ite_eq_right (by decide), add_zero]
    linear_combination 2 * ha1_m2
  have hq1_m3 : 3 * q1'.coeff (-3) = n0 := by
    rw [hq1_eq, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_smul,
      Finsupp.smul_apply, smul_eq_mul, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
      ite_eq_right (by decide), add_zero]
    linear_combination ha0_m3
  have hq0_m4 : 18 * q0'.coeff (-4) = m0 ^ 2 := by
    rw [hq0_eq, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul,
      AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul,
      AddMonoidAlgebra.coeff_single, Finsupp.single_apply, ite_eq_right (by decide), add_zero,
      ha1_lo (-4) (by decide), mul_zero, add_zero, show (-4 : ℤ) = -2 + -2 by decide,
      L1_mul_coeff_bot ha1_lo ha1_lo]
    linear_combination (2 * a1.coeff (-2) + m0) * ha1_m2
  have hQ4 : 18 * h4 ^ 4 + 12 * m0 * h4 ^ 2 + 6 * n0 * h4 + m0 ^ 2 = 0 := by
    have hc := congrArg (fun f : L1 k => f.coeff (-4)) hQZ'_eval
    have hrhs0 : (q0 - single 0 c3 * p0).coeff (-4) = 0 :=
      L1_coeff_zero_sub hq0_lo (fun n hn => L1_coeff_zero_single_mul c3 hp0_lo n (by omega)) (-4) (by decide)
    rw [hrhs0, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      L1_single_mul_coeff, L1_single_mul_coeff, L1_single_mul_coeff,
      one_mul, one_mul, one_mul,
      show (-4 : ℤ) - 12 = -16 by decide, show (-4 : ℤ) - 6 = -10 by decide,
      show (-4 : ℤ) - 3 = -7 by decide,
      hh4_m16, show (-10 : ℤ) = -2 + -8 by decide, L1_mul_coeff_bot hq2_lo hh2_lo, hh2_m8,
      show (-7 : ℤ) = -3 + -4 by decide, L1_mul_coeff_bot hq1_lo hh_lo] at hc
    dsimp only [h4] at hc ⊢
    linear_combination 18 * hc - 6 * h4 ^ 2 * hq2_m2 - 6 * h4 * hq1_m3 - hq0_m4
  exact deg34_certificates hm0_ne hm2_ne hn0_ne heq_h4 heq_h3 hmn1 hmn2 hmn4 hP3 hQ4 hP2

end Deg34Algebra

section Case4864Main

omit [CharZero k] [IsAlgClosed k] in
private theorem poly_eq_C_mul_pow_of_rootMult_48 {R : k[X]} {α : k} {d : ℕ}
    (hR : R ≠ 0) (hdeg : R.natDegree = d) (hrm : R.rootMultiplicity α = d) :
    ∃ a : k, a ≠ 0 ∧ R = C a * (X - C α) ^ d := by
  obtain ⟨S, hS⟩ := pow_rootMultiplicity_dvd R α
  rw [hrm] at hS
  have hS_ne : S ≠ 0 := by intro h; apply hR; rw [hS, h, mul_zero]
  have hS_deg : S.natDegree = 0 := by
    have h1 := congrArg natDegree hS
    rw [hdeg, natDegree_mul (pow_ne_zero d (X_sub_C_ne_zero α)) hS_ne, natDegree_pow,
      natDegree_X_sub_C, mul_one] at h1
    omega
  have hS_C : S = C (S.coeff 0) := eq_C_of_natDegree_eq_zero hS_deg
  have ha_ne : S.coeff 0 ≠ 0 := by
    intro h; apply hS_ne; rw [hS_C, h, map_zero]
  refine ⟨S.coeff 0, ha_ne, ?_⟩
  rw [hS, mul_comm]
  conv_lhs => rw [hS_C]

omit [CharZero k] [IsAlgClosed k] in
private theorem rootMultiplicity_pow_48 (f : k[X]) (hf : f ≠ 0) (z : k) :
    ∀ n : ℕ, (f ^ n).rootMultiplicity z = n * f.rootMultiplicity z
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero n hf) hf),
      rootMultiplicity_pow_48 f hf z n, Nat.succ_mul]

/-- Excludes the corner `(p, q) = (3, 4), (a, b) = (4, 12)` (`deg = (48, 64)`). -/
theorem exclude_4_12_34 {P Q : Plane k} (s0 : StandardPQ P Q 3 4 4 12) : False := by
  -- Step 1: Diagonal center, record step, rotate (4, -1) face to (-1, 4)
  obtain ⟨P', Q', s, hcorner1, hQ_cap1, hQ_corner, hQ_supp⟩ := s0.diagonal_center
  obtain ⟨c, hc, hj⟩ := rotated_bracket (P := P') (Q := Q') s.jacobian
  obtain ⟨dx, dy, g, u, v, f, l, step, hg_root, _⟩ := s.record
  obtain ⟨hx, hy, hg⟩ := step_4_12_34 step
  change 4 - dx = 1 at hx; change 12 - dy = 0 at hy
  have hdy_le : dy ≤ 12 := l.bound
  have hdx : dx = 3 := by omega
  have hdy : dy = 12 := by omega
  subst hdx; subst hdy; subst hg
  obtain ⟨u_root, hu_ne, hu_rm⟩ := hg_root.resolve_left (by decide)
  have hrowP_emb : RowAt 4 (-1) (embed P') 12 (C u * f ^ 3) :=
    reweight (r := 4) (t := -1) (e := 12) (by decide) (by decide) (by simp [start]) (by simp [start]) l.face.left
  have hrowQ_emb : RowAt 4 (-1) (embed Q') 16 (C v * f ^ 4) :=
    reweight (r := 4) (t := -1) (e := 16) (by decide) (by decide) (by simp [start]) (by simp [start]) l.face.right
  obtain ⟨Rp, hRp_eq, hrowP_rot⟩ :=
    rotate_face_general (A := 1) (B := 4) (M := 3) (by decide) (by decide) (by decide) hrowP_emb
  obtain ⟨Rq, hRq_eq, hrowQ_rot⟩ :=
    rotate_face_general (A := 1) (B := 4) (M := 4) (by decide) (by decide) (by decide) hrowQ_emb
  let α : k := u_root ^ 4
  have hα_ne : α ≠ 0 := pow_ne_zero 4 hu_ne
  have hRp_ne : Rp ≠ 0 := by intro h; apply hrowP_emb.nz; rw [hRp_eq, h, zero_comp]
  have hRq_ne : Rq ≠ 0 := by intro h; apply hrowQ_emb.nz; rw [hRq_eq, h, zero_comp]
  have hf_deg : f.natDegree = 12 := l.face.degree
  have hRp_deg : Rp.natDegree = 9 := by
    have h1 := congrArg natDegree hRp_eq
    rw [natDegree_C_mul l.face.scaleP, natDegree_pow, hf_deg, natDegree_comp, natDegree_X_pow] at h1
    omega
  have hRq_deg : Rq.natDegree = 12 := by
    have h1 := congrArg natDegree hRq_eq
    rw [natDegree_C_mul l.face.scaleQ, natDegree_pow, hf_deg, natDegree_comp, natDegree_X_pow] at h1
    omega
  have hRp_rm : Rp.rootMultiplicity α = 9 := by
    have h1 : (C u * f ^ 3).rootMultiplicity u_root = 9 := by
      rw [rootMultiplicity_C_mul l.face.scaleP, rootMultiplicity_pow_48 f l.face.root u_root 3, hu_rm]
    rw [hRp_eq, pullback_order hRp_ne hu_ne (by decide : 0 < 4)] at h1
    exact h1
  have hRq_rm : Rq.rootMultiplicity α = 12 := by
    have h1 : (C v * f ^ 4).rootMultiplicity u_root = 12 := by
      rw [rootMultiplicity_C_mul l.face.scaleQ, rootMultiplicity_pow_48 f l.face.root u_root 4, hu_rm]
    rw [hRq_eq, pullback_order hRq_ne hu_ne (by decide : 0 < 4)] at h1
    exact h1
  obtain ⟨aP, haP_ne, hRp_form⟩ := poly_eq_C_mul_pow_of_rootMult_48 hRp_ne hRp_deg hRp_rm
  obtain ⟨aQ, haQ_ne, hRq_form⟩ := poly_eq_C_mul_pow_of_rootMult_48 hRq_ne hRq_deg hRq_rm
  have hmainP : RowAt (-1) 4 (rotated P') 12 (C aP * X ^ 3 * (X - C α) ^ 9) := by
    have h1 : X ^ 3 * Rp.comp (X ^ 1) = C aP * X ^ 3 * (X - C α) ^ 9 := by
      rw [pow_one, comp_X, hRp_form, ← mul_assoc, mul_comm (X ^ 3)]
    change RowAt (-1) 4 (rotated P') 12 _ at hrowP_rot
    rwa [h1] at hrowP_rot
  have hmainQ : RowAt (-1) 4 (rotated Q') 16 (C aQ * X ^ 4 * (X - C α) ^ 12) := by
    have h1 : X ^ 4 * Rq.comp (X ^ 1) = C aQ * X ^ 4 * (X - C α) ^ 12 := by
      rw [pow_one, comp_X, hRq_form, ← mul_assoc, mul_comm (X ^ 4)]
    change RowAt (-1) 4 (rotated Q') 16 _ at hrowQ_rot
    rwa [h1] at hrowQ_rot
  -- Step 2: Advance to slope (1, -3) via advance_to_three
  have hF_supp0 : ∀ e ∈ (rotated P').coeff.support, e.2 ≤ 3 * 4 := by
    intro e he
    rw [rotated_support] at he
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp he
    exact (s.left w hw).1
  have hgF_deg : (C aP * X ^ 3 * (X - C α) ^ 9).natDegree = 3 * 4 := by
    have h1 : C aP * X ^ 3 ≠ 0 := mul_ne_zero (C_ne_zero.mpr haP_ne) (pow_ne_zero 3 X_ne_zero)
    rw [natDegree_mul h1 (pow_ne_zero 9 (X_sub_C_ne_zero α)), natDegree_C_mul haP_ne,
      natDegree_X_pow, natDegree_pow, natDegree_X_sub_C]
  have hdiv_full : ∀ m : ℕ, 12 ∣ (4 - 1) * m → 3 ∣ m → 3 * 4 ∣ m := by
    intro m h12 h3
    have h4 : 4 ∣ m := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 3) (by simpa using h12)
    exact (by decide : Nat.Coprime 3 4).mul_dvd_of_dvd_of_dvd h3 h4
  obtain ⟨β, hF1_cap3, hG1_cap3, hF1_row4, _, _, hjac1⟩ :=
    advance_to_three (p := 3) (q := 4) (a := 4) (A := 1) (B := 4) (d0 := 12)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hmainP hgF_deg (by decide) (by simp [IsRoot]) (by simp [IsRoot]) hα_ne.symm
      hdiv_full hcorner1 hF_supp0 hQ_cap1 hQ_corner hQ_supp hc hj
  let F1 : L k := shiftMap 2 β (rotated P')
  let G1 : L k := shiftMap 2 β (rotated Q')
  have hG1_row4 : RowAt (-1) 4 G1 16 (C aQ * X ^ 4 * (X - C α) ^ 12) :=
    shiftMap_preserves_neg_face (A := 1) (B := 4) (N := 2) (by decide) (by decide) hmainQ
  -- Step 3: Shift on slope (-1, 4) by α so the corner moves to (24, 9) / (32, 12)
  let F2 : L k := shiftMap 4 α F1
  let G2 : L k := shiftMap 4 α G1
  have hF2_cap3 : capped 1 (-3) 0 F2 := shiftMap_preserves_capped_below (K := 3) (N := 4) (by decide) α hF1_cap3
  have hG2_cap3 : capped 1 (-3) 0 G2 := shiftMap_preserves_capped_below (K := 3) (N := 4) (by decide) α hG1_cap3
  have hF2_row4 : RowAt (-1) 4 F2 12 (C aP * (X + C α) ^ 3 * X ^ 9) := by
    have h := shiftMap_self_row α hF1_row4
    have hcomp : (C aP * X ^ 3 * (X - C α) ^ 9).comp (X + C α) = C aP * (X + C α) ^ 3 * X ^ 9 := by
      simp only [mul_comp, C_comp, pow_comp, sub_comp, X_comp, add_sub_cancel_right]
    rwa [hcomp] at h
  have hG2_row4 : RowAt (-1) 4 G2 16 (C aQ * (X + C α) ^ 4 * X ^ 12) := by
    have h := shiftMap_self_row α hG1_row4
    have hcomp : (C aQ * X ^ 4 * (X - C α) ^ 12).comp (X + C α) = C aQ * (X + C α) ^ 4 * X ^ 12 := by
      simp only [mul_comp, C_comp, pow_comp, sub_comp, X_comp, add_sub_cancel_right]
    rwa [hcomp] at h
  have hjac2 : jac F2 G2 = single (0, 0) c := by
    dsimp only [F2, G2]; rw [shiftMap_jac, hjac1, shiftMap_constant]
  have hF2_corn : F2.coeff (((3 * 8 : ℕ) : ℤ), 3 * 3) ≠ 0 := by
    have hc9 := topRow_coeff (ρ := -1) (σ := 4) (d := ((12 : ℕ) : ℤ)) (by decide)
      (i := 24) (j := 9) (by simp [wt]) F2
    rw [hF2_row4.row] at hc9
    change F2.coeff (24, 9) ≠ 0
    rw [← hc9, mul_comm (C aP * (X + C α) ^ 3), coeff_X_pow_mul', ite_eq_left (le_refl 9),
      Nat.sub_self, coeff_C_mul, coeff_zero_eq_eval_zero, eval_pow, eval_add, eval_X, eval_C, zero_add]
    exact mul_ne_zero haP_ne (pow_ne_zero 3 hα_ne)
  have hG2_corn : G2.coeff (((4 * 8 : ℕ) : ℤ), 4 * 3) ≠ 0 := by
    have hc12 := topRow_coeff (ρ := -1) (σ := 4) (d := ((16 : ℕ) : ℤ)) (by decide)
      (i := 32) (j := 12) (by simp [wt]) G2
    rw [hG2_row4.row] at hc12
    change G2.coeff (32, 12) ≠ 0
    rw [← hc12, mul_comm (C aQ * (X + C α) ^ 4), coeff_X_pow_mul', ite_eq_left (le_refl 12),
      Nat.sub_self, coeff_C_mul, coeff_zero_eq_eval_zero, eval_pow, eval_add, eval_X, eval_C, zero_add]
    exact mul_ne_zero haQ_ne (pow_ne_zero 4 hα_ne)
  have hF2_clear : ∀ e ∈ F2.coeff.support,
      wt (-1) 4 e = (3 : ℤ) * ((-1) * (8 : ℤ) + 4 * (3 : ℤ)) → 3 * 3 ≤ e.2 := by
    intro e he hwt
    have hnz := Finsupp.mem_support_iff.mp he
    have hc_eq := topRow_coeff (ρ := -1) (σ := 4) (d := ((12 : ℕ) : ℤ)) (by decide)
      (i := e.1) (j := e.2) (by simpa using hwt) F2
    rw [hF2_row4.row] at hc_eq
    have hne : (C aP * (X + C α) ^ 3 * X ^ 9).coeff e.2 ≠ 0 := hc_eq.symm ▸ hnz
    rw [mul_comm (C aP * (X + C α) ^ 3), coeff_X_pow_mul'] at hne
    by_contra hlt
    rw [ite_eq_right (by omega)] at hne
    exact hne rfl
  have hG2_clear : ∀ e ∈ G2.coeff.support,
      wt (-1) 4 e = (4 : ℤ) * ((-1) * (8 : ℤ) + 4 * (3 : ℤ)) → 4 * 3 ≤ e.2 := by
    intro e he hwt
    have hnz := Finsupp.mem_support_iff.mp he
    have hc_eq := topRow_coeff (ρ := -1) (σ := 4) (d := ((16 : ℕ) : ℤ)) (by decide)
      (i := e.1) (j := e.2) (by simpa using hwt) G2
    rw [hG2_row4.row] at hc_eq
    have hne : (C aQ * (X + C α) ^ 4 * X ^ 12).coeff e.2 ≠ 0 := hc_eq.symm ▸ hnz
    rw [mul_comm (C aQ * (X + C α) ^ 4), coeff_X_pow_mul'] at hne
    by_contra hlt
    rw [ite_eq_right (by omega)] at hne
    exact hne rfl
  -- Step 4: Sweep lower slopes (-1, 4) -> (-1, 3) -> shift -> (-4, 11)
  have ⟨hF2_cap_m13, hG2_cap_m13⟩ :=
    coprime_lower_sweep (p := 3) (q := 4) (i0 := 8) (j0 := 3) (Rhi := 1) (Shi := 4) (Rlo := 1) (Slo := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (fun n => by omega)
      (by simpa using hF2_row4.cap) (by simpa using hG2_row4.cap)
      hF2_clear hG2_clear hF2_corn hG2_corn hc hjac2
  obtain ⟨γ, a3, b3, ha3_ne, hb3_ne, hF3_row3_raw, hG3_row3_raw, hF3_corn, hG3_corn,
      hF3_clear, hG3_clear, hjac3⟩ :=
    integer_slope_shift (p := 3) (q := 4) (i0 := 8) (j0 := 3) (n := 3) (Rhi := 1) (Shi := 4)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
      (by simpa using hF2_row4.cap) (by simpa using hG2_row4.cap)
      hF2_cap_m13 hG2_cap_m13 hF2_corn hG2_corn hc hjac2
  let F3 : L k := shiftMap 3 γ F2
  let G3 : L k := shiftMap 3 γ G2
  have hF3_row3 : RowAt (-1) 3 F3 3 (C a3 * X ^ 9) := by simpa using hF3_row3_raw
  have hG3_row3 : RowAt (-1) 3 G3 4 (C b3 * X ^ 12) := by simpa using hG3_row3_raw
  have hF3_cap_below : capped 1 (-3) 0 F3 := shiftMap_preserves_capped_below (K := 3) (N := 3) (by decide) γ hF2_cap3
  have hG3_cap_below : capped 1 (-3) 0 G3 := shiftMap_preserves_capped_below (K := 3) (N := 3) (by decide) γ hG2_cap3
  have hF3_row4 : RowAt (-1) 4 F3 12 (C aP * (X + C α) ^ 3 * X ^ 9) :=
    shiftMap_preserves_neg_face (A := 1) (B := 4) (N := 3) (by decide) (by decide) hF2_row4
  have ⟨hF3_cap411, _⟩ :=
    coprime_lower_sweep (p := 3) (q := 4) (i0 := 8) (j0 := 3) (Rhi := 1) (Shi := 3) (Rlo := 4) (Slo := 11)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (fun n => by omega)
      (by simpa using hF3_row3.cap) (by simpa using hG3_row3.cap)
      hF3_clear hG3_clear hF3_corn hG3_corn hc hjac3
  -- Step 5: Realize as polynomials P0, Q0 in k[Y][X] via realizeK 3 and lift to (L1 k)[X]
  obtain ⟨P0, hP0_ins, hP0_coeff⟩ := realizeK 3 F3 hF3_cap_below
  obtain ⟨Q0, hQ0_ins, hQ0_coeff⟩ := realizeK 3 G3 hG3_cap_below
  have hjac0 : jac9 P0 Q0 = monomial 1 (C (-c)) :=
    realizeK_jac (K := 3) (by decide) hP0_ins hQ0_ins hjac3
  have hP0_hi : ∀ i : ℕ, 3 < i → P0.coeff i = 0 := by
    intro i hi
    ext j
    rw [hP0_coeff, Polynomial.coeff_zero]
    by_contra hne
    have hc3 := hF3_row3.cap _ (Finsupp.mem_support_iff.mpr hne)
    simp only [wt] at hc3
    omega
  have hQ0_hi : ∀ i : ℕ, 4 < i → Q0.coeff i = 0 := by
    intro i hi
    ext j
    rw [hQ0_coeff, Polynomial.coeff_zero]
    by_contra hne
    have hc4 := hG3_row3.cap _ (Finsupp.mem_support_iff.mpr hne)
    simp only [wt] at hc4
    omega
  have hP0_c3 : P0.coeff 3 = C a3 * X ^ 9 := by
    ext j
    rw [hP0_coeff]
    have ht := topRow_coeff (ρ := -1) (σ := 3) (d := ((3 : ℕ) : ℤ)) (by decide)
      (i := ((3 : ℕ) : ℤ) * (j : ℤ) - ((3 : ℕ) : ℤ)) (j := j) (by simp [wt]) F3
    rw [hF3_row3.row] at ht
    exact ht.symm
  have hQ0_c4 : Q0.coeff 4 = C b3 * X ^ 12 := by
    ext j
    rw [hQ0_coeff]
    have ht := topRow_coeff (ρ := -1) (σ := 3) (d := ((4 : ℕ) : ℤ)) (by decide)
      (i := ((3 : ℕ) : ℤ) * (j : ℤ) - ((4 : ℕ) : ℤ)) (j := j) (by simp [wt]) G3
    rw [hG3_row3.row] at ht
    exact ht.symm
  have hP0_expand : P0 = C (C a3 * X ^ 9) * X ^ 3 + C (P0.coeff 2) * X ^ 2 +
      C (P0.coeff 1) * X + C (P0.coeff 0) := by
    have hcoeff : ∀ i : ℕ, P0.coeff i =
        (C (C a3 * X ^ 9) * X ^ 3 + C (P0.coeff 2) * X ^ 2 +
          C (P0.coeff 1) * X + C (P0.coeff 0)).coeff i := by
      intro i
      by_cases hi : i ≤ 3
      · interval_cases i <;>
          simp only [Polynomial.coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C,
            Nat.reduceEqDiff, ↓reduceIte, add_zero, zero_add, hP0_c3]
      · rw [hP0_hi i (by omega)]
        have hR : (C (C a3 * X ^ 9) * X ^ 3 + C (P0.coeff 2) * X ^ 2 +
            C (P0.coeff 1) * X + C (P0.coeff 0)).natDegree ≤ 3 := by compute_degree!
        rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    ext i j; rw [hcoeff i]
  have hQ0_expand : Q0 = C (C b3 * X ^ 12) * X ^ 4 + C (Q0.coeff 3) * X ^ 3 +
      C (Q0.coeff 2) * X ^ 2 + C (Q0.coeff 1) * X + C (Q0.coeff 0) := by
    have hcoeff : ∀ i : ℕ, Q0.coeff i =
        (C (C b3 * X ^ 12) * X ^ 4 + C (Q0.coeff 3) * X ^ 3 +
          C (Q0.coeff 2) * X ^ 2 + C (Q0.coeff 1) * X + C (Q0.coeff 0)).coeff i := by
      intro i
      by_cases hi : i ≤ 4
      · interval_cases i <;>
          simp only [Polynomial.coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C,
            Nat.reduceEqDiff, ↓reduceIte, add_zero, zero_add, hQ0_c4]
      · rw [hQ0_hi i (by omega)]
        have hR : (C (C b3 * X ^ 12) * X ^ 4 + C (Q0.coeff 3) * X ^ 3 +
            C (Q0.coeff 2) * X ^ 2 + C (Q0.coeff 1) * X + C (Q0.coeff 0)).natDegree ≤ 4 := by
          compute_degree!
        rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    ext i j; rw [hcoeff i]
  -- Lift and rescale to (L1 k)[X]
  let p2 : L1 k := single 0 a3⁻¹ * embedY (P0.coeff 2)
  let p1 : L1 k := single 0 a3⁻¹ * embedY (P0.coeff 1)
  let p0 : L1 k := single 0 a3⁻¹ * embedY (P0.coeff 0)
  let q3 : L1 k := single 0 b3⁻¹ * embedY (Q0.coeff 3)
  let q2 : L1 k := single 0 b3⁻¹ * embedY (Q0.coeff 2)
  let q1 : L1 k := single 0 b3⁻¹ * embedY (Q0.coeff 1)
  let q0 : L1 k := single 0 b3⁻¹ * embedY (Q0.coeff 0)
  have hliftC : ∀ r : k[X], liftL1 (C r) = C (embedY r) := fun r => by
    simp [liftL1]
  have hliftX : liftL1 (X : Polynomial (Polynomial k)) = X := by
    simp [liftL1]
  have hlift_term : ∀ (r : k[X]) (n : ℕ), liftL1 (C r * X ^ n) = C (embedY r) * X ^ n := fun r n => by
    rw [map_mul, map_pow, hliftC, hliftX]
  have hlift_term1 : ∀ (r : k[X]), liftL1 (C r * X) = C (embedY r) * X := fun r => by
    rw [map_mul, hliftC, hliftX]
  have hP_lift : C (single 0 a3⁻¹) * liftL1 P0 =
      C (single 9 1) * X ^ 3 + C p2 * X ^ 2 + C p1 * X + C p0 := by
    conv_lhs => rw [hP0_expand]
    rw [map_add, map_add, map_add, hlift_term, hlift_term, hlift_term1, hliftC,
      mul_add, mul_add, mul_add]
    have hC9 : single 0 a3⁻¹ * embedY (C a3 * X ^ 9) = single 9 1 := by
      rw [show C a3 * (X : k[X]) ^ 9 = monomial 9 a3 by rw [C_mul_X_pow_eq_monomial],
        embedY_monomial, L1_single_mul_single, zero_add, inv_mul_cancel₀ ha3_ne]
      norm_num
    dsimp only [p2, p1, p0]
    simp only [← mul_assoc, ← map_mul, hC9]
  have hQ_lift : C (single 0 b3⁻¹) * liftL1 Q0 =
      C (single 12 1) * X ^ 4 + C q3 * X ^ 3 + C q2 * X ^ 2 + C q1 * X + C q0 := by
    conv_lhs => rw [hQ0_expand]
    rw [map_add, map_add, map_add, map_add, hlift_term, hlift_term, hlift_term, hlift_term1,
      hliftC, mul_add, mul_add, mul_add, mul_add]
    have hC12 : single 0 b3⁻¹ * embedY (C b3 * X ^ 12) = single 12 1 := by
      rw [show C b3 * (X : k[X]) ^ 12 = monomial 12 b3 by rw [C_mul_X_pow_eq_monomial],
        embedY_monomial, L1_single_mul_single, zero_add, inv_mul_cancel₀ hb3_ne]
      norm_num
    dsimp only [q3, q2, q1, q0]
    simp only [← mul_assoc, ← map_mul, hC12]
  let c' : k := -(a3⁻¹ * b3⁻¹ * c)
  have hc'_ne : c' ≠ 0 := neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (inv_ne_zero ha3_ne) (inv_ne_zero hb3_ne)) hc)
  have hjacL : L1jac
      (C (single 9 1) * X ^ 3 + C p2 * X ^ 2 + C p1 * X + C p0)
      (C (single 12 1) * X ^ 4 + C q3 * X ^ 3 + C q2 * X ^ 2 + C q1 * X + C q0) =
      C (single 0 c') * X := by
    rw [← hP_lift, ← hQ_lift]
    have hscale : L1jac (C (single 0 a3⁻¹) * liftL1 P0) (C (single 0 b3⁻¹) * liftL1 Q0) =
        C (single 0 a3⁻¹ * single 0 b3⁻¹) * L1jac (liftL1 P0) (liftL1 Q0) := by
      simp only [L1jac, derivative_mul, derivative_C, zero_mul, zero_add, dYP_mul, dYP_C,
        dY_single_zero, map_zero, zero_mul, zero_add, map_mul]
      ring
    rw [hscale, ← liftL1_jac, hjac0]
    have hm1 : liftL1 (monomial 1 (C (-c) : k[X])) = C (single 0 (-c)) * X := by
      rw [← C_mul_X_pow_eq_monomial, pow_one, map_mul, hliftC, hliftX]
      have hCmc : embedY (C (-c) : k[X]) = single 0 (-c) := by
        rw [← monomial_zero_left, embedY_monomial]; simp
      rw [hCmc]
    rw [hm1, ← mul_assoc, ← map_mul, L1_single_mul_single, L1_single_mul_single]
    congr 2; dsimp only [c']; congr 1; ring
  have hp2_lo : ∀ n : ℤ, n < 5 → p2.coeff n = 0 := by
    intro n hn
    dsimp only [p2]
    rw [L1_single_mul_coeff, sub_zero, embedY_coeff]
    split_ifs with h0
    · by_contra hne
      have hne' : (P0.coeff 2).coeff n.toNat ≠ 0 := fun hz => hne (by rw [hz, mul_zero])
      rw [hP0_coeff] at hne'
      have hc411 := hF3_cap411 _ (Finsupp.mem_support_iff.mpr hne')
      simp only [wt] at hc411
      omega
    · rw [mul_zero]
  have hp2_hi : ∀ n : ℤ, 10 < n → p2.coeff n = 0 := by
    intro n hn
    dsimp only [p2]
    rw [L1_single_mul_coeff, sub_zero, embedY_coeff, ite_eq_left (by omega)]
    by_contra hne
    have hne' : (P0.coeff 2).coeff n.toNat ≠ 0 := fun hz => hne (by rw [hz, mul_zero])
    rw [hP0_coeff] at hne'
    have hc4 := hF3_row4.cap _ (Finsupp.mem_support_iff.mpr hne')
    simp only [wt] at hc4
    omega
  have hp2_top : p2.coeff 10 ≠ 0 := by
    dsimp only [p2]
    rw [L1_single_mul_coeff, sub_zero, embedY_coeff, ite_eq_left (by decide)]
    apply mul_ne_zero (inv_ne_zero ha3_ne)
    change (P0.coeff 2).coeff 10 ≠ 0
    rw [hP0_coeff]
    have ht := topRow_coeff (ρ := -1) (σ := 4) (d := ((12 : ℕ) : ℤ)) (by decide)
      (i := ((3 : ℕ) : ℤ) * ((10 : ℕ) : ℤ) - ((2 : ℕ) : ℤ)) (j := 10) (by simp [wt]) F3
    rw [hF3_row4.row] at ht
    rw [← ht, mul_comm (C aP * (X + C α) ^ 3), coeff_X_pow_mul', ite_eq_left (by decide),
      show 10 - 9 = 1 by decide, coeff_C_mul]
    have hc1 : ((X + C α) ^ 3).coeff 1 = 3 * α ^ 2 := by
      have hexp : (X + C α) ^ 3 = C (α ^ 3) + C (3 * α ^ 2) * X + C (3 * α) * X ^ 2 + X ^ 3 := by
        simp only [map_mul, map_pow, map_ofNat]; ring
      rw [hexp]
      simp only [Polynomial.coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C, coeff_X_pow,
        Nat.reduceEqDiff, ↓reduceIte, add_zero, zero_add]
    rw [hc1]
    exact mul_ne_zero haP_ne (mul_ne_zero (by norm_num) (pow_ne_zero 2 hα_ne))
  have hp1_lo : ∀ n : ℤ, n < 1 → p1.coeff n = 0 := by
    intro n hn
    dsimp only [p1]
    rw [L1_single_mul_coeff, sub_zero, embedY_coeff]
    split_ifs with h0
    · by_contra hne
      have hne' : (P0.coeff 1).coeff n.toNat ≠ 0 := fun hz => hne (by rw [hz, mul_zero])
      rw [hP0_coeff] at hne'
      have hc411 := hF3_cap411 _ (Finsupp.mem_support_iff.mpr hne')
      simp only [wt] at hc411
      omega
    · rw [mul_zero]
  have hp0_lo : ∀ n : ℤ, n < 0 → p0.coeff n = 0 := by
    intro n hn
    dsimp only [p0]
    rw [L1_single_mul_coeff, sub_zero, embedY_coeff, ite_eq_right (by omega), mul_zero]
  have hq0_lo : ∀ n : ℤ, n < 0 → q0.coeff n = 0 := by
    intro n hn
    dsimp only [q0]
    rw [L1_single_mul_coeff, sub_zero, embedY_coeff, ite_eq_right (by omega), mul_zero]
  exact deg34_L1_contra hc'_ne hp2_lo hp2_hi hp2_top hp1_lo hp0_lo hq0_lo hjacL

end Case4864Main

end BlueWindowClass
