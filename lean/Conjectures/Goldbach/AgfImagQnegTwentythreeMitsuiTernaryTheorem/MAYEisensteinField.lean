import Mathlib

-- Apache-2.0. Adapted for the ternary theorem in discriminant -23.
-- Based on sudaoer, goldbach-proofs, Maynard2020IncompleteNormFormsAsymptotic4k,
-- revision f4ef75465d2f098184841c6659f81293635ed421.

namespace MaynardPureNorm

open Polynomial

variable {R : Type*} [CommRing R] [Nontrivial R]

noncomputable def purePolynomial (n : ℕ) (θ : R) : R[X] := X ^ n - C θ

noncomputable def basis {n : ℕ} (hn : 0 < n) (θ : R) :
    Module.Basis (Fin n) R (AdjoinRoot (purePolynomial n θ)) :=
  ((AdjoinRoot.powerBasis' (g := purePolynomial n θ) (monic_X_pow_sub_C θ hn.ne')).basis).reindex
    (finCongr (by exact natDegree_X_pow_sub_C θ))

theorem basis_apply {n : ℕ} (hn : 0 < n) (θ : R) (i : Fin n) :
    basis hn θ i = (AdjoinRoot.root (purePolynomial n θ)) ^ i.val := by
  unfold basis
  rw [Module.Basis.reindex_apply, PowerBasis.basis_eq_pow]
  rfl

omit [Nontrivial R] in
theorem root_pow (n : ℕ) (θ : R) :
    (AdjoinRoot.root (purePolynomial n θ)) ^ n = algebraMap R (AdjoinRoot (purePolynomial n θ)) θ := by
  have h := AdjoinRoot.mk_self (f := purePolynomial n θ)
  change AdjoinRoot.mk (purePolynomial n θ) (X ^ n - C θ) = 0 at h
  rw [map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C] at h
  exact sub_eq_zero.mp h

noncomputable def element (n : ℕ) (θ : R) (c : ℕ → R) : AdjoinRoot (purePolynomial n θ) :=
  ∑ i : Fin n, c i.val • (AdjoinRoot.root (purePolynomial n θ)) ^ i.val

private theorem coordinate_small {n x : ℕ} (hn : 0 < n) (θ : R) (hx : x < n) (r : Fin n) :
    (basis hn θ).repr ((AdjoinRoot.root (purePolynomial n θ)) ^ x) r =
      if x = r.val then 1 else 0 := by
  let i : Fin n := ⟨x, hx⟩
  have hb : basis hn θ i = (AdjoinRoot.root (purePolynomial n θ)) ^ x := basis_apply hn θ i
  rw [← hb, Module.Basis.repr_self, Finsupp.single_apply]
  by_cases h : x = r.val
  · have hi : i = r := Fin.ext h
    simp [hi, h]
  · have hi : i ≠ r := fun he => h (congrArg Fin.val he)
    simp [hi, h]

private theorem coordinate_large {n x : ℕ} (hn : 0 < n) (θ : R) (hx : n ≤ x)
    (hx' : x < 2 * n) (r : Fin n) :
    (basis hn θ).repr ((AdjoinRoot.root (purePolynomial n θ)) ^ x) r =
      θ * (if x - n = r.val then 1 else 0) := by
  let α := AdjoinRoot.root (purePolynomial n θ)
  have he : α ^ x = θ • α ^ (x - n) := by
    calc α ^ x = α ^ n * α ^ (x - n) := by rw [← pow_add, Nat.add_sub_of_le hx]
         _ = _ := by rw [Algebra.smul_def, root_pow]
  change (basis hn θ).repr (α ^ x) r = _
  rw [he, map_smul, Finsupp.smul_apply, smul_eq_mul, coordinate_small hn θ (by omega) r]

omit [Nontrivial R] in
theorem element_eq_polynomial (n : ℕ) (θ : R) (c : ℕ → R) :
    element n θ c = AdjoinRoot.mk (purePolynomial n θ)
      (∑ i : Fin n, C (c i.val) * X ^ i.val) := by
  simp [element, Algebra.smul_def, AdjoinRoot.mk_X, AdjoinRoot.mk_C, AdjoinRoot.algebraMap_eq]

private theorem coordinate_shift {n : ℕ} (hn : 0 < n) (θ : R) (c : ℕ → R) (i r s : Fin n) :
    c i.val * (basis hn θ).repr ((AdjoinRoot.root (purePolynomial n θ)) ^ (i.val + s.val)) r =
      if s.val ≤ r.val then (if i.val = r.val - s.val then c i.val else 0)
      else (if i.val = n + r.val - s.val then θ * c i.val else 0) := by
  have hi := i.isLt
  have hr := r.isLt
  have hs := s.isLt
  by_cases hlt : i.val + s.val < n
  · rw [coordinate_small hn θ hlt r]
    split_ifs <;> first | (exfalso; omega) | simp
  · rw [coordinate_large hn θ (by omega) (by omega) r]
    split_ifs <;> first | (exfalso; omega) | simp [mul_comm]

omit [Nontrivial R] in
private theorem sum_coordinate {n x : ℕ} (hx : x < n) (f : ℕ → R) :
    (∑ i : Fin n, if i.val = x then f i.val else 0) = f x := by
  classical
  let j : Fin n := ⟨x, hx⟩
  rw [Finset.sum_eq_single j]
  · simp [j]
  · intro i _ hne
    exact ite_eq_right (fun h => hne (Fin.ext h))
  · simp

theorem leftMulMatrix_eq {n : ℕ} (hn : 0 < n) (θ : R) (c : ℕ → R) :
    Algebra.leftMulMatrix (basis hn θ) (element n θ c) = Matrix.of (fun r s : Fin n =>
      if s.val ≤ r.val then c (r.val - s.val) else θ * c (n + r.val - s.val)) := by
  classical
  ext r s
  rw [Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply]
  change (basis hn θ).repr ((element n θ c) * (basis hn θ s)) r = _
  rw [basis_apply, Matrix.of_apply]
  simp only [element, Finset.sum_mul, smul_mul_assoc, ← pow_add, map_sum, Finsupp.finsetSum_apply,
    map_smul, Finsupp.smul_apply, smul_eq_mul]
  simp_rw [coordinate_shift hn θ c _ r s]
  by_cases h : s.val ≤ r.val
  · simp only [h, ↓reduceIte]
    exact sum_coordinate (by omega : r.val - s.val < n) c
  · simp only [h, ↓reduceIte]
    exact sum_coordinate (by omega : n + r.val - s.val < n) (fun v => θ * c v)

theorem det_eq_norm {n : ℕ} (hn : 0 < n) (θ : R) (c : ℕ → R) :
    (Matrix.of (fun r s : Fin n => if s.val ≤ r.val then c (r.val - s.val)
      else θ * c (n + r.val - s.val))).det = Algebra.norm R (element n θ c) := by
  rw [Algebra.norm_eq_matrix_det (basis hn θ), leftMulMatrix_eq]

theorem map_norm_element {T : Type*} [CommRing T] [Nontrivial T] (φ : R →+* T)
    {n : ℕ} (hn : 0 < n) (θ : R) (c : ℕ → R) :
    φ (Algebra.norm R (element n θ c)) = Algebra.norm T (element n (φ θ) (fun i => φ (c i))) := by
  rw [← det_eq_norm hn θ c, φ.map_det, ← det_eq_norm hn (φ θ) (fun i => φ (c i))]
  apply congrArg Matrix.det
  ext r s
  change φ (if s.val ≤ r.val then c (r.val - s.val) else θ * c (n + r.val - s.val)) =
    if s.val ≤ r.val then φ (c (r.val - s.val)) else φ θ * φ (c (n + r.val - s.val))
  by_cases h : s.val ≤ r.val <;> simp only [h, ↓reduceIte, map_mul]

theorem frozen_int_norm {n k N : ℕ} (hn : 0 < n) (θ : ℕ) (a : Fin (n - k) → Fin N) :
    let coeff : ℕ → ℤ := fun t => if h : t < n - k then (((a ⟨t, h⟩).val + 1 : ℕ) : ℤ) else 0
    (Matrix.of (fun r s : Fin n => if s.val ≤ r.val then coeff (r.val - s.val)
      else (θ : ℤ) * coeff (n + r.val - s.val))).det = Algebra.norm ℤ (element n (θ : ℤ) coeff) := by
  intro coeff
  exact det_eq_norm hn (θ : ℤ) coeff

theorem frozen_rat_norm {n k N : ℕ} (hn : 0 < n) (θ : ℕ) (a : Fin (n - k) → Fin N) :
    let coeff : ℕ → ℤ := fun t => if h : t < n - k then (((a ⟨t, h⟩).val + 1 : ℕ) : ℤ) else 0
    (((Matrix.of (fun r s : Fin n => if s.val ≤ r.val then coeff (r.val - s.val)
      else (θ : ℤ) * coeff (n + r.val - s.val))).det : ℤ) : ℚ) =
      Algebra.norm ℚ (element n (θ : ℚ) (fun t => (coeff t : ℚ))) := by
  intro coeff
  rw [det_eq_norm hn (θ : ℤ) coeff]
  calc
    _ = Algebra.norm ℚ (element n ((Int.castRingHom ℚ) (θ : ℤ)) (fun i => (coeff i : ℚ))) :=
      map_norm_element (Int.castRingHom ℚ) hn (θ : ℤ) coeff
    _ = _ := congrArg (fun z : ℚ => Algebra.norm ℚ (element n z (fun i => (coeff i : ℚ))))
      (map_natCast (Int.castRingHom ℚ) θ)

end MaynardPureNorm

namespace MaynardPureNorm

open Polynomial

abbrev RadicalAlgebra (n θ : ℕ) := AdjoinRoot ((X : ℚ[X])^n - C (θ:ℚ))

theorem xpow_sub_is_eisenstein {n θ p : ℕ} (hn : 0 < n) (hp : p.Prime)
    (hd : p ∣ θ) (hnd : ¬ p ^ 2 ∣ θ) :
    (((X : ℤ[X])^n) - C (θ : ℤ)).IsEisensteinAt (Ideal.span { (p:ℤ) }) := by
  have hI := Ideal.isPrime_span_singleton_of_prime (Nat.prime_iff_prime_int.mp hp)
  apply (monic_X_pow_sub_C (θ:ℤ) hn.ne').isEisensteinAt_of_mem_of_notMem hI.ne_top
  · intro i hi
    rw [natDegree_X_pow_sub_C] at hi
    rw [Ideal.mem_span_singleton, coeff_sub, coeff_X_pow, ite_eq_right (Nat.ne_of_lt hi), zero_sub, dvd_neg]
    by_cases hi0 : i = 0
    · rw [hi0, coeff_C_zero]
      exact_mod_cast hd
    · simp [hi0]
  · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, coeff_sub, coeff_X_pow,
      ite_eq_right (Nat.ne_of_lt hn), coeff_C_zero, zero_sub, dvd_neg]
    exact_mod_cast hnd

theorem pure_irreducible_int {n θ : ℕ} (hn : 0 < n)
    (hθ : ∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬ p ^ 2 ∣ θ) :
    Irreducible ((X : ℤ[X])^n - C (θ:ℤ)) := by
  obtain ⟨p,hp,hd,hnd⟩ := hθ
  exact (xpow_sub_is_eisenstein hn hp hd hnd).irreducible
    (Ideal.isPrime_span_singleton_of_prime (Nat.prime_iff_prime_int.mp hp))
    (monic_X_pow_sub_C (θ:ℤ) hn.ne').isPrimitive (by simpa only [natDegree_X_pow_sub_C] using hn)

theorem pure_irreducible_rat {n θ : ℕ} (hn : 0 < n)
    (hθ : ∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬ p ^ 2 ∣ θ) :
    Irreducible ((X : ℚ[X])^n - C (θ:ℚ)) := by
  have h := (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast
    (monic_X_pow_sub_C (θ:ℤ) hn.ne').isPrimitive).mp (pure_irreducible_int hn hθ)
  simpa using h

noncomputable abbrev radicalField {n θ : ℕ} (hn : 0 < n)
    (hθ : ∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬ p ^ 2 ∣ θ) : Field (RadicalAlgebra n θ) := by
  letI : Fact (Irreducible ((X : ℚ[X])^n - C (θ:ℚ))) := ⟨pure_irreducible_rat hn hθ⟩
  exact AdjoinRoot.instField

noncomputable def radicalPowerBasis {n : ℕ} (hn : 0 < n) (θ : ℕ) :
    PowerBasis ℚ (RadicalAlgebra n θ) := AdjoinRoot.powerBasis' (monic_X_pow_sub_C (θ:ℚ) hn.ne')

theorem radical_power_basis_generator {n : ℕ} (hn : 0 < n) (θ : ℕ) :
    (radicalPowerBasis hn θ).gen = AdjoinRoot.root ((X : ℚ[X])^n-C (θ:ℚ)) := rfl

theorem radical_finrank {n : ℕ} (hn : 0 < n) (θ : ℕ) :
    Module.finrank ℚ (RadicalAlgebra n θ) = n :=
  (radicalPowerBasis hn θ).finrank.trans (natDegree_X_pow_sub_C (θ:ℚ))

theorem radical_module_finite {n : ℕ} (hn : 0 < n) (θ : ℕ) :
    Module.Finite ℚ (RadicalAlgebra n θ) := (monic_X_pow_sub_C (θ:ℚ) hn.ne').finite_adjoinRoot

theorem radical_number_field {n θ : ℕ} (hn : 0 < n)
    (hθ : ∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬ p ^ 2 ∣ θ) :
    letI := radicalField hn hθ
    NumberField (RadicalAlgebra n θ) := by
  let : Fact (Irreducible ((X : ℚ[X])^n - C (θ:ℚ))) := ⟨pure_irreducible_rat hn hθ⟩
  let := radical_module_finite hn θ
  exact NumberField.of_module_finite ℚ (RadicalAlgebra n θ)

theorem cast_pure_det (n θ : ℕ) (c : ℕ → ℤ) :
    (((Matrix.of fun r s : Fin n => if s.val ≤ r.val then c (r.val-s.val)
      else (θ:ℤ) * c (n+r.val-s.val)).det : ℤ) : ℚ) =
    (Matrix.of fun r s : Fin n => if s.val ≤ r.val then (c (r.val-s.val) : ℚ)
      else (θ:ℚ) * (c (n+r.val-s.val) : ℚ)).det := by
  rw [Int.cast_det]
  congr 1
  ext r s
  simp only [Matrix.map_apply, Matrix.of_apply]
  split <;> simp

theorem radical_minpoly {n : ℕ} (hn : 0 < n) (θ : ℕ) :
    minpoly ℚ (AdjoinRoot.root ((X : ℚ[X])^n - C (θ:ℚ))) = (X : ℚ[X])^n - C (θ:ℚ) :=
  AdjoinRoot.minpoly_powerBasis_gen_of_monic (monic_X_pow_sub_C (θ:ℚ) hn.ne')

theorem frozen_number_field_norm {n k N θ : ℕ} (hn : 0 < n)
    (hθ : ∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬ p ^ 2 ∣ θ) (a : Fin (n-k) → Fin N) :
    letI := radicalField hn hθ
    let c : ℕ → ℤ := fun t => if h : t < n-k then (((a ⟨t,h⟩).val+1 : ℕ) : ℤ) else 0
    NumberField (RadicalAlgebra n θ) ∧ Module.finrank ℚ (RadicalAlgebra n θ) = n ∧
      (((Matrix.of fun r s : Fin n => if s.val ≤ r.val then c (r.val-s.val)
         else (θ:ℤ) * c (n+r.val-s.val)).det : ℤ) : ℚ) =
        Algebra.norm ℚ (element n (θ:ℚ) (fun i => (c i : ℚ))) := by
  exact ⟨radical_number_field hn hθ, radical_finrank hn θ, frozen_rat_norm hn θ a⟩

end MaynardPureNorm
