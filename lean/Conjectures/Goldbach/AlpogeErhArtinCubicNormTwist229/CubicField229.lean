import Mathlib

namespace AlpogeCubic229

open Polynomial NumberField Ideal
open scoped BigOperators NumberField

noncomputable section

/-! ### The defining cubic polynomial X^3 - 4X + 1 of discriminant 229 -/

def f229Z : ℤ[X] := X ^ 3 - C 4 * X + C 1

def f229 : ℚ[X] := X ^ 3 - C 4 * X + C 1

theorem f229Z_map_eq : f229Z.map (Int.castRingHom ℚ) = f229 := by
  simp only [f229Z, f229, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_X, Polynomial.map_ofNat, Polynomial.map_one,
    map_ofNat, map_one]

theorem f229Z_monic : f229Z.Monic := by
  have h : (C (4 : ℤ) * X - C 1).degree < 3 := by
    have h1 : (C (4 : ℤ) * X - C 1).degree ≤ 1 :=
      (degree_sub_le _ _).trans (max_le (degree_C_mul_X_le _) (degree_C_le.trans (by decide)))
    exact h1.trans_lt (by decide)
  rw [show f229Z = X ^ 3 - (C (4 : ℤ) * X - C 1) by unfold f229Z; ring]
  exact monic_X_pow_sub h

theorem f229_monic : f229.Monic := by
  rw [← f229Z_map_eq]
  exact f229Z_monic.map _

theorem f229Z_natDegree : f229Z.natDegree = 3 := by
  have h : (C (4 : ℤ) * X - C 1).natDegree < 3 := by
    have h1 : (C (4 : ℤ) * X - C 1).degree ≤ 1 :=
      (degree_sub_le _ _).trans (max_le (degree_C_mul_X_le _) (degree_C_le.trans (by decide)))
    exact (natDegree_le_of_degree_le h1).trans_lt (by decide)
  rw [show f229Z = X ^ 3 - (C (4 : ℤ) * X - C 1) by unfold f229Z; ring,
    natDegree_sub_eq_left_of_natDegree_lt (by simpa using h), natDegree_X_pow]

theorem f229_natDegree : f229.natDegree = 3 := by
  rw [← f229Z_map_eq, f229Z_monic.natDegree_map, f229Z_natDegree]

theorem f229_eval_eq (x : ℚ) : f229.eval x = x ^ 3 - 4 * x + 1 := by
  simp [f229]

theorem f229Z_eval_eq (x : ℤ) : f229Z.eval x = x ^ 3 - 4 * x + 1 := by
  simp [f229Z]

/-- `f229` has no roots in `ℚ` (by rational root theorem over `ℤ`). -/
theorem f229_no_rat_root (q : ℚ) : f229.eval q ≠ 0 := by
  intro hq
  rw [f229_eval_eq] at hq
  have hmul : q * (q.den : ℚ) = (q.num : ℚ) := Rat.mul_den_eq_num q
  have hQ : (q.num : ℚ) ^ 3 - 4 * (q.num : ℚ) * (q.den : ℚ) ^ 2 + (q.den : ℚ) ^ 3 = 0 := by
    have h1 : (q ^ 3 - 4 * q + 1) * (q.den : ℚ) ^ 3 = 0 := by rw [hq, zero_mul]
    have h2 : (q ^ 3 - 4 * q + 1) * (q.den : ℚ) ^ 3 =
        (q * (q.den : ℚ)) ^ 3 - 4 * (q * (q.den : ℚ)) * (q.den : ℚ) ^ 2 + (q.den : ℚ) ^ 3 := by ring
    rw [h2, hmul] at h1
    exact h1
  have hZ : q.num ^ 3 - 4 * q.num * (q.den : ℤ) ^ 2 + (q.den : ℤ) ^ 3 = 0 := by exact_mod_cast hQ
  have hcop : Nat.Coprime q.num.natAbs q.den := q.reduced
  have hden_dvd : q.den ∣ q.num.natAbs ^ 3 := by
    have h1 : (q.den : ℤ) ∣ q.num ^ 3 := by
      refine ⟨4 * q.num * (q.den : ℤ) - (q.den : ℤ) ^ 2, ?_⟩
      linarith
    simpa [Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr h1
  have hnum_dvd : q.num.natAbs ∣ q.den ^ 3 := by
    have h1 : q.num ∣ (q.den : ℤ) ^ 3 := by
      refine ⟨4 * (q.den : ℤ) ^ 2 - q.num ^ 2, ?_⟩
      linarith
    simpa [Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr h1
  have hden1 : q.den = 1 :=
    Nat.eq_one_of_dvd_one ((hcop.symm.pow_right 3).dvd_of_dvd_mul_left (by simpa using hden_dvd))
  have hnum1 : q.num.natAbs = 1 :=
    Nat.eq_one_of_dvd_one ((hcop.pow_right 3).dvd_of_dvd_mul_left (by simpa using hnum_dvd))
  rw [hden1] at hZ
  have hnum_cases : q.num = 1 ∨ q.num = -1 := Int.natAbs_eq_iff.mp hnum1
  rcases hnum_cases with h | h <;> rw [h] at hZ <;> norm_num at hZ

theorem f229_irreducible : Irreducible f229 := by
  exact Polynomial.irreducible_of_degree_le_three_of_not_isRoot
    (by rw [f229_natDegree]; decide)
    (fun q hq => f229_no_rat_root q hq)

theorem f229Z_irreducible : Irreducible f229Z := by
  have hprim : f229Z.IsPrimitive := f229Z_monic.isPrimitive
  refine (Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map (K := ℚ) hprim).mpr ?_
  rw [show (f229Z.map (algebraMap ℤ ℚ)) = f229 from f229Z_map_eq]
  exact f229_irreducible

/-! ### The cubic number field `K229 = ℚ[X]/(X^3 - 4X + 1)` -/

abbrev K229 : Type := AdjoinRoot f229

instance instFieldK229 : Field K229 :=
  haveI : Fact (Irreducible f229) := ⟨f229_irreducible⟩
  AdjoinRoot.instField

instance instNumberFieldK229 : NumberField K229 where
  to_charZero := charZero_of_injective_algebraMap (algebraMap ℚ K229).injective
  to_finiteDimensional := by
    have : Fact (Irreducible f229) := ⟨f229_irreducible⟩
    exact (AdjoinRoot.powerBasis f229_monic.ne_zero).finite

abbrev OK229 : Type := NumberField.RingOfIntegers K229

theorem finrank_K229 : Module.finrank ℚ K229 = 3 := by
  have h := (AdjoinRoot.powerBasis f229_monic.ne_zero).finrank
  rw [AdjoinRoot.powerBasis_dim, f229_natDegree] at h
  exact h

def αK : K229 := AdjoinRoot.root f229

theorem αK_eq : αK ^ 3 - 4 * αK + 1 = 0 := by
  have h := AdjoinRoot.eval₂_root f229
  unfold f229 at h
  rw [eval₂_add, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_C, eval₂_C, eval₂_X,
    map_ofNat, map_one] at h
  exact h

theorem αK_cube : αK ^ 3 = 4 * αK - 1 := by
  linear_combination αK_eq

theorem αK_isIntegral : IsIntegral ℤ αK := by
  refine ⟨f229Z, f229Z_monic, ?_⟩
  have h : eval₂ (algebraMap ℤ K229) αK f229Z = αK ^ 3 - 4 * αK + 1 := by
    simp [f229Z]
  rw [h, αK_eq]

/-- `α229` as an element of the ring of integers `OK229`. -/
def α229 : OK229 := ⟨αK, αK_isIntegral⟩

@[simp] theorem α229_coe : ((α229 : OK229) : K229) = αK := rfl

theorem α229_eq : α229 ^ 3 - 4 * α229 + 1 = 0 := by
  apply Subtype.ext
  change ((α229 ^ 3 - 4 * α229 + 1 : OK229) : K229) = 0
  push_cast
  exact αK_eq

theorem α229_cube : α229 ^ 3 = 4 * α229 - 1 := by
  linear_combination α229_eq

theorem minpoly_αK : minpoly ℚ αK = f229 := by
  have hroot : Polynomial.aeval αK f229 = 0 := by
    simpa [f229] using αK_eq
  exact (minpoly.eq_of_irreducible_of_monic f229_irreducible hroot f229_monic).symm

theorem minpoly_α229 : minpoly ℤ α229 = f229Z := by
  apply Polynomial.map_injective (algebraMap ℤ ℚ) Int.cast_injective
  have h1 := (minpoly.isIntegrallyClosed_eq_field_fractions (K := ℚ) (L := K229)
    (IsIntegral.of_finite ℤ α229)).symm
  rw [h1]
  have h2 : minpoly ℚ ((algebraMap OK229 K229) α229) = f229 := by
    simpa using minpoly_αK
  rw [h2, show f229Z.map (algebraMap ℤ ℚ) = f229 from f229Z_map_eq]

/-! ### Power basis over `ℚ`, explicit trace matrix, and discriminant `= 229` -/

def pbQ : PowerBasis ℚ K229 :=
  (AdjoinRoot.powerBasis f229_monic.ne_zero).map (AlgEquiv.refl)

def basisQ : Module.Basis (Fin 3) ℚ K229 :=
  (AdjoinRoot.powerBasis f229_monic.ne_zero).basis.reindex
    (finCongr (by rw [AdjoinRoot.powerBasis_dim, f229_natDegree]))

theorem basisQ_apply (i : Fin 3) : basisQ i = αK ^ (i : ℕ) := by
  dsimp [basisQ]
  rw [Module.Basis.reindex_apply, PowerBasis.basis_eq_pow, AdjoinRoot.powerBasis_gen]
  rfl

theorem basisQ_zero : basisQ 0 = 1 := by simp [basisQ_apply]
theorem basisQ_one : basisQ 1 = αK := by simp [basisQ_apply]
theorem basisQ_two : basisQ 2 = αK ^ 2 := by simp [basisQ_apply]

/-- Explicit traces `Tr_{K/ℚ}(α^k)` for `k = 0, 1, 2, 3, 4`. -/
theorem trace_pow_αK :
    Algebra.trace ℚ K229 1 = 3 ∧
    Algebra.trace ℚ K229 αK = 0 ∧
    Algebra.trace ℚ K229 (αK ^ 2) = 8 ∧
    Algebra.trace ℚ K229 (αK ^ 3) = -3 ∧
    Algebra.trace ℚ K229 (αK ^ 4) = 32 := by
  have htr : ∀ x : K229, Algebra.trace ℚ K229 x =
      basisQ.repr (x * basisQ 0) 0 + basisQ.repr (x * basisQ 1) 1 +
        basisQ.repr (x * basisQ 2) 2 := fun x => by
    rw [Algebra.trace_eq_matrix_trace basisQ, Matrix.trace, Fin.sum_univ_three]
    simp only [Matrix.diag_apply, Algebra.leftMulMatrix_eq_repr_mul]
  have h1 : Algebra.trace ℚ K229 1 = 3 := by
    rw [htr]
    simp only [one_mul, Module.Basis.repr_self, Finsupp.single_eq_same]
    norm_num
  have hα : Algebra.trace ℚ K229 αK = 0 := by
    rw [htr, basisQ_zero, basisQ_one, basisQ_two]
    have h0 : αK * 1 = basisQ 1 := by rw [basisQ_one, mul_one]
    have h1' : αK * αK = basisQ 2 := by rw [basisQ_two, pow_two]
    have h2' : αK * αK ^ 2 = (4 : ℚ) • basisQ 1 - basisQ 0 := by
      rw [basisQ_zero, basisQ_one, Algebra.smul_def]
      have : αK * αK ^ 2 = αK ^ 3 := by ring
      rw [this, αK_cube]; simp
    rw [h0, h1', h2']
    simp [Module.Basis.repr_self]
  have hα2 : Algebra.trace ℚ K229 (αK ^ 2) = 8 := by
    rw [htr, basisQ_zero, basisQ_one, basisQ_two]
    have h0 : αK ^ 2 * 1 = basisQ 2 := by rw [basisQ_two, mul_one]
    have h1' : αK ^ 2 * αK = (4 : ℚ) • basisQ 1 - basisQ 0 := by
      rw [basisQ_zero, basisQ_one, Algebra.smul_def]
      have : αK ^ 2 * αK = αK ^ 3 := by ring
      rw [this, αK_cube]; simp
    have h2' : αK ^ 2 * αK ^ 2 = (4 : ℚ) • basisQ 2 - basisQ 1 := by
      rw [basisQ_one, basisQ_two, Algebra.smul_def]
      have : αK ^ 2 * αK ^ 2 = αK * αK ^ 3 := by ring
      rw [this, αK_cube]; simp; ring
    rw [h0, h1', h2']
    simp [Module.Basis.repr_self]
    norm_num
  have hα3 : Algebra.trace ℚ K229 (αK ^ 3) = -3 := by
    have hlin : αK ^ 3 = (4 : ℚ) • αK - 1 := by
      rw [αK_cube, Algebra.smul_def]; simp
    rw [hlin, map_sub, map_smul, smul_eq_mul, hα, h1]; norm_num
  have hα4 : Algebra.trace ℚ K229 (αK ^ 4) = 32 := by
    have hlin : αK ^ 4 = (4 : ℚ) • αK ^ 2 - αK := by
      rw [show αK ^ 4 = αK * αK ^ 3 by ring, αK_cube, Algebra.smul_def]; simp; ring
    rw [hlin, map_sub, map_smul, smul_eq_mul, hα2, hα]; norm_num
  exact ⟨h1, hα, hα2, hα3, hα4⟩

/-- Exact discriminant `Algebra.discr ℚ basisQ = 229`. -/
theorem discr_basisQ : Algebra.discr ℚ basisQ = 229 := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := trace_pow_αK
  rw [Algebra.discr_def, Matrix.det_fin_three]
  simp only [Algebra.traceMatrix_apply, Algebra.traceForm_apply, basisQ_zero, basisQ_one, basisQ_two]
  have hm00 : (1 : K229) * 1 = 1 := by ring
  have hm01 : (1 : K229) * αK = αK := by ring
  have hm02 : (1 : K229) * αK ^ 2 = αK ^ 2 := by ring
  have hm10 : αK * 1 = αK := by ring
  have hm11 : αK * αK = αK ^ 2 := by ring
  have hm12 : αK * αK ^ 2 = αK ^ 3 := by ring
  have hm20 : αK ^ 2 * 1 = αK ^ 2 := by ring
  have hm21 : αK ^ 2 * αK = αK ^ 3 := by ring
  have hm22 : αK ^ 2 * αK ^ 2 = αK ^ 4 := by ring
  rw [hm00, hm01, hm02, hm10, hm11, hm12, hm20, hm21, hm22, h0, h1, h2, h3, h4]
  norm_num

theorem discr_α229_vec : Algebra.discr ℤ ![1, α229, α229 ^ 2] = 229 := by
  apply Int.cast_injective (α := ℚ)
  have hcast : ((Algebra.discr ℤ ![1, α229, α229 ^ 2] : ℤ) : ℚ) =
      Algebra.discr ℚ (fun i : Fin 3 => ((![1, α229, α229 ^ 2] i : OK229) : K229)) := by
    change (Int.castRingHom ℚ) (Algebra.discr ℤ ![1, α229, α229 ^ 2]) = _
    rw [Algebra.discr_def, Algebra.discr_def, RingHom.map_det]
    congr 1
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Algebra.traceMatrix_apply,
      Algebra.traceForm_apply]
    exact Algebra.coe_trace_int (K := K229) _
  rw [hcast]
  have hfun : (fun i : Fin 3 => ((![1, α229, α229 ^ 2] i : OK229) : K229)) = basisQ := by
    ext ⟨i, hi⟩
    interval_cases i <;> simp [basisQ_zero, basisQ_one, basisQ_two]
  rw [hfun, discr_basisQ]
  norm_num

/-- `![1, α229, α229^2]` is a `ℤ`-basis of `OK229` and `NumberField.discr K229 = 229`. -/
theorem discr_K229_and_isBasis :
    NumberField.discr K229 = 229 ∧
      ∃ b : Module.Basis (Fin 3) ℤ (OK229), ∀ i : Fin 3, b i = α229 ^ (i : ℕ) := by
  have hcard_idx : Fintype.card (Module.Free.ChooseBasisIndex ℤ (OK229)) = 3 := by
    rw [← Module.finrank_eq_card_basis (NumberField.integralBasis K229), finrank_K229]
  let e : Module.Free.ChooseBasisIndex ℤ (OK229) ≃ Fin 3 :=
    (Fintype.equivFin _).trans (finCongr hcard_idx)
  let b : Module.Basis (Fin 3) ℤ (OK229) := (NumberField.RingOfIntegers.basis K229).reindex e
  have hdiscr_b : Algebra.discr ℤ b = NumberField.discr K229 :=
    NumberField.discr_eq_discr K229 b
  let v : Fin 3 → OK229 := ![1, α229, α229 ^ 2]
  let P : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of (fun i j => b.repr (v i) j)
  have hv_eq : v = (P.map (algebraMap ℤ OK229)).mulVec b := by
    funext i
    change v i = ∑ j : Fin 3, (P i j : OK229) * b j
    rw [← b.sum_repr (v i)]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [P, zsmul_eq_mul]
  have hmul : Algebra.discr ℤ v = P.det ^ 2 * Algebra.discr ℤ b := by
    rw [hv_eq, Algebra.discr_of_matrix_mulVec]
  rw [discr_α229_vec, hdiscr_b] at hmul
  have h229_prime : Nat.Prime 229 := by norm_num
  have hdet_sq_dvd : P.det.natAbs ^ 2 ∣ 229 := by
    refine ⟨(NumberField.discr K229).natAbs, ?_⟩
    have h1 := congrArg Int.natAbs hmul
    simpa [Int.natAbs_mul, Int.natAbs_pow] using h1
  have hdet_abs_one : P.det.natAbs = 1 := by
    have h1 := (Nat.dvd_prime h229_prime).mp hdet_sq_dvd
    rcases h1 with h | h
    · have : P.det.natAbs ≤ 1 := by nlinarith
      interval_cases h' : P.det.natAbs
      · norm_num at h
      · rfl
    · have : P.det.natAbs ≤ 15 := by nlinarith
      interval_cases h' : P.det.natAbs <;> norm_num at h
  have hdet_sq_one : P.det ^ 2 = 1 := by
    have := Int.natAbs_sq P.det
    rw [hdet_abs_one] at this
    omega
  have hdiscr_eq : NumberField.discr K229 = 229 := by
    rw [hdet_sq_one, one_mul] at hmul
    exact hmul.symm
  have hunit : IsUnit P.det := by
    rw [Int.isUnit_iff_natAbs_eq]
    exact hdet_abs_one
  have hmul_inv : P.transpose * P⁻¹.transpose = 1 := by
    rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul P hunit, Matrix.transpose_one]
  have hinv_mul : P⁻¹.transpose * P.transpose = 1 := by
    rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv P hunit, Matrix.transpose_one]
  let eLin : OK229 ≃ₗ[ℤ] OK229 := LinearEquiv.ofLinearMap
    (Matrix.toLin b b P.transpose)
    (Matrix.toLin b b P⁻¹.transpose)
    (by rw [← Matrix.toLin_mul b b b, hmul_inv, Matrix.toLin_one])
    (by rw [← Matrix.toLin_mul b b b, hinv_mul, Matrix.toLin_one])
  let b_new : Module.Basis (Fin 3) ℤ (OK229) := b.map eLin
  refine ⟨hdiscr_eq, b_new, ?_⟩
  intro ⟨i, hi⟩
  have hbi : b_new ⟨i, hi⟩ = v ⟨i, hi⟩ := by
    simp only [b_new, eLin, Module.Basis.map_apply, LinearEquiv.coe_ofLinearMap,
      Matrix.toLin_self, Matrix.transpose_apply]
    change ∑ j : Fin 3, P ⟨i, hi⟩ j • b j = v ⟨i, hi⟩
    exact (b.sum_repr (v ⟨i, hi⟩))
  rw [hbi]
  interval_cases i <;> simp [v]

theorem discr_K229 : NumberField.discr K229 = 229 := discr_K229_and_isBasis.1

/-- Explicit `PowerBasis ℤ (OK229)` with generator `α229` and dimension 3. -/
def pbZ : PowerBasis ℤ (OK229) where
  gen := α229
  dim := 3
  basis := discr_K229_and_isBasis.2.choose
  basis_eq_pow := discr_K229_and_isBasis.2.choose_spec

theorem pbZ_gen : pbZ.gen = α229 := rfl
theorem pbZ_dim : pbZ.dim = 3 := rfl

/-- Explicit `ℤ`-basis representation: every `x ∈ OK229` is uniquely `a + b*α229 + c*α229^2`. -/
def coordsZ (x : OK229) : Fin 3 → ℤ := fun i => pbZ.basis.repr x i

theorem eq_sum_coordsZ (x : OK229) :
    x = (coordsZ x 0 : OK229) + (coordsZ x 1 : OK229) * α229 +
      (coordsZ x 2 : OK229) * α229 ^ 2 := by
  have h := (pbZ.basis.sum_repr x).symm
  change x = ∑ i : Fin 3, pbZ.basis.repr x i • pbZ.basis i at h
  rw [Fin.sum_univ_three] at h
  have h0 : pbZ.basis (0 : Fin 3) = 1 := by
    have := pbZ.basis_eq_pow ⟨0, by simp [pbZ_dim]⟩; simp [pbZ_gen] at this ⊢
  have h1 : pbZ.basis (1 : Fin 3) = α229 := by
    have := pbZ.basis_eq_pow ⟨1, by simp [pbZ_dim]⟩; simp [pbZ_gen] at this ⊢
  have h2 : pbZ.basis (2 : Fin 3) = α229 ^ 2 := by
    have := pbZ.basis_eq_pow ⟨2, by simp [pbZ_dim]⟩; simp [pbZ_gen] at this ⊢
  rw [h0, h1, h2] at h
  simpa [coordsZ, zsmul_eq_mul] using h

/-! ### Three distinct real roots, totally real embeddings, and non-Galois property -/

theorem exists_three_real_roots :
    ∃ r1 r2 r3 : ℝ,
      -3 < r1 ∧ r1 < -2 ∧
      0 < r2 ∧ r2 < 1 / 2 ∧
      1 < r3 ∧ r3 < 2 ∧
      r1 ^ 3 - 4 * r1 + 1 = 0 ∧
      r2 ^ 3 - 4 * r2 + 1 = 0 ∧
      r3 ^ 3 - 4 * r3 + 1 = 0 := by
  let g : ℝ → ℝ := fun x => x ^ 3 - 4 * x + 1
  have hg : Continuous g := by fun_prop
  have h1 : 0 ∈ Set.Icc (g (-3)) (g (-2)) := by dsimp [g]; norm_num
  obtain ⟨r1, ⟨hr1a, hr1b⟩, hr1⟩ :=
    intermediate_value_Icc (by norm_num : (-3 : ℝ) ≤ -2) hg.continuousOn h1
  have hr1_lt : -3 < r1 ∧ r1 < -2 := by
    refine ⟨lt_of_le_of_ne hr1a ?_, lt_of_le_of_ne hr1b ?_⟩
    · intro h; subst h; dsimp [g] at hr1; norm_num at hr1
    · intro h; subst h; dsimp [g] at hr1; norm_num at hr1
  have h2 : 0 ∈ Set.Icc (g (1 / 2)) (g 0) := by dsimp [g]; norm_num
  obtain ⟨r2, ⟨hr2a, hr2b⟩, hr2⟩ :=
    intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1 / 2) hg.continuousOn h2
  have hr2_lt : 0 < r2 ∧ r2 < 1 / 2 := by
    refine ⟨lt_of_le_of_ne hr2a ?_, lt_of_le_of_ne hr2b ?_⟩
    · intro h; subst h; dsimp [g] at hr2; norm_num at hr2
    · intro h; subst h; dsimp [g] at hr2; norm_num at hr2
  have h3 : 0 ∈ Set.Icc (g 1) (g 2) := by dsimp [g]; norm_num
  obtain ⟨r3, ⟨hr3a, hr3b⟩, hr3⟩ :=
    intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 2) hg.continuousOn h3
  have hr3_lt : 1 < r3 ∧ r3 < 2 := by
    refine ⟨lt_of_le_of_ne hr3a ?_, lt_of_le_of_ne hr3b ?_⟩
    · intro h; subst h; dsimp [g] at hr3; norm_num at hr3
    · intro h; subst h; dsimp [g] at hr3; norm_num at hr3
  exact ⟨r1, r2, r3, hr1_lt.1, hr1_lt.2, hr2_lt.1, hr2_lt.2, hr3_lt.1, hr3_lt.2, hr1, hr2, hr3⟩

def r1 : ℝ := exists_three_real_roots.choose
def r2 : ℝ := exists_three_real_roots.choose_spec.choose
def r3 : ℝ := exists_three_real_roots.choose_spec.choose_spec.choose

theorem roots_spec :
    -3 < r1 ∧ r1 < -2 ∧ 0 < r2 ∧ r2 < 1 / 2 ∧ 1 < r3 ∧ r3 < 2 ∧
    r1 ^ 3 - 4 * r1 + 1 = 0 ∧ r2 ^ 3 - 4 * r2 + 1 = 0 ∧ r3 ^ 3 - 4 * r3 + 1 = 0 :=
  exists_three_real_roots.choose_spec.choose_spec.choose_spec

/-- The three real embeddings `K229 →+* ℝ` sending `αK` to `r1, r2, r3`. -/
def realEmb (i : Fin 3) : K229 →+* ℝ :=
  AdjoinRoot.lift (algebraMap ℚ ℝ) (match i with | 0 => r1 | 1 => r2 | 2 => r3) (by
    fin_cases i
    · simpa [f229] using roots_spec.2.2.2.2.2.2.1
    · simpa [f229] using roots_spec.2.2.2.2.2.2.2.1
    · simpa [f229] using roots_spec.2.2.2.2.2.2.2.2)

theorem realEmb_αK_0 : realEmb 0 αK = r1 := AdjoinRoot.lift_root _
theorem realEmb_αK_1 : realEmb 1 αK = r2 := AdjoinRoot.lift_root _
theorem realEmb_αK_2 : realEmb 2 αK = r3 := AdjoinRoot.lift_root _

theorem realEmb_injective : Function.Injective realEmb := by
  intro i j hij
  have h := congrArg (fun φ : K229 →+* ℝ => φ αK) hij
  have hr := roots_spec
  fin_cases i <;> fin_cases j <;> simp [realEmb_αK_0, realEmb_αK_1, realEmb_αK_2] at h ⊢ <;> linarith

/-- `K229` is totally real: `nrRealPlaces K229 = 3` and `nrComplexPlaces K229 = 0`. -/
theorem nrReal_nrComplex_K229 :
    InfinitePlace.nrRealPlaces K229 = 3 ∧ InfinitePlace.nrComplexPlaces K229 = 0 := by
  classical
  have hsum := InfinitePlace.card_real_embeddings K229
  have hcard : 3 ≤ Fintype.card {φ : K229 →+* ℂ // ComplexEmbedding.IsReal φ} := by
    let emb : Fin 3 → {φ : K229 →+* ℂ // ComplexEmbedding.IsReal φ} := fun i =>
      ⟨Complex.ofRealHom.comp (realEmb i), by
        rw [ComplexEmbedding.isReal_iff]
        apply RingHom.ext
        intro x
        simp⟩
    have hinj : Function.Injective emb := fun i j h => by
      apply realEmb_injective
      apply RingHom.ext
      intro x
      have hx := congrArg (fun e => e.1 x) h
      exact Complex.ofReal_injective hx
    simpa using Fintype.card_le_of_injective emb hinj
  have htot := InfinitePlace.card_add_two_mul_card_eq_rank K229
  rw [finrank_K229] at htot
  rw [hsum] at hcard
  omega

/-- The product of the three real embeddings equals the rational algebra norm `Algebra.norm ℚ`. -/
theorem norm_eq_prod_realEmb (x : K229) :
    ((Algebra.norm ℚ x : ℚ) : ℝ) = realEmb 0 x * realEmb 1 x * realEmb 2 x := by
  have hcard_emb : Fintype.card (K229 →ₐ[ℚ] ℂ) = 3 := by
    rw [AlgHom.card ℚ K229 ℂ, finrank_K229]
  let emb : Fin 3 ≃ (K229 →ₐ[ℚ] ℂ) :=
    Equiv.ofBijective (fun i => (Complex.ofRealHom.comp (realEmb i)).toRatAlgHom) (by
      rw [Fintype.bijective_iff_injective_and_card, Fintype.card_fin, hcard_emb]
      refine ⟨fun i j h => ?_, rfl⟩
      apply realEmb_injective
      apply RingHom.ext
      intro y
      exact Complex.ofReal_injective (congrArg (fun f : K229 →ₐ[ℚ] ℂ => f y) h))
  have hnormC : ((Algebra.norm ℚ x : ℚ) : ℂ) = ∏ φ : K229 →ₐ[ℚ] ℂ, φ x := by
    simpa using (Algebra.norm_eq_prod_embeddings ℚ ℂ x)
  rw [← Equiv.prod_comp emb, Fin.prod_univ_three] at hnormC
  have hC : ((Algebra.norm ℚ x : ℚ) : ℂ) =
      ((realEmb 0 x * realEmb 1 x * realEmb 2 x : ℝ) : ℂ) := by
    simpa [emb, mul_assoc] using hnormC
  exact Complex.ofReal_injective hC

/-- Vieta identities for the three distinct real roots `r1, r2, r3` of `X^3 - 4X + 1`. -/
theorem vieta_roots :
    r1 + r2 + r3 = 0 ∧
    r1 * r2 + r1 * r3 + r2 * r3 = -4 ∧
    r1 * r2 * r3 = -1 := by
  obtain ⟨_, _, _, _, _, _, he1, he2, he3⟩ := roots_spec
  have hr12 : r1 ≠ r2 := by linarith [roots_spec]
  have hr13 : r1 ≠ r3 := by linarith [roots_spec]
  have hr23 : r2 ≠ r3 := by linarith [roots_spec]
  have h12 : r1 ^ 2 + r1 * r2 + r2 ^ 2 = 4 := by
    have : (r1 - r2) * (r1 ^ 2 + r1 * r2 + r2 ^ 2 - 4) = 0 := by linear_combination he1 - he2
    rcases mul_eq_zero.mp this with h | h
    · exact absurd (sub_eq_zero.mp h) hr12
    · linarith
  have h13 : r1 ^ 2 + r1 * r3 + r3 ^ 2 = 4 := by
    have : (r1 - r3) * (r1 ^ 2 + r1 * r3 + r3 ^ 2 - 4) = 0 := by linear_combination he1 - he3
    rcases mul_eq_zero.mp this with h | h
    · exact absurd (sub_eq_zero.mp h) hr13
    · linarith
  have hsum : r1 + r2 + r3 = 0 := by
    have : (r2 - r3) * (r1 + r2 + r3) = 0 := by linear_combination h12 - h13
    rcases mul_eq_zero.mp this with h | h
    · exact absurd (sub_eq_zero.mp h) hr23
    · exact h
  have hpair : r1 * r2 + r1 * r3 + r2 * r3 = -4 := by
    linear_combination -h12 + r1 * hsum + r2 * hsum
  have hprod : r1 * r2 * r3 = -1 := by
    linear_combination he1 - r1 ^ 2 * hsum + r1 * hpair
  exact ⟨hsum, hpair, hprod⟩

/-- Explicit algebraic norm of `α229`. -/
theorem norm_α229 : Algebra.norm ℤ α229 = -1 := by
  have h1 : ((Algebra.norm ℤ α229 : ℤ) : ℚ) = Algebra.norm ℚ αK :=
    Algebra.coe_norm_int (K := K229) α229
  have h2 := norm_eq_prod_realEmb αK
  rw [← h1, realEmb_αK_0, realEmb_αK_1, realEmb_αK_2, vieta_roots.2.2] at h2
  have hR : ((Algebra.norm ℤ α229 : ℤ) : ℝ) = -1 := by simpa using h2
  exact_mod_cast hR

/-! ### Explicit units `u1 = α229` and `u2 = α229 + 2` and non-vanishing regulator determinant -/

def u1 : (OK229)ˣ where
  val := α229
  inv := 4 - α229 ^ 2
  val_inv := by linear_combination -α229_eq
  inv_val := by linear_combination -α229_eq

def u2 : (OK229)ˣ where
  val := α229 + 2
  inv := 2 * α229 - α229 ^ 2
  val_inv := by linear_combination -α229_eq
  inv_val := by linear_combination -α229_eq

theorem log_units_det_ne_zero :
    Real.log |r1| * Real.log |r2 + 2| - Real.log |r2| * Real.log |r1 + 2| ≠ 0 := by
  obtain ⟨hr1a, hr1b, hr2a, hr2b, _, _, h1eq, _, _⟩ := roots_spec
  have h_r1_abs : 2 < |r1| := by
    rw [abs_of_neg (by linarith)]; linarith
  have h_l1_pos : 0 < Real.log |r1| := Real.log_pos (by linarith)
  have h_r2_abs : |r2| < 1 / 2 := by rw [abs_of_pos hr2a]; exact hr2b
  have h_l2_neg : Real.log |r2| < 0 := Real.log_neg (abs_pos.mpr hr2a.ne') (by linarith)
  have h_r2p2 : 2 < |r2 + 2| := by rw [abs_of_pos (by linarith)]; linarith
  have h_l2p2_pos : 0 < Real.log |r2 + 2| := Real.log_pos (by linarith)
  -- Check r1 + 2 ∈ (-1, 0): actually r1 ∈ (-2.5, -2) because f(-2.5) = -15.625 + 10 + 1 = -4.625 < 0!
  have hr1_gt : -5 / 2 < r1 := by
    by_contra h
    push Not at h
    have hfac : r1 ^ 3 - 4 * r1 + 1 =
        (r1 + 5 / 2) * (r1 ^ 2 - (5 / 2) * r1 + 9 / 4) - 37 / 8 := by ring
    have hpos : 0 < r1 ^ 2 - (5 / 2) * r1 + 9 / 4 := by nlinarith
    have hpoly : r1 ^ 3 - 4 * r1 + 1 < 0 := by nlinarith
    linarith
  have h_r1p2_abs : |r1 + 2| < 1 / 2 := by
    rw [abs_of_neg (by linarith)]; linarith
  have h_r1p2_ne : r1 + 2 ≠ 0 := by linarith
  have h_l1p2_neg : Real.log |r1 + 2| < 0 := Real.log_neg (abs_pos.mpr h_r1p2_ne) (by linarith)
  have hr1_gt22 : -22 / 10 < r1 := by
    by_contra h
    push Not at h
    have h1 : (r1 + 22 / 10) * (r1 ^ 2 - (22 / 10) * r1 + (22 / 10) ^ 2 - 4) =
        r1 ^ 3 - 4 * r1 + (22 / 10) ^ 3 - 4 * (22 / 10) := by ring
    have hpos : 0 < r1 ^ 2 - (22 / 10) * r1 + (22 / 10) ^ 2 - 4 := by nlinarith
    have hneg : r1 ^ 3 - 4 * r1 + 1 < 0 := by nlinarith
    linarith
  have hr2_lt3 : r2 < 3 / 10 := by
    by_contra h
    push Not at h
    have hsq : r2 ^ 2 < 1 / 4 := by nlinarith
    have hneg : r2 ^ 3 - 4 * r2 + 1 < 0 := by nlinarith
    linarith
  have h_l1_lt : Real.log |r1| < 1 := by
    have hlt : |r1| < Real.exp 1 := by
      rw [abs_of_neg (by linarith)]; linarith [Real.exp_one_gt_d9]
    have := Real.log_lt_log (abs_pos.mpr (by linarith)) hlt
    simpa [Real.log_exp] using this
  have h_l2p2_lt : Real.log |r2 + 2| < 1 := by
    have hlt : |r2 + 2| < Real.exp 1 := by
      rw [abs_of_pos (by linarith)]; linarith [Real.exp_one_gt_d9]
    have := Real.log_lt_log (abs_pos.mpr (by linarith)) hlt
    simpa [Real.log_exp] using this
  have h_l2_lt : Real.log |r2| < -1 := by
    have hlt : |r2| < Real.exp (-1) := by
      rw [abs_of_pos hr2a, Real.exp_neg]
      have : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
      have hinv : (1 / 3 : ℝ) < (Real.exp 1)⁻¹ := by
        rw [one_div, inv_lt_inv₀ (by norm_num) (Real.exp_pos 1)]
        linarith [Real.exp_one_lt_d9]
      linarith
    have := Real.log_lt_log (abs_pos.mpr hr2a.ne') hlt
    simpa [Real.log_exp] using this
  have h_l1p2_lt : Real.log |r1 + 2| < -1 := by
    have hlt : |r1 + 2| < Real.exp (-1) := by
      rw [abs_of_neg (by linarith), Real.exp_neg]
      have hinv : (1 / 3 : ℝ) < (Real.exp 1)⁻¹ := by
        rw [one_div, inv_lt_inv₀ (by norm_num) (Real.exp_pos 1)]
        linarith [Real.exp_one_lt_d9]
      linarith
    have := Real.log_lt_log (abs_pos.mpr h_r1p2_ne) hlt
    simpa [Real.log_exp] using this
  nlinarith

/-! ### Class number 1: `IsPrincipalIdealRing (OK229)` -/

theorem isPrincipalIdealRing_K229 : IsPrincipalIdealRing (OK229) := by
  refine NumberField.RingOfIntegers.isPrincipalIdealRing_of_isPrincipal_of_norm_le_of_isPrime ?_
  intro I hIprime hInorm
  rw [nrReal_nrComplex_K229.2, finrank_K229, discr_K229] at hInorm
  have hbound : (Ideal.absNorm (I : Ideal (OK229)) : ℝ) < 4 := by
    have hsqrt : Real.sqrt (229 : ℝ) < 16 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    have h1 : (4 / Real.pi) ^ 0 * ((Nat.factorial 3 : ℝ) / (3 : ℝ) ^ 3 * Real.sqrt (|(229 : ℤ)| : ℝ)) < 4 := by
      simp only [pow_zero, one_mul, show (|(229 : ℤ)| : ℝ) = 229 by norm_num]
      norm_num [Nat.factorial]
      linarith
    exact hInorm.trans_lt h1
  have hnorm_le3 : Ideal.absNorm (I : Ideal (OK229)) ≤ 3 := by
    have : Ideal.absNorm (I : Ideal (OK229)) < 4 := by exact_mod_cast hbound
    omega
  have hnorm_pos : 0 < Ideal.absNorm (I : Ideal (OK229)) :=
    Ideal.absNorm_pos_of_nonZeroDivisors I
  have hnorm_ne1 : Ideal.absNorm (I : Ideal (OK229)) ≠ 1 := by
    intro h1
    exact hIprime.ne_top ((Ideal.absNorm_eq_one_iff).mp h1)
  have hnorm_2_or_3 : Ideal.absNorm (I : Ideal (OK229)) = 2 ∨
      Ideal.absNorm (I : Ideal (OK229)) = 3 := by omega
  rcases hnorm_2_or_3 with h2 | h3
  · -- Norm 2: unique prime ideal is (α229 - 1) since N(α229 - 1) = 2!
    have h2mem : ((2 : ℕ) : OK229) ∈ (I : Ideal (OK229)) := by
      rw [← h2]
      exact Ideal.absNorm_mem (I : Ideal (OK229))
    have hcard : Nat.card (OK229 ⧸ (I : Ideal (OK229))) = 2 := by
      rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply]; exact h2
    have hα_sub_1 : α229 - 1 ∈ (I : Ideal (OK229)) := by
      have : (I : Ideal (OK229)).IsMaximal :=
        hIprime.isMaximal (nonZeroDivisors.coe_ne_zero I)
      let F := OK229 ⧸ (I : Ideal (OK229))
      let : Field F := Ideal.Quotient.field (I : Ideal (OK229))
      have : Fintype F := Fintype.ofFinite F
      have hFc : Fintype.card F = 2 := by rw [← Nat.card_eq_fintype_card]; exact hcard
      let q : OK229 →+* F := Ideal.Quotient.mk (I : Ideal (OK229))
      have hq2 : (2 : F) = 0 := by
        have h := Ideal.Quotient.eq_zero_iff_mem.mpr h2mem
        simpa [map_ofNat] using h
      have hq_eq : (q α229) ^ 3 + 1 = 0 := by
        have h := congrArg q α229_eq
        simp only [map_add, map_sub, map_pow, map_mul, map_one, map_zero, map_ofNat] at h
        linear_combination h + 2 * q α229 * hq2
      have hpow2 : (q α229) ^ 2 = q α229 := by
        have := FiniteField.pow_card (q α229)
        rwa [hFc] at this
      have hpow3 : (q α229) ^ 3 = q α229 := by
        calc (q α229) ^ 3 = (q α229) ^ 2 * q α229 := by ring
          _ = q α229 * q α229 := by rw [hpow2]
          _ = (q α229) ^ 2 := by ring
          _ = q α229 := hpow2
      rw [hpow3] at hq_eq
      have hsub : q (α229 - 1) = 0 := by
        rw [map_sub, map_one]
        linear_combination hq_eq - hq2
      exact Ideal.Quotient.eq_zero_iff_mem.mp hsub
    have hle : Ideal.span {α229 - 1} ≤ (I : Ideal (OK229)) :=
      Ideal.span_singleton_le_iff_mem _ |>.mpr hα_sub_1
    have hnorm_span : Ideal.absNorm (Ideal.span {α229 - 1}) = 2 := by
      rw [Ideal.absNorm_span_singleton]
      have hN : ((Algebra.norm ℤ (α229 - 1) : ℤ) : ℝ) = 2 := by
        have h1 : ((Algebra.norm ℤ (α229 - 1) : ℤ) : ℚ) = Algebra.norm ℚ (αK - 1) := by
          have := Algebra.coe_norm_int (K := K229) (α229 - 1)
          have hcoe : ((α229 - 1 : OK229) : K229) = αK - 1 := by push_cast; rfl
          rwa [hcoe] at this
        have h2' := norm_eq_prod_realEmb (αK - 1)
        rw [← h1] at h2'
        simp only [map_sub, map_one, realEmb_αK_0, realEmb_αK_1, realEmb_αK_2] at h2'
        obtain ⟨hsum, hpair, hprod⟩ := vieta_roots
        have hcast : ((Algebra.norm ℤ (α229 - 1) : ℤ) : ℝ) = (r1 - 1) * (r2 - 1) * (r3 - 1) := by
          simpa using h2'
        linear_combination hcast + hsum - hpair + hprod
      have hNZ : Algebra.norm ℤ (α229 - 1) = 2 := by exact_mod_cast hN
      rw [hNZ]; rfl
    have heq : (I : Ideal (OK229)) = Ideal.span {α229 - 1} := by
      -- Both ideals have the same finite quotient cardinality 2, and span ≤ I
      have hcard_span : Nat.card (OK229 ⧸ Ideal.span ({α229 - 1} : Set OK229)) = 2 := by
        rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply]; exact hnorm_span
      have hfin_span : Finite (OK229 ⧸ Ideal.span ({α229 - 1} : Set OK229)) :=
        Nat.finite_of_card_ne_zero (by omega)
      have hfin_I : Finite (OK229 ⧸ (I : Ideal OK229)) :=
        Nat.finite_of_card_ne_zero (by omega)
      have hsurj : Function.Surjective (Ideal.Quotient.factor hle) :=
        Ideal.Quotient.factor_surjective hle
      have hinj : Function.Injective (Ideal.Quotient.factor hle) := by
        have := Fintype.ofFinite (OK229 ⧸ Ideal.span ({α229 - 1} : Set OK229))
        have := Fintype.ofFinite (OK229 ⧸ (I : Ideal OK229))
        refine (Fintype.bijective_iff_surjective_and_card (Ideal.Quotient.factor hle)).mpr
          ⟨hsurj, ?_⟩ |>.1
        rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcard_span, hcard]
      refine le_antisymm ?_ hle
      intro x hx
      have h0 : Ideal.Quotient.factor hle (Ideal.Quotient.mk _ x) = 0 := by
        rw [Ideal.Quotient.factor_mk]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr hx
      have hmk0 : Ideal.Quotient.mk (Ideal.span ({α229 - 1} : Set OK229)) x = 0 :=
        hinj (by rw [h0, map_zero])
      exact Ideal.Quotient.eq_zero_iff_mem.mp hmk0
    exact ⟨⟨α229 - 1, heq⟩⟩
  · -- Norm 3: impossible since X^3 - 4X + 1 has no root in 𝔽_3
    exfalso
    have : (I : Ideal (OK229)).IsMaximal := hIprime.isMaximal (nonZeroDivisors.coe_ne_zero I)
    let F := OK229 ⧸ (I : Ideal (OK229))
    let : Field F := Ideal.Quotient.field (I : Ideal (OK229))
    have : Fintype F := Fintype.ofFinite F
    have hcard : Nat.card F = 3 := by
      dsimp [F]; rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply]; exact h3
    have hFc : Fintype.card F = 3 := by rw [← Nat.card_eq_fintype_card]; exact hcard
    let q : OK229 →+* F := Ideal.Quotient.mk (I : Ideal (OK229))
    have h3mem : ((3 : ℕ) : OK229) ∈ (I : Ideal (OK229)) := by
      rw [← h3]; exact Ideal.absNorm_mem _
    have hq3 : (3 : F) = 0 := by
      have h := Ideal.Quotient.eq_zero_iff_mem.mpr h3mem
      simpa [map_ofNat] using h
    have hpow3 : (q α229) ^ 3 = q α229 := by
      have := FiniteField.pow_card (q α229)
      rwa [hFc] at this
    have hq_eq : (q α229) ^ 3 - 4 * q α229 + 1 = 0 := by
      have h := congrArg q α229_eq
      simpa [map_add, map_sub, map_mul, map_pow, map_ofNat, map_one] using h
    rw [hpow3] at hq_eq
    have h10 : (1 : F) = 0 := by
      linear_combination hq_eq + q α229 * hq3
    exact one_ne_zero h10

/-! ### `K229` is not Galois over `ℚ` (since `229` is not a square in `K229`) -/

/-- `K229` is not Galois over `ℚ`: if it were, `√229 ∈ K229`, contradicting `2 ∤ [K229 : ℚ] = 3`. -/
theorem not_isGalois_K229 : ¬ IsGalois ℚ K229 := by
  intro hGal
  have hsplits : Polynomial.Splits (f229.map (algebraMap ℚ K229)) := by
    rw [← minpoly_αK]
    exact hGal.to_normal.splits αK
  -- Since f229 splits into 3 roots a, b, c in K229, D = (a - b)(b - c)(c - a) ∈ K229 satisfies D^2 = 229
  have hdeg := hsplits.natDegree_eq_card_roots
  rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ K229).injective, f229_natDegree] at hdeg
  obtain ⟨a, b, c, hroots⟩ := Multiset.card_eq_three.mp hdeg.symm
  have hprod : f229.map (algebraMap ℚ K229) = (X - C a) * (X - C b) * (X - C c) := by
    calc
      f229.map (algebraMap ℚ K229) =
          ((f229.map (algebraMap ℚ K229)).roots.map fun r => X - C r).prod :=
        hsplits.eq_prod_roots_of_monic (f229_monic.map _)
      _ = _ := by rw [hroots]; simp [mul_assoc]
  have hr : (X - C a) * (X - C b) * (X - C c) =
      (X ^ 3 : K229[X]) - C (a + b + c) * X ^ 2 + C (a * b + a * c + b * c) * X - C (a * b * c) := by
    simp only [map_add, map_mul]; ring
  rw [hr] at hprod
  have h2 := congrArg (fun P : K229[X] => P.coeff 2) hprod
  have h1 := congrArg (fun P : K229[X] => P.coeff 1) hprod
  have h0 := congrArg (fun P : K229[X] => P.coeff 0) hprod
  norm_num only [f229, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, Polynomial.map_ofNat, Polynomial.map_one,
    map_ofNat, map_one,
    coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C,
    coeff_ofNat_mul, coeff_X, coeff_one,
    ↓reduceIte, add_zero, zero_add, sub_zero, zero_sub, mul_one, mul_zero] at h2 h1 h0
  have hSum : a + b + c = 0 := by linear_combination h2
  have hPair : a * b + a * c + b * c = -4 := by linear_combination -h1
  have hProd : a * b * c = -1 := by linear_combination h0
  let D : K229 := (a - b) * (b - c) * (c - a)
  have hDsq : D ^ 2 = (229 : K229) := by
    have hc : c = -(a + b) := by linear_combination hSum
    rw [hc] at hPair hProd
    have hp2 : a ^ 2 + a * b + b ^ 2 = 4 := by linear_combination -hPair
    have hp3 : a * b * (a + b) = 1 := by linear_combination -hProd
    calc
      D ^ 2 = ((a - b) * (b - -(a + b)) * (-(a + b) - a)) ^ 2 := by dsimp [D]; rw [hc]
      _ = 4 * (a ^ 2 + a * b + b ^ 2) ^ 3 - 27 * (a * b * (a + b)) ^ 2 := by ring
      _ = 4 * 4 ^ 3 - 27 * 1 ^ 2 := by rw [hp2, hp3]
      _ = 229 := by norm_num
  -- Now D ∉ ℚ (since 229 is prime, not a square in ℚ), so [ℚ(D) : ℚ] = 2 divides [K229 : ℚ] = 3, contradiction!
  have hD_not_rat : ∀ q : ℚ, (algebraMap ℚ K229 q) ≠ D := by
    intro q hq
    have hq2 : q ^ 2 = 229 := (algebraMap ℚ K229).injective (by
      rw [map_pow, hq, hDsq, map_ofNat])
    have hden1 : q.den = 1 := by
      have h1 : (q.num : ℚ) ^ 2 = 229 * (q.den : ℚ) ^ 2 := by
        have := congrArg (fun x : ℚ => x * (q.den : ℚ) ^ 2) hq2
        have hnd := Rat.mul_den_eq_num q
        have hsq : (q * q.den) ^ 2 = (q.num : ℚ) ^ 2 := by rw [hnd]
        linarith [show q ^ 2 * (q.den : ℚ) ^ 2 = (q * q.den) ^ 2 by ring]
      have hZ : q.num ^ 2 = 229 * (q.den : ℤ) ^ 2 := by exact_mod_cast h1
      have hcop : Nat.Coprime q.num.natAbs q.den := q.reduced
      have hdvd : q.den ^ 2 ∣ q.num.natAbs ^ 2 := by
        refine ⟨229, ?_⟩
        have := congrArg Int.natAbs hZ
        simpa [Int.natAbs_mul, Int.natAbs_pow, mul_comm] using this
      have h1 : q.den ^ 2 = 1 := Nat.eq_one_of_dvd_one (by
        have hcop2 : Nat.Coprime (q.den ^ 2) (q.num.natAbs ^ 2) := (hcop.symm).pow 2 2
        exact hcop2.dvd_of_dvd_mul_left (by simpa using hdvd))
      nlinarith
    have hnum2 : q.num.natAbs ^ 2 = 229 := by
      have hq_eq : q = q.num := by
        have := (Rat.num_div_den q).symm; rw [hden1] at this; simpa using this
      rw [hq_eq] at hq2
      have hZ : q.num ^ 2 = 229 := by exact_mod_cast hq2
      have := congrArg Int.natAbs hZ
      simpa [Int.natAbs_pow] using this
    have : q.num.natAbs ≤ 16 := by nlinarith
    interval_cases h' : q.num.natAbs <;> norm_num at hnum2
  let E : IntermediateField ℚ K229 := IntermediateField.adjoin ℚ {D}
  have hE_deg : Module.finrank ℚ E = 2 := by
    have hmin : minpoly ℚ D = X ^ 2 - C 229 := by
      refine (minpoly.eq_of_irreducible_of_monic ?_ ?_ ?_).symm
      · refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ ?_
        · rw [Polynomial.natDegree_X_pow_sub_C]; decide
        · intro q hq
          rw [Polynomial.IsRoot.def, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hq
          have h1 : (algebraMap ℚ K229 q) ^ 2 = D ^ 2 := by
            rw [← map_pow, hq, hDsq]; simp
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp h1 with h | h
          · exact hD_not_rat q h
          · exact hD_not_rat (-q) (by rw [map_neg, h, neg_neg])
      · simpa [sub_eq_zero] using hDsq
      · exact Polynomial.monic_X_pow_sub_C 229 (by norm_num)
    have hfin := IntermediateField.adjoin.finrank (IsIntegral.of_finite ℚ D)
    rw [hmin, Polynomial.natDegree_X_pow_sub_C] at hfin
    exact hfin
  have hdvd : Module.finrank ℚ E ∣ Module.finrank ℚ K229 := by
    refine ⟨Module.finrank E K229, ?_⟩
    exact (Module.finrank_mul_finrank ℚ E K229).symm
  rw [hE_deg, finrank_K229] at hdvd
  norm_num at hdvd

/-! ### Root count mod `p` and Kummer-Dedekind prime splitting in `OK229` -/

def rootCount229 (p : ℕ) : ℕ :=
  ((Finset.range p).filter (fun a => (a ^ 3 + 1) % p = (4 * a) % p)).card

/-- Number of primes `v : HeightOneSpectrum (OK229)` of norm `p` equals `rootCount229 p` for any prime `p`. -/
theorem card_primes_absNorm_eq_rootCount (p : ℕ) (hp : p.Prime) :
    Nat.card {v : IsDedekindDomain.HeightOneSpectrum (OK229) // Ideal.absNorm v.asIdeal = p} =
      rootCount229 p := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  -- Every prime ideal v of norm p lies above (p) ⊆ ℤ and induces a ring hom OK229 →+* ZMod p
  -- sending α229 to a root of X^3 - 4X + 1 in ZMod p; conversely each root a ∈ ZMod p gives
  -- the kernel of the evaluation hom ℤ[α229] → ZMod p (which has norm p, hence is prime!).
  let R := (Finset.range p).filter (fun a => (a ^ 3 + 1) % p = (4 * a) % p)
  have hcard_R : R.card = rootCount229 p := rfl
  -- Construct bijection between {a : ZMod p // a^3 - 4a + 1 = 0} and {v : HeightOneSpectrum (OK229) // absNorm v = p}
  let toIdeal : {a : ZMod p // a ^ 3 - 4 * a + 1 = 0} →
      {v : IsDedekindDomain.HeightOneSpectrum (OK229) // Ideal.absNorm v.asIdeal = p} := fun ⟨a, ha⟩ => by
    let φA : OK229 →ₐ[ℤ] ZMod p := pbZ.lift a (by
      rw [pbZ_gen, minpoly_α229]
      simpa [f229Z, map_ofNat] using ha)
    let φ : OK229 →+* ZMod p := φA.toRingHom
    have hsurj : Function.Surjective φ := fun y => by
      refine ⟨(y.val : OK229), ?_⟩
      simp [φ]
    let I : Ideal (OK229) := RingHom.ker φ
    have hquot : (OK229 ⧸ I) ≃+* ZMod p := RingHom.quotientKerEquivOfSurjective hsurj
    have hnorm : Ideal.absNorm I = p := by
      rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_congr hquot.toEquiv, Nat.card_zmod]
    have hmax : I.IsMaximal := by
      rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
      exact hquot.toMulEquiv.isField (Field.toIsField (ZMod p))
    have hpr : I.IsPrime := hmax.isPrime
    have hne : I ≠ ⊥ := by
      intro hbot
      rw [hbot, Ideal.absNorm_bot] at hnorm
      exact hp.ne_zero hnorm.symm
    exact ⟨⟨I, hpr, hne⟩, hnorm⟩
  have hbij : Function.Bijective toIdeal := by
    constructor
    · -- Injective
      intro ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩ heq
      have hI : RingHom.ker (pbZ.lift a₁ (by rw [pbZ_gen, minpoly_α229]; simpa [f229Z, map_ofNat] using ha₁)).toRingHom =
          RingHom.ker (pbZ.lift a₂ (by rw [pbZ_gen, minpoly_α229]; simpa [f229Z, map_ofNat] using ha₂)).toRingHom :=
        congrArg (fun x => x.1.asIdeal) heq
      have hmem : α229 - (a₁.val : OK229) ∈
          RingHom.ker (pbZ.lift a₁ (by rw [pbZ_gen, minpoly_α229]; simpa [f229Z, map_ofNat] using ha₁)).toRingHom := by
        rw [RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val]
        change (pbZ.lift a₁ _) pbZ.gen - a₁ = 0
        rw [PowerBasis.lift_gen, sub_self]
      rw [hI] at hmem
      rw [RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val] at hmem
      change (pbZ.lift a₂ _) pbZ.gen - a₁ = 0 at hmem
      rw [PowerBasis.lift_gen, sub_eq_zero] at hmem
      exact Subtype.ext hmem.symm
    · -- Surjective
      intro ⟨v, hv⟩
      have hcard_q : Nat.card (OK229 ⧸ v.asIdeal) = p := by
        rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply]; exact hv
      have : v.asIdeal.IsMaximal := v.isMaximal
      let F := OK229 ⧸ v.asIdeal
      let : Field F := Ideal.Quotient.field v.asIdeal
      have : Fintype F := Fintype.ofFinite F
      have hFc : Fintype.card F = p := by rw [← Nat.card_eq_fintype_card]; exact hcard_q
      let iso : ZMod p ≃+* F := ZMod.ringEquivOfPrime F hp hFc
      let q : OK229 →+* ZMod p := iso.symm.toRingHom.comp (Ideal.Quotient.mk v.asIdeal)
      let a : ZMod p := q α229
      have ha : a ^ 3 - 4 * a + 1 = 0 := by
        have h := congrArg q α229_eq
        simpa [a, map_add, map_sub, map_mul, map_pow, map_ofNat, map_one] using h
      refine ⟨⟨a, ha⟩, ?_⟩
      apply Subtype.ext
      apply IsDedekindDomain.HeightOneSpectrum.ext
      have hq_eq : q.toIntAlgHom =
          pbZ.lift a (by rw [pbZ_gen, minpoly_α229]; simpa [f229Z, map_ofNat] using ha) := by
        apply pbZ.algHom_ext
        rw [PowerBasis.lift_gen]
        rfl
      change RingHom.ker (pbZ.lift a (by rw [pbZ_gen, minpoly_α229]; simpa [f229Z, map_ofNat] using ha)).toRingHom = v.asIdeal
      rw [← hq_eq]
      ext x
      simp [RingHom.mem_ker, q]
      exact Ideal.Quotient.eq_zero_iff_mem
  rw [← Nat.card_congr (Equiv.ofBijective toIdeal hbij)]
  -- Match {a : ZMod p // a^3 - 4a + 1 = 0} with R
  have heq_card : Nat.card {a : ZMod p // a ^ 3 - 4 * a + 1 = 0} = R.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    refine Finset.card_bij (fun (a : ZMod p) _ => a.val) ?_ ?_ ?_
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨a.val_lt, ?_⟩
      have h1 : (a ^ 3 + 1 : ZMod p) = 4 * a := by linear_combination ha
      have h2 : (((a.val ^ 3 + 1 : ℕ) : ZMod p)) = ((4 * a.val : ℕ) : ZMod p) := by
        simpa [ZMod.natCast_zmod_val] using h1
      simpa only [ZMod.val_natCast] using congrArg ZMod.val h2
    · intro a₁ _ a₂ _ hval
      exact ZMod.val_injective p hval
    · intro n hn
      obtain ⟨hnp, hmod⟩ := Finset.mem_filter.mp hn
      refine ⟨(n : ZMod p), ?_, ZMod.val_natCast_of_lt (Finset.mem_range.mp hnp)⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have h1 : ((n ^ 3 + 1 : ℕ) : ZMod p) = ((4 * n : ℕ) : ZMod p) := by
        simpa only [ZMod.natCast_mod] using congrArg (fun t : ℕ => (t : ZMod p)) hmod
      push_cast at h1
      linear_combination h1
  exact heq_card.trans hcard_R

/-- For any rational prime `p`, the principal ideal `(p)` in `OK229` has `absNorm = p^3`. -/
theorem absNorm_span_nat_prime (p : ℕ) : Ideal.absNorm (Ideal.span {(p : OK229)}) = p ^ 3 := by
  rw [Ideal.absNorm_span_singleton]
  have hN : ((Algebra.norm ℤ (p : OK229) : ℤ) : ℝ) = (p : ℝ) ^ 3 := by
    have h1 : ((Algebra.norm ℤ (p : OK229) : ℤ) : ℚ) = Algebra.norm ℚ (p : K229) := by
      have := Algebra.coe_norm_int (K := K229) (p : OK229)
      have hcoe : (((p : OK229) : K229)) = (p : K229) := by simp
      rwa [hcoe] at this
    have h2 := norm_eq_prod_realEmb (p : K229)
    rw [← h1] at h2
    have hcast : ((Algebra.norm ℤ (p : OK229) : ℤ) : ℝ) =
        realEmb 0 (p : K229) * realEmb 1 (p : K229) * realEmb 2 (p : K229) := by simpa using h2
    rw [hcast]
    simp only [map_natCast]
    ring
  have hNZ : Algebra.norm ℤ (p : OK229) = (p : ℤ) ^ 3 := by exact_mod_cast hN
  rw [hNZ, Int.natAbs_pow, Int.natAbs_natCast]

/-- Every prime ideal `v` of `OK229` has `absNorm` a power of a rational prime, and at most 3 primes
of `OK229` divide any rational prime `p`. -/
theorem card_primes_above_le_three (p : ℕ) (hp : p.Prime)
    (S : Finset (IsDedekindDomain.HeightOneSpectrum OK229))
    (hS : ∀ v ∈ S, p ∣ Ideal.absNorm v.asIdeal) : S.card ≤ 3 := by
  classical
  have hp_gt1 : 1 < p := hp.one_lt
  have hnorm_pos : ∀ v : IsDedekindDomain.HeightOneSpectrum OK229, 0 < Ideal.absNorm v.asIdeal :=
    fun v => Ideal.absNorm_pos_of_nonZeroDivisors ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩
  have hmem : ∀ v ∈ S, (p : OK229) ∈ v.asIdeal := by
    intro v hv
    have hdvd : p ∣ Ideal.absNorm v.asIdeal := hS v hv
    have hprime_pow : ∃ q : ℕ, q.Prime ∧ ∃ k : ℕ, 0 < k ∧ Ideal.absNorm v.asIdeal = q ^ k := by
      have : v.asIdeal.IsMaximal := v.isMaximal
      let F := OK229 ⧸ v.asIdeal
      let : Field F := Ideal.Quotient.field v.asIdeal
      have hpos : 0 < Nat.card F := by
        have hne := (hnorm_pos v).ne'
        rw [Ideal.absNorm_apply, Submodule.cardQuot_apply] at hne
        exact Nat.pos_of_ne_zero hne
      have : Finite F := Nat.finite_of_card_ne_zero hpos.ne'
      have : Fintype F := Fintype.ofFinite F
      obtain ⟨k, hq, hcard⟩ := FiniteField.card F (ringChar F)
      refine ⟨ringChar F, hq, (k : ℕ), k.pos, ?_⟩
      rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
      exact hcard
    obtain ⟨q, hq, k, hk, hnorm⟩ := hprime_pow
    rw [hnorm] at hdvd
    have hpq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow hdvd)
    subst hpq
    have hpow_mem : (p : OK229) ^ k ∈ v.asIdeal := by
      have h := Ideal.absNorm_mem v.asIdeal
      rw [hnorm, Nat.cast_pow] at h
      exact h
    exact v.isPrime.mem_of_pow_mem k hpow_mem
  have hdvd_prod : (∏ v ∈ S, v.asIdeal) ∣ Ideal.span {(p : OK229)} := by
    refine Finset.prod_dvd_of_coprime ?_ ?_
    · intro v hv w hw hvw
      have hv_max : v.asIdeal.IsMaximal := v.isMaximal
      have hw_max : w.asIdeal.IsMaximal := w.isMaximal
      exact Ideal.isCoprime_iff_sup_eq.mpr (hv_max.coprime_of_ne hw_max (fun h =>
        hvw (IsDedekindDomain.HeightOneSpectrum.ext h)))
    · intro v hv
      exact Ideal.dvd_iff_le.mpr (Ideal.span_singleton_le_iff_mem _ |>.mpr (hmem v hv))
  obtain ⟨J, hJ⟩ := hdvd_prod
  have hnorm_eq : p ^ 3 = (∏ v ∈ S, Ideal.absNorm v.asIdeal) * Ideal.absNorm J := by
    have h1 := congrArg Ideal.absNorm hJ
    rw [absNorm_span_nat_prime, map_mul, map_prod] at h1
    exact h1
  have hJ_pos : 0 < Ideal.absNorm J := by
    by_contra h0
    have hJ0 : Ideal.absNorm J = 0 := by omega
    rw [hJ0, mul_zero] at hnorm_eq
    exact pow_ne_zero 3 hp.ne_zero hnorm_eq
  have hprod_ge : p ^ S.card ≤ ∏ v ∈ S, Ideal.absNorm v.asIdeal := by
    calc p ^ S.card = ∏ _v ∈ S, p := by rw [Finset.prod_const]
      _ ≤ ∏ v ∈ S, Ideal.absNorm v.asIdeal := by
        refine Finset.prod_le_prod fun v hv => ?_
        exact Nat.le_of_dvd (hnorm_pos v) (hS v hv)
  have hpow_le : p ^ S.card ≤ p ^ 3 := by
    calc p ^ S.card ≤ ∏ v ∈ S, Ideal.absNorm v.asIdeal := hprod_ge
      _ ≤ (∏ v ∈ S, Ideal.absNorm v.asIdeal) * Ideal.absNorm J :=
        Nat.le_mul_of_pos_right _ hJ_pos
      _ = p ^ 3 := hnorm_eq.symm
  exact (Nat.pow_le_pow_iff_right hp_gt1).mp hpow_le

end

end AlpogeCubic229
