import Conjectures.Erdos.P269.Part00
noncomputable section
/- Inlined local module IntegerImageCoordinates. -/
section




/-! Bounded coordinates on the image of an arbitrary integer source matrix. -/

namespace Erdos269Proof

open Matrix

noncomputable def integerImageBasisBound (targetRank sourceRank : ℕ) (B : ℝ) : ℤ :=
  generatedLatticeBasisBound targetRank sourceRank (Int.ceil B)

theorem bounded_integer_matrix_image_basis {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℤ) {B : ℝ} (hB : 0 ≤ B)
    (hA : ∀ i j, |(A i j : ℝ)| ≤ B) :
    ∃ k ≤ m, ∃ basis : Module.Basis (Fin k) ℤ A.mulVecLin.range,
      ∀ j i, |(basis j : Fin m → ℤ) i| ≤ integerImageBasisBound m n B := by
  let standard := Pi.basisFun ℤ (Fin n)
  let f := A.mulVecLin.rangeRestrict
  let generators : Fin n → A.mulVecLin.range := fun j => f (standard j)
  have hspan : Submodule.span ℤ (Set.range generators) = ⊤ := by
    calc
      Submodule.span ℤ (Set.range generators) =
          Submodule.map f (Submodule.span ℤ (Set.range standard)) := by
        rw [Submodule.map_span, ← Set.range_comp]
        rfl
      _ = ⊤ := by
        rw [standard.span_eq, Submodule.map_top,
          LinearMap.range_eq_top.mpr A.mulVecLin.surjective_rangeRestrict]
  have hcolumn (j : Fin n) : (generators j : Fin m → ℤ) = fun i => A i j := by
    change A *ᵥ (standard j) = _
    simp only [standard, Pi.basisFun_apply, Matrix.mulVec_single_one]
    rfl
  have hbound : ∀ j i, |(generators j : Fin m → ℤ) i| ≤ Int.ceil B := by
    intro j i
    have hreal : |((generators j : Fin m → ℤ) i : ℝ)| ≤ B := by
      simpa only [hcolumn] using hA i j
    exact_mod_cast hreal.trans (Int.le_ceil B)
  obtain ⟨k, hk, basis, hbasis⟩ := bounded_generated_integer_lattice_basis m
    A.mulVecLin.range generators hspan (Int.ceil_nonneg hB) hbound
  exact ⟨k, hk, basis, by simpa only [Fintype.card_fin, integerImageBasisBound] using hbasis⟩

noncomputable def integerImageCoordinateMap {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) ℤ) (basis : Module.Basis (Fin k) ℤ A.mulVecLin.range) :
    (Fin n → ℤ) →ₗ[ℤ] (Fin k → ℤ) :=
  basis.equivFun.toLinearMap.comp A.mulVecLin.rangeRestrict

theorem integerImageCoordinateMap_surjective {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) ℤ) (basis : Module.Basis (Fin k) ℤ A.mulVecLin.range) :
    Function.Surjective (integerImageCoordinateMap A basis) :=
  basis.equivFun.surjective.comp A.mulVecLin.surjective_rangeRestrict

theorem integerImageCoordinateMap_kernel {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) ℤ) (basis : Module.Basis (Fin k) ℤ A.mulVecLin.range) :
    (integerImageCoordinateMap A basis).ker = A.mulVecLin.ker := by
  ext x
  simp only [LinearMap.mem_ker, integerImageCoordinateMap, LinearMap.comp_apply]
  constructor
  · intro h
    have hx : A.mulVecLin.rangeRestrict x = 0 :=
      basis.equivFun.injective (h.trans basis.equivFun.map_zero.symm)
    exact congrArg (fun y : A.mulVecLin.range => y.val) hx
  · intro h
    have hx : A.mulVecLin.rangeRestrict x = 0 := Subtype.ext h
    rw [hx, map_zero]

noncomputable def integerImageCoordinateMatrix {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) ℤ) (basis : Module.Basis (Fin k) ℤ A.mulVecLin.range) :
    Matrix (Fin k) (Fin n) ℤ :=
  LinearMap.toMatrix' (integerImageCoordinateMap A basis)

theorem integerImageCoordinateMatrix_map {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) ℤ) (basis : Module.Basis (Fin k) ℤ A.mulVecLin.range) :
    (integerImageCoordinateMatrix A basis).mulVecLin = integerImageCoordinateMap A basis := by
  apply LinearMap.ext
  intro x
  exact LinearMap.toMatrix'_mulVec _ x

theorem integerImageCoordinateMatrix_surjective {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) ℤ) (basis : Module.Basis (Fin k) ℤ A.mulVecLin.range) :
    Function.Surjective (integerImageCoordinateMatrix A basis).mulVec := by
  change Function.Surjective (integerImageCoordinateMatrix A basis).mulVecLin
  rw [integerImageCoordinateMatrix_map]
  exact integerImageCoordinateMap_surjective A basis

theorem integerImageCoordinateMatrix_kernel {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) ℤ) (basis : Module.Basis (Fin k) ℤ A.mulVecLin.range) :
    (integerImageCoordinateMatrix A basis).mulVecLin.ker = A.mulVecLin.ker := by
  rw [integerImageCoordinateMatrix_map, integerImageCoordinateMap_kernel]

theorem integer_image_coordinate_matrix_bound {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) ℤ) (basis : Module.Basis (Fin k) ℤ A.mulVecLin.range)
    {B K : ℝ} (hB : 0 ≤ B) (hK : 0 ≤ K)
    (hA : ∀ i j, |(A i j : ℝ)| ≤ B)
    (hbasis : ∀ j i, |((basis j : Fin m → ℤ) i : ℝ)| ≤ K) (i : Fin k) (j : Fin n) :
    |(integerImageCoordinateMatrix A basis i j : ℝ)| ≤
      (Nat.factorial k : ℝ) * ((m : ℝ) * K ^ 2 + m * K * B) ^ k := by
  let y := A.mulVecLin.rangeRestrict (Pi.single j 1)
  have hy (r : Fin m) : |((y : Fin m → ℤ) r : ℝ)| ≤ B := by
    change |((A *ᵥ Pi.single j 1) r : ℝ)| ≤ B
    rw [Matrix.mulVec_single_one]
    exact hA r j
  change |(basis.equivFun y i : ℝ)| ≤ _
  exact integer_basis_coordinate_bound basis y hK hB hbasis hy i

end Erdos269Proof

end

/- Inlined local module IntegerSaturation. -/
section


/-! Exact integer equations for the saturated lattice in a rational column space. -/

namespace Erdos269Proof

open Matrix

noncomputable def integerGramAnnihilator {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℤ) :
    Matrix (Fin m) (Fin m) ℤ :=
  (Aᵀ * A).det • 1 - A * (Aᵀ * A).adjugate * Aᵀ

theorem integerGramAnnihilator_mul {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℤ) :
    integerGramAnnihilator A * A = 0 := by
  simp only [integerGramAnnihilator, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul,
    Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.mul_smul, Matrix.mul_one, sub_self]

theorem integerGramAnnihilator_real {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℤ) :
    (integerGramAnnihilator A).map (Int.castRingHom ℝ) =
      ((Aᵀ * A).det : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ) -
        A.map (Int.castRingHom ℝ) * ((Aᵀ * A).adjugate * Aᵀ).map (Int.castRingHom ℝ) := by
  have hform : integerGramAnnihilator A =
      (Aᵀ * A).det • 1 - A * ((Aᵀ * A).adjugate * Aᵀ) := by
    simp only [integerGramAnnihilator, Matrix.mul_assoc]
  rw [hform]
  ext i j
  simp [Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    Matrix.mul_apply, Matrix.intCast_apply]

theorem integerGramAnnihilator_real_kernel {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℤ)
    (hinjective : Function.Injective A.mulVec) :
    ((integerGramAnnihilator A).map (Int.castRingHom ℝ)).mulVecLin.ker =
      (A.map (Int.castRingHom ℝ)).mulVecLin.range := by
  let C := A.map (Int.castRingHom ℝ)
  let F := ((Aᵀ * A).adjugate * Aᵀ).map (Int.castRingHom ℝ)
  let d : ℝ := (Aᵀ * A).det
  have hd : d ≠ 0 := by
    change ((Aᵀ * A).det : ℝ) ≠ 0
    exact_mod_cast integer_injection_gram_det_ne_zero A hinjective
  have hproduct : (integerGramAnnihilator A).map (Int.castRingHom ℝ) * C = 0 := by
    have h := congrArg (fun M : Matrix (Fin m) (Fin k) ℤ => M.map (Int.castRingHom ℝ))
      (integerGramAnnihilator_mul A)
    have hzero : (0 : Matrix (Fin m) (Fin k) ℤ).map (Int.castRingHom ℝ) = 0 := by
      ext i j
      simp [Matrix.map_apply]
    rw [Matrix.map_mul, hzero] at h
    exact h
  ext x
  change ((integerGramAnnihilator A).map (Int.castRingHom ℝ)) *ᵥ x = 0 ↔
    ∃ y, C *ᵥ y = x
  constructor
  · intro hx
    have hform : d • x - C *ᵥ (F *ᵥ x) = 0 := by
      rw [integerGramAnnihilator_real, Matrix.sub_mulVec, Matrix.smul_mulVec,
        Matrix.one_mulVec, ← Matrix.mulVec_mulVec] at hx
      exact hx
    have hsolve : C *ᵥ (F *ᵥ x) = d • x := (sub_eq_zero.mp hform).symm
    refine ⟨d⁻¹ • (F *ᵥ x), ?_⟩
    rw [Matrix.mulVec_smul, hsolve, smul_smul, inv_mul_cancel₀ hd, one_smul]
  · rintro ⟨y, rfl⟩
    rw [Matrix.mulVec_mulVec, hproduct, Matrix.zero_mulVec]

noncomputable def integerColumnSaturation {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℤ) :
    Submodule ℤ (Fin m → ℤ) :=
  ((A.map (Int.castRingHom ℝ)).mulVecLin.range.restrictScalars ℤ).comap
    (integerVectorCast (Fin m))

theorem integer_matrix_kernel_cast {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (z : Fin n → ℤ) :
    A *ᵥ z = 0 ↔ A.map (Int.castRingHom ℝ) *ᵥ (fun i => (z i : ℝ)) = 0 := by
  have hcast : (fun i => ((A *ᵥ z) i : ℝ)) =
      A.map (Int.castRingHom ℝ) *ᵥ (fun i => (z i : ℝ)) := by
    funext i
    exact (Int.castRingHom ℝ).map_mulVec A z i
  rw [← hcast]
  constructor
  · intro h
    simp only [h, Pi.zero_apply, Int.cast_zero]
    rfl
  · intro h
    funext i
    have hi := congrFun h i
    change ((A *ᵥ z) i : ℝ) = 0 at hi
    change (A *ᵥ z) i = 0
    exact_mod_cast hi

theorem integerGramAnnihilator_kernel {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℤ)
    (hinjective : Function.Injective A.mulVec) :
    (integerGramAnnihilator A).mulVecLin.ker = integerColumnSaturation A := by
  ext z
  change integerGramAnnihilator A *ᵥ z = 0 ↔
    (fun i => (z i : ℝ)) ∈ (A.map (Int.castRingHom ℝ)).mulVecLin.range
  rw [integer_matrix_kernel_cast, ← integerGramAnnihilator_real_kernel A hinjective]
  rfl

end Erdos269Proof

end

/- Inlined local module IntegerColumnSpan. -/
section



/-! The real column space is preserved on passing to an integral image basis. -/

namespace Erdos269Proof

open Matrix

theorem integerImageBasis_real_range {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) ℤ) (basis : Module.Basis (Fin k) ℤ A.mulVecLin.range) :
    ((integerBasisMatrix basis).map (Int.castRingHom ℝ)).mulVecLin.range =
      (A.map (Int.castRingHom ℝ)).mulVecLin.range := by
  let C := integerBasisMatrix basis
  let Q := integerImageCoordinateMatrix A basis
  have hfactor : C * Q = A := by
    apply Matrix.ext_of_mulVec_single
    intro j
    rw [← Matrix.mulVec_mulVec]
    change C *ᵥ ((integerImageCoordinateMatrix A basis).mulVecLin (Pi.single j 1)) = _
    rw [integerImageCoordinateMatrix_map]
    exact integerBasisMatrix_coordinates basis (A.mulVecLin.rangeRestrict (Pi.single j 1))
  have hpreimage (j : Fin k) : ∃ z : Fin n → ℤ, A *ᵥ z = (basis j : Fin m → ℤ) :=
    (basis j).property
  choose lift hlift using hpreimage
  let D : Matrix (Fin n) (Fin k) ℤ := fun i j => lift j i
  have hreverse : A * D = C := by
    ext i j
    exact congrFun (hlift j) i
  have hfactorReal : C.map (Int.castRingHom ℝ) * Q.map (Int.castRingHom ℝ) =
      A.map (Int.castRingHom ℝ) := by
    have h := congrArg (fun M : Matrix (Fin m) (Fin n) ℤ => M.map (Int.castRingHom ℝ)) hfactor
    simpa only [Matrix.map_mul] using h
  have hreverseReal : A.map (Int.castRingHom ℝ) * D.map (Int.castRingHom ℝ) =
      C.map (Int.castRingHom ℝ) := by
    have h := congrArg (fun M : Matrix (Fin m) (Fin k) ℤ => M.map (Int.castRingHom ℝ)) hreverse
    simpa only [Matrix.map_mul] using h
  apply le_antisymm
  · intro x hx
    obtain ⟨z, hz⟩ := hx
    refine ⟨D.map (Int.castRingHom ℝ) *ᵥ z, ?_⟩
    change A.map (Int.castRingHom ℝ) *ᵥ (D.map (Int.castRingHom ℝ) *ᵥ z) = x
    rw [Matrix.mulVec_mulVec, hreverseReal]
    exact hz
  · intro x hx
    obtain ⟨z, hz⟩ := hx
    refine ⟨Q.map (Int.castRingHom ℝ) *ᵥ z, ?_⟩
    change C.map (Int.castRingHom ℝ) *ᵥ (Q.map (Int.castRingHom ℝ) *ᵥ z) = x
    rw [Matrix.mulVec_mulVec, hfactorReal]
    exact hz

theorem integerColumnSaturation_image_basis {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) ℤ) (basis : Module.Basis (Fin k) ℤ A.mulVecLin.range) :
    integerColumnSaturation (integerBasisMatrix basis) = integerColumnSaturation A := by
  unfold integerColumnSaturation
  rw [integerImageBasis_real_range A basis]

end Erdos269Proof

end

/- Inlined local module ArbitraryMatrixKernel. -/
section


/-! Bounded integer kernels for arbitrary finite source matrices. -/

namespace Erdos269Proof

open Matrix

noncomputable def integerImageMatrixBound (targetRank sourceRank imageRank : ℕ) (B : ℝ) : ℝ :=
  let K : ℝ := integerImageBasisBound targetRank sourceRank B
  (Nat.factorial imageRank : ℝ) * (targetRank * K ^ 2 + targetRank * K * B) ^ imageRank

theorem arbitrary_integer_matrix_kernel_basis {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℤ) {B : ℝ} (hB : 0 ≤ B)
    (hA : ∀ i j, |(A i j : ℝ)| ≤ B) :
    ∃ r ≤ m, ∃ k : ℕ, ∃ basis : Module.Basis (Fin k) ℤ A.mulVecLin.ker,
      Module.finrank ℤ A.mulVecLin.range = r ∧ k + r = n ∧
      ∀ i j, |(basis i : Fin n → ℤ) j| ≤
        integerKernelBasisBound n r (integerImageMatrixBound m n r B) := by
  obtain ⟨r, hr, imageBasis, himageBasis⟩ := bounded_integer_matrix_image_basis A hB hA
  let K : ℝ := integerImageBasisBound m n B
  have hKint : 0 ≤ integerImageBasisBound m n B :=
    generatedLatticeBasisBound_nonnegative m n (Int.ceil_nonneg hB)
  have hK : 0 ≤ K := by
    change (0 : ℝ) ≤ (integerImageBasisBound m n B : ℝ)
    exact_mod_cast hKint
  have himageBound : ∀ j i, |((imageBasis j : Fin m → ℤ) i : ℝ)| ≤ K := by
    intro j i
    change |((imageBasis j : Fin m → ℤ) i : ℝ)| ≤ (integerImageBasisBound m n B : ℝ)
    exact_mod_cast himageBasis j i
  let Q := integerImageCoordinateMatrix A imageBasis
  have hQBound : ∀ i j, |(Q i j : ℝ)| ≤ integerImageMatrixBound m n r B :=
    fun i j => integer_image_coordinate_matrix_bound A imageBasis hB hK hA himageBound i j
  have hQNonnegative : 0 ≤ integerImageMatrixBound m n r B := by
    change 0 ≤ (Nat.factorial r : ℝ) * ((m : ℝ) * K ^ 2 + m * K * B) ^ r
    positivity
  obtain ⟨k, kernelBasis, hrank, hkernelBasis⟩ := bounded_integer_matrix_kernel_basis Q
    (integerImageCoordinateMatrix_surjective A imageBasis) hQNonnegative hQBound
  have hkernel : Q.mulVecLin.ker = A.mulVecLin.ker := integerImageCoordinateMatrix_kernel A imageBasis
  let equivalence := LinearEquiv.ofEq Q.mulVecLin.ker A.mulVecLin.ker hkernel
  let basis := kernelBasis.map equivalence
  have himageRank : Module.finrank ℤ A.mulVecLin.range = r := by
    simpa using Module.finrank_eq_card_basis imageBasis
  refine ⟨r, hr, k, basis, himageRank, ?_, ?_⟩
  · simpa only [Fintype.card_fin] using hrank
  · intro i j
    simpa only [basis, equivalence, Module.Basis.map_apply, LinearEquiv.coe_ofEq_apply,
      Fintype.card_fin] using hkernelBasis i j

end Erdos269Proof

end

/- Inlined local module IntegerSaturationBounds. -/
section



/-! Bounded equations and bases for the saturated lattice of an integer column space. -/

namespace Erdos269Proof

open Matrix

theorem integer_matrix_product_entry_bound {ι κ τ : Type*} [Fintype κ]
    (A : Matrix ι κ ℤ) (B : Matrix κ τ ℤ) {U V : ℝ}
    (hA : ∀ i j, |(A i j : ℝ)| ≤ U) (hB : ∀ i j, |(B i j : ℝ)| ≤ V) (i : ι) (j : τ) :
    |((A * B) i j : ℝ)| ≤ Fintype.card κ * U * V := by
  simpa only [Matrix.mul_apply, Matrix.transpose_apply] using
    integer_log_coefficients_pullback_bound A Bᵀ hA (fun i j => hB j i) i j

theorem integer_adjugate_entry_bound {κ : Type*} [Fintype κ] [DecidableEq κ]
    (A : Matrix κ κ ℤ) (hdet : A.det ≠ 0) {H : ℝ} (hH : 0 ≤ H)
    (hA : ∀ i j, |(A i j : ℝ)| ≤ H) (i j : κ) :
    |(A.adjugate i j : ℝ)| ≤ (Nat.factorial (Fintype.card κ) : ℝ) *
      (H + (Nat.factorial (Fintype.card κ) : ℝ) * H ^ Fintype.card κ) ^ Fintype.card κ := by
  let D : ℝ := (Nat.factorial (Fintype.card κ) : ℝ) * H ^ Fintype.card κ
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hdetBound : |(A.det : ℝ)| ≤ D := integer_matrix_det_abs_upper A hA
  have hsolve : A *ᵥ (fun r => A.adjugate r j) = fun r => if r = j then A.det else 0 := by
    funext r
    have h := congrArg (fun M : Matrix κ κ ℤ => M r j) (Matrix.mul_adjugate A)
    simpa only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero] using h
  have hb : ∀ r, |((if r = j then A.det else 0 : ℤ) : ℝ)| ≤ H + D := by
    intro r
    by_cases hr : r = j
    · simpa only [hr, ite_true] using hdetBound.trans (le_add_of_nonneg_left hH)
    · simpa only [hr, ite_false, Int.cast_zero, abs_zero] using add_nonneg hH hD
  exact integer_matrix_coordinate_bound A (fun r => if r = j then A.det else 0)
    (fun r => A.adjugate r j) hsolve hdet
    (fun r s => (hA r s).trans (le_add_of_nonneg_right hD)) hb i

noncomputable def integerSaturationEquationBound (ambientRank columnRank : ℕ) (K : ℝ) : ℝ :=
  let gramBound := ambientRank * K ^ 2
  let determinantBound := (Nat.factorial columnRank : ℝ) * gramBound ^ columnRank
  let adjugateBound := (Nat.factorial columnRank : ℝ) *
    (gramBound + determinantBound) ^ columnRank
  determinantBound + columnRank * K * (columnRank * adjugateBound * K)

theorem integerGramAnnihilator_entry_bound {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℤ)
    (hinjective : Function.Injective A.mulVec) {K : ℝ}
    (hA : ∀ i j, |(A i j : ℝ)| ≤ K) (i j : Fin m) :
    |(integerGramAnnihilator A i j : ℝ)| ≤ integerSaturationEquationBound m k K := by
  let G := Aᵀ * A
  let H : ℝ := m * K ^ 2
  let D : ℝ := (Nat.factorial k : ℝ) * H ^ k
  let T : ℝ := (Nat.factorial k : ℝ) * (H + D) ^ k
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hG : ∀ r s, |(G r s : ℝ)| ≤ H := by
    intro r s
    simpa only [Matrix.transpose_transpose, Fintype.card_fin] using
      integer_gram_entry_bound Aᵀ (fun r s => hA s r) r s
  have hdetBound : |(G.det : ℝ)| ≤ D := by
    simpa only [Fintype.card_fin] using integer_matrix_det_abs_upper G hG
  have hAdj : ∀ r s, |(G.adjugate r s : ℝ)| ≤ T := by
    intro r s
    simpa only [Fintype.card_fin] using integer_adjugate_entry_bound G
      (integer_injection_gram_det_ne_zero A hinjective) hH hG r s
  have hF : ∀ r s, |((G.adjugate * Aᵀ) r s : ℝ)| ≤ (k : ℝ) * T * K := by
    intro r s
    simpa only [Fintype.card_fin] using
      integer_matrix_product_entry_bound G.adjugate Aᵀ hAdj (fun r s => hA s r) r s
  have hproduct : |((A * (G.adjugate * Aᵀ)) i j : ℝ)| ≤
      (k : ℝ) * K * ((k : ℝ) * T * K) := by
    simpa only [Fintype.card_fin] using integer_matrix_product_entry_bound A
      (G.adjugate * Aᵀ) hA hF i j
  have hdiagonal : |(((G.det • (1 : Matrix (Fin m) (Fin m) ℤ)) i j) : ℝ)| ≤ D := by
    by_cases hij : i = j
    · simpa [Matrix.intCast_apply, hij] using hdetBound
    · simpa [Matrix.one_apply, Matrix.intCast_apply, hij] using hD
  change |(((G.det • (1 : Matrix (Fin m) (Fin m) ℤ)) i j -
    (A * G.adjugate * Aᵀ) i j : ℤ) : ℝ)| ≤ _
  rw [Int.cast_sub, Matrix.mul_assoc]
  exact (abs_sub _ _).trans (add_le_add hdiagonal hproduct)

theorem bounded_integer_column_saturation_basis {m k : ℕ}
    (A : Matrix (Fin m) (Fin k) ℤ) (hinjective : Function.Injective A.mulVec)
    {K : ℝ} (hK : 0 ≤ K) (hA : ∀ i j, |(A i j : ℝ)| ≤ K) :
    ∃ q ≤ m, ∃ d : ℕ, ∃ basis : Module.Basis (Fin d) ℤ (integerColumnSaturation A),
      d + q = m ∧ ∀ i j, |(basis i : Fin m → ℤ) j| ≤
        integerKernelBasisBound m q (integerImageMatrixBound m m q
          (integerSaturationEquationBound m k K)) := by
  have hnonnegative : 0 ≤ integerSaturationEquationBound m k K := by
    dsimp [integerSaturationEquationBound]
    positivity
  obtain ⟨q, hq, d, basis, _, hrank, hbound⟩ := arbitrary_integer_matrix_kernel_basis
    (integerGramAnnihilator A) hnonnegative (integerGramAnnihilator_entry_bound A hinjective hA)
  let e := LinearEquiv.ofEq (integerGramAnnihilator A).mulVecLin.ker
    (integerColumnSaturation A) (integerGramAnnihilator_kernel A hinjective)
  refine ⟨q, hq, d, basis.map e, hrank, ?_⟩
  intro i j
  simpa only [Module.Basis.map_apply, e, LinearEquiv.coe_ofEq_apply] using hbound i j

end Erdos269Proof

end

/- Inlined local module ColumnSaturationBasis. -/
section



/-! Bounded bases for all integer points in the real span of bounded integer generators. -/

namespace Erdos269Proof

noncomputable def saturatedColumnBasisBound (m n imageRank equationRank : ℕ) (B : ℝ) : ℤ :=
  integerKernelBasisBound m equationRank
    (integerImageMatrixBound m m equationRank
      (integerSaturationEquationBound m imageRank (integerImageBasisBound m n B : ℝ)))

theorem bounded_integer_column_saturation {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℤ) {B : ℝ} (hB : 0 ≤ B)
    (hA : ∀ i j, |(A i j : ℝ)| ≤ B) :
    ∃ r ≤ m, ∃ q ≤ m, ∃ d : ℕ,
      ∃ basis : Module.Basis (Fin d) ℤ (integerColumnSaturation A),
      d + q = m ∧ ∀ i j, |(basis i : Fin m → ℤ) j| ≤ saturatedColumnBasisBound m n r q B := by
  obtain ⟨r, hr, imageBasis, himageBasis⟩ := bounded_integer_matrix_image_basis A hB hA
  let K : ℝ := integerImageBasisBound m n B
  have hK : 0 ≤ K := by
    change (0 : ℝ) ≤ (integerImageBasisBound m n B : ℝ)
    exact_mod_cast generatedLatticeBasisBound_nonnegative m n (Int.ceil_nonneg hB)
  have hcolumns : ∀ i j, |(integerBasisMatrix imageBasis i j : ℝ)| ≤ K := by
    intro i j
    change |((imageBasis j : Fin m → ℤ) i : ℝ)| ≤ (integerImageBasisBound m n B : ℝ)
    exact_mod_cast himageBasis j i
  obtain ⟨q, hq, d, basis, hdimension, hbound⟩ := bounded_integer_column_saturation_basis
    (integerBasisMatrix imageBasis) (integerBasisMatrix_injective imageBasis) hK hcolumns
  let e := LinearEquiv.ofEq (integerColumnSaturation (integerBasisMatrix imageBasis))
    (integerColumnSaturation A) (integerColumnSaturation_image_basis A imageBasis)
  refine ⟨r, hr, q, hq, d, basis.map e, hdimension, ?_⟩
  intro i j
  simpa only [Module.Basis.map_apply, e, LinearEquiv.coe_ofEq_apply,
    saturatedColumnBasisBound] using hbound i j

end Erdos269Proof

end

/- Inlined local module IntegralGram. -/
section


/-! Unit lower bound for the Gram determinant of independent integer vectors. -/

namespace Erdos269Proof

theorem integer_gram_det_ge_one {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (v : κ → ι → ℤ)
    (hv : LinearIndependent ℝ (fun j => (WithLp.toLp 2 (fun i => (v j i : ℝ)) :
      EuclideanSpace ℝ ι))) :
    (1 : ℝ) ≤ (Matrix.gram ℝ (fun j => (WithLp.toLp 2 (fun i => (v j i : ℝ)) :
      EuclideanSpace ℝ ι))).det := by
  classical
  let G : Matrix κ κ ℤ := fun j k => ∑ i, v j i * v k i
  have hcast : Matrix.gram ℝ (fun j => (WithLp.toLp 2 (fun i => (v j i : ℝ)) :
      EuclideanSpace ℝ ι)) = G.map (Int.castRingHom ℝ) := by
    ext j k
    rw [Matrix.gram_apply, PiLp.inner_apply]
    simp only [Real.inner_apply]
    change (∑ i, (v j i : ℝ) * (v k i : ℝ)) =
      ((∑ i, v j i * v k i : ℤ) : ℝ)
    push_cast
    rfl
  have hdet : (Matrix.gram ℝ (fun j => (WithLp.toLp 2 (fun i => (v j i : ℝ)) :
      EuclideanSpace ℝ ι))).det = (G.det : ℝ) := by
    rw [hcast]
    exact ((Int.castRingHom ℝ).map_det G).symm
  have hpos := (Matrix.posDef_gram_of_linearIndependent hv).det_pos
  rw [hdet] at hpos ⊢
  have hz : (0 : ℤ) < G.det := by exact_mod_cast hpos
  exact_mod_cast (show (1 : ℤ) ≤ G.det from by omega)

end Erdos269Proof

end

/- Inlined local module LatticePacking. -/
section










/-! Convex-body difference estimates used in the lattice packing arguments. -/

namespace Erdos269Proof

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

theorem centered_difference_mem {B : Set E} (hB : Convex ℝ B)
    (hsym : ∀ x ∈ B, -x ∈ B) {x y : E} (hx : x ∈ B) (hy : y ∈ B) :
    (1 / 2 : ℝ) • (x - y) ∈ B := by
  have h := hB hx (hsym y hy) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  simpa only [sub_eq_add_neg, smul_add, smul_neg] using h

theorem contraction_mem {B : Set E} (hB : Convex ℝ B) (hzero : (0 : E) ∈ B)
    {x : E} (hx : x ∈ B) {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) : a • x ∈ B := by
  have h := hB hx hzero ha (by linarith : 0 ≤ 1 - a) (by ring : a + (1 - a) = 1)
  simpa using h

theorem scaled_difference_mem {B : Set E} (hB : Convex ℝ B)
    (hsym : ∀ x ∈ B, -x ∈ B) (hzero : (0 : E) ∈ B)
    {x y : E} (hx : x ∈ B) (hy : y ∈ B) {L m : ℝ}
    (hL : 0 ≤ L) (hm : 0 < m) (hscale : 2 * L ≤ m) :
    (m⁻¹ : ℝ) • (L • x - L • y) ∈ B := by
  have hhalf := centered_difference_mem hB hsym hx hy
  have hfactor : 0 ≤ 2 * L / m := by positivity
  have hfactor1 : 2 * L / m ≤ 1 := (div_le_one hm).mpr hscale
  have h := contraction_mem hB hzero hhalf hfactor hfactor1
  have hscalar : (2 * L / m) * (1 / 2 : ℝ) = m⁻¹ * L := by
    field_simp [ne_of_gt hm] <;> ring
  rw [smul_smul, hscalar, ← smul_smul, smul_sub] at h
  exact h

theorem card_le_colors_mul_of_fiber_injections {α β γ : Type*}
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (points : Finset α) (colors : Finset β) (targets : Finset γ)
    (color : α → β) (hcolor : ∀ x ∈ points, color x ∈ colors)
    (embed : β → α → γ)
    (hmem : ∀ c ∈ colors, ∀ x ∈ points, color x = c → embed c x ∈ targets)
    (hinj : ∀ c ∈ colors, Set.InjOn (embed c) {x | x ∈ points ∧ color x = c}) :
    points.card ≤ colors.card * targets.card := by
  by_contra h
  obtain ⟨c, hc, hsize⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to hcolor
    (Nat.lt_of_not_ge h)
  have hbound : (points.filter fun x => color x = c).card ≤ targets.card := by
    apply Finset.card_le_card_of_injOn (embed c)
    · intro x hx
      obtain ⟨hxp, hxc⟩ := Finset.mem_filter.mp hx
      exact hmem c hc x hxp hxc
    · intro x hx y hy hxy
      exact hinj c hc (Finset.mem_filter.mp hx) (Finset.mem_filter.mp hy) hxy
  exact (Nat.not_lt_of_ge hbound) hsize

def realVector {r : ℕ} (x : Fin r → ℤ) : Fin r → ℝ := fun i => x i

theorem integer_dilation_count {r m : ℕ} (hm : 0 < m)
    {B : Set (Fin r → ℝ)} (hB : Convex ℝ B)
    (hsym : ∀ x ∈ B, -x ∈ B) (hzero : 0 ∈ B)
    {L : ℝ} (hL : 0 ≤ L) (hscale : 2 * L ≤ m)
    (points targets : Finset (Fin r → ℤ))
    (hpoints : ∀ x ∈ points, ∃ u ∈ B, realVector x = L • u)
    (htargets : ∀ z : Fin r → ℤ, realVector z ∈ B → z ∈ targets) :
    points.card ≤ m ^ r * targets.card := by
  classical
  let : NeZero m := ⟨Nat.ne_of_gt hm⟩
  let color : (Fin r → ℤ) → (Fin r → ZMod m) := fun x i => x i
  let anchor : (Fin r → ZMod m) → (Fin r → ℤ) := fun c =>
    if h : ∃ x ∈ points, color x = c then h.choose else 0
  have hanchor (c : Fin r → ZMod m) (h : ∃ x ∈ points, color x = c) :
      anchor c ∈ points ∧ color (anchor c) = c := by
    simpa only [anchor, dite_eq_left h] using h.choose_spec
  let embed : (Fin r → ZMod m) → (Fin r → ℤ) → (Fin r → ℤ) :=
    fun c x i => (x i - anchor c i) / m
  have identity (c : Fin r → ZMod m) (x : Fin r → ℤ) (hx : x ∈ points)
      (hc : color x = c) (i : Fin r) :
      (m : ℤ) * embed c x i = x i - anchor c i := by
    have ha := hanchor c ⟨x, hx, hc⟩
    have heq : (x i : ZMod m) = (anchor c i : ZMod m) := by
      exact congrFun (hc.trans ha.2.symm) i
    have hdiv : (m : ℤ) ∣ x i - anchor c i := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mp
      simp only [Int.cast_sub, heq, sub_self]
    exact Int.mul_ediv_cancel' hdiv
  have hmem (c : Fin r → ZMod m) (_hc : c ∈ (Finset.univ : Finset (Fin r → ZMod m)))
      (x : Fin r → ℤ) (hx : x ∈ points) (hc : color x = c) : embed c x ∈ targets := by
    obtain ⟨u, hu, hxu⟩ := hpoints x hx
    have ha := hanchor c ⟨x, hx, hc⟩
    obtain ⟨v, hv, hav⟩ := hpoints (anchor c) ha.1
    apply htargets
    have heq : realVector (embed c x) = (m : ℝ)⁻¹ • (L • u - L • v) := by
      ext i
      have hi := identity c x hx hc i
      have hir : (m : ℝ) * (embed c x i : ℝ) = (x i : ℝ) - (anchor c i : ℝ) := by
        exact_mod_cast hi
      have hxui := congrFun hxu i
      have havi := congrFun hav i
      change (x i : ℝ) = L * u i at hxui
      change (anchor c i : ℝ) = L * v i at havi
      change (embed c x i : ℝ) = (m : ℝ)⁻¹ * (L * u i - L * v i)
      rw [← hxui, ← havi, ← hir]
      field_simp
    rw [heq]
    exact scaled_difference_mem hB hsym hzero hu hv hL (by exact_mod_cast hm) hscale
  have hinj (c : Fin r → ZMod m) (_hc : c ∈ (Finset.univ : Finset (Fin r → ZMod m))) :
      Set.InjOn (embed c) {x | x ∈ points ∧ color x = c} := by
    intro x hx y hy hxy
    ext i
    have hxi := identity c x hx.1 hx.2 i
    have hyi := identity c y hy.1 hy.2 i
    have hei := congrFun hxy i
    rw [hei] at hxi
    omega
  have hbound := card_le_colors_mul_of_fiber_injections points Finset.univ targets color
    (fun _ _ => Finset.mem_univ _) embed hmem hinj
  simpa using hbound

end Erdos269Proof

end

/- Inlined local module MeasurePacking. -/
section




/-! Uniform finite packing bounds derived from a lattice fundamental domain. -/

namespace Erdos269Proof

open MeasureTheory
open scoped Pointwise ENNReal

theorem finite_fundamental_packing {G E : Type*} [AddGroup G] [AddAction G E]
    [MeasurableSpace E] [MeasurableConstVAdd G E] (μ : Measure E)
    [VAddInvariantMeasure G E μ] {F K : Set E}
    (hF : IsAddFundamentalDomain G F μ) (points : Finset G)
    (hcontained : ∀ g ∈ points, g +ᵥ F ⊆ K) :
    (points.card : ℝ≥0∞) * μ F ≤ μ K := by
  classical
  have hdisjoint : Set.Pairwise (↑points) (fun g h : G => AEDisjoint μ (g +ᵥ F) (h +ᵥ F)) :=
    fun _ _ _ _ h => hF.aedisjoint h
  have hmeasure := measure_biUnion_finset₀ hdisjoint
    (fun g _ => hF.nullMeasurableSet_vadd g)
  have hsub : (⋃ g ∈ points, g +ᵥ F) ⊆ K := by
    intro x hx
    obtain ⟨g, hg, hx⟩ := Set.mem_iUnion₂.mp hx
    exact hcontained g hg hx
  calc
    (points.card : ℝ≥0∞) * μ F = μ (⋃ g ∈ points, g +ᵥ F) := by
      rw [hmeasure]
      simp only [measure_vadd, Finset.sum_const, nsmul_eq_mul]
    _ ≤ μ K := measure_mono hsub

end Erdos269Proof

end

/- Inlined local module ConvexPacking. -/
section




/-! Fundamental cells bounded by their actual spanning vectors. -/

namespace Erdos269Proof

open MeasureTheory
open scoped Pointwise ENNReal

theorem finite_sum_mem_card_dilate {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    {B : Set E} (hB : Convex ℝ B) (hzero : (0 : E) ∈ B)
    (s : Finset ι) (v : ι → E) (hv : ∀ i ∈ s, v i ∈ B) :
    ∃ z ∈ B, ∑ i ∈ s, v i = (s.card : ℝ) • z := by
  classical
  by_cases hs : s.Nonempty
  · have hn : (0 : ℝ) < s.card := by exact_mod_cast Finset.card_pos.mpr hs
    let z := ∑ i ∈ s, (s.card : ℝ)⁻¹ • v i
    have hz : z ∈ B := hB.sum_mem
      (fun i _ => inv_nonneg.mpr (le_of_lt hn))
      (by simp [hn.ne']) hv
    refine ⟨z, hz, ?_⟩
    dsimp [z]
    rw [Finset.smul_sum]
    simp only [smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
  · have he : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
    exact ⟨0, hzero, by simp [he]⟩

theorem fundamentalDomain_subset_card_dilate {E ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
    (b : Module.Basis ι ℝ E) {B : Set E} (hB : Convex ℝ B)
    (hzero : (0 : E) ∈ B) (hb : ∀ i, b i ∈ B) :
    ZSpan.fundamentalDomain b ⊆ (Fintype.card ι : ℝ) • B := by
  intro x hx
  have hv (i : ι) : b.repr x i • b i ∈ B :=
    contraction_mem hB hzero (hb i) (hx i).1 (hx i).2.le
  obtain ⟨z, hz, hsum⟩ := finite_sum_mem_card_dilate hB hzero Finset.univ
    (fun i => b.repr x i • b i) (fun i _ => hv i)
  refine ⟨z, hz, ?_⟩
  simpa only [Finset.card_univ, b.sum_repr] using hsum.symm

theorem convex_dilate_add {E : Type*} [AddCommGroup E] [Module ℝ E]
    {B : Set E} (hB : Convex ℝ B) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : 0 < a + b) {x y : E} (hx : x ∈ a • B) (hy : y ∈ b • B) :
    x + y ∈ (a + b) • B := by
  obtain ⟨u, hu, rfl⟩ := hx
  obtain ⟨v, hv, rfl⟩ := hy
  have hz := hB hu hv (div_nonneg ha hab.le) (div_nonneg hb hab.le)
    (by rw [← add_div, div_self hab.ne'])
  refine ⟨(a / (a + b)) • u + (b / (a + b)) • v, hz, ?_⟩
  change (a + b) • ((a / (a + b)) • u + (b / (a + b)) • v) = a • u + b • v
  rw [smul_add, smul_smul, smul_smul]
  field_simp

theorem basis_lattice_finite_packing {E ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (b : Module.Basis ι ℝ E) (μ : Measure E) [μ.IsAddHaarMeasure]
    {B : Set E} (hB : Convex ℝ B) (hzero : (0 : E) ∈ B)
    (hb : ∀ i, b i ∈ B)
    (points : Finset (Submodule.span ℤ (Set.range b)))
    (hpoints : ∀ x ∈ points, (x : E) ∈ B) :
    (points.card : ℝ≥0∞) * μ (ZSpan.fundamentalDomain b) ≤
      μ ((1 + (Fintype.card ι : ℝ)) • B) := by
  let : VAddInvariantMeasure (Submodule.span ℤ (Set.range b)) E μ :=
    (inferInstance : VAddInvariantMeasure (Submodule.span ℤ (Set.range b)).toAddSubgroup E μ)
  apply finite_fundamental_packing μ (ZSpan.isAddFundamentalDomain b μ) points
  intro x hx y hy
  obtain ⟨z, hz, rfl⟩ := hy
  change (x : E) + z ∈ (1 + (Fintype.card ι : ℝ)) • B
  apply convex_dilate_add hB (by norm_num) (Nat.cast_nonneg _) (by positivity)
  · simpa using hpoints x hx
  · exact fundamentalDomain_subset_card_dilate b hB hzero hb hz

theorem basis_lattice_finite_packing_dilate {E ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (b : Module.Basis ι ℝ E) (μ : Measure E) [μ.IsAddHaarMeasure]
    {B : Set E} (hB : Convex ℝ B) (hzero : (0 : E) ∈ B)
    (hb : ∀ i, b i ∈ B) {L : ℝ} (hL : 0 ≤ L)
    (points : Finset (Submodule.span ℤ (Set.range b)))
    (hpoints : ∀ x ∈ points, (x : E) ∈ L • B) :
    (points.card : ℝ≥0∞) * μ (ZSpan.fundamentalDomain b) ≤
      ENNReal.ofReal ((L + Fintype.card ι) ^ Module.finrank ℝ E) * μ B := by
  let : VAddInvariantMeasure (Submodule.span ℤ (Set.range b)) E μ :=
    (inferInstance : VAddInvariantMeasure (Submodule.span ℤ (Set.range b)).toAddSubgroup E μ)
  by_cases hsum : 0 < L + Fintype.card ι
  · rw [← Measure.addHaar_smul_of_nonneg μ (by positivity)]
    apply finite_fundamental_packing μ (ZSpan.isAddFundamentalDomain b μ) points
    intro x hx y hy
    obtain ⟨z, hz, rfl⟩ := hy
    change (x : E) + z ∈ (L + (Fintype.card ι : ℝ)) • B
    exact convex_dilate_add hB hL (Nat.cast_nonneg _) hsum (hpoints x hx)
      (fundamentalDomain_subset_card_dilate b hB hzero hb hz)
  · have hcard : Fintype.card ι = 0 := by
      have : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
      have : (Fintype.card ι : ℝ) = 0 := by linarith
      exact_mod_cast this
    have hfin : Module.finrank ℝ E = 0 := by rw [Module.finrank_eq_card_basis b, hcard]
    have : Subsingleton E := Module.finrank_zero_iff.mp hfin
    have hp : points.card ≤ 1 := Finset.card_le_one.mpr (fun a _ b _ => Subsingleton.elim a b)
    have hfull : B = Set.univ := Set.eq_univ_of_forall (fun x => Subsingleton.elim x 0 ▸ hzero)
    have hf : ZSpan.fundamentalDomain b = Set.univ := by
      ext x
      simp only [ZSpan.mem_fundamentalDomain, Set.mem_univ, iff_true]
      intro i
      exact (Fintype.card_eq_zero_iff.mp hcard).elim i
    rw [hf, hfull, hfin, pow_zero, ENNReal.ofReal_one, one_mul]
    exact mul_le_of_le_one_left (show (0 : ℝ≥0∞) ≤ μ Set.univ from zero_le)
      (by exact_mod_cast hp)

theorem basis_lattice_coset_packing {E ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (b : Module.Basis ι ℝ E) (μ : Measure E) [μ.IsAddHaarMeasure]
    (L : Submodule ℤ E)
    [Fintype (L ⧸ ((Submodule.span ℤ (Set.range b)).toAddSubgroup.addSubgroupOf L.toAddSubgroup))]
    {B : Set E} (hB : Convex ℝ B) (hzero : (0 : E) ∈ B)
    (hsym : ∀ x ∈ B, -x ∈ B) (hb : ∀ i, b i ∈ B)
    (points : Finset L) (hpoints : ∀ x ∈ points, (x : E) ∈ B) :
    (points.card : ℝ≥0∞) * μ (ZSpan.fundamentalDomain b) ≤
      (Fintype.card (L ⧸ ((Submodule.span ℤ (Set.range b)).toAddSubgroup.addSubgroupOf
        L.toAddSubgroup)) : ℝ≥0∞) *
      (ENNReal.ofReal ((2 + Fintype.card ι) ^ Module.finrank ℝ E) * μ B) := by
  classical
  let H := Submodule.span ℤ (Set.range b)
  let K : AddSubgroup L := H.toAddSubgroup.addSubgroupOf L.toAddSubgroup
  let color : L → L ⧸ K := QuotientAddGroup.mk
  let d : ℝ≥0∞ := μ (ZSpan.fundamentalDomain b)
  let bound : ℝ≥0∞ := ENNReal.ofReal ((2 + Fintype.card ι) ^ Module.finrank ℝ E) * μ B
  have fibers (c : L ⧸ K) :
      ((points.filter fun x => color x = c).card : ℝ≥0∞) * d ≤ bound := by
    let S := points.filter fun x => color x = c
    by_cases hS : S.Nonempty
    · obtain ⟨a, ha⟩ := hS
      have haP : a ∈ points := (Finset.mem_filter.mp ha).1
      have diff_mem (x : S) : ((x.val - a : L) : E) ∈ H := by
        have hcx : color x.val = color a :=
          (Finset.mem_filter.mp x.property).2.trans (Finset.mem_filter.mp ha).2.symm
        have hK : x.val - a ∈ K := (QuotientAddGroup.eq_iff_sub_mem).mp hcx
        exact hK
      let embed : S → H := fun x => ⟨(x.val - a : L), diff_mem x⟩
      have hembed : Function.Injective embed := by
        intro x y hxy
        have hdiff : (x.val : E) - (a : E) = (y.val : E) - (a : E) :=
          congrArg (fun z : H => (z : E)) hxy
        apply Subtype.ext
        apply Subtype.ext
        exact (sub_left_inj).mp hdiff
      let images := Finset.univ.image embed
      have himages : images.card = S.card := by
        simpa [images] using Finset.card_image_of_injective Finset.univ hembed
      have hp' : ∀ z ∈ images, (z : E) ∈ (2 : ℝ) • B := by
        intro z hz
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hz
        have hxP : x.val ∈ points := (Finset.mem_filter.mp x.property).1
        have hd := centered_difference_mem hB hsym (hpoints x.val hxP) (hpoints a haP)
        refine ⟨(1 / 2 : ℝ) • ((x.val : E) - (a : E)), hd, ?_⟩
        change (2 : ℝ) • ((1 / 2 : ℝ) • ((x.val : E) - (a : E))) = (x.val : E) - (a : E)
        simp only [smul_smul]
        norm_num
      have hpack := basis_lattice_finite_packing_dilate b μ hB hzero hb
        (by norm_num : (0 : ℝ) ≤ 2) images hp'
      simpa only [himages] using hpack
    · have : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
      change (S.card : ℝ≥0∞) * d ≤ bound
      simp [this]
  have hcard : points.card = ∑ c : L ⧸ K, (points.filter fun x => color x = c).card :=
    Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
  calc
    (points.card : ℝ≥0∞) * d =
        ∑ c : L ⧸ K, ((points.filter fun x => color x = c).card : ℝ≥0∞) * d := by
      rw [hcard, Nat.cast_sum, Finset.sum_mul]
    _ ≤ ∑ _c : L ⧸ K, bound := Finset.sum_le_sum (fun c _ => fibers c)
    _ = (Fintype.card (L ⧸ K) : ℝ≥0∞) * bound := by simp

set_option maxHeartbeats 1000000 in
theorem lattice_count_from_spanning_basis {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℝ (ι → ℝ)) (L : Submodule ℤ (ι → ℝ))
    [DiscreteTopology L] [IsZLattice ℝ L]
    (hsub : Submodule.span ℤ (Set.range b) ≤ L)
    {B : Set (ι → ℝ)} (hB : Convex ℝ B) (hzero : (0 : ι → ℝ) ∈ B)
    (hsym : ∀ x ∈ B, -x ∈ B) (hb : ∀ i, b i ∈ B)
    (hbounded : Bornology.IsBounded B) (points : Finset L)
    (hpoints : ∀ x ∈ points, (x : ι → ℝ) ∈ B) :
    (points.card : ℝ) ≤ (2 + Fintype.card ι : ℝ) ^ Fintype.card ι *
      (volume.real B / ZLattice.covolume L) := by
  classical
  let H := Submodule.span ℤ (Set.range b)
  let K : AddSubgroup L := H.toAddSubgroup.addSubgroupOf L.toAddSubgroup
  have hindex : (K.index : ℝ) = ZLattice.covolume H / ZLattice.covolume L :=
    (ZLattice.covolume_div_covolume_eq_relIndex H L hsub).symm
  have hindex0 : K.index ≠ 0 := by
    intro hz
    rw [hz, Nat.cast_zero] at hindex
    exact (ne_of_gt (div_pos (ZLattice.covolume_pos H) (ZLattice.covolume_pos L))) hindex.symm
  let := AddSubgroup.fintypeOfIndexNeZero hindex0
  have hcount := basis_lattice_coset_packing b volume L hB hzero hsym hb points hpoints
  have hindexcard : Fintype.card (L ⧸ K) = K.index := by
    rw [AddSubgroup.index_eq_card, Nat.card_eq_fintype_card]
  have hright : (Fintype.card (L ⧸ K) : ℝ≥0∞) *
      (ENNReal.ofReal ((2 + Fintype.card ι : ℝ) ^ Module.finrank ℝ (ι → ℝ)) * volume B) ≠ ∞ := by
    apply ENNReal.mul_ne_top (by simp)
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hbounded.measure_lt_top.ne
  have hr := ENNReal.toReal_mono hright hcount
  have hdet : (volume (ZSpan.fundamentalDomain b)).toReal = ZLattice.covolume H := by
    exact (ZLattice.covolume_eq_measure_fundamentalDomain H volume
      (ZSpan.isAddFundamentalDomain b volume)).symm
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal
    (by positivity : 0 ≤ (2 + Fintype.card ι : ℝ) ^ Module.finrank ℝ (ι → ℝ)),
    hdet, hindexcard, hindex] at hr
  rw [Module.finrank_pi] at hr
  change (points.card : ℝ) ≤ (2 + Fintype.card ι : ℝ) ^ Fintype.card ι *
    ((volume B).toReal / ZLattice.covolume L)
  apply (mul_le_mul_iff_left₀ (ZLattice.covolume_pos H)).mp
  calc
    (points.card : ℝ) * ZLattice.covolume H ≤
        (ZLattice.covolume H / ZLattice.covolume L) *
          ((2 + Fintype.card ι : ℝ) ^ Fintype.card ι * (volume B).toReal) := hr
    _ = ((2 + Fintype.card ι : ℝ) ^ Fintype.card ι *
        ((volume B).toReal / ZLattice.covolume L)) * ZLattice.covolume H := by ring

theorem lattice_count_spanning_body {ι : Type*} [Fintype ι]
    (L : Submodule ℤ (ι → ℝ)) [DiscreteTopology L] [IsZLattice ℝ L]
    {B : Set (ι → ℝ)} (hB : Convex ℝ B) (hzero : (0 : ι → ℝ) ∈ B)
    (hsym : ∀ x ∈ B, -x ∈ B) (hbounded : Bornology.IsBounded B)
    (hspan : Submodule.span ℝ (B ∩ (L : Set (ι → ℝ))) = ⊤)
    (points : Finset L) (hpoints : ∀ x ∈ points, (x : ι → ℝ) ∈ B) :
    (points.card : ℝ) ≤ (2 + Fintype.card ι : ℝ) ^ Fintype.card ι *
      (volume.real B / ZLattice.covolume L) := by
  classical
  let b₀ := Module.Basis.ofSpan hspan.ge
  let := FiniteDimensional.fintypeBasisIndex b₀
  let b : Module.Basis ι ℝ (ι → ℝ) := b₀.reindex
    (Fintype.equivOfCardEq (by rw [← Module.finrank_eq_card_basis b₀, Module.finrank_pi]))
  have hb (i : ι) : b i ∈ B ∩ (L : Set (ι → ℝ)) := by
    apply Module.Basis.ofSpan_subset hspan.ge
    have hrange : Set.range b = Set.range b₀ := Module.Basis.range_reindex _ _
    rw [← hrange]
    exact ⟨i, rfl⟩
  apply lattice_count_from_spanning_basis b L
    (Submodule.span_le.mpr (fun _ hx => by obtain ⟨i, rfl⟩ := hx; exact (hb i).2))
    hB hzero hsym (fun i => (hb i).1) hbounded points hpoints

end Erdos269Proof

end

/- Inlined local module IntrinsicPacking. -/
section


/-! Lattice packing inside the intrinsic span of actual witnesses. -/

namespace Erdos269Proof

open MeasureTheory
open scoped Pointwise ENNReal

set_option maxHeartbeats 1000000 in
theorem intrinsic_lattice_count_from_basis {E ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Fintype ι]
    (b : Module.Basis ι ℝ E) (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L]
    (hsub : Submodule.span ℤ (Set.range b) ≤ L)
    {B : Set E} (hB : Convex ℝ B) (hzero : (0 : E) ∈ B)
    (hsym : ∀ x ∈ B, -x ∈ B) (hb : ∀ i, b i ∈ B)
    (hbounded : Bornology.IsBounded B) (points : Finset L)
    (hpoints : ∀ x ∈ points, (x : E) ∈ B) :
    (points.card : ℝ) ≤ (2 + Module.finrank ℝ E : ℝ) ^ Module.finrank ℝ E *
      (volume.real B / ZLattice.covolume L) := by
  classical
  let H := Submodule.span ℤ (Set.range b)
  let K : AddSubgroup L := H.toAddSubgroup.addSubgroupOf L.toAddSubgroup
  have hindex : (K.index : ℝ) = ZLattice.covolume H / ZLattice.covolume L :=
    (ZLattice.covolume_div_covolume_eq_relIndex' H L hsub).symm
  have hindex0 : K.index ≠ 0 := by
    intro hz
    rw [hz, Nat.cast_zero] at hindex
    exact (ne_of_gt (div_pos (ZLattice.covolume_pos H) (ZLattice.covolume_pos L))) hindex.symm
  let := AddSubgroup.fintypeOfIndexNeZero hindex0
  have hcount := basis_lattice_coset_packing b volume L hB hzero hsym hb points hpoints
  have hindexcard : Fintype.card (L ⧸ K) = K.index := by
    rw [AddSubgroup.index_eq_card, Nat.card_eq_fintype_card]
  have hright : (Fintype.card (L ⧸ K) : ℝ≥0∞) *
      (ENNReal.ofReal ((2 + Fintype.card ι : ℝ) ^ Module.finrank ℝ E) * volume B) ≠ ∞ := by
    apply ENNReal.mul_ne_top (by simp)
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hbounded.measure_lt_top.ne
  have hr := ENNReal.toReal_mono hright hcount
  have hdet : (volume (ZSpan.fundamentalDomain b)).toReal = ZLattice.covolume H :=
    (ZLattice.covolume_eq_measure_fundamentalDomain H volume
      (ZSpan.isAddFundamentalDomain b volume)).symm
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal
    (by positivity : 0 ≤ (2 + Fintype.card ι : ℝ) ^ Module.finrank ℝ E),
    hdet, hindexcard, hindex] at hr
  rw [← Module.finrank_eq_card_basis b] at hr
  change (points.card : ℝ) ≤ (2 + Module.finrank ℝ E : ℝ) ^ Module.finrank ℝ E *
    ((volume B).toReal / ZLattice.covolume L)
  apply (mul_le_mul_iff_left₀ (ZLattice.covolume_pos H)).mp
  calc
    (points.card : ℝ) * ZLattice.covolume H ≤
        (ZLattice.covolume H / ZLattice.covolume L) *
          ((2 + Module.finrank ℝ E : ℝ) ^ Module.finrank ℝ E * (volume B).toReal) := hr
    _ = ((2 + Module.finrank ℝ E : ℝ) ^ Module.finrank ℝ E *
        ((volume B).toReal / ZLattice.covolume L)) * ZLattice.covolume H := by ring

theorem intrinsic_lattice_count_spanning_body {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {B : Set E} (hB : Convex ℝ B) (hzero : (0 : E) ∈ B)
    (hsym : ∀ x ∈ B, -x ∈ B) (hbounded : Bornology.IsBounded B)
    (hspan : Submodule.span ℝ (B ∩ (L : Set E)) = ⊤)
    (points : Finset L) (hpoints : ∀ x ∈ points, (x : E) ∈ B) :
    (points.card : ℝ) ≤ (2 + Module.finrank ℝ E : ℝ) ^ Module.finrank ℝ E *
      (volume.real B / ZLattice.covolume L) := by
  classical
  let b := Module.Basis.ofSpan hspan.ge
  let := FiniteDimensional.fintypeBasisIndex b
  have hb (i) : b i ∈ B ∩ (L : Set E) :=
    Module.Basis.ofSpan_subset hspan.ge (Set.mem_range_self i)
  exact intrinsic_lattice_count_from_basis b L
    (Submodule.span_le.mpr (fun _ hx => by obtain ⟨i, rfl⟩ := hx; exact (hb i).2))
    hB hzero hsym (fun i => (hb i).1) hbounded points hpoints

end Erdos269Proof

end

/- Inlined local module IntegralCovolume. -/
section



/-! Intrinsic lattice covolume expressed by its Gram determinant. -/

namespace Erdos269Proof

open MeasureTheory

theorem covolume_sq_eq_gram {E ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Fintype ι] [DecidableEq ι]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (b : Module.Basis ι ℤ L) (o : OrthonormalBasis ι ℝ E) :
    ZLattice.covolume L ^ 2 = (Matrix.gram ℝ (fun i => (b i : E))).det := by
  have hvol : volume.real (ZSpan.fundamentalDomain o.toBasis) = 1 := by
    rw [measureReal_congr (ZSpan.fundamentalDomain_ae_parallelepiped o.toBasis volume)]
    exact congrArg ENNReal.toReal o.volume_parallelepiped
  have hcv := ZLattice.covolume_eq_det_mul_measureReal L volume b o.toBasis
  rw [hvol, mul_one] at hcv
  rw [hcv, sq_abs, Module.Basis.det_apply]
  let M : Matrix ι ι ℝ := fun i j => o.repr (b j : E) i
  have hmatrix : o.toBasis.toMatrix (fun i => (b i : E)) = M := by
    ext i j
    rfl
  change (o.toBasis.toMatrix (fun i => (b i : E))).det ^ 2 = _
  rw [hmatrix, Matrix.gram_eq_conjTranspose_mul o]
  change M.det ^ 2 = (M.conjTranspose * M).det
  rw [Matrix.det_mul, Matrix.det_conjTranspose]
  simp [pow_two]

theorem covolume_ge_one_of_integer_coordinates {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq κ]
    (E : Submodule ℝ (EuclideanSpace ℝ ι))
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (b : Module.Basis κ ℤ L) (o : OrthonormalBasis κ ℝ E)
    (v : κ → ι → ℤ)
    (hv : ∀ j, ((b j : E) : EuclideanSpace ℝ ι) = WithLp.toLp 2 (fun i => (v j i : ℝ))) :
    1 ≤ ZLattice.covolume L := by
  have hli : LinearIndependent ℝ (fun j => (WithLp.toLp 2 (fun i => (v j i : ℝ)) :
      EuclideanSpace ℝ ι)) := by
    have h := (b.ofZLatticeBasis ℝ).linearIndependent.map' E.subtype (by simp)
    convert h using 1
    funext j
    simp only [Function.comp_apply, Module.Basis.ofZLatticeBasis_apply]
    exact (hv j).symm
  have hgram := integer_gram_det_ge_one v hli
  have hsame : Matrix.gram ℝ (fun j => (b j : E)) =
      Matrix.gram ℝ (fun j => (WithLp.toLp 2 (fun i => (v j i : ℝ)) :
        EuclideanSpace ℝ ι)) := by
    ext j k
    simp only [Matrix.gram_apply]
    rw [← hv j, ← hv k]
    rfl
  rw [← hsame, ← covolume_sq_eq_gram L b o] at hgram
  have hp := ZLattice.covolume_pos L
  nlinarith

end Erdos269Proof

end

/- Inlined local module LatticeCoordinates. -/
section


/-! Normalized volume and lattice packing in arbitrary linear coordinates. -/

namespace Erdos269Proof

open MeasureTheory

theorem normalized_volume_linear_coordinates {E F ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] [Fintype ι]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (b : Module.Basis ι ℤ L) (e : F ≃L[ℝ] E)
    {B : Set F} (hB : MeasurableSet B) :
    volume.real (e '' B) / ZLattice.covolume L =
      volume.real B / ZLattice.covolume (ZLattice.comap ℝ L e.toLinearMap) := by
  let bF := b.ofZLatticeComap ℝ L e.toLinearEquiv
  have heB : MeasurableSet (e '' B) := e.toHomeomorph.measurableEmbedding.measurableSet_image.mpr hB
  have hE := ZLattice.volume_image_eq_volume_div_covolume' L b heB.nullMeasurableSet
  have hF := ZLattice.volume_image_eq_volume_div_covolume'
    (ZLattice.comap ℝ L e.toLinearMap) bF hB.nullMeasurableSet
  have hcoordinates : (b.ofZLatticeBasis ℝ L).equivFun '' (e '' B) =
      (bF.ofZLatticeBasis ℝ (ZLattice.comap ℝ L e.toLinearMap)).equivFun '' B := by
    have hbF : bF.ofZLatticeBasis ℝ (ZLattice.comap ℝ L e.toLinearMap) =
        (b.ofZLatticeBasis ℝ L).map e.symm.toLinearEquiv :=
      Module.Basis.ofZLatticeBasis_comap ℝ L e b
    rw [hbF, Module.Basis.map_equivFun, ← Set.image_comp]
    rfl
  have heq : volume (e '' B) / ENNReal.ofReal (ZLattice.covolume L) =
      volume B / ENNReal.ofReal (ZLattice.covolume (ZLattice.comap ℝ L e.toLinearMap)) := by
    rw [← hE, ← hF, hcoordinates]
  have hr := congrArg ENNReal.toReal heq
  simpa only [ENNReal.toReal_div, ENNReal.toReal_ofReal (ZLattice.covolume_pos L).le,
    ENNReal.toReal_ofReal (ZLattice.covolume_pos
      (ZLattice.comap ℝ L e.toLinearMap)).le, measureReal_def] using hr

end Erdos269Proof

end

/- Inlined local module IntegralSection. -/
section


/-! An integer section of a lattice projection extends to a real linear section. -/

namespace Erdos269Proof

theorem exists_integer_lattice_section {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (L : Submodule ℤ E) (M : Submodule ℤ F)
    [DiscreteTopology L] [IsZLattice ℝ L] [DiscreteTopology M] [IsZLattice ℝ M]
    (f : E →ₗ[ℝ] F) (hmap : ∀ x ∈ L, f x ∈ M)
    (hsurj : ∀ y ∈ M, ∃ x ∈ L, f x = y) :
    ∃ g : M →ₗ[ℤ] L, ∀ y : M, f (g y : E) = (y : F) := by
  let fZ : L →ₗ[ℤ] M := (f.restrictScalars ℤ).restrict hmap
  have hfZ : Function.Surjective fZ := by
    intro y
    obtain ⟨x, hx, hxy⟩ := hsurj y y.property
    exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  letI : Module.Free ℤ M := ZLattice.module_free ℝ M
  obtain ⟨g, hg⟩ := fZ.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hfZ)
  refine ⟨g, ?_⟩
  intro y
  exact congrArg Subtype.val (LinearMap.congr_fun hg y)

theorem extends_integer_lattice_section {E F ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (L : Submodule ℤ E) (M : Submodule ℤ F)
    [DiscreteTopology L] [IsZLattice ℝ L] [DiscreteTopology M] [IsZLattice ℝ M]
    [Fintype ι] (b : Module.Basis ι ℤ M)
    (f : E →ₗ[ℝ] F) (g : M →ₗ[ℤ] L)
    (hg : ∀ y : M, f (g y : E) = (y : F)) :
    ∃ s : F →ₗ[ℝ] E, f.comp s = LinearMap.id ∧
      ∀ y : M, s (y : F) = (g y : E) := by
  let bR := b.ofZLatticeBasis ℝ M
  let s : F →ₗ[ℝ] E := bR.constr ℝ (fun i => (g (b i) : E))
  have hs : ∀ i, s (b i : F) = (g (b i) : E) := by
    intro i
    simpa only [bR, Module.Basis.ofZLatticeBasis_apply] using
      bR.constr_basis ℝ (fun j => (g (b j) : E)) i
  refine ⟨s, ?_, ?_⟩
  · apply bR.ext
    intro i
    simp only [LinearMap.comp_apply, LinearMap.id_apply, bR,
      Module.Basis.ofZLatticeBasis_apply]
    rw [hs, hg]
  · intro y
    rw [← b.sum_repr y]
    simp only [map_sum, map_smul, Submodule.coe_sum, Submodule.coe_smul,
      map_zsmul, hs]

theorem exists_lattice_preserving_real_section {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (L : Submodule ℤ E) (M : Submodule ℤ F)
    [DiscreteTopology L] [IsZLattice ℝ L] [DiscreteTopology M] [IsZLattice ℝ M]
    (f : E →ₗ[ℝ] F) (hmap : ∀ x ∈ L, f x ∈ M)
    (hsurj : ∀ y ∈ M, ∃ x ∈ L, f x = y) :
    ∃ s : F →ₗ[ℝ] E, f.comp s = LinearMap.id ∧ ∀ y ∈ M, s y ∈ L := by
  obtain ⟨g, hg⟩ := exists_integer_lattice_section L M f hmap hsurj
  letI : Module.Free ℤ M := ZLattice.module_free ℝ M
  letI : Module.Finite ℤ M := ZLattice.module_finite ℝ M
  let b := Module.Free.chooseBasis ℤ M
  letI := Fintype.ofFinite (Module.Free.ChooseBasisIndex ℤ M)
  obtain ⟨s, hs, hext⟩ := extends_integer_lattice_section L M b f g hg
  refine ⟨s, hs, ?_⟩
  intro y hy
  rw [hext ⟨y, hy⟩]
  exact (g ⟨y, hy⟩).property

end Erdos269Proof

end

/- Inlined local module ProductCovolume. -/
section


/-! Product lattice covolumes in the same coordinates as product volume. -/

namespace Erdos269Proof

open MeasureTheory

theorem product_fundamentalDomain {E F ι κ : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (bE : Module.Basis ι ℝ E) (bF : Module.Basis κ ℝ F) :
    ZSpan.fundamentalDomain (bE.prod bF) =
      ZSpan.fundamentalDomain bE ×ˢ ZSpan.fundamentalDomain bF := by
  ext x
  simp only [ZSpan.mem_fundamentalDomain, Set.mem_prod, Sum.forall,
    Module.Basis.prod_repr_inl, Module.Basis.prod_repr_inr]

theorem product_lattice_covolume {E F ι κ : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] [Fintype ι] [Fintype κ]
    (bE : Module.Basis ι ℝ E) (bF : Module.Basis κ ℝ F) :
    ZLattice.covolume (Submodule.span ℤ (Set.range
      ((bE.prod bF).map (WithLp.linearEquiv 2 ℝ (E × F)).symm))) =
      ZLattice.covolume (Submodule.span ℤ (Set.range bE)) *
        ZLattice.covolume (Submodule.span ℤ (Set.range bF)) := by
  let b := (bE.prod bF).map (WithLp.linearEquiv 2 ℝ (E × F)).symm
  rw [ZLattice.covolume_eq_measure_fundamentalDomain _ volume
    (ZSpan.isAddFundamentalDomain b volume)]
  rw [ZLattice.covolume_eq_measure_fundamentalDomain _ volume
    (ZSpan.isAddFundamentalDomain bE volume)]
  rw [ZLattice.covolume_eq_measure_fundamentalDomain _ volume
    (ZSpan.isAddFundamentalDomain bF volume)]
  have hset : ZSpan.fundamentalDomain b =
      (WithLp.ofLp : WithLp 2 (E × F) → E × F) ⁻¹'
        (ZSpan.fundamentalDomain bE ×ˢ ZSpan.fundamentalDomain bF) := by
    rw [← product_fundamentalDomain bE bF]
    change ZSpan.fundamentalDomain
      ((bE.prod bF).map (WithLp.linearEquiv 2 ℝ (E × F)).symm) = _
    rw [← ZSpan.map_fundamentalDomain]
    exact (WithLp.linearEquiv 2 ℝ (E × F)).symm.image_eq_preimage_symm _
  rw [hset]
  have hmeasure := (WithLp.volume_preserving_ofLp E F).measureReal_preimage
    ((ZSpan.fundamentalDomain_measurableSet bE).prod
      (ZSpan.fundamentalDomain_measurableSet bF)).nullMeasurableSet
  rw [hmeasure, Measure.volume_eq_prod, measureReal_prod_prod]

end Erdos269Proof

end

/- Inlined local module FiberVolume. -/
section


/-! Fubini bounds with explicit base support and uniform vertical fiber volume. -/

namespace Erdos269Proof

open MeasureTheory
open scoped ENNReal

theorem product_fiber_volume_bound {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    (μ : Measure E) (ν : Measure F) [SFinite μ] [SFinite ν]
    {S : Set (E × F)} {T : Set E} (hS : MeasurableSet S) (hT : MeasurableSet T)
    (hsupport : ∀ p ∈ S, p.1 ∈ T) {C : ℝ≥0∞}
    (hfiber : ∀ x ∈ T, ν (Prod.mk x ⁻¹' S) ≤ C) :
    μ.prod ν S ≤ μ T * C := by
  rw [Measure.prod_apply hS]
  calc
    (∫⁻ x, ν (Prod.mk x ⁻¹' S) ∂μ) ≤ ∫⁻ x, T.indicator (fun _ => C) x ∂μ := by
      apply lintegral_mono
      intro x
      by_cases hx : x ∈ T
      · simpa [Set.indicator_of_mem hx] using hfiber x hx
      · have hempty : Prod.mk x ⁻¹' S = ∅ := by
          apply Set.eq_empty_iff_forall_notMem.mpr
          intro y hy
          exact hx (hsupport (x, y) hy)
        simp [hempty, hx]
    _ = μ T * C := by rw [lintegral_indicator hT, setLIntegral_const, mul_comm]

theorem product_fiber_volume_real_bound {E F : Type*}
    [MeasurableSpace E] [MeasurableSpace F]
    (μ : Measure E) (ν : Measure F) [SFinite μ] [SFinite ν]
    {S : Set (E × F)} {T : Set E} (hS : MeasurableSet S) (hT : MeasurableSet T)
    (hTfinite : μ T ≠ ∞) (hsupport : ∀ p ∈ S, p.1 ∈ T)
    {C : ℝ} (hC : 0 ≤ C) (hfiber : ∀ x ∈ T, ν (Prod.mk x ⁻¹' S) ≤ ENNReal.ofReal C) :
    (μ.prod ν).real S ≤ μ.real T * C := by
  have h := product_fiber_volume_bound μ ν hS hT hsupport hfiber
  have hfinite : μ T * ENNReal.ofReal C ≠ ∞ :=
    ENNReal.mul_ne_top hTfinite ENNReal.ofReal_ne_top
  have hr := ENNReal.toReal_mono hfinite h
  simpa only [measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_ofReal hC] using hr

end Erdos269Proof

end

/- Inlined local module SplitFiberPacking. -/
section


/-! Lattice packing after an exact split into base and vertical coordinates. -/

namespace Erdos269Proof

open MeasureTheory
open scoped ENNReal

theorem split_fiber_lattice_count {E F G ι κ : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    [MeasurableSpace G] [BorelSpace G] [Fintype ι] [Fintype κ]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (latticeBasis : Module.Basis (ι ⊕ κ) ℤ L)
    (baseBasis : Module.Basis ι ℝ F) (fiberBasis : Module.Basis κ ℝ G)
    (e : WithLp 2 (F × G) ≃L[ℝ] E)
    (hsplit : ZLattice.comap ℝ L e.toLinearMap = Submodule.span ℤ
      (Set.range ((baseBasis.prod fiberBasis).map (WithLp.linearEquiv 2 ℝ (F × G)).symm)))
    {B : Set E} (hconvex : Convex ℝ B) (hzero : (0 : E) ∈ B)
    (hsymmetric : ∀ x ∈ B, -x ∈ B) (hbounded : Bornology.IsBounded B)
    (hspan : Submodule.span ℝ (B ∩ (L : Set E)) = ⊤)
    (points : Finset L) (hpoints : ∀ x ∈ points, (x : E) ∈ B)
    {T : Set F} {S : Set (F × G)} (hT : MeasurableSet T) (hTfinite : volume T ≠ ∞)
    (hS : MeasurableSet S)
    (hcoordinates : B = e '' (WithLp.toLp 2 '' S))
    (hsupport : ∀ p ∈ S, p.1 ∈ T)
    {C : ℝ} (hC : 0 ≤ C)
    (hfiber : ∀ x ∈ T, volume (Prod.mk x ⁻¹' S) ≤ ENNReal.ofReal C) :
    (points.card : ℝ) ≤ (2 + Module.finrank ℝ E : ℝ) ^ Module.finrank ℝ E *
      (volume.real T * C /
        (ZLattice.covolume (Submodule.span ℤ (Set.range baseBasis)) *
          ZLattice.covolume (Submodule.span ℤ (Set.range fiberBasis)))) := by
  have hcount := intrinsic_lattice_count_spanning_body L hconvex hzero hsymmetric
    hbounded hspan points hpoints
  let S' : Set (WithLp 2 (F × G)) := WithLp.toLp 2 '' S
  have hS' : MeasurableSet S' :=
    (MeasurableEquiv.toLp 2 (F × G)).measurableSet_image.mpr hS
  have hnormalized := normalized_volume_linear_coordinates L latticeBasis e hS'
  rw [← hcoordinates, hsplit, product_lattice_covolume] at hnormalized
  have hmeasure : volume.real S' = volume.real S := by
    have heq : S' = (WithLp.ofLp : WithLp 2 (F × G) → F × G) ⁻¹' S :=
      (WithLp.linearEquiv 2 ℝ (F × G)).symm.image_eq_preimage_symm S
    rw [heq]
    exact (WithLp.volume_preserving_ofLp F G).measureReal_preimage hS.nullMeasurableSet
  rw [hmeasure] at hnormalized
  have hvolume := product_fiber_volume_real_bound volume volume hS hT hTfinite
    hsupport hC hfiber
  rw [← Measure.volume_eq_prod] at hvolume
  rw [hnormalized] at hcount
  refine hcount.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact div_le_div_of_nonneg_right hvolume
    (mul_pos
      (ZLattice.covolume_pos (Submodule.span ℤ (Set.range baseBasis)))
      (ZLattice.covolume_pos (Submodule.span ℤ (Set.range fiberBasis)))).le

end Erdos269Proof

end

/- Inlined local module ProductLattice. -/
section


/-! Product bases generate exactly the product of the two integral lattices. -/

namespace Erdos269Proof

theorem product_basis_span {E F ι κ : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (bE : Module.Basis ι ℝ E) (bF : Module.Basis κ ℝ F) :
    Submodule.span ℤ (Set.range (bE.prod bF)) =
      (Submodule.span ℤ (Set.range bE)).prod (Submodule.span ℤ (Set.range bF)) := by
  have hrange : Set.range (bE.prod bF) =
      LinearMap.inl ℤ E F '' Set.range bE ∪ LinearMap.inr ℤ E F '' Set.range bF := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      cases i with
      | inl i => exact Or.inl ⟨bE i, Set.mem_range_self i, by simp⟩
      | inr i => exact Or.inr ⟨bF i, Set.mem_range_self i, by simp⟩
    · rintro (⟨_, ⟨i, rfl⟩, rfl⟩ | ⟨_, ⟨i, rfl⟩, rfl⟩)
      · exact ⟨Sum.inl i, by simp⟩
      · exact ⟨Sum.inr i, by simp⟩
  rw [hrange, Submodule.span_union, Submodule.span_image, Submodule.span_image]
  ext x
  constructor
  · intro hx
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨a, ha, rfl⟩ := hy
    obtain ⟨b, hb, rfl⟩ := hz
    exact ⟨by simpa using ha, by simpa using hb⟩
  · intro hx
    exact Submodule.mem_sup.mpr
      ⟨(x.1, 0), ⟨x.1, hx.1, rfl⟩, (0, x.2), ⟨x.2, hx.2, rfl⟩, by simp⟩

theorem withLp_product_lattice_membership {E F ι κ : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (bE : Module.Basis ι ℝ E) (bF : Module.Basis κ ℝ F)
    (x : WithLp 2 (E × F)) :
    x ∈ Submodule.span ℤ (Set.range
      ((bE.prod bF).map (WithLp.linearEquiv 2 ℝ (E × F)).symm)) ↔
      x.fst ∈ Submodule.span ℤ (Set.range bE) ∧
        x.snd ∈ Submodule.span ℤ (Set.range bF) := by
  let e := (WithLp.linearEquiv 2 ℝ (E × F)).symm
  have hrange : Set.range ((bE.prod bF).map e) = e '' Set.range (bE.prod bF) := by
    ext y
    simp only [Set.mem_range, Set.mem_image, Module.Basis.map_apply]
    aesop
  rw [hrange]
  change x ∈ Submodule.span ℤ
    ((e.restrictScalars ℤ : (E × F) →ₗ[ℤ] WithLp 2 (E × F)) ''
      Set.range (bE.prod bF)) ↔ _
  rw [Submodule.span_image]
  change x ∈ Submodule.map (e.toLinearMap.restrictScalars ℤ)
    (Submodule.span ℤ (Set.range (bE.prod bF))) ↔ _
  rw [product_basis_span]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact hy
  · intro hx
    exact ⟨WithLp.ofLp x, hx, rfl⟩

end Erdos269Proof

end

/- Inlined local module LatticeSplit. -/
section




/-! Exact splitting of a lattice into its projected lattice and integral kernel. -/

namespace Erdos269Proof

noncomputable def kernelProjection {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (f : E →ₗ[ℝ] F) (s : F →ₗ[ℝ] E) (hs : f.comp s = LinearMap.id) :
    E →ₗ[ℝ] f.ker :=
  (LinearMap.id - s.comp f).codRestrict f.ker (by
    intro x
    have h := LinearMap.congr_fun hs (f x)
    simpa using sub_eq_zero.mpr h.symm)

theorem kernelProjection_coe {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (f : E →ₗ[ℝ] F) (s : F →ₗ[ℝ] E) (hs : f.comp s = LinearMap.id) (x : E) :
    (kernelProjection f s hs x : E) = x - s (f x) := rfl

noncomputable def linearSplitEquiv {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (f : E →ₗ[ℝ] F) (s : F →ₗ[ℝ] E) (hs : f.comp s = LinearMap.id) :
    E ≃ₗ[ℝ] F × f.ker where
  toLinearMap := f.prod (kernelProjection f s hs)
  invFun y := s y.1 + y.2
  left_inv x := by simp [kernelProjection_coe]
  right_inv y := by
    have hf : ∀ z, f (s z) = z := LinearMap.congr_fun hs
    apply Prod.ext
    · simp [hf]
    · apply Subtype.ext
      simp [kernelProjection_coe, hf]

theorem kernel_lattice_spans {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (L : Submodule ℤ E) (M : Submodule ℤ F)
    [DiscreteTopology L] [IsZLattice ℝ L]
    (f : E →ₗ[ℝ] F) (s : F →ₗ[ℝ] E) (hs : f.comp s = LinearMap.id)
    (hmap : ∀ x ∈ L, f x ∈ M) (hsection : ∀ y ∈ M, s y ∈ L) :
    Submodule.span ℝ
      (L.comap (f.ker.subtype.restrictScalars ℤ) : Set f.ker) = ⊤ := by
  let r := kernelProjection f s hs
  have hr : ∀ x ∈ L, r x ∈ L.comap (f.ker.subtype.restrictScalars ℤ) := by
    intro x hx
    change x - s (f x) ∈ L
    exact L.sub_mem hx (hsection _ (hmap _ hx))
  have hsurj : Function.Surjective r := by
    intro y
    refine ⟨y, ?_⟩
    apply Subtype.ext
    simp [r, kernelProjection_coe]
  have hle : Submodule.map r (Submodule.span ℝ (L : Set E)) ≤
      Submodule.span ℝ
        (L.comap (f.ker.subtype.restrictScalars ℤ) : Set f.ker) := by
    rw [Submodule.map_span]
    exact Submodule.span_mono (by rintro _ ⟨x, hx, rfl⟩; exact hr x hx)
  rw [IsZLattice.span_top, Submodule.map_top, LinearMap.range_eq_top.mpr hsurj] at hle
  exact top_le_iff.mp hle

theorem split_lattice_membership {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (L : Submodule ℤ E) (M : Submodule ℤ F)
    (f : E →ₗ[ℝ] F) (s : F →ₗ[ℝ] E) (hs : f.comp s = LinearMap.id)
    (hmap : ∀ x ∈ L, f x ∈ M) (hsection : ∀ y ∈ M, s y ∈ L) (x : E) :
    x ∈ L ↔ f x ∈ M ∧
      kernelProjection f s hs x ∈ L.comap (f.ker.subtype.restrictScalars ℤ) := by
  constructor
  · intro hx
    exact ⟨hmap x hx, L.sub_mem hx (hsection _ (hmap _ hx))⟩
  · rintro ⟨hfx, hr⟩
    change x - s (f x) ∈ L at hr
    have h := L.add_mem (hsection _ hfx) hr
    simpa using h

theorem integer_lattice_split_bijective {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (L : Submodule ℤ E) (M : Submodule ℤ F)
    (f : E →ₗ[ℝ] F) (s : F →ₗ[ℝ] E) (hs : f.comp s = LinearMap.id)
    (hmap : ∀ x ∈ L, f x ∈ M) (hsection : ∀ y ∈ M, s y ∈ L) :
    Function.Bijective (fun x : L =>
      (⟨f (x : E), hmap x x.property⟩,
        ⟨kernelProjection f s hs (x : E),
          L.sub_mem x.property (hsection _ (hmap x x.property))⟩) :
        L → M × L.comap (f.ker.subtype.restrictScalars ℤ)) := by
  constructor
  · intro x y hxy
    apply Subtype.ext
    apply (linearSplitEquiv f s hs).injective
    apply Prod.ext
    · exact congrArg (fun z => (z.1 : F)) hxy
    · exact congrArg (fun z => (z.2 : f.ker)) hxy
  · intro y
    refine ⟨⟨s (y.1 : F) + (y.2 : f.ker),
      L.add_mem (hsection y.1 y.1.property) y.2.property⟩, ?_⟩
    have hf : ∀ z, f (s z) = z := LinearMap.congr_fun hs
    apply Prod.ext
    · apply Subtype.ext
      simp [hf]
    · apply Subtype.ext
      apply Subtype.ext
      simp [kernelProjection_coe, hf]

noncomputable def integerLatticeSplitEquiv {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (L : Submodule ℤ E) (M : Submodule ℤ F)
    (f : E →ₗ[ℝ] F) (s : F →ₗ[ℝ] E) (hs : f.comp s = LinearMap.id)
    (hmap : ∀ x ∈ L, f x ∈ M) (hsection : ∀ y ∈ M, s y ∈ L) :
    L ≃ₗ[ℤ] M × L.comap (f.ker.subtype.restrictScalars ℤ) := by
  let base := (f.restrictScalars ℤ).restrict hmap
  let vertical := ((kernelProjection f s hs).restrictScalars ℤ).restrict
    (p := L) (q := L.comap (f.ker.subtype.restrictScalars ℤ))
    (fun x hx => L.sub_mem hx (hsection _ (hmap _ hx)))
  exact LinearEquiv.ofBijective (base.prod vertical)
    (integer_lattice_split_bijective L M f s hs hmap hsection)

noncomputable def latticeSplitCoordinates {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (f : E →ₗ[ℝ] F) (s : F →ₗ[ℝ] E) (hs : f.comp s = LinearMap.id) :
    WithLp 2 (F × f.ker) ≃L[ℝ] E :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ F f.ker).trans
    (linearSplitEquiv f s hs).symm.toContinuousLinearEquiv

theorem split_pullback_lattice {E F ι κ : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (L : Submodule ℤ E) (M : Submodule ℤ F)
    [DiscreteTopology L] [IsZLattice ℝ L] [DiscreteTopology M] [IsZLattice ℝ M]
    (f : E →ₗ[ℝ] F) (s : F →ₗ[ℝ] E) (hs : f.comp s = LinearMap.id)
    (hmap : ∀ x ∈ L, f x ∈ M) (hsection : ∀ y ∈ M, s y ∈ L)
    (bM : Module.Basis ι ℤ M)
    [DiscreteTopology (L.comap (f.ker.subtype.restrictScalars ℤ))]
    [IsZLattice ℝ (L.comap (f.ker.subtype.restrictScalars ℤ))]
    (bK : Module.Basis κ ℤ (L.comap (f.ker.subtype.restrictScalars ℤ))) :
    ZLattice.comap ℝ L (latticeSplitCoordinates f s hs).toLinearMap =
      Submodule.span ℤ (Set.range
        (((bM.ofZLatticeBasis ℝ M).prod (bK.ofZLatticeBasis ℝ _)).map
          (WithLp.linearEquiv 2 ℝ (F × f.ker)).symm)) := by
  ext y
  rw [withLp_product_lattice_membership, Module.Basis.ofZLatticeBasis_span,
    Module.Basis.ofZLatticeBasis_span]
  change s y.fst + (y.snd : E) ∈ L ↔
    y.fst ∈ M ∧ y.snd ∈ L.comap (f.ker.subtype.restrictScalars ℤ)
  rw [split_lattice_membership L M f s hs hmap hsection]
  have hf : ∀ z, f (s z) = z := LinearMap.congr_fun hs
  have hker : kernelProjection f s hs (s y.fst + (y.snd : E)) = y.snd := by
    apply Subtype.ext
    simp [kernelProjection_coe, hf]
  simp only [map_add, LinearMap.map_coe_ker, add_zero, hf, hker]

end Erdos269Proof

end

/- Inlined local module IntegralIsometry. -/
section


/-! Intrinsic unit covolume bound from any isometric embedding into integer coordinates. -/

namespace Erdos269Proof

theorem covolume_ge_one_of_integral_isometry {E ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Fintype ι]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (f : E →ₗᵢ[ℝ] EuclideanSpace ℝ ι)
    (hinteger : ∀ x : L, ∃ v : ι → ℤ, f (x : E) = WithLp.toLp 2 (fun i => (v i : ℝ))) :
    1 ≤ ZLattice.covolume L := by
  classical
  letI : Module.Free ℤ L := ZLattice.module_free ℝ L
  letI : Module.Finite ℤ L := ZLattice.module_finite ℝ L
  letI := Fintype.ofFinite (Module.Free.ChooseBasisIndex ℤ L)
  let b := Module.Free.chooseBasis ℤ L
  let e : Fin (Module.finrank ℝ E) ≃ Module.Free.ChooseBasisIndex ℤ L :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_fin, ← Module.finrank_eq_card_basis (b.ofZLatticeBasis ℝ L)])
  let o := (stdOrthonormalBasis ℝ E).reindex e
  choose v hv using fun j => hinteger (b j)
  have hli : LinearIndependent ℝ (fun j =>
      (WithLp.toLp 2 (fun i => (v j i : ℝ)) : EuclideanSpace ℝ ι)) := by
    have h := (b.ofZLatticeBasis ℝ L).linearIndependent.map' f.toLinearMap
      (LinearMap.ker_eq_bot.mpr f.injective)
    convert h using 1
    funext j
    simpa only [Function.comp_apply, Module.Basis.ofZLatticeBasis_apply,
      LinearIsometry.coe_toLinearMap] using (hv j).symm
  have hgram := integer_gram_det_ge_one v hli
  have hsame : Matrix.gram ℝ (fun j => (b j : E)) =
      Matrix.gram ℝ (fun j =>
        (WithLp.toLp 2 (fun i => (v j i : ℝ)) : EuclideanSpace ℝ ι)) := by
    ext j k
    simp only [Matrix.gram_apply]
    rw [← hv j, ← hv k]
    exact (f.inner_map_map _ _).symm
  rw [← hsame, ← covolume_sq_eq_gram L b o] at hgram
  have hp := ZLattice.covolume_pos L
  nlinarith

end Erdos269Proof

end

/- Inlined local module ProjectionPacking. -/
section



/-! The volume-to-covolume bound for a lattice projection and its integral kernel. -/

namespace Erdos269Proof

open MeasureTheory
open scoped ENNReal

theorem projection_fiber_lattice_count {E F ι κ : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] [Fintype ι] [Fintype κ]
    (L : Submodule ℤ E) (M : Submodule ℤ F)
    [DiscreteTopology L] [IsZLattice ℝ L] [DiscreteTopology M] [IsZLattice ℝ M]
    (f : E →ₗ[ℝ] F) (s : F →ₗ[ℝ] E) (hs : f.comp s = LinearMap.id)
    (hmap : ∀ x ∈ L, f x ∈ M) (hsection : ∀ y ∈ M, s y ∈ L)
    (bL : Module.Basis (ι ⊕ κ) ℤ L) (bM : Module.Basis ι ℤ M)
    [DiscreteTopology (L.comap (f.ker.subtype.restrictScalars ℤ))]
    [IsZLattice ℝ (L.comap (f.ker.subtype.restrictScalars ℤ))]
    (bK : Module.Basis κ ℤ (L.comap (f.ker.subtype.restrictScalars ℤ)))
    {B : Set E} (hconvex : Convex ℝ B) (hzero : (0 : E) ∈ B)
    (hsymmetric : ∀ x ∈ B, -x ∈ B) (hbounded : Bornology.IsBounded B)
    (hspan : Submodule.span ℝ (B ∩ (L : Set E)) = ⊤)
    (points : Finset L) (hpoints : ∀ x ∈ points, (x : E) ∈ B)
    {T : Set F} {S : Set (F × f.ker)}
    (hT : MeasurableSet T) (hTfinite : volume T ≠ ∞) (hS : MeasurableSet S)
    (hcoordinates : B = latticeSplitCoordinates f s hs '' (WithLp.toLp 2 '' S))
    (hsupport : ∀ p ∈ S, p.1 ∈ T) {C : ℝ} (hC : 0 ≤ C)
    (hfiber : ∀ x ∈ T, volume (Prod.mk x ⁻¹' S) ≤ ENNReal.ofReal C) :
    (points.card : ℝ) ≤ (2 + Module.finrank ℝ E : ℝ) ^ Module.finrank ℝ E *
      (volume.real T * C /
        (ZLattice.covolume M *
          ZLattice.covolume (L.comap (f.ker.subtype.restrictScalars ℤ)))) := by
  have h := split_fiber_lattice_count L bL (bM.ofZLatticeBasis ℝ M)
    (bK.ofZLatticeBasis ℝ _) (latticeSplitCoordinates f s hs)
    (split_pullback_lattice L M f s hs hmap hsection bM bK)
    hconvex hzero hsymmetric hbounded hspan points hpoints hT hTfinite hS
    hcoordinates hsupport hC hfiber
  simpa only [Module.Basis.ofZLatticeBasis_span] using h

theorem lattice_projection_count {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    (L : Submodule ℤ E) (M : Submodule ℤ F)
    [DiscreteTopology L] [IsZLattice ℝ L] [DiscreteTopology M] [IsZLattice ℝ M]
    (f : E →ₗ[ℝ] F) (hmap : ∀ x ∈ L, f x ∈ M)
    (hsurj : ∀ y ∈ M, ∃ x ∈ L, f x = y)
    {B : Set E} (hconvex : Convex ℝ B) (hzero : (0 : E) ∈ B)
    (hsymmetric : ∀ x ∈ B, -x ∈ B) (hbounded : Bornology.IsBounded B)
    (hB : MeasurableSet B) (hspan : Submodule.span ℝ (B ∩ (L : Set E)) = ⊤)
    (points : Finset L) (hpoints : ∀ x ∈ points, (x : E) ∈ B)
    {T : Set F} (hT : MeasurableSet T) (hTfinite : volume T ≠ ∞)
    (hsupport : ∀ x ∈ B, f x ∈ T) {C : ℝ} (hC : 0 ≤ C)
    (hfiber : ∀ x ∈ T, ∀ z : E,
      volume {y : f.ker | z + y ∈ B} ≤ ENNReal.ofReal C) :
    ∃ s : F →ₗ[ℝ] E, f.comp s = LinearMap.id ∧
      (points.card : ℝ) ≤ (2 + Module.finrank ℝ E : ℝ) ^ Module.finrank ℝ E *
        (volume.real T * C /
          (ZLattice.covolume M *
            ZLattice.covolume (L.comap (f.ker.subtype.restrictScalars ℤ)))) := by
  obtain ⟨s, hs, hsection⟩ := exists_lattice_preserving_real_section L M f hmap hsurj
  let K := L.comap (f.ker.subtype.restrictScalars ℤ)
  letI : DiscreteTopology K := ZLattice.comap_discreteTopology ℝ L
    f.ker.subtype.continuous_of_finiteDimensional (by exact Subtype.coe_injective)
  letI : IsZLattice ℝ K := ⟨kernel_lattice_spans L M f s hs hmap hsection⟩
  letI : Module.Free ℤ M := ZLattice.module_free ℝ M
  letI : Module.Finite ℤ M := ZLattice.module_finite ℝ M
  letI : Module.Free ℤ K := ZLattice.module_free ℝ K
  letI : Module.Finite ℤ K := ZLattice.module_finite ℝ K
  letI := Fintype.ofFinite (Module.Free.ChooseBasisIndex ℤ M)
  letI := Fintype.ofFinite (Module.Free.ChooseBasisIndex ℤ K)
  let bM := Module.Free.chooseBasis ℤ M
  let bK := Module.Free.chooseBasis ℤ K
  let bL := (bM.prod bK).map (integerLatticeSplitEquiv L M f s hs hmap hsection).symm
  let e := latticeSplitCoordinates f s hs
  let S : Set (F × f.ker) := {p | s p.1 + p.2 ∈ B}
  have hS : MeasurableSet S := by
    apply hB.preimage
    exact ((s.continuous_of_finiteDimensional.comp continuous_fst).add
      (f.ker.subtype.continuous_of_finiteDimensional.comp continuous_snd)).measurable
  have hcoordinates : B = e '' (WithLp.toLp 2 '' S) := by
    ext x
    constructor
    · intro hx
      refine ⟨e.symm x, ?_, e.apply_symm_apply x⟩
      refine ⟨WithLp.ofLp (e.symm x), ?_, rfl⟩
      change s (f x) + (kernelProjection f s hs x : E) ∈ B
      simpa [kernelProjection_coe] using hx
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      exact hp
  have hsupportS : ∀ p ∈ S, p.1 ∈ T := by
    intro p hp
    have h := hsupport _ hp
    have hf : f (s p.1) = p.1 := LinearMap.congr_fun hs p.1
    simpa only [map_add, LinearMap.map_coe_ker, add_zero, hf] using h
  have hfiberS : ∀ x ∈ T, volume (Prod.mk x ⁻¹' S) ≤ ENNReal.ofReal C := by
    intro x hx
    exact hfiber x hx (s x)
  exact ⟨s, hs, projection_fiber_lattice_count L M f s hs hmap hsection bL bM bK
    hconvex hzero hsymmetric hbounded hspan points hpoints hT hTfinite hS
    hcoordinates hsupportS hC hfiberS⟩

theorem integral_projection_count {E F ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] [Fintype ι]
    (L : Submodule ℤ E) (M : Submodule ℤ F)
    [DiscreteTopology L] [IsZLattice ℝ L] [DiscreteTopology M] [IsZLattice ℝ M]
    (embedding : E →ₗᵢ[ℝ] EuclideanSpace ℝ ι)
    (hinteger : ∀ x : L, ∃ v : ι → ℤ,
      embedding (x : E) = WithLp.toLp 2 (fun i => (v i : ℝ)))
    (f : E →ₗ[ℝ] F) (hmap : ∀ x ∈ L, f x ∈ M)
    (hsurj : ∀ y ∈ M, ∃ x ∈ L, f x = y)
    {B : Set E} (hconvex : Convex ℝ B) (hzero : (0 : E) ∈ B)
    (hsymmetric : ∀ x ∈ B, -x ∈ B) (hbounded : Bornology.IsBounded B)
    (hB : MeasurableSet B) (hspan : Submodule.span ℝ (B ∩ (L : Set E)) = ⊤)
    (points : Finset L) (hpoints : ∀ x ∈ points, (x : E) ∈ B)
    {T : Set F} (hT : MeasurableSet T) (hTfinite : volume T ≠ ∞)
    (hsupport : ∀ x ∈ B, f x ∈ T) {C : ℝ} (hC : 0 ≤ C)
    (hfiber : ∀ x ∈ T, ∀ z : E,
      volume {y : f.ker | z + y ∈ B} ≤ ENNReal.ofReal C) :
    (points.card : ℝ) ≤ (2 + Module.finrank ℝ E : ℝ) ^ Module.finrank ℝ E *
      (volume.real T * C / ZLattice.covolume M) := by
  obtain ⟨s, hs, hcount⟩ := lattice_projection_count L M f hmap hsurj hconvex hzero
    hsymmetric hbounded hB hspan points hpoints hT hTfinite hsupport hC hfiber
  let K := L.comap (f.ker.subtype.restrictScalars ℤ)
  letI : DiscreteTopology K := ZLattice.comap_discreteTopology ℝ L
    f.ker.subtype.continuous_of_finiteDimensional (by exact Subtype.coe_injective)
  have hKspan : Submodule.span ℝ (K : Set f.ker) = ⊤ := by
    obtain ⟨s', hs', hsection'⟩ := exists_lattice_preserving_real_section L M f hmap hsurj
    exact kernel_lattice_spans L M f s' hs' hmap hsection'
  letI : IsZLattice ℝ K := ⟨hKspan⟩
  have hK : 1 ≤ ZLattice.covolume K :=
    covolume_ge_one_of_integral_isometry K (embedding.comp f.ker.subtypeₗᵢ)
      (fun x => hinteger ⟨(x : f.ker), x.property⟩)
  have hden : ZLattice.covolume M ≤ ZLattice.covolume M * ZLattice.covolume K := by
    nlinarith [ZLattice.covolume_pos M]
  exact hcount.trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left (mul_nonneg measureReal_nonneg hC)
      (ZLattice.covolume_pos M) hden) (by positivity))

end Erdos269Proof

end

/- Inlined local module FiberBall. -/
section


/-! Uniform intrinsic volume bounds for thin fibers, including translated slices. -/

namespace Erdos269Proof

open MeasureTheory
open scoped ENNReal

theorem unit_ball_volume_le_cube {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] :
    volume (Metric.closedBall (0 : E) 1) ≤
      ENNReal.ofReal ((2 : ℝ) ^ Module.finrank ℝ E) := by
  let o := stdOrthonormalBasis ℝ E
  let cube : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :=
    (WithLp.ofLp : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →
      Fin (Module.finrank ℝ E) → ℝ) ⁻¹'
        Set.pi Set.univ (fun _ => Set.Icc (-1 : ℝ) 1)
  have hcube : MeasurableSet cube := by
    exact (measurable_pi_iff.mpr (fun _ => by fun_prop))
      (MeasurableSet.pi Set.countable_univ (fun _ _ => measurableSet_Icc))
  have hvolume : volume cube = ENNReal.ofReal ((2 : ℝ) ^ Module.finrank ℝ E) := by
    rw [(PiLp.volume_preserving_ofLp _).measure_preimage
      (MeasurableSet.pi Set.countable_univ (fun _ _ => measurableSet_Icc)).nullMeasurableSet]
    rw [volume_pi, Measure.pi_pi]
    simp [Real.volume_Icc, ENNReal.ofReal_pow]
    norm_num
  have hbound : Metric.closedBall (0 : E) 1 ⊆ o.repr ⁻¹' cube := by
    intro x hx
    change ∀ i ∈ Set.univ, (o.repr x) i ∈ Set.Icc (-1 : ℝ) 1
    intro i _
    have hn : ‖x‖ ≤ 1 := by simpa using hx
    have hi := PiLp.norm_apply_le (o.repr x) i
    rw [o.repr.norm_map] at hi
    have habs : |(o.repr x) i| ≤ 1 := by
      simpa only [Real.norm_eq_abs] using hi.trans hn
    exact abs_le.mp habs
  calc
    volume (Metric.closedBall (0 : E) 1) ≤ volume (o.repr ⁻¹' cube) := measure_mono hbound
    _ = volume cube := o.measurePreserving_repr.measure_preimage hcube.nullMeasurableSet
    _ = _ := hvolume

theorem small_ball_volume_bound {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (center : E) {radius : ℝ} (hradius : 0 ≤ radius) :
    volume (Metric.closedBall center radius) ≤
      ENNReal.ofReal ((2 * radius) ^ Module.finrank ℝ E) := by
  rw [Measure.addHaar_closedBall' volume center hradius]
  calc
    ENNReal.ofReal (radius ^ Module.finrank ℝ E) *
        volume (Metric.closedBall (0 : E) 1) ≤
      ENNReal.ofReal (radius ^ Module.finrank ℝ E) *
        ENNReal.ofReal ((2 : ℝ) ^ Module.finrank ℝ E) := by
      gcongr
      exact unit_ball_volume_le_cube
    _ = ENNReal.ofReal ((2 * radius) ^ Module.finrank ℝ E) := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [mul_pow]
      ring

theorem thin_linear_fiber_volume {E F G : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (f : E →ₗ[ℝ] F) (g : E →ₗ[ℝ] G) (slope : F →ₗ[ℝ] G)
    (vertical : f.ker →ₗᵢ[ℝ] G) (hvertical : ∀ y : f.ker, vertical y = g (y : E))
    {B : Set E} {intercept : G} {δ : ℝ} (hδ : 0 ≤ δ)
    (hthin : ∀ x ∈ B, ‖g x - slope (f x) - intercept‖ ≤ δ) (z : E) :
    volume {y : f.ker | z + y ∈ B} ≤
      ENNReal.ofReal ((4 * δ) ^ Module.finrank ℝ f.ker) := by
  classical
  let fiber : Set f.ker := {y | z + y ∈ B}
  by_cases hempty : fiber = ∅
  · simp [fiber] at hempty
    rw [hempty]
    simp
  · obtain ⟨y₀, hy₀⟩ := Set.nonempty_iff_ne_empty.mpr hempty
    have hsub : fiber ⊆ Metric.closedBall y₀ (2 * δ) := by
      intro y hy
      have hy' := hthin (z + y) hy
      have hy₀' := hthin (z + y₀) hy₀
      have hnorm := norm_sub_le
        (g (z + y) - slope (f (z + y)) - intercept)
        (g (z + y₀) - slope (f (z + y₀)) - intercept)
      have heq : (g (z + y) - slope (f (z + y)) - intercept) -
          (g (z + y₀) - slope (f (z + y₀)) - intercept) = vertical (y - y₀) := by
        rw [hvertical]
        simp only [map_add, map_sub, LinearMap.map_coe_ker, add_zero,
          Submodule.coe_sub]
        abel
      rw [heq, vertical.norm_map] at hnorm
      rw [Metric.mem_closedBall, dist_eq_norm]
      linarith
    exact (measure_mono hsub).trans (by
      have h := small_ball_volume_bound y₀ (by positivity : 0 ≤ 2 * δ)
      convert h using 1 <;> congr 2 <;> ring)

end Erdos269Proof

end

/- Inlined local module ThinProjection. -/
section


/-! A quantitative dense-slice exclusion of a nonzero vertical dimension. -/

namespace Erdos269Proof

open MeasureTheory
open scoped ENNReal

theorem thin_projection_count {E F G ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [Fintype ι]
    (L : Submodule ℤ E) (M : Submodule ℤ F)
    [DiscreteTopology L] [IsZLattice ℝ L] [DiscreteTopology M] [IsZLattice ℝ M]
    (embedding : E →ₗᵢ[ℝ] EuclideanSpace ℝ ι)
    (hinteger : ∀ x : L, ∃ v : ι → ℤ,
      embedding (x : E) = WithLp.toLp 2 (fun i => (v i : ℝ)))
    (f : E →ₗ[ℝ] F) (hmap : ∀ x ∈ L, f x ∈ M)
    (hsurj : ∀ y ∈ M, ∃ x ∈ L, f x = y)
    (g : E →ₗ[ℝ] G) (slope : F →ₗ[ℝ] G)
    (vertical : f.ker →ₗᵢ[ℝ] G) (hvertical : ∀ y : f.ker, vertical y = g (y : E))
    {B : Set E} (hconvex : Convex ℝ B) (hzero : (0 : E) ∈ B)
    (hsymmetric : ∀ x ∈ B, -x ∈ B) (hbounded : Bornology.IsBounded B)
    (hB : MeasurableSet B) (hspan : Submodule.span ℝ (B ∩ (L : Set E)) = ⊤)
    (points : Finset L) (hpoints : ∀ x ∈ points, (x : E) ∈ B)
    {T : Set F} (hT : MeasurableSet T) (hTfinite : volume T ≠ ∞)
    (hsupport : ∀ x ∈ B, f x ∈ T) {intercept : G} {δ : ℝ} (hδ : 0 ≤ δ)
    (hthin : ∀ x ∈ B, ‖g x - slope (f x) - intercept‖ ≤ δ) :
    (points.card : ℝ) ≤ (2 + Module.finrank ℝ E : ℝ) ^ Module.finrank ℝ E *
      (volume.real T * (4 * δ) ^ Module.finrank ℝ f.ker / ZLattice.covolume M) := by
  exact integral_projection_count L M embedding hinteger f hmap hsurj
    hconvex hzero hsymmetric hbounded hB hspan points hpoints hT hTfinite hsupport
    (by positivity) (fun _ _ z => thin_linear_fiber_volume f g slope vertical hvertical hδ hthin z)

theorem dense_thin_kernel_zero {k : ℕ} {n A N t : ℝ}
    (hA : 0 ≤ A) (hN : 0 ≤ N) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hupper : n ≤ A * N * t ^ k) (hlower : A * N * t < n) : k = 0 := by
  by_contra hk
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  have hpower : t ^ (j + 1) ≤ t := by
    rw [pow_succ]
    nlinarith [pow_le_one₀ ht0 ht1 (n := j)]
  have h : A * N * t ^ (j + 1) ≤ A * N * t :=
    mul_le_mul_of_nonneg_left hpower (mul_nonneg hA hN)
  exact (not_lt_of_ge (hupper.trans h)) hlower

theorem injective_of_dense_thin_bound {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E →ₗ[ℝ] F) {n A N t : ℝ}
    (hA : 0 ≤ A) (hN : 0 ≤ N) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hupper : n ≤ A * N * t ^ Module.finrank ℝ f.ker)
    (hlower : A * N * t < n) : Function.Injective f := by
  have hdim := dense_thin_kernel_zero hA hN ht0 ht1 hupper hlower
  exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp hdim)

private theorem thin_count_dimension_zero (d k n : ℕ) (V C : ℝ≥0∞) {δ : ℝ}
    (hδ : 0 ≤ δ) (hsmall : 4 * δ ≤ 1)
    (hcount : (n : ℝ) ≤ (2 + d : ℝ) ^ d * (V.toReal * (4 * δ) ^ k / C.toReal))
    (hdense : (2 + d : ℝ) ^ d * (V.toReal / C.toReal) * (4 * δ) < n) :
    k = 0 := by
  refine dense_thin_kernel_zero (n := n) (A := (2 + d : ℝ) ^ d)
    (N := V.toReal / C.toReal) (t := 4 * δ) (by positivity)
    (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (by positivity) hsmall ?_ hdense
  rw [mul_assoc, div_mul_eq_mul_div₀]
  exact hcount

set_option maxHeartbeats 1000000 in
theorem dense_thin_projection_injective {E F G ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [Fintype ι]
    (L : Submodule ℤ E) (M : Submodule ℤ F)
    [DiscreteTopology L] [IsZLattice ℝ L] [DiscreteTopology M] [IsZLattice ℝ M]
    (embedding : E →ₗᵢ[ℝ] EuclideanSpace ℝ ι)
    (hinteger : ∀ x : L, ∃ v : ι → ℤ,
      embedding (x : E) = WithLp.toLp 2 (fun i => (v i : ℝ)))
    (f : E →ₗ[ℝ] F) (hmap : ∀ x ∈ L, f x ∈ M)
    (hsurj : ∀ y ∈ M, ∃ x ∈ L, f x = y)
    (g : E →ₗ[ℝ] G) (slope : F →ₗ[ℝ] G)
    (vertical : f.ker →ₗᵢ[ℝ] G) (hvertical : ∀ y : f.ker, vertical y = g (y : E))
    {B : Set E} (hconvex : Convex ℝ B) (hzero : (0 : E) ∈ B)
    (hsymmetric : ∀ x ∈ B, -x ∈ B) (hbounded : Bornology.IsBounded B)
    (hB : MeasurableSet B) (hspan : Submodule.span ℝ (B ∩ (L : Set E)) = ⊤)
    (points : Finset L) (hpoints : ∀ x ∈ points, (x : E) ∈ B)
    {T : Set F} (hT : MeasurableSet T) (hTfinite : volume T ≠ ∞)
    (hsupport : ∀ x ∈ B, f x ∈ T) {intercept : G} {δ : ℝ} (hδ : 0 ≤ δ)
    (hδsmall : 4 * δ ≤ 1)
    (hthin : ∀ x ∈ B, ‖g x - slope (f x) - intercept‖ ≤ δ)
    (hdense : (2 + Module.finrank ℝ E : ℝ) ^ Module.finrank ℝ E *
      (volume.real T / ZLattice.covolume M) * (4 * δ) < points.card) :
    Function.Injective f := by
  have hcount := thin_projection_count L M embedding hinteger f hmap hsurj
    g slope vertical hvertical hconvex hzero hsymmetric hbounded hB hspan points hpoints
    hT hTfinite hsupport hδ hthin
  apply LinearMap.ker_eq_bot.mp
  apply Submodule.finrank_eq_zero.mp
  exact thin_count_dimension_zero (Module.finrank ℝ E) (Module.finrank ℝ f.ker)
    points.card (volume T) (addCovolume M F volume) hδ hδsmall hcount hdense

theorem real_projection_surjective {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : Submodule ℤ E) (M : Submodule ℤ F) [DiscreteTopology M] [IsZLattice ℝ M]
    (f : E →ₗ[ℝ] F) (hsurj : ∀ y ∈ M, ∃ x ∈ L, f x = y) :
    Function.Surjective f := by
  apply LinearMap.range_eq_top.mp
  apply top_le_iff.mp
  rw [← IsZLattice.span_top (K := ℝ) (L := M)]
  apply Submodule.span_le.mpr
  intro y hy
  obtain ⟨x, _, hxy⟩ := hsurj y hy
  exact ⟨x, hxy⟩

theorem exact_graph_of_bijective_projection {E F G : Type*}
    [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    [AddCommGroup G] [Module ℝ G] (f : E →ₗ[ℝ] F) (g : E →ₗ[ℝ] G)
    (hf : Function.Bijective f) :
    ∃ P : F →ₗ[ℝ] G, ∀ x, g x = P (f x) := by
  let e := LinearEquiv.ofBijective f hf
  exact ⟨g.comp e.symm.toLinearMap, fun x => by simp [e]⟩

end Erdos269Proof

end

/- Inlined local module DenseGraph. -/
section


/-! An exact horizontal graph from a dense thin slice in its actual witness span. -/

namespace Erdos269Proof

open MeasureTheory
open scoped ENNReal

noncomputable def horizontalProjection {F G : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (E : Submodule ℝ (WithLp 2 (F × G))) : E →ₗ[ℝ] F :=
  (WithLp.fstL 2 ℝ F G).toLinearMap.comp E.subtype

noncomputable def verticalProjection {F G : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (E : Submodule ℝ (WithLp 2 (F × G))) : E →ₗ[ℝ] G :=
  (WithLp.sndL 2 ℝ F G).toLinearMap.comp E.subtype

noncomputable def verticalKernelIsometry {F G : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (E : Submodule ℝ (WithLp 2 (F × G))) :
    (horizontalProjection E).ker →ₗᵢ[ℝ] G where
  toLinearMap := (verticalProjection E).comp (horizontalProjection E).ker.subtype
  norm_map' y := by
    have hfst : ((y : E) : WithLp 2 (F × G)).fst = 0 := y.property
    have hnorm := WithLp.prod_norm_sq_eq_of_L2 ((y : E) : WithLp 2 (F × G))
    rw [hfst, norm_zero, zero_pow (by norm_num : 2 ≠ 0), zero_add] at hnorm
    change ‖((y : E) : WithLp 2 (F × G)).snd‖ = ‖y‖
    have hn : ‖y‖ = ‖((y : E) : WithLp 2 (F × G))‖ := rfl
    rw [hn]
    nlinarith [norm_nonneg ((y : E) : WithLp 2 (F × G)),
      norm_nonneg (((y : E) : WithLp 2 (F × G)).snd)]

theorem exact_graph_of_dense_thin_slice {F G ι : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    [MeasurableSpace G] [BorelSpace G] [Fintype ι]
    (E : Submodule ℝ (WithLp 2 (F × G)))
    (L : Submodule ℤ E) (M : Submodule ℤ F)
    [DiscreteTopology L] [IsZLattice ℝ L] [DiscreteTopology M] [IsZLattice ℝ M]
    (embedding : E →ₗᵢ[ℝ] EuclideanSpace ℝ ι)
    (hinteger : ∀ x : L, ∃ v : ι → ℤ,
      embedding (x : E) = WithLp.toLp 2 (fun i => (v i : ℝ)))
    (hmap : ∀ x ∈ L, horizontalProjection E x ∈ M)
    (hsurj : ∀ y ∈ M, ∃ x ∈ L, horizontalProjection E x = y)
    (slope : F →ₗ[ℝ] G)
    {B : Set E} (hconvex : Convex ℝ B) (hzero : (0 : E) ∈ B)
    (hsymmetric : ∀ x ∈ B, -x ∈ B) (hbounded : Bornology.IsBounded B)
    (hB : MeasurableSet B) (hspan : Submodule.span ℝ (B ∩ (L : Set E)) = ⊤)
    (points : Finset L) (hpoints : ∀ x ∈ points, (x : E) ∈ B)
    {T : Set F} (hT : MeasurableSet T) (hTfinite : volume T ≠ ∞)
    (hsupport : ∀ x ∈ B, horizontalProjection E x ∈ T)
    {intercept : G} {δ : ℝ} (hδ : 0 ≤ δ) (hδsmall : 4 * δ ≤ 1)
    (hthin : ∀ x ∈ B,
      ‖verticalProjection E x - slope (horizontalProjection E x) - intercept‖ ≤ δ)
    (hdense : (2 + Module.finrank ℝ E : ℝ) ^ Module.finrank ℝ E *
      (volume.real T / ZLattice.covolume M) * (4 * δ) < points.card) :
    ∃ P : F →ₗ[ℝ] G, ∀ x : E, verticalProjection E x = P (horizontalProjection E x) := by
  have hinj := dense_thin_projection_injective L M embedding hinteger
    (horizontalProjection E) hmap hsurj (verticalProjection E) slope
    (verticalKernelIsometry E) (fun _ => rfl) hconvex hzero hsymmetric hbounded hB
    hspan points hpoints hT hTfinite hsupport hδ hδsmall hthin hdense
  exact exact_graph_of_bijective_projection (horizontalProjection E) (verticalProjection E)
    ⟨hinj, real_projection_surjective L M (horizontalProjection E) hsurj⟩

end Erdos269Proof

end

/- Inlined local module ProjectedLattice. -/
section


/-! The image of an integral witness lattice is a full discrete base lattice. -/

namespace Erdos269Proof

theorem discrete_sublattice {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (M Γ : Submodule ℤ F) [DiscreteTopology Γ] (hsub : M ≤ Γ) :
    DiscreteTopology M := by
  let inclusion : M → Γ := fun x => ⟨x, hsub x.property⟩
  have hcontinuous : Continuous inclusion :=
    continuous_subtype_val.subtype_mk (fun x => hsub x.property)
  apply DiscreteTopology.of_continuous_injective (f := inclusion) hcontinuous
  intro x y h
  exact Subtype.ext (congrArg (fun z : Γ => (z : F)) h)

theorem projected_lattice_spans {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (f : E →ₗ[ℝ] F) (hf : Function.Surjective f) :
    Submodule.span ℝ (L.map (f.restrictScalars ℤ) : Set F) = ⊤ := by
  have himage : (L.map (f.restrictScalars ℤ) : Set F) = f '' (L : Set E) := by
    ext y
    constructor
    · rintro ⟨x, hx, hxy⟩
      exact ⟨x, hx, hxy⟩
    · rintro ⟨x, hx, hxy⟩
      exact ⟨x, hx, hxy⟩
  rw [himage, ← Submodule.map_span, IsZLattice.span_top, Submodule.map_top,
    LinearMap.range_eq_top.mpr hf]

theorem projected_lattice_discrete {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : Submodule ℤ E) (Γ : Submodule ℤ F) [DiscreteTopology Γ]
    (f : E →ₗ[ℝ] F) (hmap : ∀ x ∈ L, f x ∈ Γ) :
    DiscreteTopology (L.map (f.restrictScalars ℤ)) := by
  apply discrete_sublattice (L.map (f.restrictScalars ℤ)) Γ
  rintro _ ⟨x, hx, rfl⟩
  exact hmap x hx

theorem witness_lattice_spans {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : Submodule ℤ E) {witnesses : Set E}
    (hmem : witnesses ⊆ (L : Set E)) (hspan : Submodule.span ℝ witnesses = ⊤) :
    Submodule.span ℝ (L : Set E) = ⊤ := by
  exact top_le_iff.mp (hspan ▸ Submodule.span_mono hmem)

theorem lattice_in_witness_span {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : Submodule ℤ E) (witnesses : Set E) (hmem : witnesses ⊆ (L : Set E)) :
    Submodule.span ℝ
      (L.comap ((Submodule.span ℝ witnesses).subtype.restrictScalars ℤ) :
        Set (Submodule.span ℝ witnesses)) = ⊤ := by
  let W := Submodule.span ℝ witnesses
  let K := L.comap (W.subtype.restrictScalars ℤ)
  apply (Submodule.map_injective_of_injective W.injective_subtype).eq_iff.mp
  rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨x, _, rfl⟩
    exact x.property
  · apply Submodule.span_le.mpr
    intro x hx
    exact Submodule.subset_span
      ⟨⟨x, Submodule.subset_span hx⟩, hmem hx, rfl⟩

end Erdos269Proof

end

/- Inlined local module ThinBody. -/
section



/-! The symmetric thin body used for anchored dense-slice witnesses. -/

namespace Erdos269Proof

open MeasureTheory

noncomputable def thinBody {F G : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (E : Submodule ℝ (WithLp 2 (F × G))) (slope : F →L[ℝ] G) (R δ : ℝ) : Set E :=
  {x | ‖horizontalProjection E x‖ ≤ R ∧
    ‖verticalProjection E x - slope (horizontalProjection E x)‖ ≤ δ}

theorem thinBody_convex {F G : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (E : Submodule ℝ (WithLp 2 (F × G))) (slope : F →L[ℝ] G) (R δ : ℝ) :
    Convex ℝ (thinBody E slope R δ) := by
  have h₁ := (convex_closedBall (0 : F) R).linear_preimage (horizontalProjection E)
  have h₂ := (convex_closedBall (0 : G) δ).linear_preimage
    (verticalProjection E - slope.toLinearMap.comp (horizontalProjection E))
  convert h₁.inter h₂ using 1
  ext x
  simp only [thinBody, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage,
    Metric.mem_closedBall, dist_zero_right, LinearMap.sub_apply, LinearMap.comp_apply,
    ContinuousLinearMap.coe_coe]

theorem thinBody_zero {F G : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (E : Submodule ℝ (WithLp 2 (F × G))) (slope : F →L[ℝ] G)
    {R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 ≤ δ) : (0 : E) ∈ thinBody E slope R δ := by
  simpa only [thinBody, Set.mem_ofPred_eq, map_zero, sub_zero, norm_zero] using And.intro hR hδ

theorem thinBody_symmetric {F G : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (E : Submodule ℝ (WithLp 2 (F × G))) (slope : F →L[ℝ] G) (R δ : ℝ) :
    ∀ x ∈ thinBody E slope R δ, -x ∈ thinBody E slope R δ := by
  intro x hx
  simpa only [thinBody, Set.mem_ofPred_eq, map_neg, neg_sub_neg, norm_neg,
    norm_sub_rev] using hx

theorem thinBody_measurable {F G : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    (E : Submodule ℝ (WithLp 2 (F × G))) [MeasurableSpace E] [BorelSpace E]
    (slope : F →L[ℝ] G) (R δ : ℝ) : MeasurableSet (thinBody E slope R δ) := by
  have h₁ : Continuous (horizontalProjection E) :=
    (horizontalProjection E).continuous_of_finiteDimensional
  have h₂ : Continuous (fun x => verticalProjection E x - slope (horizontalProjection E x)) :=
    (verticalProjection E).continuous_of_finiteDimensional.sub (slope.continuous.comp h₁)
  exact (isClosed_le h₁.norm continuous_const).measurableSet.inter
    (isClosed_le h₂.norm continuous_const).measurableSet

theorem thinBody_bounded {F G : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (E : Submodule ℝ (WithLp 2 (F × G))) (slope : F →L[ℝ] G)
    {R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 ≤ δ) :
    Bornology.IsBounded (thinBody E slope R δ) := by
  apply isBounded_iff_forall_norm_le.mpr
  refine ⟨R + δ + ‖slope‖ * R, ?_⟩
  intro x hx
  have hvertical : ‖verticalProjection E x‖ ≤ δ + ‖slope‖ * R := by
    calc
      ‖verticalProjection E x‖ ≤
          ‖verticalProjection E x - slope (horizontalProjection E x)‖ +
            ‖slope (horizontalProjection E x)‖ := by
        have h := norm_add_le
          (verticalProjection E x - slope (horizontalProjection E x))
          (slope (horizontalProjection E x))
        simpa only [sub_add_cancel] using h
      _ ≤ δ + ‖slope‖ * R := add_le_add hx.2
        ((slope.le_opNorm _).trans (mul_le_mul_of_nonneg_left hx.1 (norm_nonneg _)))
  have heq : (x : WithLp 2 (F × G)) =
      WithLp.toLp 2 (horizontalProjection E x, 0) +
        WithLp.toLp 2 (0, verticalProjection E x) := by
    rw [← WithLp.toLp_add]
    simp only [Prod.mk_add_mk, add_zero, zero_add]
    rfl
  have hnorm : ‖x‖ ≤ ‖horizontalProjection E x‖ + ‖verticalProjection E x‖ := by
    change ‖(x : WithLp 2 (F × G))‖ ≤ _
    rw [heq]
    convert norm_add_le (WithLp.toLp 2 (horizontalProjection E x, (0 : G)))
      (WithLp.toLp 2 ((0 : F), verticalProjection E x)) using 1 <;> simp
  linarith [hx.1]

end Erdos269Proof

end

/- Inlined local module DenseWitnessGraph. -/
section


/-! A dense graph criterion with the symmetric witness body constructed explicitly. -/

namespace Erdos269Proof

open MeasureTheory

theorem exact_graph_of_dense_witness_body {F G ι : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    [MeasurableSpace G] [BorelSpace G] [Fintype ι]
    (E : Submodule ℝ (WithLp 2 (F × G)))
    (L : Submodule ℤ E) (M : Submodule ℤ F)
    [DiscreteTopology L] [IsZLattice ℝ L] [DiscreteTopology M] [IsZLattice ℝ M]
    (embedding : E →ₗᵢ[ℝ] EuclideanSpace ℝ ι)
    (hinteger : ∀ x : L, ∃ v : ι → ℤ,
      embedding (x : E) = WithLp.toLp 2 (fun i => (v i : ℝ)))
    (hmap : ∀ x ∈ L, horizontalProjection E x ∈ M)
    (hsurj : ∀ y ∈ M, ∃ x ∈ L, horizontalProjection E x = y)
    (slope : F →L[ℝ] G) {R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 ≤ δ)
    (hsmall : 4 * δ ≤ 1) (points : Finset L)
    (hbase : ∀ x ∈ points, ‖horizontalProjection E (x : E)‖ ≤ R)
    (hthin : ∀ x ∈ points,
      ‖verticalProjection E (x : E) - slope (horizontalProjection E (x : E))‖ ≤ δ)
    (hspan : Submodule.span ℝ ((fun x : L => (x : E)) '' (points : Set L)) = ⊤)
    (hdense : (2 + Module.finrank ℝ E : ℝ) ^ Module.finrank ℝ E *
      (volume.real (Metric.closedBall (0 : F) R) / ZLattice.covolume M) * (4 * δ) <
        points.card) :
    ∃ P : F →ₗ[ℝ] G, ∀ x : E, verticalProjection E x = P (horizontalProjection E x) := by
  have hpoints : ∀ x ∈ points, (x : E) ∈ thinBody E slope R δ :=
    fun x hx => ⟨hbase x hx, hthin x hx⟩
  have hbodySpan : Submodule.span ℝ (thinBody E slope R δ ∩ (L : Set E)) = ⊤ := by
    apply top_le_iff.mp
    rw [← hspan]
    apply Submodule.span_mono
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨hpoints x hx, x.property⟩
  apply exact_graph_of_dense_thin_slice E L M embedding hinteger hmap hsurj
    (intercept := 0) (δ := δ)
    slope.toLinearMap (thinBody_convex E slope R δ) (thinBody_zero E slope hR hδ)
    (thinBody_symmetric E slope R δ) (thinBody_bounded E slope hR hδ)
    (thinBody_measurable E slope R δ) hbodySpan points hpoints
    Metric.isClosed_closedBall.measurableSet (isCompact_closedBall (0 : F) R).measure_lt_top.ne
  case hsupport =>
    intro x hx
    simpa only [Metric.mem_closedBall, dist_zero_right] using hx.1
  case hδ => exact hδ
  case hδsmall => exact hsmall
  case hthin =>
    intro x hx
    simpa only [ContinuousLinearMap.coe_coe, sub_zero] using hx.2
  case hdense => exact hdense

end Erdos269Proof

end

/- Inlined local module ProjectionIndex. -/
section


/-! Quantitative subgroup index bounds from a dense graph slice. -/

namespace Erdos269Proof

open MeasureTheory

theorem sublattice_covolume_ge {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (M Γ : Submodule ℤ E) [DiscreteTopology M] [IsZLattice ℝ M]
    [DiscreteTopology Γ] [IsZLattice ℝ Γ] (hsub : M ≤ Γ) :
    ZLattice.covolume Γ ≤ ZLattice.covolume M := by
  have hratio := ZLattice.covolume_div_covolume_eq_relIndex' M Γ hsub
  have hD : 0 < M.toAddSubgroup.relIndex Γ.toAddSubgroup := by
    have hpos : (0 : ℝ) < M.toAddSubgroup.relIndex Γ.toAddSubgroup := by
      rw [← hratio]
      exact div_pos (ZLattice.covolume_pos M) (ZLattice.covolume_pos Γ)
    exact_mod_cast hpos
  have hDreal : (1 : ℝ) ≤ M.toAddSubgroup.relIndex Γ.toAddSubgroup := by
    exact_mod_cast hD
  rw [← hratio] at hDreal
  have h := (le_div_iff₀ (ZLattice.covolume_pos Γ)).mp hDreal
  simpa only [one_mul] using h

theorem dense_projection_index_bound {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (M Γ : Submodule ℤ E) [DiscreteTopology M] [IsZLattice ℝ M]
    [DiscreteTopology Γ] [IsZLattice ℝ Γ] (hsub : M ≤ Γ)
    {n V C A : ℝ} (hV : 0 < V) (hC : 0 ≤ C) (hA : 0 < A)
    (hlower : V / (A * ZLattice.covolume Γ) ≤ n)
    (hupper : n ≤ C * V / ZLattice.covolume M) :
    (M.toAddSubgroup.relIndex Γ.toAddSubgroup : ℝ) ≤ C * A := by
  have hM := ZLattice.covolume_pos M
  have hΓ := ZLattice.covolume_pos Γ
  have h := hlower.trans hupper
  have hcross : V * ZLattice.covolume M ≤
      C * V * (A * ZLattice.covolume Γ) :=
    (div_le_div_iff₀ (mul_pos hA hΓ) hM).mp h
  have hbound : ZLattice.covolume M ≤ C * A * ZLattice.covolume Γ := by
    apply (mul_le_mul_iff_left₀ hV).mp
    nlinarith [hcross]
  rw [← ZLattice.covolume_div_covolume_eq_relIndex' M Γ hsub]
  exact (div_le_iff₀ hΓ).mpr hbound

theorem finite_index_clears_lattice_denominator {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (Γ M : Submodule ℤ E) (hsub : M ≤ Γ) (P : E →ₗ[ℝ] F)
    (Λ : Submodule ℤ F) (hP : ∀ x ∈ M, P x ∈ Λ) (x : Γ) :
    ((M.toAddSubgroup.relIndex Γ.toAddSubgroup : ℕ) : ℝ) • P (x : E) ∈ Λ := by
  have hmultiple := M.toAddSubgroup.nsmul_relIndex_mem
    (K := Γ.toAddSubgroup) (g := (x : E)) x.property
  have h := hP _ hmultiple
  simpa only [map_nsmul, Nat.cast_smul_eq_nsmul] using h

end Erdos269Proof

end

/- Inlined local module DenseBaseGraph. -/
section



/-! Derive the projected lattice and density comparison from actual witnesses. -/

namespace Erdos269Proof

open MeasureTheory

theorem dense_witness_graph_of_base_density {F G ι : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    [MeasurableSpace G] [BorelSpace G] [Fintype ι]
    (E : Submodule ℝ (WithLp 2 (F × G)))
    (L : Submodule ℤ E) (Γ : Submodule ℤ F)
    [DiscreteTopology L] [DiscreteTopology Γ] [IsZLattice ℝ Γ]
    (embedding : E →ₗᵢ[ℝ] EuclideanSpace ℝ ι)
    (hinteger : ∀ x : L, ∃ v : ι → ℤ,
      embedding (x : E) = WithLp.toLp 2 (fun i => (v i : ℝ)))
    (hmap : ∀ x ∈ L, horizontalProjection E x ∈ Γ)
    (slope : F →L[ℝ] G) {R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 ≤ δ)
    (hsmall : 4 * δ ≤ 1) (points : Finset L)
    (hbase : ∀ x ∈ points, ‖horizontalProjection E (x : E)‖ ≤ R)
    (hthin : ∀ x ∈ points,
      ‖verticalProjection E (x : E) - slope (horizontalProjection E (x : E))‖ ≤ δ)
    (hspan : Submodule.span ℝ ((fun x : L => (x : E)) '' (points : Set L)) = ⊤)
    (hbaseSpan : Submodule.span ℝ
      ((fun x : L => horizontalProjection E (x : E)) '' (points : Set L)) = ⊤)
    (hdense : (2 + Module.finrank ℝ E : ℝ) ^ Module.finrank ℝ E *
      (volume.real (Metric.closedBall (0 : F) R) / ZLattice.covolume Γ) * (4 * δ) <
        points.card) :
    ∃ P : F →ₗ[ℝ] G, ∀ x : E, verticalProjection E x = P (horizontalProjection E x) := by
  letI : IsZLattice ℝ L := ⟨witness_lattice_spans L
    (by rintro _ ⟨x, _, rfl⟩; exact x.property) hspan⟩
  let f := horizontalProjection E
  let M := L.map (f.restrictScalars ℤ)
  have hsub : M ≤ Γ := by
    rintro _ ⟨x, hx, rfl⟩
    exact hmap x hx
  letI : DiscreteTopology M := projected_lattice_discrete L Γ f hmap
  have hf : Function.Surjective f := by
    apply LinearMap.range_eq_top.mp
    apply top_le_iff.mp
    rw [← hbaseSpan]
    apply Submodule.span_le.mpr
    rintro _ ⟨x, _, rfl⟩
    exact ⟨(x : E), rfl⟩
  letI : IsZLattice ℝ M := ⟨projected_lattice_spans L f hf⟩
  have hdenseM : (2 + Module.finrank ℝ E : ℝ) ^ Module.finrank ℝ E *
      (volume.real (Metric.closedBall (0 : F) R) / ZLattice.covolume M) * (4 * δ) <
        points.card := by
    apply lt_of_le_of_lt _ hdense
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact div_le_div_of_nonneg_left measureReal_nonneg (ZLattice.covolume_pos Γ)
      (sublattice_covolume_ge M Γ hsub)
  apply exact_graph_of_dense_witness_body E L M embedding hinteger
    (fun x hx => ⟨x, hx, rfl⟩)
    (by rintro _ ⟨x, hx, rfl⟩; exact ⟨x, hx, rfl⟩)
    slope hR hδ hsmall points hbase hthin hspan hdenseM

end Erdos269Proof

end

/- Inlined local module IntegerLattice. -/
section


/-! The standard Euclidean integer lattice and its restriction to a witness span. -/

namespace Erdos269Proof

noncomputable abbrev integerEuclideanLattice (ι : Type*) [Fintype ι] :
    Submodule ℤ (EuclideanSpace ℝ ι) :=
  Submodule.span ℤ (Set.range (EuclideanSpace.basisFun ι ℝ).toBasis)

theorem mem_integerEuclideanLattice {ι : Type*} [Fintype ι]
    (x : EuclideanSpace ℝ ι) :
    x ∈ integerEuclideanLattice ι ↔ ∃ z : ι → ℤ,
      x = WithLp.toLp 2 (fun i => (z i : ℝ)) := by
  classical
  constructor
  · intro hx
    have h := ((EuclideanSpace.basisFun ι ℝ).toBasis.mem_span_iff_repr_mem ℤ x).mp hx
    have hcoordinates : ∀ i, ∃ z : ℤ, (z : ℝ) = x i := by
      intro i
      obtain ⟨z, hz⟩ := h i
      exact ⟨z, hz⟩
    choose z hz using hcoordinates
    refine ⟨z, ?_⟩
    ext i
    exact (hz i).symm
  · rintro ⟨z, rfl⟩
    apply ((EuclideanSpace.basisFun ι ℝ).toBasis.mem_span_iff_repr_mem ℤ _).mpr
    intro i
    refine ⟨z i, ?_⟩
    simp only [EuclideanSpace.basisFun_toBasis, PiLp.basisFun_repr]
    rfl

theorem integerEuclideanLattice_discrete (ι : Type*) [Fintype ι] :
    DiscreteTopology (integerEuclideanLattice ι) := by
  unfold integerEuclideanLattice
  infer_instance

theorem integerEuclideanLattice_full (ι : Type*) [Fintype ι] :
    IsZLattice ℝ (integerEuclideanLattice ι) := by
  unfold integerEuclideanLattice
  infer_instance

noncomputable def witnessIntegerLattice {ι : Type*} [Fintype ι]
    (E : Submodule ℝ (EuclideanSpace ℝ ι)) : Submodule ℤ E :=
  (integerEuclideanLattice ι).comap (E.subtype.restrictScalars ℤ)

theorem witnessIntegerLattice_discrete {ι : Type*} [Fintype ι]
    (E : Submodule ℝ (EuclideanSpace ℝ ι)) :
    DiscreteTopology (witnessIntegerLattice E) := by
  exact ZLattice.comap_discreteTopology ℝ (integerEuclideanLattice ι)
    E.subtype.continuous_of_finiteDimensional E.injective_subtype

theorem witnessIntegerLattice_full {ι : Type*} [Fintype ι]
    (witnesses : Set (EuclideanSpace ℝ ι))
    (hinteger : ∀ x ∈ witnesses, ∃ z : ι → ℤ,
      x = WithLp.toLp 2 (fun i => (z i : ℝ))) :
    letI := witnessIntegerLattice_discrete (Submodule.span ℝ witnesses)
    IsZLattice ℝ (witnessIntegerLattice (Submodule.span ℝ witnesses)) := by
  letI := witnessIntegerLattice_discrete (Submodule.span ℝ witnesses)
  constructor
  exact lattice_in_witness_span (integerEuclideanLattice ι) witnesses
    (fun x hx => (mem_integerEuclideanLattice x).mpr (hinteger x hx))

end Erdos269Proof

end

/- Inlined local module EuclideanColumnLattice. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]



/-! Identify a saturated integer column lattice with its intrinsic Euclidean lattice. -/

namespace Erdos269Proof

noncomputable def integerEuclideanCast (m : ℕ) :
    (Fin m → ℤ) →ₗ[ℤ] EuclideanSpace ℝ (Fin m) :=
  ((WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm.toLinearMap.restrictScalars ℤ).comp
    (integerVectorCast (Fin m))

theorem integerEuclideanCast_apply {m : ℕ} (z : Fin m → ℤ) :
    integerEuclideanCast m z = WithLp.toLp 2 (fun i => (z i : ℝ)) := rfl

theorem integerEuclideanCast_injective (m : ℕ) :
    Function.Injective (integerEuclideanCast m) := by
  intro x y h
  funext i
  have hi := congrArg (fun z : EuclideanSpace ℝ (Fin m) => z i) h
  change (x i : ℝ) = (y i : ℝ) at hi
  exact_mod_cast hi

noncomputable def integerColumnSpace {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin m)) :=
  (A.map (Int.castRingHom ℝ)).mulVecLin.range.map
    (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm.toLinearMap

theorem integerColumnSpace_eq_span {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    integerColumnSpace A =
      Submodule.span ℝ (Set.range (fun j => integerEuclideanCast m (A.col j))) := by
  rw [integerColumnSpace, Matrix.range_mulVecLin, Submodule.map_span, ← Set.range_comp]
  rfl

theorem integerColumnSpace_full {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    letI : DiscreteTopology (witnessIntegerLattice (integerColumnSpace A)) :=
      witnessIntegerLattice_discrete (integerColumnSpace A)
    IsZLattice ℝ (witnessIntegerLattice (integerColumnSpace A)) := by
  rw [integerColumnSpace_eq_span]
  apply witnessIntegerLattice_full
  rintro x ⟨j, rfl⟩
  exact ⟨A.col j, rfl⟩

noncomputable def integerColumnLatticeMap {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    integerColumnSaturation A →ₗ[ℤ] witnessIntegerLattice (integerColumnSpace A) where
  toFun z :=
    ⟨⟨integerEuclideanCast m z,
      ⟨integerVectorCast (Fin m) z, z.property, rfl⟩⟩, by
        change integerEuclideanCast m z ∈ integerEuclideanLattice (Fin m)
        exact (mem_integerEuclideanLattice _).mpr ⟨z, rfl⟩⟩
  map_add' x y := by
    apply Subtype.ext
    apply Subtype.ext
    exact map_add (integerEuclideanCast m) (x : Fin m → ℤ) (y : Fin m → ℤ)
  map_smul' c x := by
    apply Subtype.ext
    apply Subtype.ext
    exact map_smul (integerEuclideanCast m) c (x : Fin m → ℤ)

theorem integerColumnLatticeMap_bijective {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℤ) : Function.Bijective (integerColumnLatticeMap A) := by
  constructor
  · intro x y h
    apply Subtype.ext
    apply integerEuclideanCast_injective m
    exact congrArg (fun z : witnessIntegerLattice (integerColumnSpace A) =>
      ((z : integerColumnSpace A) : EuclideanSpace ℝ (Fin m))) h
  · intro y
    have hy : ((y : integerColumnSpace A) : EuclideanSpace ℝ (Fin m)) ∈
        integerEuclideanLattice (Fin m) := y.property
    obtain ⟨z, hz⟩ := (mem_integerEuclideanLattice _).mp hy
    have hspace : integerEuclideanCast m z ∈ integerColumnSpace A := by
      rw [integerEuclideanCast_apply, ← hz]
      exact (y : integerColumnSpace A).property
    obtain ⟨x, hx, hcast⟩ := hspace
    have heq : x = integerVectorCast (Fin m) z :=
      (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm.injective hcast
    have hzmem : z ∈ integerColumnSaturation A := by
      change integerVectorCast (Fin m) z ∈ (A.map (Int.castRingHom ℝ)).mulVecLin.range
      exact heq ▸ hx
    refine ⟨⟨z, hzmem⟩, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    exact hz.symm

noncomputable def integerColumnLatticeEquiv {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℤ) :
    integerColumnSaturation A ≃ₗ[ℤ] witnessIntegerLattice (integerColumnSpace A) :=
  LinearEquiv.ofBijective (integerColumnLatticeMap A) (integerColumnLatticeMap_bijective A)

theorem integerColumnLatticeEquiv_apply {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℤ) (z : integerColumnSaturation A) :
    (((integerColumnLatticeEquiv A z : witnessIntegerLattice (integerColumnSpace A)) :
      integerColumnSpace A) : EuclideanSpace ℝ (Fin m)) = integerEuclideanCast m z := rfl

end Erdos269Proof

end

/- Inlined local module IntegerRealRank. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]


/-! Real rank of an injective integer column family and its saturated lattice. -/

namespace Erdos269Proof

open Matrix

theorem integer_matrix_real_injective {m k : ℕ}
    (A : Matrix (Fin m) (Fin k) ℤ) (hinjective : Function.Injective A.mulVec) :
    Function.Injective (A.map (Int.castRingHom ℝ)).mulVec := by
  have hdet : ((Aᵀ * A).map (Int.castRingHom ℝ)).det ≠ 0 := by
    rw [← integer_matrix_det_cast]
    exact_mod_cast integer_injection_gram_det_ne_zero A hinjective
  have hgram := Matrix.mulVec_injective_of_det_ne_zero hdet
  intro x y hxy
  apply hgram
  have h := congrArg (fun z => (A.map (Int.castRingHom ℝ))ᵀ *ᵥ z) hxy
  have htranspose : Aᵀ.map (Int.castRingHom ℝ) = (A.map (Int.castRingHom ℝ))ᵀ := rfl
  simpa only [Matrix.map_mul, htranspose, ← Matrix.mulVec_mulVec] using h

theorem integerColumnSpace_finrank {m k : ℕ}
    (A : Matrix (Fin m) (Fin k) ℤ) (hinjective : Function.Injective A.mulVec) :
    Module.finrank ℝ (integerColumnSpace A) = k := by
  unfold integerColumnSpace
  rw [LinearEquiv.finrank_map_eq]
  simpa using LinearMap.finrank_range_of_inj (f := (A.map (Int.castRingHom ℝ)).mulVecLin)
    (integer_matrix_real_injective A hinjective)

theorem integerColumnSaturation_basis_card {m k d : ℕ}
    (A : Matrix (Fin m) (Fin k) ℤ) (hinjective : Function.Injective A.mulVec)
    (basis : Module.Basis (Fin d) ℤ (integerColumnSaturation A)) : d = k := by
  let b := basis.map (integerColumnLatticeEquiv A)
  have hdimension : Module.finrank ℝ (integerColumnSpace A) = d := by
    simpa using Module.finrank_eq_card_basis
      (b.ofZLatticeBasis ℝ (witnessIntegerLattice (integerColumnSpace A)))
  exact hdimension.symm.trans (integerColumnSpace_finrank A hinjective)

end Erdos269Proof

end

/- Inlined local module IntegerWitnessSelection. -/
section


/-! A bounded number of actual witnesses determines their entire real span. -/

namespace Erdos269Proof

theorem bounded_integer_witness_columns {m : ℕ} (witnesses : Set (Fin m → ℤ))
    {B : ℝ} (hbound : ∀ z ∈ witnesses, ∀ i, |(z i : ℝ)| ≤ B) :
    ∃ n ≤ m, ∃ A : Matrix (Fin m) (Fin n) ℤ,
      (∀ j, A.col j ∈ witnesses) ∧
      (∀ i j, |(A i j : ℝ)| ≤ B) ∧
      LinearIndependent ℝ (A.map (Int.castRingHom ℝ)).col ∧
      (A.map (Int.castRingHom ℝ)).mulVecLin.range =
        Submodule.span ℝ (integerVectorCast (Fin m) '' witnesses) := by
  classical
  let v : witnesses → (Fin m → ℝ) := fun z => integerVectorCast (Fin m) z
  obtain ⟨κ, a, _, hspan, hli⟩ := exists_linearIndependent' ℝ v
  let : Finite κ := hli.finite
  let : Fintype κ := Fintype.ofFinite κ
  let n := Fintype.card κ
  let e : Fin n ≃ κ := (Fintype.equivFin κ).symm
  let w : Fin n → (Fin m → ℤ) := fun j => a (e j)
  let A : Matrix (Fin m) (Fin n) ℤ := fun i j => w j i
  have hcolumn : (A.map (Int.castRingHom ℝ)).col = v ∘ a ∘ e := rfl
  have hindependent : LinearIndependent ℝ (A.map (Int.castRingHom ℝ)).col := by
    rw [hcolumn]
    exact hli.comp e e.injective
  have hn : n ≤ m := by
    simpa using hindependent.fintype_card_le_finrank
  refine ⟨n, hn, A, ?_, ?_, hindependent, ?_⟩
  · intro j
    exact (a (e j)).property
  · intro i j
    exact hbound (w j) (a (e j)).property i
  · rw [Matrix.range_mulVecLin, hcolumn]
    have hrange : Set.range (v ∘ a ∘ e) = Set.range (v ∘ a) := by
      ext x
      constructor
      · rintro ⟨j, rfl⟩
        exact ⟨e j, rfl⟩
      · rintro ⟨j, rfl⟩
        obtain ⟨i, rfl⟩ := e.surjective j
        exact ⟨i, rfl⟩
    rw [hrange, hspan]
    congr 1
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨z, z.property, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z, hz⟩, rfl⟩

end Erdos269Proof

end

/- Inlined local module BoundedWitnessLattice. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! Bounded intrinsic lattice bases for the span of an arbitrary bounded witness family. -/

namespace Erdos269Proof

theorem bounded_integer_column_lattice_basis {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℤ) {B : ℝ} (hB : 0 ≤ B)
    (hA : ∀ i j, |(A i j : ℝ)| ≤ B) :
    ∃ r ≤ m, ∃ q ≤ m, ∃ d ≤ m,
      ∃ basis : Module.Basis (Fin d) ℤ (witnessIntegerLattice (integerColumnSpace A)),
      Module.finrank ℝ (integerColumnSpace A) = d ∧
      ∀ i j, |(((basis i : integerColumnSpace A) : EuclideanSpace ℝ (Fin m)) j)| ≤
        (saturatedColumnBasisBound m n r q B : ℝ) := by
  obtain ⟨r, hr, q, hq, d, basis, hdimension, hbound⟩ :=
    bounded_integer_column_saturation A hB hA
  let b := basis.map (integerColumnLatticeEquiv A)
  have hrank : Module.finrank ℝ (integerColumnSpace A) = d := by
    simpa using Module.finrank_eq_card_basis
      (b.ofZLatticeBasis ℝ (witnessIntegerLattice (integerColumnSpace A)))
  refine ⟨r, hr, q, hq, d, by omega, b, hrank, ?_⟩
  intro i j
  have h := hbound i j
  have hreal : |((basis i : Fin m → ℤ) j : ℝ)| ≤
      (saturatedColumnBasisBound m n r q B : ℝ) := by exact_mod_cast h
  exact hreal

noncomputable def integerWitnessSpace {m : ℕ} (witnesses : Set (Fin m → ℤ)) :
    Submodule ℝ (EuclideanSpace ℝ (Fin m)) :=
  Submodule.span ℝ (integerEuclideanCast m '' witnesses)

theorem integerWitnessSpace_full {m : ℕ} (witnesses : Set (Fin m → ℤ)) :
    IsZLattice ℝ (witnessIntegerLattice (integerWitnessSpace witnesses)) := by
  apply witnessIntegerLattice_full
  rintro x ⟨z, _, rfl⟩
  exact ⟨z, rfl⟩

noncomputable def witnessLatticeBasisBound (m : ℕ) (B : ℝ) : ℤ :=
  (Finset.univ : Finset (Fin (m + 1) × Fin (m + 1) × Fin (m + 1))).sup'
    Finset.univ_nonempty (fun t => saturatedColumnBasisBound m t.1 t.2.1 t.2.2 B)

theorem saturatedColumnBasisBound_le_witnessLatticeBasisBound
    (m n r q : ℕ) (hn : n ≤ m) (hr : r ≤ m) (hq : q ≤ m) (B : ℝ) :
    saturatedColumnBasisBound m n r q B ≤ witnessLatticeBasisBound m B := by
  let t : Fin (m + 1) × Fin (m + 1) × Fin (m + 1) :=
    (⟨n, by omega⟩, ⟨r, by omega⟩, ⟨q, by omega⟩)
  exact Finset.le_sup'
    (fun t : Fin (m + 1) × Fin (m + 1) × Fin (m + 1) =>
      saturatedColumnBasisBound m t.1 t.2.1 t.2.2 B) (Finset.mem_univ t)

theorem bounded_integer_witness_lattice_basis {m : ℕ}
    (witnesses : Set (Fin m → ℤ)) {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ z ∈ witnesses, ∀ i, |(z i : ℝ)| ≤ B) :
    ∃ d ≤ m,
      ∃ basis : Module.Basis (Fin d) ℤ (witnessIntegerLattice (integerWitnessSpace witnesses)),
      Module.finrank ℝ (integerWitnessSpace witnesses) = d ∧
      ∀ i j, |(((basis i : integerWitnessSpace witnesses) :
        EuclideanSpace ℝ (Fin m)) j)| ≤ (witnessLatticeBasisBound m B : ℝ) := by
  obtain ⟨n, hn, A, _, hA, _, hspan⟩ := bounded_integer_witness_columns witnesses hbound
  have hspace : integerColumnSpace A = integerWitnessSpace witnesses := by
    rw [integerColumnSpace, hspan, Submodule.map_span, Set.image_image]
    rfl
  obtain ⟨r, hr, q, hq, d, hd, basis, hdimension, hbasis⟩ :=
    bounded_integer_column_lattice_basis A hB hA
  have hheight : (saturatedColumnBasisBound m n r q B : ℝ) ≤
      (witnessLatticeBasisBound m B : ℝ) := by
    exact_mod_cast saturatedColumnBasisBound_le_witnessLatticeBasisBound m n r q hn hr hq B
  let statement (E : Submodule ℝ (EuclideanSpace ℝ (Fin m))) : Prop :=
    ∃ d ≤ m, ∃ basis : Module.Basis (Fin d) ℤ (witnessIntegerLattice E),
      Module.finrank ℝ E = d ∧
      ∀ i j, |(((basis i : E) : EuclideanSpace ℝ (Fin m)) j)| ≤
        (witnessLatticeBasisBound m B : ℝ)
  have hresult : statement (integerColumnSpace A) :=
    ⟨d, hd, basis, hdimension, fun i j => (hbasis i j).trans hheight⟩
  exact Eq.mp (congrArg statement hspace) hresult

end Erdos269Proof

end
