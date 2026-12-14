import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.MAYEisensteinField

-- Apache-2.0. Adapted for the ternary theorem in discriminant -23.
-- Based on sudaoer, goldbach-proofs, Maynard2020IncompleteNormFormsAsymptotic4k,
-- revision f4ef75465d2f098184841c6659f81293635ed421.

namespace MaynardLattice

open MaynardPureNorm

def coefficients {n : ℕ} {R : Type*} [Zero R] (d : Fin n → R) (t : ℕ) : R :=
  if h : t < n then d ⟨t,h⟩ else 0

def mulMatrix {n : ℕ} {R : Type*} [CommRing R] (θ : R) (d : Fin n → R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of (fun r s : Fin n => if s.val ≤ r.val then coefficients d (r.val-s.val)
    else θ * coefficients d (n+r.val-s.val))

theorem matrix_det_ne_zero_rat {n θ : ℕ} (hn : 0 < n)
    (hθ : ∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬ p ^ 2 ∣ θ) {d : Fin n → ℚ} (hd : d ≠ 0) :
    (mulMatrix (θ : ℚ) d).det ≠ 0 := by
  let : Fact (Irreducible (purePolynomial n (θ : ℚ))) := ⟨pure_irreducible_rat hn hθ⟩
  have he : element n (θ : ℚ) (coefficients d) = (basis hn (θ : ℚ)).equivFun.symm d := by
    rw [Module.Basis.equivFun_symm_apply]
    unfold element
    apply Finset.sum_congr rfl
    intro i _
    simp [coefficients, basis_apply]
  change (Matrix.of _).det ≠ 0
  rw [det_eq_norm hn (θ : ℚ) (coefficients d)]
  apply (Algebra.norm_ne_zero_iff_of_basis (basis hn (θ : ℚ))).mpr
  rw [he]
  exact fun h => hd ((basis hn (θ : ℚ)).equivFun.symm.injective (h.trans (map_zero _).symm))

theorem cast_matrix_det {n θ : ℕ} (d : Fin n → ℤ) :
    ((mulMatrix (θ : ℤ) d).det : ℚ) = (mulMatrix (θ : ℚ) (fun i => (d i : ℚ))).det := by
  rw [Int.cast_det]
  apply congrArg Matrix.det
  ext r s
  simp only [Matrix.map_apply, mulMatrix, Matrix.of_apply, coefficients]
  split <;> split <;> simp

theorem integer_matrix_nonsingular {n θ : ℕ} (hn : 0 < n)
    (hθ : ∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬ p ^ 2 ∣ θ) {d : Fin n → ℤ} (hd : d ≠ 0) :
    (mulMatrix (θ : ℤ) d).det ≠ 0 ∧ IsUnit (mulMatrix (θ : ℚ) (fun i => (d i : ℚ))) := by
  have hq : (fun i => (d i : ℚ)) ≠ (0 : Fin n → ℚ) := by
    intro h
    apply hd
    funext i
    have h' : (d i : ℚ) = 0 := congrFun h i
    change d i = 0
    exact_mod_cast h'
  have hdet := matrix_det_ne_zero_rat (θ := θ) hn hθ hq
  refine ⟨fun hz => hdet ?_, (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)⟩
  rw [← cast_matrix_det, hz, Int.cast_zero]

def tailIndex {n k : ℕ} (hkn : k ≤ n) (j : Fin k) : Fin n := ⟨n - k + j.val, by omega⟩

def tailMap {R : Type*} [CommRing R] {n k : ℕ} (hkn : k ≤ n) (A : Matrix (Fin n) (Fin n) R) :
    (Fin n → R) →ₗ[R] (Fin k → R) :=
  LinearMap.pi fun j => (LinearMap.proj (tailIndex hkn j)).comp A.mulVecLin

theorem mem_kernel_iff {R : Type*} [CommRing R] {n k : ℕ} (hkn : k ≤ n)
    (A : Matrix (Fin n) (Fin n) R) (v : Fin n → R) :
    v ∈ (tailMap hkn A).ker ↔ ∀ j : Fin k, A.mulVec v (tailIndex hkn j) = 0 := by
  rw [LinearMap.mem_ker, funext_iff]
  rfl

private def tailVector {R : Type*} [Zero R] {n k : ℕ} (_hkn : k ≤ n) (y : Fin k → R) :
    Fin n → R := fun i => if h : i.val - (n - k) < k then
      if n - k ≤ i.val then y ⟨i.val - (n - k), h⟩ else 0 else 0

private theorem tailVector_at {R : Type*} [Zero R] {n k : ℕ} (hkn : k ≤ n) (y : Fin k → R)
    (j : Fin k) : tailVector hkn y (tailIndex hkn j) = y j := by
  simp [tailIndex, tailVector, j.isLt]

theorem tailMap_surjective {K : Type*} [Field K] {n k : ℕ} (hkn : k ≤ n)
    (A : Matrix (Fin n) (Fin n) K) (hA : IsUnit A) : Function.Surjective (tailMap hkn A) := by
  intro y
  obtain ⟨v, hv⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hA (tailVector hkn y)
  refine ⟨v, funext fun j => ?_⟩
  change A.mulVec v (tailIndex hkn j) = _
  rw [hv, tailVector_at]

private theorem range_contains_multiple {R : Type*} [CommRing R] {n k : ℕ} (hkn : k ≤ n)
    (A : Matrix (Fin n) (Fin n) R) (y : Fin k → R) :
    A.det • y ∈ (tailMap hkn A).range := by
  refine ⟨A.adjugate.mulVec (tailVector hkn y), funext fun j => ?_⟩
  change A.mulVec (A.adjugate.mulVec (tailVector hkn y)) (tailIndex hkn j) = _
  rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec,
    Pi.smul_apply, tailVector_at]
  rfl

theorem kernel_finrank {R : Type*} [CommRing R] [IsDomain R] {n k : ℕ} (hkn : k ≤ n)
    (A : Matrix (Fin n) (Fin n) R) (hdet : A.det ≠ 0) :
    Module.finrank R (tailMap hkn A).ker = n - k := by
  let T := tailMap hkn A
  let f : (Fin k → R) →ₗ[R] T.range :=
    (A.det • LinearMap.id : (Fin k → R) →ₗ[R] (Fin k → R)).codRestrict _ (range_contains_multiple hkn A)
  have hi : Function.Injective f := by
    intro x y he
    funext i
    apply mul_left_cancel₀ hdet
    exact congrArg (fun w : T.range => w.val i) he
  have hlow := LinearMap.finrank_le_finrank_of_injective hi
  have hupp := T.range.finrank_le
  have hadd := T.finrank_range_add_finrank_ker
  simp only [Module.finrank_pi, Fintype.card_fin] at hlow hupp hadd
  change Module.finrank R T.ker = n - k
  omega

theorem rank_integer_and_rational {n k θ : ℕ} (hn : 0 < n) (hkn : k ≤ n)
    (hθ : ∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬ p ^ 2 ∣ θ) {d : Fin n → ℤ} (hd : d ≠ 0) :
    Module.finrank ℤ (tailMap hkn (mulMatrix (θ : ℤ) d)).ker = n-k ∧
    Module.finrank ℚ (tailMap hkn (mulMatrix (θ : ℚ) (fun i => (d i : ℚ)))).ker = n-k := by
  obtain ⟨hz,hq⟩ := integer_matrix_nonsingular hn hθ hd
  exact ⟨kernel_finrank hkn _ hz, kernel_finrank hkn _ ((Matrix.isUnit_iff_isUnit_det _).mp hq).ne_zero⟩

noncomputable def integerKernelBasis {n k θ : ℕ} (hn : 0 < n) (hkn : k ≤ n)
    (hθ : ∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬ p ^ 2 ∣ θ) {d : Fin n → ℤ} (hd : d ≠ 0) :
    Module.Basis (Fin (n-k)) ℤ (tailMap hkn (mulMatrix (θ : ℤ) d)).ker :=
  Module.finBasisOfFinrankEq ℤ _ (rank_integer_and_rational hn hkn hθ hd).1

theorem independent_integer_vectors {n k θ : ℕ} (hn : 0 < n) (hkn : k ≤ n)
    (hθ : ∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬ p ^ 2 ∣ θ) {d : Fin n → ℤ} (hd : d ≠ 0) :
    ∃ v : Fin (n-k) → (Fin n → ℤ), LinearIndependent ℤ v ∧
      ∀ i, ∀ j : Fin k, (mulMatrix (θ : ℤ) d).mulVec (v i) (tailIndex hkn j) = 0 := by
  let K := (tailMap hkn (mulMatrix (θ : ℤ) d)).ker
  let b := integerKernelBasis hn hkn hθ hd
  refine ⟨fun i => (b i).val, b.linearIndependent.map' K.subtype K.ker_subtype, ?_⟩
  intro i j
  exact (mem_kernel_iff hkn _ _).mp (b i).property j

end MaynardLattice

namespace MaynardEuclideanLattice

open Module MeasureTheory

noncomputable section

theorem covolume_sqrt_gram {E ι : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] (b : Basis ι ℤ L) :
    ZLattice.covolume L volume = Real.sqrt (Matrix.gram ℝ (fun i => (b i : E))).det := by
  let v : ι → E := fun i => (b i : E)
  let e : OrthonormalBasis ι ℝ E := (stdOrthonormalBasis ℝ E).reindex
    (Fintype.equivFinOfCardEq (Module.finrank_eq_card_basis (b.ofZLatticeBasis ℝ L)).symm).symm
  have hvol : volume.real (ZSpan.fundamentalDomain e.toBasis) = 1 := by
    rw [Measure.real, measure_congr (ZSpan.fundamentalDomain_ae_parallelepiped e.toBasis volume),
      OrthonormalBasis.coe_toBasis, OrthonormalBasis.volume_parallelepiped, ENNReal.toReal_one]
  have hmat : e.toBasis.toMatrix v = Matrix.of (fun i j => e.repr (v j) i) := by
    ext i j
    simp only [Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply, Matrix.of_apply]
  calc
    _ = |(e.toBasis.toMatrix v).det| := by
      rw [ZLattice.covolume_eq_det_mul_measureReal L volume b e.toBasis, hvol, mul_one, Basis.det_apply]
      rfl
    _ = Real.sqrt (Matrix.gram ℝ v).det := by
      rw [hmat, Matrix.gram_eq_conjTranspose_mul e, Matrix.det_mul, Matrix.det_conjTranspose,
        star_trivial, ← sq, Real.sqrt_sq_eq_abs]

def latticeInSpan {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : ι → E) (hv : LinearIndependent ℝ v) : Submodule ℤ (Submodule.span ℝ (Set.range v)) :=
  Submodule.span ℤ (Set.range (Basis.span hv))

theorem covolume_in_span {E ι : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (v : ι → E) (hv : LinearIndependent ℝ v) :
    ZLattice.covolume (latticeInSpan v hv) volume = Real.sqrt (Matrix.gram ℝ v).det := by
  let b := Basis.span hv
  change ZLattice.covolume (Submodule.span ℤ (Set.range b)) volume = _
  rw [covolume_sqrt_gram _ (b.restrictScalars ℤ)]
  congr 2
  ext i j
  simp only [Matrix.gram_apply, Basis.restrictScalars_apply, Submodule.coe_inner,
    b, Basis.coe_span_apply]

def intColumn {ν ι : Type*} [Fintype ν] (K : Matrix ν ι ℤ) (j : ι) : EuclideanSpace ℝ ν :=
  WithLp.toLp 2 (fun i => (K i j : ℝ))

theorem intColumn_gram {ν ι : Type*} [Fintype ν] (K : Matrix ν ι ℤ) :
    Matrix.gram ℝ (intColumn K) = (K.transpose * K).map (fun a => (a : ℝ)) := by
  ext i j
  simp [Matrix.gram_apply, intColumn, PiLp.inner_apply, Matrix.mul_apply, mul_comm]

theorem matrix_covolume_in_span {ν ι : Type*} [Fintype ν] [Fintype ι] [DecidableEq ι]
    (K : Matrix ν ι ℤ) (hK : LinearIndependent ℝ (intColumn K)) :
    ZLattice.covolume (latticeInSpan (intColumn K) hK) volume =
      Real.sqrt (((K.transpose * K).det : ℤ) : ℝ) := by
  rw [covolume_in_span, intColumn_gram, ← Int.cast_det]

theorem intColumn_linearIndependent {ν ι : Type*} [Fintype ν] (K : Matrix ν ι ℤ)
    (hK : LinearIndependent ℤ K.col) : LinearIndependent ℝ (intColumn K) := by
  have hc : LinearIndependent ℝ (fun j => algebraMap ℤ ℝ ∘ K.col j) :=
    linearIndependent_algebraMap_comp_iff.mpr hK
  let e := (WithLp.linearEquiv 2 ℝ (ν → ℝ)).symm
  exact hc.map' e.toLinearMap (LinearMap.ker_eq_bot.mpr e.injective)

theorem integer_basis_covolume {ν ι : Type*} [Fintype ν] [Fintype ι] [DecidableEq ι]
    (K : Matrix ν ι ℤ) (hK : LinearIndependent ℤ K.col) :
    ZLattice.covolume (latticeInSpan (intColumn K) (intColumn_linearIndependent K hK)) volume =
      Real.sqrt (((K.transpose * K).det : ℤ) : ℝ) :=
  matrix_covolume_in_span K (intColumn_linearIndependent K hK)

end
end MaynardEuclideanLattice

namespace MaynardLattice

open Matrix Module

section Blocks

variable {ι κ η : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype η] [DecidableEq η]

omit [DecidableEq η] in
private theorem block_gram_identity (e : ι ⊕ κ ≃ η) (K : Matrix ι η ℤ)
    (U : Matrix κ η ℤ) (C : Matrix η κ ℤ) (hUK : U * K.transpose = 0)
    (hB : IsUnit (((Matrix.fromCols K.transpose C).submatrix e id).det)) :
    (K * K.transpose).det * (U * U.transpose).det =
      (K * K.transpose).det ^ 2 * (U * C).det ^ 2 := by
  classical
  let B := (Matrix.fromCols K.transpose C).submatrix e id
  let H := (Matrix.fromRows K U).submatrix id e
  have hKU : K * U.transpose = 0 := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] using
      congrArg Matrix.transpose hUK
  have hHB : (H * B).det = (K * K.transpose).det * (U * C).det := by
    dsimp only [H,B]
    rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id, Matrix.fromRows_mul_fromCols,
      hUK, Matrix.det_fromBlocks_zero₂₁]
  have hHH : (H * H.transpose).det = (K * K.transpose).det * (U * U.transpose).det := by
    change ((Matrix.fromRows K U).submatrix id e * (Matrix.fromRows K U).transpose.submatrix e id).det = _
    rw [Matrix.submatrix_mul_transpose_submatrix, Matrix.transpose_fromRows,
      Matrix.fromRows_mul_fromCols, hKU, hUK, Matrix.det_fromBlocks_zero₂₁]
  have hBsq : B.det ^ 2 = 1 := by
    rcases Int.isUnit_iff.mp hB with h | h <;> change B.det = _ at h <;> rw [h] <;> norm_num
  rw [Matrix.det_mul] at hHB
  rw [Matrix.det_mul, Matrix.det_transpose] at hHH
  calc
    _ = H.det ^ 2 := by linarith only [hHH]
    _ = (H.det * B.det) ^ 2 := by rw [mul_pow, hBsq, mul_one]
    _ = _ := by rw [hHB, mul_pow]

omit [Fintype κ] [DecidableEq κ] [Fintype η] [DecidableEq η] in
private theorem split_coordinates
    (T : (η → ℤ) →ₗ[ℤ] (κ → ℤ)) (s : T.range →ₗ[ℤ] (η → ℤ))
    (hs : T.rangeRestrict.comp s = LinearMap.id) :
    Function.Bijective (T.ker.subtype.coprod s) := by
  have hr (r : T.range) : T.rangeRestrict (s r) = r := LinearMap.congr_fun hs r
  have hx (x : T.ker) : T.rangeRestrict x.val = 0 := Subtype.ext x.property
  constructor
  · rintro ⟨x,r⟩ ⟨y,t⟩ h
    change x.val + s r = y.val + s t at h
    have ht := congrArg T.rangeRestrict h
    rw [map_add, map_add, hx, hx, hr, hr, zero_add, zero_add] at ht
    subst t
    exact Prod.ext (Subtype.ext (add_right_cancel h)) rfl
  · intro v
    let r := T.rangeRestrict v
    have hmem : v - s r ∈ T.ker := by
      apply LinearMap.mem_ker.mpr
      rw [map_sub]
      exact sub_eq_zero.mpr (congrArg Subtype.val (hr r)).symm
    exact ⟨(⟨v - s r, hmem⟩, r), sub_add_cancel ..⟩

omit [DecidableEq η] in
private theorem completion_isUnit (e : ι ⊕ κ ≃ η) (T : (η → ℤ) →ₗ[ℤ] (κ → ℤ))
    (bK : Module.Basis ι ℤ T.ker) (bV : Module.Basis κ ℤ T.range)
    (s : T.range →ₗ[ℤ] (η → ℤ)) (hs : T.rangeRestrict.comp s = LinearMap.id) :
    let K : Matrix ι η ℤ := fun i j => (bK i).val j
    let C : Matrix η κ ℤ := fun j i => s (bV i) j
    IsUnit (((Matrix.fromCols K.transpose C).submatrix e id).det) := by
  classical
  intro K C
  let f := LinearEquiv.ofBijective (T.ker.subtype.coprod s) (split_coordinates T s hs)
  let b := (bK.prod bV).map f
  let b₀ := (Pi.basisFun ℤ η).reindex e.symm
  have hu := b₀.isUnit_det b
  rw [Module.Basis.det_apply] at hu
  have heq : b₀.toMatrix b = (Matrix.fromCols K.transpose C).submatrix e id := by
    ext i j
    change b₀.repr (b j) i = _
    have hrepr (v : η → ℤ) : b₀.repr v i = v (e i) := by
      simp [b₀, Module.Basis.repr_reindex, Pi.basisFun_repr]
    rw [hrepr]
    cases j with
    | inl j =>
      change f ((bK.prod bV) (Sum.inl j)) (e i) = (bK j).val (e i)
      simp [f, Module.Basis.prod_apply]
    | inr j =>
      change f ((bK.prod bV) (Sum.inr j)) (e i) = s (bV j) (e i)
      simp [f, Module.Basis.prod_apply]
  rwa [heq] at hu

omit [DecidableEq η] in
theorem kernel_gram_relation (e : ι ⊕ κ ≃ η) (U : Matrix κ η ℤ)
    (bK : Module.Basis ι ℤ U.mulVecLin.ker) (bV : Module.Basis κ ℤ U.mulVecLin.range) :
    let K : Matrix ι η ℤ := fun i j => (bK i).val j
    let V : Matrix κ κ ℤ := fun i j => (bV j).val i
    V.det ≠ 0 ∧ (K * K.transpose).det * (U * U.transpose).det =
      (K * K.transpose).det ^ 2 * V.det ^ 2 := by
  classical
  intro K V
  let T := U.mulVecLin
  obtain ⟨s, hs⟩ := T.rangeRestrict.exists_rightInverse_of_surjective T.range_rangeRestrict
  let C : Matrix η κ ℤ := fun j i => s (bV i) j
  have hUK : U * K.transpose = 0 := by
    ext i j
    exact congrFun ((bK j).property : U.mulVec (bK j).val = 0) i
  have hV : U * C = V := by
    ext i j
    have he := congrArg Subtype.val (show T.rangeRestrict (s (bV j)) = bV j from LinearMap.congr_fun hs _)
    exact congrFun he i
  have hvind : LinearIndependent ℤ V.col := bV.linearIndependent.map' T.range.subtype T.range.ker_subtype
  refine ⟨Matrix.nonsingular_iff_det_ne_zero.mp (.of_linearIndependent_col hvind), ?_⟩
  simpa only [hV] using block_gram_identity e K U C hUK (completion_isUnit e T bK bV s hs)

end Blocks

end MaynardLattice

namespace MaynardLattice

open Matrix Module MaynardEuclideanLattice MeasureTheory

section Kernel

variable {ι κ η : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype η] [DecidableEq η]

noncomputable def kernelColumns (U : Matrix κ η ℤ) (bK : Module.Basis ι ℤ U.mulVecLin.ker) : Matrix η ι ℤ :=
  fun j i => (bK i).val j

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [DecidableEq η] in
theorem independent_kernelColumns (U : Matrix κ η ℤ) (bK : Module.Basis ι ℤ U.mulVecLin.ker) :
    LinearIndependent ℤ (kernelColumns U bK).col :=
  bK.linearIndependent.map' U.mulVecLin.ker.subtype U.mulVecLin.ker.ker_subtype

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [DecidableEq η] in
theorem span_kernelColumns (U : Matrix κ η ℤ) (bK : Module.Basis ι ℤ U.mulVecLin.ker) :
    Submodule.span ℤ (Set.range (kernelColumns U bK).col) = U.mulVecLin.ker := by
  change Submodule.span ℤ (Set.range (U.mulVecLin.ker.subtype ∘ bK)) = _
  rw [Set.range_comp, Submodule.span_image, bK.span_eq, Submodule.map_top, Submodule.range_subtype]

noncomputable def kernelCovolume (U : Matrix κ η ℤ) (bK : Module.Basis ι ℤ U.mulVecLin.ker) : ℝ :=
  ZLattice.covolume (latticeInSpan (intColumn (kernelColumns U bK))
    (intColumn_linearIndependent _ (independent_kernelColumns U bK))) volume

omit [Fintype κ] [DecidableEq κ] [DecidableEq η] in
theorem kernelCovolume_eq_sqrt_gram (U : Matrix κ η ℤ) (bK : Module.Basis ι ℤ U.mulVecLin.ker) :
    let W := kernelColumns U bK
    kernelCovolume U bK = Real.sqrt (((W.transpose * W).det : ℤ) : ℝ) :=
  integer_basis_covolume _ (independent_kernelColumns U bK)

omit [DecidableEq η] in
theorem kernel_gram_exact (e : ι ⊕ κ ≃ η) (U : Matrix κ η ℤ)
    (bK : Module.Basis ι ℤ U.mulVecLin.ker) (bV : Module.Basis κ ℤ U.mulVecLin.range) :
    let W := kernelColumns U bK
    let V : Matrix κ κ ℤ := fun i j => (bV j).val i
    V.det ≠ 0 ∧ 0 < (W.transpose * W).det ∧
      (U * U.transpose).det = (W.transpose * W).det * V.det ^ 2 := by
  classical
  intro W V
  obtain ⟨hv, hmul⟩ := kernel_gram_relation e U bK bV
  have hi := intColumn_linearIndependent W (independent_kernelColumns U bK)
  have hG := (Matrix.posDef_gram_iff_linearIndependent (𝕜 := ℝ)).mpr hi
  have hdet := hG.det_pos
  rw [intColumn_gram, ← Int.cast_det] at hdet
  have hg : 0 < (W.transpose * W).det := by exact_mod_cast hdet
  refine ⟨hv, hg, mul_left_cancel₀ hg.ne' ?_⟩
  calc _ = (W.transpose * W).det ^ 2 * V.det ^ 2 := hmul
       _ = _ := by ring

omit [DecidableEq η] in
theorem kernelCovolume_le (e : ι ⊕ κ ≃ η) (U : Matrix κ η ℤ)
    (bK : Module.Basis ι ℤ U.mulVecLin.ker) (bV : Module.Basis κ ℤ U.mulVecLin.range) :
    kernelCovolume U bK ≤ Real.sqrt (((U * U.transpose).det : ℤ) : ℝ) := by
  classical
  let W := kernelColumns U bK
  let V : Matrix κ κ ℤ := fun i j => (bV j).val i
  obtain ⟨hv, hg, hdet⟩ := kernel_gram_exact e U bK bV
  rw [kernelCovolume_eq_sqrt_gram, hdet]
  apply Real.sqrt_le_sqrt
  exact_mod_cast le_mul_of_one_le_right hg.le (by
    change 1 ≤ V.det ^ 2
    have hp : 0 < V.det ^ 2 := sq_pos_of_ne_zero hv
    omega)

omit [DecidableEq η] in
theorem kernelCovolume_factor (e : ι ⊕ κ ≃ η) (U : Matrix κ η ℤ)
    (bK : Module.Basis ι ℤ U.mulVecLin.ker) (bV : Module.Basis κ ℤ U.mulVecLin.range) :
    let V : Matrix κ κ ℤ := fun i j => (bV j).val i
    Real.sqrt (((U * U.transpose).det : ℤ) : ℝ) = kernelCovolume U bK * |(V.det : ℝ)| := by
  intro V
  obtain ⟨_, hg, hdet⟩ := kernel_gram_exact e U bK bV
  rw [kernelCovolume_eq_sqrt_gram, hdet, Int.cast_mul, Int.cast_pow,
    Real.sqrt_mul (by exact_mod_cast hg.le), Real.sqrt_sq_eq_abs]

omit [DecidableEq η] in
theorem kernelCovolume_eq_iff (e : ι ⊕ κ ≃ η) (U : Matrix κ η ℤ)
    (bK : Module.Basis ι ℤ U.mulVecLin.ker) (bV : Module.Basis κ ℤ U.mulVecLin.range) :
    let V : Matrix κ κ ℤ := fun i j => (bV j).val i
    kernelCovolume U bK = Real.sqrt (((U * U.transpose).det : ℤ) : ℝ) ↔ IsUnit V.det := by
  intro V
  have hg := (kernel_gram_exact e U bK bV).2.1
  have hpos : 0 < kernelCovolume U bK := by
    rw [kernelCovolume_eq_sqrt_gram]
    exact Real.sqrt_pos.mpr (by exact_mod_cast hg)
  rw [kernelCovolume_factor e U bK bV]
  change _ = _ * |(V.det : ℝ)| ↔ IsUnit V.det
  constructor
  · intro h
    have hone : |(V.det : ℝ)| = 1 := mul_left_cancel₀ hpos.ne' (h.symm.trans (mul_one _).symm)
    apply Int.isUnit_iff_abs_eq.mpr
    exact_mod_cast hone
  · intro h
    have hone : |(V.det : ℝ)| = 1 := by exact_mod_cast Int.isUnit_iff_abs_eq.mp h
    rw [hone, mul_one]

end Kernel

end MaynardLattice

namespace MaynardLattice

open Finset Matrix

private lemma det_abs_entry_bound {k : ℕ} (V : Matrix (Fin k) (Fin k) ℝ)
    {B : ℝ} (_hB : 0 ≤ B) (hv : ∀ i j, |V i j| ≤ B) :
    |V.det| ≤ (k.factorial : ℝ) * B^k := by
  classical
  have hsign (s : Equiv.Perm (Fin k)) (x : ℝ) : |Equiv.Perm.sign s • x| = |x| := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign s) with h | h <;> simp [h,Units.smul_def]
  rw [Matrix.det_apply]
  calc
    _ ≤ _ := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _s : Equiv.Perm (Fin k), B^k := by
      apply sum_le_sum
      intro s _
      rw [hsign,Finset.abs_prod]
      calc
        _ ≤ ∏ _i : Fin k, B := Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) (fun i _ => hv _ i)
        _ = _ := by simp
    _ = _ := by simp [Fintype.card_perm]

theorem gram_sqrt_det_le_entry_bound {n k : ℕ} (hkn : k ≤ n) (U : Matrix (Fin k) (Fin n) ℝ)
    {W : ℝ} (hW : 0 ≤ W) (hU : ∀ i j, |U i j| ≤ W) :
    Real.sqrt (U * U.transpose).det ≤ ((n : ℝ)*W)^k := by
  have hg (i j : Fin k) : |(U * U.transpose) i j| ≤ (n : ℝ)*W^2 := by
    rw [Matrix.mul_apply]
    calc
      _ ≤ _ := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _l : Fin n, W^2 := by
        apply sum_le_sum
        intro l _
        rw [Matrix.transpose_apply,abs_mul,sq]
        exact mul_le_mul (hU i _) (hU j _) (abs_nonneg _) hW
      _ = _ := by simp
  have hfac : (k.factorial : ℝ) ≤ (n : ℝ)^k := by
    exact_mod_cast k.factorial_le_pow.trans (Nat.pow_le_pow_left hkn k)
  apply (Real.sqrt_le_left (pow_nonneg (mul_nonneg (Nat.cast_nonneg _) hW) _)).mpr
  calc
    (U * U.transpose).det ≤ |(U * U.transpose).det| := le_abs_self _
    _ ≤ _ := det_abs_entry_bound _ (by positivity) hg
    _ ≤ (n : ℝ)^k * ((n : ℝ)*W^2)^k := mul_le_mul_of_nonneg_right hfac (by positivity)
    _ = _ := by rw [←mul_pow, ←pow_mul, Nat.mul_comm k 2, pow_mul]; ring_nf

theorem tail_mulMatrix_gram_bound {n k : ℕ} (hkn : k ≤ n) (θ : ℝ) (d : Fin n → ℝ)
    {D : ℝ} (hD : 0 ≤ D) (hd : ∀ i, |d i| ≤ D) :
    let U := (mulMatrix θ d).submatrix (tailIndex hkn) id
    Real.sqrt (U * U.transpose).det ≤ (((n : ℝ)*max 1 |θ|)*D)^k := by
  have hc (t : ℕ) : |coefficients d t| ≤ D := by
    unfold coefficients
    split_ifs
    · exact hd _
    · simpa using hD
  dsimp only
  rw [mul_assoc]
  apply gram_sqrt_det_le_entry_bound hkn _ (mul_nonneg (le_trans zero_le_one (le_max_left ..)) hD)
  intro i j
  change |if j.val ≤ (tailIndex hkn i).val then _ else _| ≤ _
  split_ifs
  · exact (hc _).trans (le_mul_of_one_le_left hD (le_max_left ..))
  · rw [abs_mul]
    exact mul_le_mul (le_max_right ..) (hc _) (abs_nonneg _) (le_trans zero_le_one (le_max_left ..))

def tailRows {R : Type*} [CommRing R] {n k : ℕ} (hkn : k ≤ n) (θ : R) (d : Fin n → R) :
    Matrix (Fin k) (Fin n) R := (mulMatrix θ d).submatrix (tailIndex hkn) id

theorem tailRows_linear {R : Type*} [CommRing R] {n k : ℕ} (hkn : k ≤ n) (θ : R)
    (d : Fin n → R) : (tailRows hkn θ d).mulVecLin = tailMap hkn (mulMatrix θ d) := by
  ext v j
  rfl

noncomputable def kernelBasisForRows {n k θ : ℕ} (hn : 0 < n) (hkn : k ≤ n)
    (hθ : ∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬ p ^ 2 ∣ θ) {d : Fin n → ℤ} (hd : d ≠ 0) :
    Module.Basis (Fin (n-k)) ℤ (tailRows hkn (θ : ℤ) d).mulVecLin.ker :=
  Module.finBasisOfFinrankEq ℤ _ (by rw [tailRows_linear]; exact (rank_integer_and_rational hn hkn hθ hd).1)

theorem maynard_kernel_covolume_le {n k θ : ℕ} (hn : 0 < n) (hkn : k ≤ n)
    (hθ : ∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬ p ^ 2 ∣ θ) {d : Fin n → ℤ} (hd : d ≠ 0) :
    let U := tailRows hkn (θ : ℤ) d
    kernelCovolume U (kernelBasisForRows hn hkn hθ hd) ≤ Real.sqrt (((U * U.transpose).det : ℤ) : ℝ) := by
  intro U
  let e : Fin (n-k) ⊕ Fin k ≃ Fin n := finSumFinEquiv.trans (finCongr (Nat.sub_add_cancel hkn))
  have hker : Module.finrank ℤ U.mulVecLin.ker = n-k := by
    rw [show U.mulVecLin = tailMap hkn (mulMatrix (θ : ℤ) d) from tailRows_linear ..]
    exact (rank_integer_and_rational hn hkn hθ hd).1
  have hdim := U.mulVecLin.finrank_range_add_finrank_ker
  rw [hker, Module.finrank_pi, Fintype.card_fin] at hdim
  let bV := Module.finBasisOfFinrankEq ℤ U.mulVecLin.range (by omega : Module.finrank ℤ U.mulVecLin.range = k)
  exact kernelCovolume_le e U _ bV

theorem cast_tailRows_gram_det {n k θ : ℕ} (hkn : k ≤ n) (d : Fin n → ℤ) :
    let U := tailRows hkn (θ : ℤ) d
    let U' := tailRows hkn (θ : ℝ) (fun i => (d i : ℝ))
    (((U * U.transpose).det : ℤ) : ℝ) = (U' * U'.transpose).det := by
  intro U U'
  have hentry (i j) : (U i j : ℝ) = U' i j := by
    dsimp [U, U', tailRows, mulMatrix, coefficients]
    split <;> split <;> simp
  rw [Int.cast_det]
  apply congrArg Matrix.det
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.transpose_apply, Int.cast_sum, Int.cast_mul, hentry]

theorem maynard_kernel_covolume_bound {n k θ : ℕ} (hn : 0 < n) (hkn : k ≤ n)
    (hθ : ∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬ p ^ 2 ∣ θ) {d : Fin n → ℤ} (hd : d ≠ 0)
    {D : ℝ} (hD : 0 ≤ D) (hsize : ∀ i, |(d i : ℝ)| ≤ D) :
    kernelCovolume (tailRows hkn (θ : ℤ) d) (kernelBasisForRows hn hkn hθ hd) ≤
      (((n : ℝ) * max 1 |(θ : ℝ)|) * D) ^ k := by
  have h := maynard_kernel_covolume_le hn hkn hθ hd
  dsimp only at h
  rw [cast_tailRows_gram_det hkn d] at h
  exact h.trans (tail_mulMatrix_gram_bound hkn (θ : ℝ) (fun i => (d i : ℝ)) hD hsize)

theorem maynard_kernel_covolume_euclidean {n k θ : ℕ} (hn : 0 < n) (hkn : k ≤ n)
    (hθ : ∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬ p ^ 2 ∣ θ) {d : Fin n → ℤ} (hd : d ≠ 0) :
    let dvec : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i => (d i : ℝ))
    kernelCovolume (tailRows hkn (θ : ℤ) d) (kernelBasisForRows hn hkn hθ hd) ≤
      (((n : ℝ) * max 1 |(θ : ℝ)|) * ‖dvec‖) ^ k := by
  intro dvec
  apply maynard_kernel_covolume_bound hn hkn hθ hd (norm_nonneg _)
  intro i
  exact PiLp.norm_apply_le dvec i

end MaynardLattice

namespace MaynardKernelReduction

open Finset Matrix Module MaynardLattice

variable {ι κ η : Type*} [Fintype ι] [DecidableEq ι] [Fintype η] [DecidableEq η]

omit [DecidableEq η] in
private theorem linear_retraction (U : Matrix κ η ℤ) :
    ∃ r : (η → ℤ) →ₗ[ℤ] U.mulVecLin.ker, ∀ y : U.mulVecLin.ker, r y.val = y := by
  let T := U.mulVecLin
  have hfree : Module.Free ℤ T.range := inferInstance
  obtain ⟨s,hs⟩ := T.rangeRestrict.exists_rightInverse_of_surjective T.range_rangeRestrict
  let P := LinearMap.id (R := ℤ) (M := η → ℤ) - s.comp T.rangeRestrict
  have hr (v : T.range) : T.rangeRestrict (s v) = v := LinearMap.congr_fun hs v
  have hP (v : η → ℤ) : P v ∈ T.ker := by
    change T (v-s (T.rangeRestrict v)) = 0
    rw [map_sub]
    exact sub_eq_zero.mpr (congrArg Subtype.val (hr (T.rangeRestrict v))).symm
  refine ⟨P.codRestrict T.ker hP,?_⟩
  intro y
  apply Subtype.ext
  change y.val - s (T.rangeRestrict y.val) = y.val
  have hy : T.rangeRestrict y.val = 0 := Subtype.ext y.property
  rw [hy,map_zero,sub_zero]

theorem kernel_integral_left_inverse (U : Matrix κ η ℤ) (b : Basis ι ℤ U.mulVecLin.ker) :
    ∃ L : Matrix ι η ℤ, L * kernelColumns U b = 1 := by
  obtain ⟨r,hr⟩ := linear_retraction U
  let get := b.equivFun.toLinearMap.comp r
  refine ⟨LinearMap.toMatrix' get,?_⟩
  ext i j
  have h := LinearMap.toMatrix'_mulVec get (b j).val
  have hrow := congrFun h i
  change (LinearMap.toMatrix' get).mulVec (b j).val i = b.equivFun (r (b j).val) i at hrow
  rw [hr,b.equivFun_self] at hrow
  change (∑ l, LinearMap.toMatrix' get i l * (b j).val l) = _
  rw [Matrix.one_apply]
  simpa only [Matrix.mulVec_apply,dotProduct,Matrix.row_apply,eq_comm] using hrow

noncomputable def reducedColumns (q : ℕ) (U : Matrix κ η ℤ) (b : Basis ι ℤ U.mulVecLin.ker) :
    Matrix η ι (ZMod q) := (kernelColumns U b).map (Int.castRingHom (ZMod q))

theorem kernel_mod_left_inverse (q : ℕ) (U : Matrix κ η ℤ) (b : Basis ι ℤ U.mulVecLin.ker) :
    ∃ L : Matrix ι η (ZMod q), L * reducedColumns q U b = 1 := by
  obtain ⟨L,hL⟩ := kernel_integral_left_inverse U b
  let f := Int.castRingHom (ZMod q)
  refine ⟨L.map f,?_⟩
  change L.map f * (kernelColumns U b).map f = _
  rw [← Matrix.map_mul,hL,Matrix.map_one f (map_zero f) (map_one f)]

theorem kernel_mod_injective (q : ℕ) (U : Matrix κ η ℤ) (b : Basis ι ℤ U.mulVecLin.ker) :
    Function.Injective (reducedColumns q U b).mulVec := by
  obtain ⟨L,hL⟩ := kernel_mod_left_inverse q U b
  intro x y he
  have h := congrArg L.mulVec he
  simpa only [Matrix.mulVec_mulVec,hL, Matrix.one_mulVec] using h

theorem kernel_mod_independent (q : ℕ) (U : Matrix κ η ℤ) (b : Basis ι ℤ U.mulVecLin.ker) :
    LinearIndependent (ZMod q) (reducedColumns q U b).col := by
  let A := reducedColumns q U b
  have hk : A.mulVecLin.ker = ⊥ := LinearMap.ker_eq_bot.mpr (kernel_mod_injective q U b)
  have hh := (Pi.basisFun (ZMod q) ι).linearIndependent.map' A.mulVecLin hk
  have he : A.mulVecLin ∘ (Pi.basisFun (ZMod q) ι) = A.col := by
    funext i; simp [Pi.basisFun_apply]
  rw [he] at hh
  exact hh

def castVector (q : ℕ) (x : η → ℤ) : η → ZMod q := fun i => x i

omit [DecidableEq ι] [DecidableEq η] in
private theorem coordinates_cast (q : ℕ) (U : Matrix κ η ℤ) (b : Basis ι ℤ U.mulVecLin.ker) (s : ι → ℤ) :
    castVector q (b.equivFun.symm s).val = (reducedColumns q U b).mulVec (fun j => (s j : ZMod q)) := by
  funext i
  rw [Module.Basis.equivFun_symm_apply]
  change (((∑ j, s j • b j : U.mulVecLin.ker).val i : ℤ) : ZMod q) =
    ∑ j, (((b j).val i : ℤ) : ZMod q) * (s j : ZMod q)
  simp only [Submodule.coe_sum,Finset.sum_apply,Int.cast_sum]
  apply Finset.sum_congr rfl
  intro j _
  change (((s j) • (b j).val i : ℤ) : ZMod q) = _
  rw [zsmul_eq_mul,Int.cast_mul,mul_comm]
  simp

omit [DecidableEq ι] [DecidableEq η] in
theorem lift_parameters (q : ℕ) (U : Matrix κ η ℤ) (b : Basis ι ℤ U.mulVecLin.ker) (y : ι → ZMod q) :
    ∃ x : U.mulVecLin.ker, castVector q x.val = (reducedColumns q U b).mulVec y := by
  choose s hs using fun j => ZMod.intCast_surjective (y j)
  exact ⟨b.equivFun.symm s, (coordinates_cast q U b s).trans (congrArg _ (funext hs))⟩

omit [DecidableEq ι] [DecidableEq η] in
theorem exact_reduction_range (q : ℕ) (U : Matrix κ η ℤ) (b : Basis ι ℤ U.mulVecLin.ker) :
    Set.range (fun x : U.mulVecLin.ker => castVector q x.val) = Set.range (reducedColumns q U b).mulVec := by
  ext v
  constructor
  · rintro ⟨x,rfl⟩
    refine ⟨fun j => (b.equivFun x j : ZMod q),?_⟩
    simpa only [b.equivFun.symm_apply_apply] using (coordinates_cast q U b (b.equivFun x)).symm
  · rintro ⟨y,rfl⟩
    exact lift_parameters q U b y

theorem kernel_reduction_card (q : ℕ) [NeZero q] (U : Matrix κ η ℤ) (b : Basis ι ℤ U.mulVecLin.ker) :
    (Set.range (fun x : U.mulVecLin.ker => castVector q x.val)).ncard = q^(Fintype.card ι) := by
  rw [exact_reduction_range q U b,Set.ncard_range_of_injective (kernel_mod_injective q U b),Nat.card_eq_fintype_card]
  simp [ZMod.card]

theorem pure_kernel_reduction_card {n k θ : ℕ} (hn : 0 < n) (hkn : k ≤ n)
    (hθ : ∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬ p^2 ∣ θ) {d : Fin n → ℤ} (hd : d ≠ 0) (q : ℕ) [NeZero q] :
    let U := tailRows hkn (θ : ℤ) d
    (Set.range (fun x : U.mulVecLin.ker => castVector q x.val)).ncard = q^(n-k) := by
  intro U
  simpa only [Fintype.card_fin] using kernel_reduction_card q U (kernelBasisForRows hn hkn hθ hd)

end MaynardKernelReduction
