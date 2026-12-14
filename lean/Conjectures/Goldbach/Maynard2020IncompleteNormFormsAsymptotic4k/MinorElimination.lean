import Mathlib
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.SplitTypeIIFinite
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.KernelReduction

namespace MaynardMinorFactor

open MvPolynomial Finset

variable {F σ ι : Type*} [Field F]

theorem common_factor_constant (D : ι → MvPolynomial σ F)
    (havoid : ∀ i : σ, ∃ s, D s ≠ 0 ∧ (D s).degreeOf i = 0)
    {H : MvPolynomial σ F} (hdiv : ∀ s, H ∣ D s) : H = C (H.coeff 0) := by
  apply MvPolynomial.vars_eq_empty_iff_eq_C.mp
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro i hi
  obtain ⟨s,hs,hdeg⟩ := havoid i
  obtain ⟨W,hW⟩ := hdiv s
  have hH : H ≠ 0 := fun h => hs (by rw [hW,h,zero_mul])
  have hW0 : W ≠ 0 := fun h => hs (by rw [hW,h,mul_zero])
  rw [hW,MvPolynomial.degreeOf_mul_eq hH hW0] at hdeg
  exact (MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mp hi) (by omega)

theorem common_factor_unit (D : ι → MvPolynomial σ F) (hnz : ∃ s, D s ≠ 0)
    (havoid : ∀ i : σ, ∃ s, D s ≠ 0 ∧ (D s).degreeOf i = 0)
    {H : MvPolynomial σ F} (hdiv : ∀ s, H ∣ D s) : IsUnit H := by
  have heq := common_factor_constant D havoid hdiv
  have hcoeff : H.coeff 0 ≠ 0 := by
    intro h
    obtain ⟨s,hs⟩ := hnz
    obtain ⟨W,hW⟩ := hdiv s
    exact hs (by rw [hW,heq,h,map_zero,zero_mul])
  exact heq ▸ (isUnit_iff_ne_zero.mpr hcoeff).map (MvPolynomial.C : F →+* MvPolynomial σ F)

theorem common_factor_unit_of_avoid [Nonempty σ] (D : ι → MvPolynomial σ F)
    (havoid : ∀ i : σ, ∃ s, D s ≠ 0 ∧ (D s).degreeOf i = 0)
    {H : MvPolynomial σ F} (hdiv : ∀ s, H ∣ D s) : IsUnit H := by
  obtain ⟨s,hs,_⟩ := havoid (Classical.arbitrary σ)
  exact common_factor_unit D ⟨s,hs⟩ havoid hdiv

theorem no_common_irreducible (D : ι → MvPolynomial σ F) (hnz : ∃ s, D s ≠ 0)
    (havoid : ∀ i : σ, ∃ s, D s ≠ 0 ∧ (D s).degreeOf i = 0) :
    ¬∃ H : MvPolynomial σ F, Irreducible H ∧ ∀ s, H ∣ D s := by
  rintro ⟨H,hH,hd⟩
  exact hH.not_isUnit (common_factor_unit D hnz havoid hd)

theorem gcd_univ_eq_one [Fintype ι] [NormalizedGCDMonoid (MvPolynomial σ F)]
    (D : ι → MvPolynomial σ F) (hnz : ∃ s, D s ≠ 0)
    (havoid : ∀ i : σ, ∃ s, D s ≠ 0 ∧ (D s).degreeOf i = 0) :
    Finset.univ.gcd D = 1 := by
  have hu : IsUnit (Finset.univ.gcd D) :=
    common_factor_unit D hnz havoid (fun s => Finset.gcd_dvd (Finset.mem_univ s))
  exact Finset.normalize_gcd.symm.trans (normalize_eq_one.mpr hu)

end MaynardMinorFactor

namespace MaynardSplitMinor

open MvPolynomial

abbrev Rows (k : ℕ) := Fin k ⊕ Fin k
abbrev Vars (m : ℕ) := Fin m ⊕ Fin m
abbrev Selection (k m : ℕ) := Rows k ↪ Fin m

def variableColumn {m : ℕ} (v : Vars m) : Fin m := v.elim id id

noncomputable def splitMatrix {k m : ℕ} {K : Type*} [CommRing K] (α : Fin m → K) :
    Matrix (Rows k) (Fin m) (MvPolynomial (Vars m) K) := fun row j =>
  row.elim (fun i => X (Sum.inl j) * C ((α j)^i.val))
    (fun i => X (Sum.inr j) * C ((α j)^i.val))

noncomputable def minor {k m : ℕ} {K : Type*} [CommRing K] (α : Fin m → K) (f : Selection k m) :
    MvPolynomial (Vars m) K := ((splitMatrix α).submatrix id f).det

noncomputable def specialize {k m : ℕ} {K : Type*} [Zero K] [One K] (f : Selection k m) :
    Vars m → K := by
  classical
  exact Sum.elim (fun j => if ∃ i : Fin k, f (Sum.inl i) = j then 1 else 0)
    (fun j => if ∃ i : Fin k, f (Sum.inr i) = j then 1 else 0)

theorem specialize_minor {k m : ℕ} {K : Type*} [CommRing K] (α : Fin m → K)
    (f : Selection k m) :
    MvPolynomial.eval (specialize f) (minor α f) =
      (Matrix.vandermonde (fun i => α (f (Sum.inl i)))).det *
      (Matrix.vandermonde (fun i => α (f (Sum.inr i)))).det := by
  classical
  let L := (Matrix.vandermonde (fun i => α (f (Sum.inl i)))).transpose
  let R := (Matrix.vandermonde (fun i => α (f (Sum.inr i)))).transpose
  let φ : MvPolynomial (Vars m) K →+* K := MvPolynomial.eval (specialize f)
  have hm : φ.mapMatrix ((splitMatrix α).submatrix id f) = Matrix.fromBlocks L 0 0 R := by
    ext i j
    cases i <;> cases j <;>
      simp [φ, L, R, splitMatrix, specialize, f.injective.eq_iff, Matrix.vandermonde_apply]
  change φ (((splitMatrix α).submatrix id f).det) = _
  rw [RingHom.map_det, hm, Matrix.det_fromBlocks_zero₂₁]
  simp [L, R]

theorem minor_ne_zero {k m : ℕ} {K : Type*} [Field K] (α : Fin m → K)
    (hα : Function.Injective α) (f : Selection k m) : minor α f ≠ 0 := by
  have hl : Function.Injective (fun i : Fin k => α (f (Sum.inl i))) :=
    hα.comp (f.injective.comp Sum.inl_injective)
  have hr : Function.Injective (fun i : Fin k => α (f (Sum.inr i))) :=
    hα.comp (f.injective.comp Sum.inr_injective)
  intro h
  have he := specialize_minor α f
  rw [h, map_zero] at he
  exact (mul_ne_zero (Matrix.det_vandermonde_ne_zero_iff.mpr hl)
    (Matrix.det_vandermonde_ne_zero_iff.mpr hr)) he.symm

private theorem minor_is_rename {k m : ℕ} {K : Type*} [CommRing K] (α : Fin m → K)
    (f : Selection k m) :
    ∃ p : MvPolynomial (Rows k ⊕ Rows k) K, MvPolynomial.rename (Sum.map f f) p = minor α f := by
  let A : Matrix (Rows k) (Rows k) (MvPolynomial (Rows k ⊕ Rows k) K) := fun i j =>
    i.elim (fun t => X (Sum.inl j)*C ((α (f j))^t.val))
      (fun t => X (Sum.inr j)*C ((α (f j))^t.val))
  let φ : MvPolynomial (Rows k ⊕ Rows k) K →+* MvPolynomial (Vars m) K :=
    (MvPolynomial.rename (Sum.map f f)).toRingHom
  have hm : φ.mapMatrix A = (splitMatrix α).submatrix id f := by
    apply Matrix.ext
    intro i j
    change MvPolynomial.rename (Sum.map f f) (A i j) = splitMatrix α i (f j)
    cases i <;> simp [A,splitMatrix]
  refine ⟨A.det, ?_⟩
  change φ A.det = _
  rw [RingHom.map_det, hm]
  rfl

theorem degreeOf_omitted {k m : ℕ} {K : Type*} [CommRing K] (α : Fin m → K)
    (f : Selection k m) (v : Vars m) (h : ∀ i, f i ≠ variableColumn v) :
    (minor α f).degreeOf v = 0 := by
  obtain ⟨p,hp⟩ := minor_is_rename α f
  by_contra hdeg
  obtain ⟨w,_,he⟩ := MvPolynomial.mem_vars_rename (Sum.map f f) p
    (hp.symm ▸ MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mpr hdeg)
  have hc := congrArg variableColumn he
  rcases w with i | i <;> exact h i hc

theorem exists_avoiding {k m : ℕ} (h : 2*k < m) (j : Fin m) :
    ∃ f : Selection k m, ∀ i, f i ≠ j := by
  cases m with
  | zero => exact Fin.elim0 j
  | succ m =>
    let b : Rows k ↪ Fin m := finSumFinEquiv.toEmbedding.trans (Fin.castLEEmb (by omega))
    exact ⟨b.trans j.succAboveEmb, fun i => Fin.succAbove_ne j (b i)⟩

theorem exists_nonzero_omitting {k m : ℕ} {K : Type*} [Field K] (α : Fin m → K)
    (hα : Function.Injective α) (h : 2*k < m) (v : Vars m) :
    ∃ f : Selection k m, minor α f ≠ 0 ∧ (minor α f).degreeOf v = 0 := by
  obtain ⟨f,hf⟩ := exists_avoiding h (variableColumn v)
  exact ⟨f, minor_ne_zero α hα f, degreeOf_omitted α f v hf⟩

theorem exists_nonzero_minor {k m : ℕ} {K : Type*} [Field K] (α : Fin m → K)
    (hα : Function.Injective α) (h : 2*k ≤ m) : ∃ f : Selection k m, minor α f ≠ 0 := by
  let f : Selection k m := finSumFinEquiv.toEmbedding.trans (Fin.castLEEmb (by omega))
  exact ⟨f, minor_ne_zero α hα f⟩

end MaynardSplitMinor

namespace MaynardSplitMinor

variable {k m : ℕ} {K : Type*} [Field K]

theorem common_minor_unit (α : Fin m → K) (hα : Function.Injective α) (h : 2*k < m)
    {H : MvPolynomial (Vars m) K} (hd : ∀ f : Selection k m, H ∣ minor α f) : IsUnit H :=
  MaynardMinorFactor.common_factor_unit (minor α) (exists_nonzero_minor α hα h.le)
    (exists_nonzero_omitting α hα h) hd

theorem no_common_irreducible_minor (α : Fin m → K) (hα : Function.Injective α) (h : 2*k < m) :
    ¬∃ H : MvPolynomial (Vars m) K, Irreducible H ∧ ∀ f : Selection k m, H ∣ minor α f :=
  MaynardMinorFactor.no_common_irreducible (minor α) (exists_nonzero_minor α hα h.le)
    (exists_nonzero_omitting α hα h)

end MaynardSplitMinor

namespace MaynardTypeIIParameter

open MvPolynomial Finset Module

noncomputable section

variable {K I J L : Type*} [Field K]

def linearSubst [Fintype J] (A : Matrix I J K) : MvPolynomial I K →ₐ[K] MvPolynomial J K :=
  aeval (fun i => ∑ j, C (A i j) * X j)

theorem linearSubst_X [Fintype J] (A : Matrix I J K) (i : I) :
    linearSubst A (X i) = ∑ j, C (A i j)*X j := aeval_X ..

theorem linearSubst_C [Fintype J] (A : Matrix I J K) (x : K) : linearSubst A (C x) = C x :=
  aeval_C ..

theorem linearSubst_comp [Fintype J] [Fintype L] (A : Matrix I J K) (B : Matrix J L K) :
    (linearSubst B).comp (linearSubst A) = linearSubst (A * B) := by
  apply MvPolynomial.algHom_ext
  intro i
  simp only [AlgHom.comp_apply, linearSubst_X, map_sum, map_mul, linearSubst_C,
    Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro l _
  ring

theorem linearSubst_one [Fintype I] [DecidableEq I] : linearSubst (1 : Matrix I I K) = AlgHom.id K _ := by
  apply MvPolynomial.algHom_ext
  intro i
  simp [linearSubst_X, Matrix.one_apply, apply_ite]

def matrixParamEquiv [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (A : Matrix I J K) (B : Matrix J I K) (hAB : A*B=1) (hBA : B*A=1) :
    MvPolynomial I K ≃ₐ[K] MvPolynomial J K :=
  AlgEquiv.ofAlgHom (linearSubst A) (linearSubst B)
    (by rw [linearSubst_comp, hBA, linearSubst_one]) (by rw [linearSubst_comp, hAB, linearSubst_one])

def basisParamEquiv {V : Type*} [AddCommGroup V] [Module K V]
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] (b : Basis I K V) (d : Basis J K V) :
    MvPolynomial I K ≃ₐ[K] MvPolynomial J K :=
  matrixParamEquiv (b.toMatrix d) (d.toMatrix b) (b.toMatrix_mul_toMatrix_flip d) (d.toMatrix_mul_toMatrix_flip b)

theorem basisParamEquiv_X {V : Type*} [AddCommGroup V] [Module K V]
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] (b : Basis I K V) (d : Basis J K V) (i : I) :
    basisParamEquiv b d (X i) = ∑ j, C (b.repr (d j) i) * X j := linearSubst_X ..

private def doubleMatrix (A : Matrix I J K) : Matrix (I ⊕ I) (J ⊕ J) K := Matrix.fromBlocks A 0 0 A

private theorem doubleMatrix_mul [Fintype J] (A : Matrix I J K) (B : Matrix J L K) :
    doubleMatrix A * doubleMatrix B = doubleMatrix (A*B) := by simp [doubleMatrix, Matrix.fromBlocks_multiply]

def pairedBasisEquiv {V : Type*} [AddCommGroup V] [Module K V]
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] (b : Basis I K V) (d : Basis J K V) :
    MvPolynomial (I ⊕ I) K ≃ₐ[K] MvPolynomial (J ⊕ J) K :=
  matrixParamEquiv (doubleMatrix (b.toMatrix d)) (doubleMatrix (d.toMatrix b))
    (by rw [doubleMatrix_mul, b.toMatrix_mul_toMatrix_flip d]; exact Matrix.fromBlocks_one)
    (by rw [doubleMatrix_mul, d.toMatrix_mul_toMatrix_flip b]; exact Matrix.fromBlocks_one)

section Forms
variable {V : Type*} [AddCommGroup V] [Module K V] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
variable (b : Basis I K V) (d : Basis J K V)

theorem pairedBasisEquiv_X_inl (i : I) : pairedBasisEquiv b d (X (Sum.inl i)) =
    ∑ j, C (b.repr (d j) i)*X (Sum.inl j) := by
  change linearSubst _ _ = _
  simp [linearSubst_X, Fintype.sum_sum_type, doubleMatrix, Basis.toMatrix_apply]

theorem pairedBasisEquiv_X_inr (i : I) : pairedBasisEquiv b d (X (Sum.inr i)) =
    ∑ j, C (b.repr (d j) i)*X (Sum.inr j) := by
  change linearSubst _ _ = _
  simp [linearSubst_X, Fintype.sum_sum_type, doubleMatrix, Basis.toMatrix_apply]

omit [Fintype J] [DecidableEq I] [DecidableEq J] in
private theorem linear_form (ℓ : V →ₗ[K] K) (j : J) : ∑ i, b.repr (d j) i * ℓ (b i) = ℓ (d j) := by
  have h := congrArg ℓ (b.sum_repr (d j))
  simpa only [map_sum, map_smul, smul_eq_mul] using h

private theorem paired_form (a : I → I ⊕ I) (a' : J → J ⊕ J)
    (ha : ∀ i, pairedBasisEquiv b d (X (a i)) = ∑ j, C (b.repr (d j) i)*X (a' j))
    (ℓ : V →ₗ[K] K) :
    pairedBasisEquiv b d (∑ i, X (a i)*C (ℓ (b i))) = ∑ j, X (a' j)*C (ℓ (d j)) := by
  simp only [map_sum, map_mul, ha, Finset.sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [← linear_form b d ℓ j, map_sum, mul_sum]
  apply sum_congr rfl
  intro i _
  rw [map_mul]
  have hc : pairedBasisEquiv b d (C (ℓ (b i))) = C (ℓ (b i)) := linearSubst_C ..
  rw [hc]
  ring

theorem paired_left_form (ℓ : V →ₗ[K] K) :
    pairedBasisEquiv b d (∑ i, X (Sum.inl i)*C (ℓ (b i))) = ∑ j, X (Sum.inl j)*C (ℓ (d j)) :=
  paired_form b d _ _ (pairedBasisEquiv_X_inl b d) ℓ

theorem paired_right_form (ℓ : V →ₗ[K] K) :
    pairedBasisEquiv b d (∑ i, X (Sum.inr i)*C (ℓ (b i))) = ∑ j, X (Sum.inr j)*C (ℓ (d j)) :=
  paired_form b d _ _ (pairedBasisEquiv_X_inr b d) ℓ

end Forms

section Minors
variable {R T ρ τ : Type*} [CommRing R] [CommRing T] [Algebra K R] [Algebra K T]
variable [Fintype ρ] [DecidableEq ρ]

theorem maps_minor (e : R ≃ₐ[K] T) (A : Matrix ρ τ R) (f : ρ → τ) :
    e (A.submatrix id f).det = ((A.map e).submatrix id f).det := e.map_det _

theorem map_maxMinorIdeal (e : R ≃ₐ[K] T) (A : Matrix ρ τ R) :
    Ideal.map (e : R →+* T) (MaynardTypeIIMinorIdeal.maxMinorIdeal A) =
      MaynardTypeIIMinorIdeal.maxMinorIdeal (A.map e) := by
  unfold MaynardTypeIIMinorIdeal.maxMinorIdeal
  rw [Ideal.map_span, ← Set.range_comp]
  apply congrArg Ideal.span
  apply congrArg Set.range
  funext f
  exact maps_minor e A f

theorem common_dvd_equiv (e : R ≃ₐ[K] T) (A : Matrix ρ τ R) (H : R) :
    (∀ f : ρ ↪ τ, e H ∣ ((A.map e).submatrix id f).det) ↔
      ∀ f : ρ ↪ τ, H ∣ (A.submatrix id f).det := by
  simp only [← maps_minor e A, map_dvd_iff]

theorem common_irreducible_equiv (e : R ≃ₐ[K] T) (A : Matrix ρ τ R) :
    (∃ G : T, Irreducible G ∧ ∀ f : ρ ↪ τ, G ∣ ((A.map e).submatrix id f).det) ↔
      ∃ H : R, Irreducible H ∧ ∀ f : ρ ↪ τ, H ∣ (A.submatrix id f).det := by
  constructor
  · rintro ⟨G, hG, hdiv⟩
    have hd : ∀ f : ρ ↪ τ, e (e.symm G) ∣ ((A.map e).submatrix id f).det := by
      simpa only [e.apply_symm_apply] using hdiv
    exact ⟨e.symm G, (MulEquiv.irreducible_iff e.symm).mpr hG, (common_dvd_equiv e A _).mp hd⟩
  · rintro ⟨H, hH, hdiv⟩
    exact ⟨e H, (MulEquiv.irreducible_iff e).mpr hH, (common_dvd_equiv e A _).mpr hdiv⟩

end Minors

open MaynardSplitRows

abbrev PairPoly (m : ℕ) (K : Type*) [Field K] := MvPolynomial (Fin m ⊕ Fin m) K

def universalTail {n k m : ℕ} (hkn : k ≤ n) (θ : K) (v : Fin m → Fin n → K) :
    Matrix (Fin k ⊕ Fin k) (Fin n) (PairPoly m K) :=
  rawTail hkn (C θ) (parameterCoefficients C v (fun i => X (Sum.inl i)))
    (parameterCoefficients C v (fun i => X (Sum.inr i)))

private theorem exists_forms {m m' n : ℕ} (v : Fin m → Fin n → K) (w : Fin m' → Fin n → K)
    (hv : LinearIndependent K v) (hw : LinearIndependent K w)
    (hs : Submodule.span K (Set.range w) = Submodule.span K (Set.range v)) :
    ∃ e : PairPoly m K ≃ₐ[K] PairPoly m' K,
      (∀ t, e (∑ i, X (Sum.inl i)*C (v i t)) = ∑ j, X (Sum.inl j)*C (w j t)) ∧
      (∀ t, e (∑ i, X (Sum.inr i)*C (v i t)) = ∑ j, X (Sum.inr j)*C (w j t)) := by
  classical
  let W := Submodule.span K (Set.range v)
  let b : Basis (Fin m) K W := Basis.span hv
  let d : Basis (Fin m') K W := (Basis.span hw).map (LinearEquiv.ofEq _ _ hs)
  let φ (t : Fin n) : W →ₗ[K] K := (LinearMap.proj t).comp W.subtype
  have h₁ (i t) : φ t (b i) = v i t := congrFun (Basis.coe_span_apply hv i) t
  have h₂ (j t) : φ t (d j) = w j t := by simp [φ,d,LinearEquiv.coe_ofEq_apply]
  exact ⟨pairedBasisEquiv b d, fun t => by simpa only [h₁,h₂] using paired_left_form b d (φ t),
    fun t => by simpa only [h₁,h₂] using paired_right_form b d (φ t)⟩

theorem exists_parameter_tail_equiv {n k m m' : ℕ} (hkn : k ≤ n) (θ : K)
    (v : Fin m → Fin n → K) (w : Fin m' → Fin n → K) (hv : LinearIndependent K v)
    (hw : LinearIndependent K w) (hs : Submodule.span K (Set.range w) = Submodule.span K (Set.range v)) :
    ∃ e : PairPoly m K ≃ₐ[K] PairPoly m' K, (universalTail hkn θ v).map e = universalTail hkn θ w := by
  obtain ⟨e, h₁, h₂⟩ := exists_forms v w hv hw hs
  refine ⟨e, ?_⟩
  have hC (u : K) : e (C u) = C u := e.commutes u
  have hx (l : ℕ) : e (parameterCoefficients C v (fun i => X (Sum.inl i)) l) =
      parameterCoefficients C w (fun j => X (Sum.inl j)) l := by
    by_cases hl : l < n <;> simp [parameterCoefficients, hl, h₁]
  have hy (l : ℕ) : e (parameterCoefficients C v (fun i => X (Sum.inr i)) l) =
      parameterCoefficients C w (fun j => X (Sum.inr j)) l := by
    by_cases hl : l < n <;> simp [parameterCoefficients, hl, h₂]
  apply Matrix.ext
  intro row col
  cases row with
  | inl i =>
    simp only [Matrix.map_apply, universalTail, rawTail, rawMatrix, Matrix.of_apply, Sum.elim_inl]
    split_ifs <;> simp only [map_mul, hC, hx]
  | inr i =>
    simp only [Matrix.map_apply, universalTail, rawTail, rawMatrix, Matrix.of_apply, Sum.elim_inr]
    split_ifs <;> simp only [map_mul, hC, hy]

theorem normalized_parameter_minors {n k m : ℕ} (hkn : k ≤ n) (θ : K)
    (α : Fin n → K) (hα : Function.Injective α) (v : Fin m → Fin n → K) (hv : LinearIndependent K v) :
    ∃ (j : Fin m ↪ Fin n) (w : Fin m → Fin n → K) (e : PairPoly m K ≃ₐ[K] PairPoly m K),
      LinearIndependent K w ∧ Submodule.span K (Set.range w) = Submodule.span K (Set.range v) ∧
      (∀ i a, evalVector α (w i) (j a) = if i = a then 1 else 0) ∧
      (universalTail hkn θ v).map e = universalTail hkn θ w ∧
      ((∃ G, Irreducible G ∧ ∀ f : (Fin k ⊕ Fin k) ↪ Fin n, G ∣ ((universalTail hkn θ w).submatrix id f).det) ↔
       ∃ H, Irreducible H ∧ ∀ f : (Fin k ⊕ Fin k) ↪ Fin n, H ∣ ((universalTail hkn θ v).submatrix id f).det) := by
  obtain ⟨j,w,hw,hs,hd⟩ := normalized_evaluation_basis α hα v hv
  obtain ⟨e, he⟩ := exists_parameter_tail_equiv hkn θ v w hv hw hs
  refine ⟨j,w,e,hw,hs,hd,he,?_⟩
  rw [← he]
  exact common_irreducible_equiv e _

end
end MaynardTypeIIParameter

namespace MaynardActualMinor

open Finset MvPolynomial MaynardSplitRows MaynardTypeIIParameter MaynardTypeIIMinorIdeal

noncomputable section

variable {K : Type*} [Field K]

private theorem normalized_minor_unit {n k m : ℕ} (hn : 0 < n) (hkn : k ≤ n) (hm : 2 * k < m)
    (θ : K) (α : Fin n → K) (hα : Function.Injective α) (hroot : ∀ i, α i ^ n = θ)
    (w : Fin m → Fin n → K) (j : Fin m ↪ Fin n)
    (hw : ∀ i a, evalVector α (w i) (j a) = if i=a then 1 else 0)
    (G : PairPoly m K) (hdiv : ∀ f : (Fin k ⊕ Fin k) ↪ Fin n, G ∣ ((universalTail hkn θ w).submatrix id f).det) :
    IsUnit G := by
  classical
  let left : Fin n → PairPoly m K := fun s => ∑ i : Fin m, X (Sum.inl i) * C (evalVector α (w i) s)
  let right : Fin n → PairPoly m K := fun s => ∑ i : Fin m, X (Sum.inr i) * C (evalVector α (w i) s)
  let B := splitRows k (C ∘ α) left right
  have hI : maxMinorIdeal (universalTail hkn θ w) = maxMinorIdeal B :=
    parameter_minor_ideal hn hkn C θ α hα hroot w (fun i => X (Sum.inl i)) (fun i => X (Sum.inr i))
  have hd : ∀ f : (Fin k ⊕ Fin k) ↪ Fin n, G ∣ (B.submatrix id f).det := by
    apply (common_dvd_iff_ideal_le B G).mpr
    rw [← hI]
    exact (common_dvd_iff_ideal_le _ _).mp hdiv
  have hL (a : Fin m) : left (j a) = X (Sum.inl a) := by
    simp [left, hw, apply_ite]
  have hR (a : Fin m) : right (j a) = X (Sum.inr a) := by
    simp [right, hw, apply_ite]
  have hB : B.submatrix id j = MaynardSplitMinor.splitMatrix (k := k) (α ∘ j) := by
    apply Matrix.ext
    intro row a
    cases row <;> simp [B, MaynardSplitMinor.splitMatrix, splitRows, Matrix.submatrix_apply, hL, hR]
  apply MaynardSplitMinor.common_minor_unit (α ∘ j) (hα.comp j.injective) hm
  intro f
  have hh := hd (f.trans j)
  change G ∣ ((B.submatrix id j).submatrix id f).det at hh
  rw [hB] at hh
  exact hh

theorem common_minor_unit_of_roots {n k m : ℕ} (hn : 0 < n) (hkn : k ≤ n) (hm : 2 * k < m)
    (θ : K) (α : Fin n → K) (hα : Function.Injective α) (hroot : ∀ i, α i ^ n = θ)
    (v : Fin m → Fin n → K) (hv : LinearIndependent K v) (H : PairPoly m K)
    (hdiv : ∀ f : (Fin k ⊕ Fin k) ↪ Fin n, H ∣ ((universalTail hkn θ v).submatrix id f).det) :
    IsUnit H := by
  classical
  obtain ⟨j,w,e,_,_,hj,he,_⟩ := normalized_parameter_minors hkn θ α hα v hv
  have hd := (common_dvd_equiv e (universalTail hkn θ v) H).mpr hdiv
  rw [he] at hd
  exact (MulEquiv.isUnit_map e).mp (normalized_minor_unit hn hkn hm θ α hα hroot w j hj (e H) hd)

section Rings
variable {R S : Type*} [CommRing R] [CommRing S]

private def coeff {n m : ℕ} (v : Fin m → Fin n → R) (side : Fin m → Fin m ⊕ Fin m)
    (l : ℕ) : MvPolynomial (Fin m ⊕ Fin m) R :=
  if h : l<n then ∑ i, X (side i) * C (v i ⟨l,h⟩) else 0

def rawParameterTail {n k m : ℕ} (hkn : k ≤ n) (θ : R) (v : Fin m → Fin n → R) :
    Matrix (Fin k ⊕ Fin k) (Fin n) (MvPolynomial (Fin m ⊕ Fin m) R) :=
  rawTail hkn (C θ) (coeff v Sum.inl) (coeff v Sum.inr)

theorem eval_rawParameterTail {n k m : ℕ} (φ : R →+* S) (hkn : k ≤ n) (θ : R)
    (v : Fin m → Fin n → R) (z : Fin m ⊕ Fin m → S) :
    (rawParameterTail hkn θ v).map (eval₂Hom φ z) =
      rawTail hkn (φ θ)
        (MaynardLattice.coefficients (∑ i, z (.inl i) • (fun j => φ (v i j))))
        (MaynardLattice.coefficients (∑ i, z (.inr i) • (fun j => φ (v i j)))) := by
  have hc (s : Fin m → Fin m ⊕ Fin m) (l : ℕ) :
      eval₂Hom φ z (coeff v s l) =
        MaynardLattice.coefficients (∑ i, z (s i) • (fun j => φ (v i j))) l := by
    by_cases hl : l < n <;>
      simp [coeff, MaynardLattice.coefficients, hl, Finset.sum_apply]
  ext row j
  cases row <;>
    simp only [Matrix.map_apply, rawParameterTail, rawTail, rawMatrix, Matrix.of_apply,
      Sum.elim_inl, Sum.elim_inr] <;>
    split_ifs <;> simp only [map_mul, eval₂Hom_C, hc]

theorem map_rawParameterTail {n k m : ℕ} (φ : R →+* S) (hkn : k ≤ n) (θ : R) (v : Fin m → Fin n → R) :
    (rawParameterTail hkn θ v).map (MvPolynomial.map φ) = rawParameterTail hkn (φ θ) (fun i j => φ (v i j)) := by
  have hc (s : Fin m → Fin m ⊕ Fin m) (l : ℕ) : MvPolynomial.map φ (coeff v s l) =
      coeff (fun i j => φ (v i j)) s l := by
    by_cases hl : l < n <;> simp [coeff, hl]
  apply Matrix.ext
  intro row j
  cases row <;>
    simp only [Matrix.map_apply, rawParameterTail, rawTail, rawMatrix, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr] <;>
    split_ifs <;> simp only [map_mul, MvPolynomial.map_C, hc]

theorem common_dvd_map {n k m : ℕ} (φ : R →+* S) (hkn : k ≤ n) (θ : R) (v : Fin m → Fin n → R)
    (H : MvPolynomial (Fin m ⊕ Fin m) R)
    (hdiv : ∀ f : (Fin k ⊕ Fin k) ↪ Fin n, H ∣ ((rawParameterTail hkn θ v).submatrix id f).det) :
    ∀ f : (Fin k ⊕ Fin k) ↪ Fin n, MvPolynomial.map φ H ∣
      ((rawParameterTail hkn (φ θ) (fun i j => φ (v i j))).submatrix id f).det := by
  intro f
  rw [← map_rawParameterTail]
  have hh := map_dvd (MvPolynomial.map (σ := Fin m ⊕ Fin m) φ) (hdiv f)
  rw [RingHom.map_det] at hh
  exact hh

theorem constant_of_map_unit {σ : Type*} (φ : R →+* K) (hi : Function.Injective φ)
    (H : MvPolynomial σ R) (hU : IsUnit (MvPolynomial.map φ H)) : H = C (H.coeff 0) := by
  obtain ⟨a, _, hc⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp hU
  have ha : φ (H.coeff 0) = a := by
    have he := congrArg (fun Q : MvPolynomial σ K => Q.coeff 0) hc
    simpa [MvPolynomial.coeff_map] using he
  apply MvPolynomial.map_injective φ hi
  rw [MvPolynomial.map_C, ha]
  exact hc

end Rings

theorem common_minor_unit {n k m : ℕ} (hkn : k ≤ n) (hm : 2 * k < m) (hn : (n : K) ≠ 0)
    (θ : K) (hθ : θ ≠ 0) (v : Fin m → Fin n → K) (hv : LinearIndependent K v)
    (H : PairPoly m K) (hdiv : ∀ f : (Fin k ⊕ Fin k) ↪ Fin n,
      H ∣ ((universalTail hkn θ v).submatrix id f).det) : IsUnit H := by
  let L := ((Polynomial.X : Polynomial K)^n-Polynomial.C θ).SplittingField
  let φ : K →+* L := algebraMap K L
  obtain ⟨α,hα,hroot⟩ := splitting_field_coordinates hn hθ
  have hv' : LinearIndependent L (fun i j => φ (v i j)) := linearIndependent_algebraMap_comp_iff.mpr hv
  have hd := common_dvd_map φ hkn θ v H hdiv
  have hn' : 0 < n := by by_contra! h; exact hn (by simp [Nat.eq_zero_of_le_zero h])
  have hU : IsUnit (MvPolynomial.map φ H) := common_minor_unit_of_roots hn' hkn hm (φ θ)
    α hα hroot (fun i j => φ (v i j)) hv' (MvPolynomial.map φ H) hd
  have heq := constant_of_map_unit φ φ.injective H hU
  have hcoeff : H.coeff 0 ≠ 0 := by
    intro hc
    have hzero : H=0 := by rw [heq,hc,map_zero]
    exact hU.ne_zero (by rw [hzero,map_zero])
  exact heq ▸ (isUnit_iff_ne_zero.mpr hcoeff).map (C : K →+* PairPoly m K)

theorem integer_common_factor_constant {n k m : ℕ} (hkn : k ≤ n) (hm : 2 * k < m) (hn : 0 < n)
    (θ : ℤ) (hθ : θ ≠ 0) (v : Fin m → Fin n → ℤ) (hv : LinearIndependent ℤ v)
    (H : MvPolynomial (Fin m ⊕ Fin m) ℤ) (hdiv : ∀ f : (Fin k ⊕ Fin k) ↪ Fin n,
      H ∣ ((rawParameterTail hkn θ v).submatrix id f).det) : H = C (H.coeff 0) := by
  let φ : ℤ →+* ℚ := algebraMap ℤ ℚ
  have hφ : Function.Injective φ := Int.cast_injective
  have hv' : LinearIndependent ℚ (fun i j => φ (v i j)) := linearIndependent_algebraMap_comp_iff.mpr hv
  have hn' : (n:ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have ht : φ θ ≠ 0 := hφ.ne hθ
  apply constant_of_map_unit φ hφ
  exact common_minor_unit hkn hm hn' (φ θ) ht (fun i j => φ (v i j)) hv' (MvPolynomial.map φ H)
    (common_dvd_map φ hkn θ v H hdiv)


theorem no_common_irreducible {n k m : ℕ} (hkn : k ≤ n) (hm : 2*k < m) (hn : (n : K) ≠ 0)
    (θ : K) (hθ : θ ≠ 0) (v : Fin m → Fin n → K) (hv : LinearIndependent K v) :
    ¬ ∃ H : PairPoly m K, Irreducible H ∧ ∀ f : (Fin k ⊕ Fin k) ↪ Fin n,
      H ∣ ((universalTail hkn θ v).submatrix id f).det := by
  rintro ⟨H, hH, hd⟩
  exact hH.not_isUnit (common_minor_unit hkn hm hn θ hθ v hv H hd)

theorem integer_no_nonconstant_common_factor {n k m : ℕ} (hkn : k ≤ n) (hm : 2*k < m) (hn : 0<n)
    (θ : ℤ) (hθ : θ ≠ 0) (v : Fin m → Fin n → ℤ) (hv : LinearIndependent ℤ v) :
    ¬ ∃ H : MvPolynomial (Fin m ⊕ Fin m) ℤ, 0 < H.totalDegree ∧
      ∀ f : (Fin k ⊕ Fin k) ↪ Fin n, H ∣ ((rawParameterTail hkn θ v).submatrix id f).det := by
  rintro ⟨H, hH, hd⟩
  have he := integer_common_factor_constant hkn hm hn θ hθ v hv H hd
  have hdeg := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mpr he
  exact (Nat.ne_of_gt hH) hdeg

end
end MaynardActualMinor

namespace MaynardElimination

open Polynomial Finset
open scoped nonZeroDivisors

noncomputable section

variable {R K ι : Type*} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]

private theorem primitive_model [NormalizedGCDMonoid R] (p : K[X]) (hp : p ≠ 0) :
    ∃ d : R[X], d.IsPrimitive ∧ Associated (d.map (algebraMap R K)) p := by
  let A := IsLocalization.integerNormalization R⁰ p
  let φ := algebraMap R K
  obtain ⟨c, hc, he⟩ := IsLocalization.integerNormalization_spec R⁰ p
  change A.map φ = c • p at he
  have hinj := IsFractionRing.injective R K
  have hc₀ : c ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hc
  have hA : A ≠ 0 := (IsFractionRing.integerNormalization_eq_zero_iff (A := R) (p := p)).not.mpr hp
  have hcont : A.content ≠ 0 := Polynomial.content_eq_zero_iff.not.mpr hA
  have hu (r : R) (hr : r ≠ 0) : IsUnit (C (φ r) : K[X]) :=
    (isUnit_iff_ne_zero.mpr (by simpa only [map_zero] using hinj.ne hr)).map Polynomial.C
  have hdA : Associated (A.map φ) (A.primPart.map φ) := by
    conv_lhs => rw [A.eq_C_content_mul_primPart, Polynomial.map_mul, map_C]
    exact associated_unit_mul_left _ _ (hu _ hcont)
  have hAp : Associated (A.map φ) p := by
    rw [he, Algebra.smul_def, Polynomial.algebraMap_apply]
    exact associated_unit_mul_left _ _ (hu _ hc₀)
  exact ⟨A.primPart, A.isPrimitive_primPart, hdA.symm.trans hAp⟩

theorem span_top_over_fraction_field [NormalizedGCDMonoid R] (f : ι → R[X])
    (hcommon : ∀ d : R[X], (∀ i, d ∣ f i) → d.natDegree = 0) :
    Ideal.span (Set.range (fun i => (f i).map (algebraMap R K))) = ⊤ := by
  classical
  let J := Ideal.span (Set.range (fun i => (f i).map (algebraMap R K)))
  let q := Submodule.IsPrincipal.generator J
  by_contra hbad
  have hu : ¬ IsUnit q := fun h => hbad (J.eq_top_of_isUnit_mem (Submodule.IsPrincipal.generator_mem J) h)
  obtain ⟨p, _, hirr, hpq⟩ := q.exists_monic_irreducible_factor hu
  obtain ⟨d, hprim, hd⟩ := primitive_model (R := R) p hirr.ne_zero
  have hD (i : ι) : d ∣ f i := by
    apply hprim.dvd_of_fraction_map_dvd_fraction_map (K := K)
    apply hd.dvd.trans (hpq.trans ?_)
    exact (Submodule.IsPrincipal.mem_iff_generator_dvd J).mp (Ideal.subset_span (Set.mem_range_self i))
  have hdeg : d.natDegree = p.natDegree := by
    rw [← Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective R K) d]
    exact natDegree_eq_of_degree_eq (degree_eq_degree_of_associated hd)
  exact hirr.natDegree_pos.ne' (hdeg.symm.trans (hcommon d hD))

theorem clear_denominators [Fintype ι] (f : ι → R[X])
    (hspan : Ideal.span (Set.range (fun i => (f i).map (algebraMap R K))) = ⊤) :
    ∃ g : R, g ≠ 0 ∧ ∃ u : ι → R[X], ∑ i, u i * f i = C g := by
  classical
  let : Algebra R[X] K[X] := Polynomial.algebra R K
  let : IsLocalization (R⁰.map (C : R →+* R[X])) K[X] := Polynomial.isLocalization R⁰ K
  let J := Ideal.span (Set.range f)
  have hm : J.map (algebraMap R[X] K[X]) = ⊤ := by
    rw [show J = Ideal.span (Set.range f) from rfl, Ideal.map_span, ← Set.range_comp]
    exact hspan
  have hone : (algebraMap R[X] K[X]) 1 ∈ J.map (algebraMap R[X] K[X]) := hm ▸ Submodule.mem_top
  obtain ⟨d, hd, hJ⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff
    (R⁰.map (C : R →+* R[X])) K[X] J 1).mp hone
  obtain ⟨g, hg, rfl⟩ := hd
  have hCg : C g ∈ J := by simpa only [mul_one] using hJ
  exact ⟨g, mem_nonZeroDivisors_iff_ne_zero.mp hg, Ideal.mem_span_range_iff_exists_fun.mp hCg⟩

theorem integral_certificate [Fintype ι] [NormalizedGCDMonoid R] (f : ι → R[X])
    (hcommon : ∀ d : R[X], (∀ i, d ∣ f i) → d.natDegree = 0) :
    ∃ g : R, g ≠ 0 ∧ ∃ u : ι → R[X], ∑ i, u i * f i = C g :=
  clear_denominators (K := FractionRing R) f (span_top_over_fraction_field f hcommon)

theorem specialization_dvd {A S : Type*} [CommRing A] [CommRing S] [Fintype ι]
    (f u : ι → A[X]) (g : A) (h : ∑ i, u i * f i = C g) (φ : A →+* S) (t D : S)
    (hd : ∀ i, D ∣ (f i).eval₂ φ t) : D ∣ φ g := by
  have he := congrArg (Polynomial.eval₂RingHom φ t) h
  change (Polynomial.eval₂RingHom φ t) (∑ i, u i * f i) = _ at he
  simp only [map_sum, map_mul, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C] at he
  rw [← he]
  exact Finset.dvd_sum (fun i _ => dvd_mul_of_dvd_right (hd i) _)

variable {σ τ : Type*} [Fintype ι]

theorem option_certificate (f : ι → MvPolynomial (Option σ) ℤ)
    (hcommon : ∀ d : MvPolynomial (Option σ) ℤ, (∀ i, d ∣ f i) → d = MvPolynomial.C (d.coeff 0)) :
    ∃ g : MvPolynomial σ ℤ, g ≠ 0 ∧ ∃ u : ι → (MvPolynomial σ ℤ)[X],
      ∑ i, u i * MvPolynomial.optionEquivLeft ℤ σ (f i) = C g := by
  classical
  let e := MvPolynomial.optionEquivLeft ℤ σ
  let := Classical.arbitrary (NormalizedGCDMonoid (MvPolynomial σ ℤ))
  apply integral_certificate (fun i => e (f i))
  intro d hdiv
  have he := hcommon (e.symm d) (fun i => by
    have h := map_dvd e.symm (hdiv i)
    simpa only [AlgEquiv.symm_apply_apply] using h)
  have hd := congrArg e he
  rw [AlgEquiv.apply_symm_apply] at hd
  rw [hd, show e = MvPolynomial.optionEquivLeft ℤ σ from rfl, MvPolynomial.optionEquivLeft_C]
  exact natDegree_C _

theorem option_elimination (f : ι → MvPolynomial (Option σ) ℤ)
    (hcommon : ∀ d : MvPolynomial (Option σ) ℤ, (∀ i, d ∣ f i) → d = MvPolynomial.C (d.coeff 0)) :
    ∃ g : MvPolynomial σ ℤ, g ≠ 0 ∧ ∀ (y : σ → ℤ) (t D : ℤ),
      (∀ i, D ∣ MvPolynomial.eval (fun j => j.elim t y) (f i)) → D ∣ MvPolynomial.eval y g := by
  obtain ⟨g,hg,u,hu⟩ := option_certificate f hcommon
  refine ⟨g,hg,fun y t D hd => ?_⟩
  apply specialization_dvd (fun i => MvPolynomial.optionEquivLeft ℤ σ (f i)) u g hu
    (MvPolynomial.eval y) t D
  intro i
  simpa only [MvPolynomial.optionEquivLeft_elim_eval, Polynomial.eval_map] using hd i

theorem coordinate_elimination (e : τ ≃ Option σ) (f : ι → MvPolynomial τ ℤ)
    (hcommon : ∀ d : MvPolynomial τ ℤ, (∀ i, d ∣ f i) → d = MvPolynomial.C (d.coeff 0)) :
    ∃ g : MvPolynomial σ ℤ, g ≠ 0 ∧ ∀ (x : τ → ℤ) (D : ℤ),
      (∀ i, D ∣ MvPolynomial.eval x (f i)) → D ∣ MvPolynomial.eval (fun j => x (e.symm (some j))) g := by
  let E := MvPolynomial.renameEquiv ℤ e
  have hE : ∀ d : MvPolynomial (Option σ) ℤ, (∀ i, d ∣ E (f i)) → d = MvPolynomial.C (d.coeff 0) := by
    intro d hdiv
    have he := hcommon (E.symm d) (fun i => by
      have h := map_dvd E.symm (hdiv i)
      simpa only [AlgEquiv.symm_apply_apply] using h)
    have hd := congrArg E he
    rw [AlgEquiv.apply_symm_apply, show E = MvPolynomial.renameEquiv ℤ e from rfl,
      MvPolynomial.renameEquiv_apply, MvPolynomial.rename_C] at hd
    rw [hd, MvPolynomial.coeff_zero_C]
  obtain ⟨g,hg,helim⟩ := option_elimination (fun i => E (f i)) hE
  refine ⟨g,hg,fun x D hd => ?_⟩
  apply helim (fun j => x (e.symm (some j))) (x (e.symm none)) D
  intro i
  have hx : (fun j : Option σ => j.elim (x (e.symm none)) (fun j => x (e.symm (some j)))) =
      x ∘ e.symm := by funext j; cases j <;> rfl
  rw [hx, show E = MvPolynomial.renameEquiv ℤ e from rfl, MvPolynomial.renameEquiv_apply,
    MvPolynomial.eval_rename, Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]
  exact hd i

theorem eliminate_one (j : τ) (f : ι → MvPolynomial τ ℤ)
    (hcommon : ∀ d : MvPolynomial τ ℤ, (∀ i, d ∣ f i) → d = MvPolynomial.C (d.coeff 0)) :
    ∃ g : MvPolynomial {a // a ≠ j} ℤ, g ≠ 0 ∧ ∀ (x : τ → ℤ) (D : ℤ),
      (∀ i, D ∣ MvPolynomial.eval x (f i)) → D ∣ MvPolynomial.eval (fun a => x a.val) g := by
  classical
  exact coordinate_elimination (Equiv.optionSubtypeNe j).symm f hcommon

end
end MaynardElimination

namespace MaynardElimination

open MvPolynomial MaynardActualMinor

noncomputable section

variable {ι τ : Type*}

theorem minor_coordinate_elimination {n k m : ℕ} (hkn : k ≤ n) (hm : 2*k < m) (hn : 0 < n)
    (θ : ℤ) (hθ : θ ≠ 0) (v : Fin m → Fin n → ℤ) (hv : LinearIndependent ℤ v)
    (j : Fin m ⊕ Fin m) :
    ∃ g : MvPolynomial {a // a ≠ j} ℤ, g ≠ 0 ∧ ∀ (x : Fin m ⊕ Fin m → ℤ) (D : ℤ),
      (∀ i : (Fin k ⊕ Fin k) ↪ Fin n, D ∣ eval x ((rawParameterTail hkn θ v).submatrix id i).det) →
        D ∣ eval (fun a => x a.val) g := by
  classical
  exact eliminate_one j (fun i : (Fin k ⊕ Fin k) ↪ Fin n =>
    ((rawParameterTail hkn θ v).submatrix id i).det)
    (integer_common_factor_constant hkn hm hn θ hθ v hv)

variable [DecidableEq τ]

def lineVariables {R : Type*} [CommRing R] (j : τ) (w : τ → R) (i : τ) : MvPolynomial τ R :=
  (if i = j then 0 else X i) + C (w i) * X j

private def inverseVariables (j : τ) (w : τ → ℚ) (i : τ) : MvPolynomial τ ℚ :=
  if i = j then C ((w j)⁻¹) * X j else X i - C (w i) * (C ((w j)⁻¹) * X j)

private theorem line_bind_inverse (j : τ) (w : τ → ℚ) (hw : w j ≠ 0)
    (p : MvPolynomial τ ℚ) : bind₁ (inverseVariables j w) (bind₁ (lineVariables j w) p) = p := by
  have hunit : C (w j) * C ((w j)⁻¹) = (1 : MvPolynomial τ ℚ) := by
    rw [← map_mul, mul_inv_cancel₀ hw, map_one]
  have h : (fun i => bind₁ (inverseVariables j w) (lineVariables j w i)) = X := by
    funext i
    by_cases hi : i = j
    · subst i
      simp [lineVariables, inverseVariables, ← mul_assoc, hunit]
    · simp [lineVariables, inverseVariables, hi]
  rw [bind₁_bind₁, h, bind₁_X_left]
  rfl

private theorem inverse_bind_line (j : τ) (w : τ → ℚ) (hw : w j ≠ 0)
    (p : MvPolynomial τ ℚ) : bind₁ (lineVariables j w) (bind₁ (inverseVariables j w) p) = p := by
  have hunit : C ((w j)⁻¹) * C (w j) = (1 : MvPolynomial τ ℚ) := by
    rw [← map_mul, inv_mul_cancel₀ hw, map_one]
  have h : (fun i => bind₁ (lineVariables j w) (inverseVariables j w i)) = X := by
    funext i
    by_cases hi : i = j
    · subst i
      simp [lineVariables, inverseVariables, ← mul_assoc, hunit]
    · have hx : C ((w j)⁻¹) * (C (w j) * X j) = X j := by rw [← mul_assoc,hunit,one_mul]
      simp [lineVariables, inverseVariables, hi, hx]
  rw [bind₁_bind₁, h, bind₁_X_left]
  rfl

theorem line_common_factor_constant (j : τ) (w : τ → ℤ) (hw : w j ≠ 0) (f : ι → MvPolynomial τ ℤ)
    (hcommon : ∀ g : MvPolynomial τ ℚ, (∀ i, g ∣ MvPolynomial.map (Int.castRingHom ℚ) (f i)) → IsUnit g)
    (d : MvPolynomial τ ℤ) (hdiv : ∀ i, d ∣ bind₁ (lineVariables j w) (f i)) :
    d = C (d.coeff 0) := by
  let φ := Int.castRingHom ℚ
  let v := φ ∘ w
  have hv : v j ≠ 0 := by simpa [v,φ] using hw
  have hline : (fun i => MvPolynomial.map φ (lineVariables j w i)) = lineVariables j v := by
    funext i
    by_cases hi : i = j <;> simp [lineVariables, hi, v]
  let D := MvPolynomial.map φ d
  have hUD : IsUnit (bind₁ (inverseVariables j v) D) := by
    apply hcommon
    intro i
    have hd := map_dvd (MvPolynomial.map (σ := τ) φ) (hdiv i)
    rw [map_bind₁, hline] at hd
    have hx := map_dvd (bind₁ (inverseVariables j v)) hd
    rw [line_bind_inverse j v hv] at hx
    exact hx
  have hU := hUD.map (bind₁ (lineVariables j v))
  rw [inverse_bind_line j v hv] at hU
  exact constant_of_map_unit φ Int.cast_injective d hU

theorem directional_elimination [Fintype ι] (j : τ) (w : τ → ℤ) (hw : w j ≠ 0) (f : ι → MvPolynomial τ ℤ)
    (hcommon : ∀ g : MvPolynomial τ ℚ, (∀ i, g ∣ MvPolynomial.map (Int.castRingHom ℚ) (f i)) → IsUnit g) :
    ∃ g : MvPolynomial {a // a ≠ j} ℤ, g ≠ 0 ∧ ∀ (y : τ → ℤ) (D : ℤ),
      (∀ i, D ∣ eval (fun a => (if a = j then 0 else y a) + w a * y j) (f i)) →
        D ∣ eval (fun a => y a.val) g := by
  obtain ⟨g,hg,h⟩ := eliminate_one j (fun i => bind₁ (lineVariables j w) (f i))
    (line_common_factor_constant j w hw f hcommon)
  refine ⟨g,hg,fun y D hd => h y D ?_⟩
  intro i
  have hx : (fun a => eval y (lineVariables j w a)) =
      (fun a => (if a = j then 0 else y a) + w a * y j) := by
    funext a
    by_cases ha : a = j <;> simp [lineVariables, ha]
  change D ∣ eval₂Hom (RingHom.id ℤ) y (bind₁ (lineVariables j w) (f i))
  rw [eval₂Hom_bind₁]
  change D ∣ eval (fun a => eval y (lineVariables j w a)) (f i)
  rw [hx]
  exact hd i

theorem minor_rational_unit {n k m : ℕ} (hkn : k ≤ n) (hm : 2*k < m) (hn : 0 < n)
    (θ : ℤ) (hθ : θ ≠ 0) (v : Fin m → Fin n → ℤ) (hv : LinearIndependent ℤ v)
    (g : MvPolynomial (Fin m ⊕ Fin m) ℚ)
    (hg : ∀ i : (Fin k ⊕ Fin k) ↪ Fin n, g ∣ MvPolynomial.map (Int.castRingHom ℚ)
      ((rawParameterTail hkn θ v).submatrix id i).det) : IsUnit g := by
  let φ := Int.castRingHom ℚ
  have hv' : LinearIndependent ℚ (fun i l => φ (v i l)) := linearIndependent_algebraMap_comp_iff.mpr hv
  have hn' : (n:ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have hθ' : φ θ ≠ 0 := by simpa [φ] using hθ
  apply common_minor_unit hkn hm hn' (φ θ) hθ' _ hv' g
  intro i
  change g ∣ ((rawParameterTail hkn (φ θ) (fun a b => φ (v a b))).submatrix id i).det
  rw [← map_rawParameterTail]
  have h := hg i
  rw [RingHom.map_det] at h
  exact h

theorem minor_directional_elimination {n k m : ℕ} (hkn : k ≤ n) (hm : 2*k < m) (hn : 0 < n)
    (θ : ℤ) (hθ : θ ≠ 0) (v : Fin m → Fin n → ℤ) (hv : LinearIndependent ℤ v)
    (j : Fin m ⊕ Fin m) (w : Fin m ⊕ Fin m → ℤ) (hw : w j ≠ 0) :
    ∃ g : MvPolynomial {a // a ≠ j} ℤ, g ≠ 0 ∧ ∀ (y : Fin m ⊕ Fin m → ℤ) (D : ℤ),
      (∀ i : (Fin k ⊕ Fin k) ↪ Fin n, D ∣ eval (fun a => (if a = j then 0 else y a) + w a * y j)
        ((rawParameterTail hkn θ v).submatrix id i).det) →
        D ∣ eval (fun a => y a.val) g := by
  classical
  exact directional_elimination j w hw (fun i : (Fin k ⊕ Fin k) ↪ Fin n =>
    ((rawParameterTail hkn θ v).submatrix id i).det) (minor_rational_unit hkn hm hn θ hθ v hv)

theorem minor_homogeneous {n k m : ℕ} (hkn : k ≤ n) (θ : ℤ)
    (v : Fin m → Fin n → ℤ) (cols : (Fin k ⊕ Fin k) ↪ Fin n) :
    ((rawParameterTail hkn θ v).submatrix id cols).det.IsHomogeneous (2*k) := by
  classical
  let c := fun (s : Fin m → Fin m ⊕ Fin m) (l : ℕ) =>
    if h : l < n then ∑ i, X (s i) * C (v i ⟨l,h⟩) else 0
  have hc (s : Fin m → Fin m ⊕ Fin m) (l : ℕ) : (c s l).IsHomogeneous 1 := by
    dsimp only [c]
    split
    · apply IsHomogeneous.sum
      intro i _
      rw [mul_comm]
      exact isHomogeneous_C_mul_X _ _
    · exact isHomogeneous_zero _ _ _
  have hrow (i : Fin k ⊕ Fin k) (a : Fin n) :
      (rawParameterTail hkn θ v i a).IsHomogeneous 1 := by
    change (MaynardSplitRows.rawTail hkn (C θ) (c Sum.inl) (c Sum.inr) i a).IsHomogeneous 1
    cases i <;>
      simp only [MaynardSplitRows.rawTail, MaynardSplitRows.rawMatrix, Matrix.of_apply,
        Sum.elim_inl, Sum.elim_inr] <;>
      split <;> first | exact hc _ _ | exact (hc _ _).C_mul _
  rw [Matrix.det_apply]
  apply IsHomogeneous.sum
  intro π _
  have hp := IsHomogeneous.prod Finset.univ
    (fun i => rawParameterTail hkn θ v (π i) (cols i)) (fun _ => 1) (fun i _ => hrow _ _)
  have hp' : (∏ i, rawParameterTail hkn θ v (π i) (cols i)).IsHomogeneous (2*k) := by
    simpa [two_mul] using hp
  rw [Units.smul_def, zsmul_eq_mul, ← map_intCast (C : ℤ →+* MvPolynomial (Fin m ⊕ Fin m) ℤ)]
  exact hp'.C_mul _

theorem minor_code_elimination {n k m : ℕ} (hkn : k ≤ n) (hm : 2*k < m) (hn : 0 < n)
    (θ : ℤ) (hθ : θ ≠ 0) (v : Fin m → Fin n → ℤ) (hv : LinearIndependent ℤ v)
    (j : Fin m ⊕ Fin m) (w : Fin m ⊕ Fin m → ℤ) (hw : w j ≠ 0) :
    ∃ g : MvPolynomial {a // a ≠ j} ℤ, g ≠ 0 ∧ ∀ (x : Fin m ⊕ Fin m → ℤ) (D : ℤ),
      (∀ i : (Fin k ⊕ Fin k) ↪ Fin n, D ∣ eval x ((rawParameterTail hkn θ v).submatrix id i).det) →
        D ∣ eval (fun a => w j * x a.val - w a.val * x j) g := by
  obtain ⟨g,hg,h⟩ := minor_directional_elimination hkn hm hn θ hθ v hv j w hw
  refine ⟨g,hg,fun x D hd => ?_⟩
  let y := fun a => if a = j then x j else w j * x a - w a * x j
  have hrest : (fun a : {a // a ≠ j} => w j * x a.val - w a.val * x j) = fun a => y a.val := by
    funext a
    simp [y,a.property]
  rw [hrest]
  apply h y D
  intro i
  have he : (fun a => (if a = j then 0 else y a) + w a * y j) = w j • x := by
    funext a
    by_cases ha : a = j <;> simp [y,ha]
  rw [he, (minor_homogeneous hkn θ v i).eval_smul]
  exact dvd_mul_of_dvd_right (hd i) _

def lineFamily (j : τ) (w : τ → ℤ) (F : MvPolynomial τ ℤ) :
    MvPolynomial (Option {a // a ≠ j}) ℤ :=
  rename (Equiv.optionSubtypeNe j).symm (bind₁ (lineVariables j w) F)

def linePolynomial (j : τ) (w : τ → ℤ) (F : MvPolynomial τ ℤ) :
    Polynomial (MvPolynomial {a // a ≠ j} ℤ) :=
  optionEquivLeft ℤ _ (lineFamily j w F)

variable {d : ℕ} {F : MvPolynomial τ ℤ}

theorem lineFamily_homogeneous (j : τ) (w : τ → ℤ) (hF : F.IsHomogeneous d) :
    (lineFamily j w F).IsHomogeneous d := by
  have hx (i : τ) : (lineVariables j w i).IsHomogeneous 1 := by
    apply IsHomogeneous.add _ (isHomogeneous_C_mul_X _ _)
    split
    · exact isHomogeneous_zero _ _ _
    · exact isHomogeneous_X _ _
  have hh := hF.aeval (lineVariables j w) hx
  rw [one_mul, aeval_eq_bind₁] at hh
  exact hh.rename_isHomogeneous

theorem linePolynomial_degree_le (j : τ) (w : τ → ℤ) (hF : F.IsHomogeneous d) :
    (linePolynomial j w F).natDegree ≤ d := by
  rw [linePolynomial, natDegree_optionEquivLeft]
  exact (degreeOf_le_totalDegree _ _).trans (lineFamily_homogeneous j w hF).totalDegree_le

theorem linePolynomial_coeff_degree (j : τ) (w : τ → ℤ) (hF : F.IsHomogeneous d) (i : ℕ) :
    ((linePolynomial j w F).coeff i).totalDegree ≤ d-i := by
  have ht := (lineFamily_homogeneous j w hF).totalDegree_le
  by_cases h : i ≤ (lineFamily j w F).totalDegree
  · have hc := totalDegree_coeff_optionEquivLeft_add_le ℤ _ (lineFamily j w F) i h
    rw [linePolynomial]
    omega
  · have hn : (linePolynomial j w F).natDegree < i := by
      rw [linePolynomial,natDegree_optionEquivLeft]
      exact (degreeOf_le_totalDegree _ _).trans_lt (not_le.mp h)
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hn, totalDegree_zero]
    exact Nat.zero_le _

theorem eval_linePolynomial (j : τ) (w : τ → ℤ) (F : MvPolynomial τ ℤ)
    (y : {a // a ≠ j} → ℤ) (t : ℤ) :
    Polynomial.eval₂ (eval y) t (linePolynomial j w F) =
      eval (fun i => (if hi : i = j then 0 else y ⟨i,hi⟩) + w i * t) F := by
  rw [linePolynomial, ← Polynomial.eval_map, ← optionEquivLeft_elim_eval, lineFamily, eval_rename]
  let x := (fun a => Option.elim a t y) ∘ (Equiv.optionSubtypeNe j).symm
  change eval₂Hom (RingHom.id ℤ) x (bind₁ (lineVariables j w) F) = _
  rw [eval₂Hom_bind₁]
  change eval (fun i => eval x (lineVariables j w i)) F = _
  have hx : x j = t := by simp [x]
  congr 2
  funext i
  by_cases hi : i = j
  · simp [lineVariables,hi,hx]
  · have hxi : x i = y ⟨i,hi⟩ := by simp [x,Equiv.optionSubtypeNe_symm_of_ne hi]
    simp [lineVariables,hi,hx,hxi]

theorem linePolynomial_coeff (j : τ) (w : τ → ℤ) (hF : F.IsHomogeneous d) :
    (linePolynomial j w F).coeff d = C (eval w F) := by
  let φ := eval (0 : {a // a ≠ j} → ℤ)
  have hmap : (linePolynomial j w F).map φ = Polynomial.C (eval w F) * Polynomial.X^d := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply Set.infinite_univ.mono
    intro t _
    change Polynomial.eval t _ = Polynomial.eval t _
    rw [Polynomial.eval_map, show φ = eval 0 from rfl, eval_linePolynomial,
      Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X]
    have he : (fun i => (if hi : i = j then (0 : ℤ) else (0 : {a // a ≠ j} → ℤ) ⟨i,hi⟩) + w i * t)
        = t • w := by
      funext i
      by_cases hi : i = j <;> simp [hi,mul_comm]
    rw [he,hF.eval_smul,mul_comm]
  have hc := congrArg (fun P : Polynomial ℤ => P.coeff d) hmap
  simp only [Polynomial.coeff_map,Polynomial.coeff_C_mul_X_pow,ite_true] at hc
  have hd : ((linePolynomial j w F).coeff d).totalDegree = 0 :=
    Nat.eq_zero_of_le_zero (by simpa using linePolynomial_coeff_degree j w hF d)
  have he := totalDegree_eq_zero_iff_eq_C.mp hd
  rw [he] at hc ⊢
  rw [show φ = eval 0 from rfl, eval_C] at hc
  exact congrArg C hc

theorem linePolynomial_degree (j : τ) (w : τ → ℤ) (hF : F.IsHomogeneous d) (hw : eval w F ≠ 0) :
    (linePolynomial j w F).natDegree = d := by
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero (linePolynomial_degree_le j w hF)
  rw [linePolynomial_coeff j w hF]
  exact C_ne_zero.mpr hw

theorem eval_linePolynomial_code (j : τ) (w : τ → ℤ) (hF : F.IsHomogeneous d) (x : τ → ℤ) :
    Polynomial.eval₂ (eval (fun a : {a // a ≠ j} => w j * x a.val - w a.val * x j)) (x j)
      (linePolynomial j w F) = w j ^ d * eval x F := by
  rw [eval_linePolynomial]
  have he : (fun i => (if hi : i = j then 0 else w j * x i - w i * x j) + w i * x j)
      = w j • x := by
    funext i
    by_cases hi : i = j <;> simp [hi]
  rw [he,hF.eval_smul]

theorem line_common_degree_zero (j : τ) (w : τ → ℤ) (hw : w j ≠ 0) (f : ι → MvPolynomial τ ℤ)
    (hcommon : ∀ g : MvPolynomial τ ℚ, (∀ i, g ∣ MvPolynomial.map (Int.castRingHom ℚ) (f i)) → IsUnit g)
    (P : Polynomial (MvPolynomial {a // a ≠ j} ℤ)) (hd : ∀ i, P ∣ linePolynomial j w (f i)) :
    P.natDegree = 0 := by
  let E := (renameEquiv ℤ (Equiv.optionSubtypeNe j).symm).trans (optionEquivLeft ℤ _)
  have he := line_common_factor_constant j w hw f hcommon (E.symm P) (fun i => by
    have h : P ∣ E (bind₁ (lineVariables j w) (f i)) := hd i
    simpa only [AlgEquiv.symm_apply_apply] using map_dvd E.symm h)
  have hP := congrArg E he
  rw [AlgEquiv.apply_symm_apply] at hP
  rw [hP]
  simp only [E, AlgEquiv.trans_apply, renameEquiv_apply, rename_C, optionEquivLeft_C,
    Polynomial.natDegree_C]

theorem minor_line_common_degree_zero {n k m : ℕ} (hkn : k ≤ n) (hm : 2*k < m) (hn : 0 < n)
    (θ : ℤ) (hθ : θ ≠ 0) (v : Fin m → Fin n → ℤ) (hv : LinearIndependent ℤ v)
    (j : Fin m ⊕ Fin m) (w : Fin m ⊕ Fin m → ℤ) (hw : w j ≠ 0)
    (P : Polynomial (MvPolynomial {a // a ≠ j} ℤ))
    (hd : ∀ i : (Fin k ⊕ Fin k) ↪ Fin n,
      P ∣ linePolynomial j w ((rawParameterTail hkn θ v).submatrix id i).det) : P.natDegree = 0 :=
  line_common_degree_zero j w hw (fun i : (Fin k ⊕ Fin k) ↪ Fin n =>
    ((rawParameterTail hkn θ v).submatrix id i).det) (minor_rational_unit hkn hm hn θ hθ v hv) P hd

end
end MaynardElimination
