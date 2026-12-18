import Mathlib

open scoped Matrix

namespace LeinsterMatrix

section RankOne
variable {K V : Type*} [Field K] [CharP K 2] [AddCommGroup V] [Module K V]

def rankOnePerturbation (A : V ≃ₗ[K] V) (u : V) (ell : V →ₗ[K] K) : V →ₗ[K] V :=
  A.toLinearMap + ell.smulRight u

 
theorem rankOne_kernel_iff (A : V ≃ₗ[K] V) (u : V) (ell : V →ₗ[K] K) (x : V) :
    rankOnePerturbation A u ell x = 0 ↔ x = ell x • A.symm u := by
  constructor
  · intro hx
    have hAx : A x = ell x • u := by
      simpa only [rankOnePerturbation, LinearMap.add_apply, LinearEquiv.coe_coe,
        LinearMap.smulRight_apply, add_eq_zero_iff_eq_neg, ← neg_smul,
        CharTwo.neg_eq] using hx
    calc
      x = A.symm (A x) := (A.symm_apply_apply x).symm
      _ = A.symm (ell x • u) := congrArg A.symm hAx
      _ = ell x • A.symm u := A.symm.map_smul _ _
  · intro hx
    have hAx : A x = ell x • u := by
      simpa only [map_smul, LinearEquiv.apply_symm_apply] using congrArg A hx
    change A x + ell x • u = 0
    rw [hAx, ← add_smul, CharTwo.add_self_eq_zero, zero_smul]

 
theorem rankOne_ker_eq_bot (A : V ≃ₗ[K] V) (u : V) (ell : V →ₗ[K] K)
    (htau : ell (A.symm u) = 0) :
    LinearMap.ker (rankOnePerturbation A u ell) = ⊥ := by
  ext x
  simp only [LinearMap.mem_ker, Submodule.mem_bot]
  constructor
  · intro hx
    have heq := (rankOne_kernel_iff A u ell x).mp hx
    have hell : ell x = 0 := by
      have := congrArg ell heq
      simpa [htau] using this
    simpa [hell] using heq
  · intro hx
    subst x
    simp

 
theorem rankOne_ker_eq_span (A : V ≃ₗ[K] V) (u : V) (ell : V →ₗ[K] K)
    (htau : ell (A.symm u) = 1) :
    LinearMap.ker (rankOnePerturbation A u ell) = K ∙ (A.symm u) := by
  ext x
  simp only [LinearMap.mem_ker, Submodule.mem_span_singleton]
  constructor
  · intro hx
    exact ⟨ell x, ((rankOne_kernel_iff A u ell x).mp hx).symm⟩
  · rintro ⟨c, rfl⟩
    apply (rankOne_kernel_iff A u ell _).mpr
    simp [htau]

theorem rankOne_ker_finrank_zero (A : V ≃ₗ[K] V) (u : V) (ell : V →ₗ[K] K)
    (htau : ell (A.symm u) = 0) :
    Module.finrank K (LinearMap.ker (rankOnePerturbation A u ell)) = 0 := by
  rw [rankOne_ker_eq_bot A u ell htau]
  simp

theorem rankOne_ker_finrank_one (A : V ≃ₗ[K] V) (u : V) (ell : V →ₗ[K] K)
    (htau : ell (A.symm u) = 1) :
    Module.finrank K (LinearMap.ker (rankOnePerturbation A u ell)) = 1 := by
  rw [rankOne_ker_eq_span A u ell htau]
  apply finrank_span_singleton
  intro hv
  simp [hv] at htau

end RankOne


end LeinsterMatrix


namespace LeinsterMatrix

 
def StrictLower {N : ℕ} {R : Type*} [Zero R] (T : Matrix (Fin N) (Fin N) R) : Prop :=
  ∀ i j, i.val ≤ j.val → T i j = 0

section Nilpotence
variable {N : ℕ} {R : Type*} [Ring R]

theorem strictLower_pow_entry (T : Matrix (Fin N) (Fin N) R) (hT : StrictLower T)
    (k : ℕ) : ∀ i j, i.val < j.val + k → (T ^ k) i j = 0 := by
  induction k with
  | zero =>
    intro i j hij
    have hne : i ≠ j := by intro h; subst j; omega
    simp [hne]
  | succ k ih =>
    intro i j hij
    rw [pow_succ, Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro l hl
    by_cases hlj : l.val ≤ j.val
    · rw [hT l j hlj, mul_zero]
    · have hil : i.val < l.val + k := by omega
      rw [ih i l hil, zero_mul]

theorem strictLower_pow_dimension (T : Matrix (Fin N) (Fin N) R) (hT : StrictLower T) :
    T ^ N = 0 := by
  ext i j
  apply strictLower_pow_entry T hT N
  have hi := i.isLt
  omega

theorem strictLower_isNilpotent (T : Matrix (Fin N) (Fin N) R) (hT : StrictLower T) :
    IsNilpotent T := ⟨N, strictLower_pow_dimension T hT⟩

theorem strictLower_isUnit_one_add (T : Matrix (Fin N) (Fin N) R) (hT : StrictLower T) :
    IsUnit (1 + T) := (strictLower_isNilpotent T hT).isUnit_one_add

end Nilpotence


end LeinsterMatrix

namespace LeinsterMatrix

section MatrixKernel
variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K] [CharP K 2]

noncomputable def matrixEquiv (A : Matrix ι ι K) (hA : IsUnit A) :
    (ι → K) ≃ₗ[K] (ι → K) :=
  { Matrix.mulVecLin A with
    invFun := Matrix.mulVec A⁻¹
    left_inv := by
      intro x
      change A⁻¹ *ᵥ (A *ᵥ x) = x
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A
        ((Matrix.isUnit_iff_isUnit_det A).mp hA), Matrix.one_mulVec]
    right_inv := by
      intro x
      change A *ᵥ (A⁻¹ *ᵥ x) = x
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A
        ((Matrix.isUnit_iff_isUnit_det A).mp hA), Matrix.one_mulVec] }

def endpointUpdate (p q : ι) : Matrix ι ι K :=
  Matrix.vecMulVec (Pi.single p 1) (Pi.single q 1)

omit [CharP K 2] in
theorem endpointUpdate_mulVec (p q : ι) (x : ι → K) :
    endpointUpdate p q *ᵥ x = x q • (Pi.single p 1 : ι → K) := by
  ext i
  simp [endpointUpdate, Matrix.mulVec, dotProduct, Matrix.vecMulVec,
    Pi.single_apply]

omit [CharP K 2] in
theorem endpointUpdate_linear (A : Matrix ι ι K) (hA : IsUnit A) (p q : ι) :
    Matrix.mulVecLin (A + endpointUpdate p q) =
      rankOnePerturbation (matrixEquiv A hA) (Pi.single p 1) (LinearMap.proj q) := by
  apply LinearMap.ext
  intro x
  change (A + endpointUpdate p q) *ᵥ x = A *ᵥ x + x q • (Pi.single p 1 : ι → K)
  rw [Matrix.add_mulVec, endpointUpdate_mulVec]

 
theorem matrix_kernel_iff (A : Matrix ι ι K) (hA : IsUnit A) (p q : ι) (x : ι → K) :
    (A + endpointUpdate p q) *ᵥ x = 0 ↔
      x = x q • (A⁻¹ *ᵥ (Pi.single p 1 : ι → K)) := by
  change Matrix.mulVecLin (A + endpointUpdate p q) x = 0 ↔ _
  rw [endpointUpdate_linear A hA p q]
  exact rankOne_kernel_iff (matrixEquiv A hA) _ (LinearMap.proj q) x

theorem matrix_ker_eq_bot (A : Matrix ι ι K) (hA : IsUnit A) (p q : ι)
    (htau : (A⁻¹ *ᵥ (Pi.single p 1 : ι → K)) q = 0) :
    LinearMap.ker (Matrix.mulVecLin (A + endpointUpdate p q)) = ⊥ := by
  rw [endpointUpdate_linear A hA p q]
  exact rankOne_ker_eq_bot (matrixEquiv A hA) _ (LinearMap.proj q) htau

theorem matrix_ker_eq_span (A : Matrix ι ι K) (hA : IsUnit A) (p q : ι)
    (htau : (A⁻¹ *ᵥ (Pi.single p 1 : ι → K)) q = 1) :
    LinearMap.ker (Matrix.mulVecLin (A + endpointUpdate p q)) =
      K ∙ (A⁻¹ *ᵥ (Pi.single p 1 : ι → K)) := by
  rw [endpointUpdate_linear A hA p q]
  exact rankOne_ker_eq_span (matrixEquiv A hA) _ (LinearMap.proj q) htau

theorem matrix_ker_finrank_one (A : Matrix ι ι K) (hA : IsUnit A) (p q : ι)
    (htau : (A⁻¹ *ᵥ (Pi.single p 1 : ι → K)) q = 1) :
    Module.finrank K (LinearMap.ker (Matrix.mulVecLin (A + endpointUpdate p q))) = 1 := by
  rw [endpointUpdate_linear A hA p q]
  exact rankOne_ker_finrank_one (matrixEquiv A hA) _ (LinearMap.proj q) htau

end MatrixKernel

section DAG
variable {N : ℕ} {K : Type*} [Field K] [CharP K 2]

theorem dag_kernel_iff (T : Matrix (Fin N) (Fin N) K) (hT : StrictLower T)
    (p q : Fin N) (x : Fin N → K) :
    (1 + T + endpointUpdate p q) *ᵥ x = 0 ↔
      x = x q • ((1 + T)⁻¹ *ᵥ (Pi.single p 1 : Fin N → K)) :=
  matrix_kernel_iff (1 + T) (strictLower_isUnit_one_add T hT) p q x

end DAG


end LeinsterMatrix

namespace LeinsterMatrix

section GeometricPaths
variable {N : ℕ} {K : Type*} [Field K] [CharP K 2]

 
theorem dag_inverse_eq_geometric (T : Matrix (Fin N) (Fin N) K) (hT : StrictLower T) :
    (1 + T)⁻¹ = ∑ k ∈ Finset.range N, T ^ k := by
  have hneg : -T = T := by
    ext i j
    exact CharTwo.neg_eq (T i j)
  have hprod : (∑ k ∈ Finset.range N, T ^ k) * (1 + T) = 1 := by
    simpa [sub_eq_add_neg, hneg, strictLower_pow_dimension T hT] using
      (geom_sum_mul_neg T N)
  have hunit := strictLower_isUnit_one_add T hT
  have hdet := (Matrix.isUnit_iff_isUnit_det (1 + T)).mp hunit
  calc
    (1 + T)⁻¹ = 1 * (1 + T)⁻¹ := (one_mul _).symm
    _ = ((∑ k ∈ Finset.range N, T ^ k) * (1 + T)) * (1 + T)⁻¹ := by rw [hprod]
    _ = (∑ k ∈ Finset.range N, T ^ k) * ((1 + T) * (1 + T)⁻¹) := mul_assoc _ _ _
    _ = ∑ k ∈ Finset.range N, T ^ k := by rw [Matrix.mul_nonsing_inv _ hdet, mul_one]

 
def dagPathSum (T : Matrix (Fin N) (Fin N) K) (p q : Fin N) : K :=
  ∑ k ∈ Finset.range N, (T ^ k) q p

theorem dag_terminal_coord_eq_pathSum (T : Matrix (Fin N) (Fin N) K)
    (hT : StrictLower T) (p q : Fin N) :
    ((1 + T)⁻¹ *ᵥ (Pi.single p 1 : Fin N → K)) q = dagPathSum T p q := by
  rw [dag_inverse_eq_geometric T hT]
  simp [dagPathSum]

end GeometricPaths

section F2Dimensions

private theorem f2_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  have hx := x.val_lt
  have hv : x.val = 0 ∨ x.val = 1 := by omega
  rcases hv with hv | hv
  · left
    calc
      x = (x.val : ZMod 2) := x.natCast_zmod_val.symm
      _ = 0 := by rw [hv]; norm_num
  · right
    calc
      x = (x.val : ZMod 2) := x.natCast_zmod_val.symm
      _ = 1 := by rw [hv]; norm_num

theorem matrix_ker_finrank_f2 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι (ZMod 2)) (hA : IsUnit A) (p q : ι) :
    Module.finrank (ZMod 2) (LinearMap.ker (Matrix.mulVecLin (A + endpointUpdate p q))) =
      ((A⁻¹ *ᵥ (Pi.single p 1 : ι → ZMod 2)) q).val := by
  rcases f2_zero_or_one ((A⁻¹ *ᵥ (Pi.single p 1 : ι → ZMod 2)) q) with htau | htau
  · rw [matrix_ker_eq_bot A hA p q htau, htau]
    simp
  · rw [matrix_ker_finrank_one A hA p q htau, htau]
    rfl

 
theorem dag_ker_finrank (N : ℕ) (T : Matrix (Fin N) (Fin N) (ZMod 2))
    (hT : StrictLower T) (p q : Fin N) :
    Module.finrank (ZMod 2) (LinearMap.ker
      (Matrix.mulVecLin (1 + T + endpointUpdate p q))) = (dagPathSum T p q).val := by
  rw [← dag_terminal_coord_eq_pathSum T hT p q]
  exact matrix_ker_finrank_f2 (1 + T) (strictLower_isUnit_one_add T hT) p q

end F2Dimensions


end LeinsterMatrix

namespace LeinsterMatrix

section LeftKernel
variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K] [CharP K 2]

omit [Fintype ι] [CharP K 2] in
theorem endpointUpdate_transpose (p q : ι) :
    (endpointUpdate p q : Matrix ι ι K)ᵀ = endpointUpdate q p := by
  ext i j
  simp [endpointUpdate, Matrix.transpose_apply, Matrix.vecMulVec_apply, mul_comm]

omit [CharP K 2] in
theorem matrix_transpose_isUnit (A : Matrix ι ι K) (hA : IsUnit A) : IsUnit Aᵀ := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose]
  exact (Matrix.isUnit_iff_isUnit_det A).mp hA

omit [CharP K 2] in
theorem inverse_transpose_terminal_coord (A : Matrix ι ι K) (p q : ι) :
    ((Aᵀ)⁻¹ *ᵥ (Pi.single q 1 : ι → K)) p =
      (A⁻¹ *ᵥ (Pi.single p 1 : ι → K)) q := by
  rw [← Matrix.transpose_nonsing_inv]
  simp

 
theorem matrix_left_ker_eq_span (A : Matrix ι ι K) (hA : IsUnit A) (p q : ι)
    (htau : (A⁻¹ *ᵥ (Pi.single p 1 : ι → K)) q = 1) :
    LinearMap.ker (Matrix.mulVecLin (A + endpointUpdate p q)ᵀ) =
      K ∙ A⁻¹.row q := by
  rw [Matrix.transpose_add, endpointUpdate_transpose]
  have htau' := (inverse_transpose_terminal_coord A p q).trans htau
  have h := matrix_ker_eq_span Aᵀ (matrix_transpose_isUnit A hA) q p htau'
  simpa [← Matrix.transpose_nonsing_inv] using h

end LeftKernel

section LeftF2Dimension
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem matrix_left_ker_finrank_f2 (A : Matrix ι ι (ZMod 2)) (hA : IsUnit A) (p q : ι) :
    Module.finrank (ZMod 2) (LinearMap.ker (Matrix.mulVecLin (A + endpointUpdate p q)ᵀ)) =
      ((A⁻¹ *ᵥ (Pi.single p 1 : ι → ZMod 2)) q).val := by
  rw [Matrix.transpose_add, endpointUpdate_transpose,
    matrix_ker_finrank_f2 Aᵀ (matrix_transpose_isUnit A hA) q p,
    inverse_transpose_terminal_coord A p q]

theorem dag_left_ker_finrank (N : ℕ) (T : Matrix (Fin N) (Fin N) (ZMod 2))
    (hT : StrictLower T) (p q : Fin N) :
    Module.finrank (ZMod 2) (LinearMap.ker
      (Matrix.mulVecLin (1 + T + endpointUpdate p q)ᵀ)) = (dagPathSum T p q).val := by
  rw [← dag_terminal_coord_eq_pathSum T hT p q]
  exact matrix_left_ker_finrank_f2 (1 + T) (strictLower_isUnit_one_add T hT) p q

end LeftF2Dimension


end LeinsterMatrix

namespace LeinsterMatrix

section Invertibility
variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K] [CharP K 2]

 
theorem matrix_isUnit_of_tau_zero (A : Matrix ι ι K) (hA : IsUnit A) (p q : ι)
    (htau : (A⁻¹ *ᵥ (Pi.single p 1 : ι → K)) q = 0) :
    IsUnit (A + endpointUpdate p q) := by
  apply Matrix.mulVec_injective_iff_isUnit.mp
  exact LinearMap.ker_eq_bot.mp (matrix_ker_eq_bot A hA p q htau)

end Invertibility

section CommonKernels
variable {F K V : Type*} [Field K] [AddCommGroup V] [Module K V]

def commonKernel (D : F → (V →ₗ[K] V)) : Submodule K V := ⨅ f, LinearMap.ker (D f)

 
theorem commonKernel_eq_bot_of_member (D : F → (V →ₗ[K] V)) (f : F)
    (hf : LinearMap.ker (D f) = ⊥) : commonKernel D = ⊥ := by
  apply bot_unique
  exact (iInf_le (fun f => LinearMap.ker (D f)) f).trans hf.le

 
theorem commonKernel_eq_span [Nonempty F] (D : F → (V →ₗ[K] V)) (v : V)
    (hf : ∀ f, LinearMap.ker (D f) = K ∙ v) : commonKernel D = K ∙ v := by
  simp [commonKernel, hf]

end CommonKernels


end LeinsterMatrix


namespace LeinsterMatrix

section Block
variable {K V W : Type*} [Field K] [CharP K 2]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

include K in
private theorem module_neg_eq_self (x : V) : -x = x := by
  rw [← neg_one_smul K x, CharTwo.neg_eq (1 : K), one_smul]

include K in
private theorem module_add_eq_zero (x y : V) : x + y = 0 ↔ x = y := by
  rw [add_eq_zero_iff_eq_neg, module_neg_eq_self (K := K)]

 
def blockOperator (D : V →ₗ[K] V) (R : V →ₗ[K] W) (S : W →ₗ[K] V) :
    (V × W × W) →ₗ[K] (V × W × W) where
  toFun t := (D t.1 + S t.2.2, R t.1 + t.2.1, t.2.2)
  map_add' a b := by
    ext <;> simp [map_add, add_assoc, add_left_comm, add_comm]
  map_smul' c a := by
    ext <;> simp [map_smul, smul_add]

theorem block_kernel_iff (D : V →ₗ[K] V) (R : V →ₗ[K] W) (S : W →ₗ[K] V)
    (x : V) (y z : W) :
    blockOperator D R S (x,y,z) = 0 ↔ D x = 0 ∧ y = R x ∧ z = 0 := by
  change (D x + S z, R x + y, z) = (0,0,0) ↔ _
  simp only [Prod.mk.injEq]
  constructor
  · rintro ⟨hD, hR, hz⟩
    refine ⟨?_, ?_, hz⟩
    · simpa [hz] using hD
    · exact ((module_add_eq_zero (K := K) (R x) y).mp hR).symm
  · rintro ⟨hD, hy, hz⟩
    refine ⟨?_, ?_, hz⟩
    · simp [hD, hz]
    · exact (module_add_eq_zero (K := K) (R x) y).mpr hy.symm

 
noncomputable def blockKernelEquiv (D : V →ₗ[K] V) (R : V →ₗ[K] W) (S : W →ₗ[K] V) :
    LinearMap.ker (blockOperator D R S) ≃ₗ[K] LinearMap.ker D := {
    toFun := fun t => ⟨t.1.1,
      ((block_kernel_iff D R S t.1.1 t.1.2.1 t.1.2.2).mp t.2).1⟩
    invFun := fun x => ⟨(x.1, R x.1, 0),
      (block_kernel_iff D R S _ _ _).mpr ⟨x.2, rfl, rfl⟩⟩
    left_inv := by
      intro t
      apply Subtype.ext
      have ht := (block_kernel_iff D R S t.1.1 t.1.2.1 t.1.2.2).mp t.2
      exact Prod.ext rfl (Prod.ext ht.2.1.symm ht.2.2.symm)
    right_inv := by intro x; rfl
    map_add' := by intro a b; rfl
    map_smul' := by intro c a; rfl }

theorem blockKernel_finrank (D : V →ₗ[K] V) (R : V →ₗ[K] W) (S : W →ₗ[K] V) :
    Module.finrank K (LinearMap.ker (blockOperator D R S)) =
      Module.finrank K (LinearMap.ker D) :=
  (blockKernelEquiv D R S).finrank_eq

end Block

def familyKernel {F K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (D : F → (V →ₗ[K] V)) : Submodule K V := ⨅ f, LinearMap.ker (D f)

section CommonBlock
variable {F K V W : Type*} [Nonempty F] [Field K] [CharP K 2]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

 
noncomputable def commonBlockKernelEquiv (D : F → (V →ₗ[K] V))
    (R : V →ₗ[K] W) (S : W →ₗ[K] V) :
    familyKernel (fun f => blockOperator (D f) R S) ≃ₗ[K] familyKernel D := by
  classical
  exact {
    toFun := fun t => ⟨t.1.1, by
      apply (Submodule.mem_iInf _).mpr
      intro f
      have ht := ((Submodule.mem_iInf _).mp t.2) f
      exact ((block_kernel_iff (D f) R S t.1.1 t.1.2.1 t.1.2.2).mp ht).1⟩
    invFun := fun x => ⟨(x.1, R x.1, 0), by
      apply (Submodule.mem_iInf _).mpr
      intro f
      exact (block_kernel_iff (D f) R S _ _ _).mpr
        ⟨((Submodule.mem_iInf _).mp x.2) f, rfl, rfl⟩⟩
    left_inv := by
      intro t
      apply Subtype.ext
      let f : F := Classical.choice inferInstance
      have ht := (block_kernel_iff (D f) R S t.1.1 t.1.2.1 t.1.2.2).mp
        (((Submodule.mem_iInf _).mp t.2) f)
      exact Prod.ext rfl (Prod.ext ht.2.1.symm ht.2.2.symm)
    right_inv := by intro x; rfl
    map_add' := by intro a b; rfl
    map_smul' := by intro c a; rfl }

theorem commonBlockKernel_finrank (D : F → (V →ₗ[K] V))
    (R : V →ₗ[K] W) (S : W →ₗ[K] V) :
    Module.finrank K (familyKernel (fun f => blockOperator (D f) R S)) =
      Module.finrank K (familyKernel D) :=
  (commonBlockKernelEquiv D R S).finrank_eq

end CommonBlock


end LeinsterMatrix

namespace LeinsterMatrix

section VaryingBlock
variable {F K V W : Type*} [Field K] [CharP K 2]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

 
theorem commonBlockKernel_eq_bot_of_injective_sum
    (D : F → (V →ₗ[K] V)) (R : F → (V →ₗ[K] W)) (S : F → (W →ₗ[K] V))
    (f g : F) (hinj : Function.Injective (R f + R g)) :
    familyKernel (fun h => blockOperator (D h) (R h) (S h)) = ⊥ := by
  apply bot_unique
  intro t ht
  change t = 0
  have hf := (block_kernel_iff (D f) (R f) (S f) t.1 t.2.1 t.2.2).mp
    (((Submodule.mem_iInf _).mp ht) f)
  have hg := (block_kernel_iff (D g) (R g) (S g) t.1 t.2.1 t.2.2).mp
    (((Submodule.mem_iInf _).mp ht) g)
  have hR : (R f + R g) t.1 = 0 := by
    change R f t.1 + R g t.1 = 0
    rw [← hf.2.1, ← hg.2.1]
    exact (module_add_eq_zero (K := K) _ _).mpr rfl
  have hx : t.1 = 0 := hinj (by simpa using hR)
  apply Prod.ext hx
  exact Prod.ext (by simp [hf.2.1, hx]) hf.2.2

end VaryingBlock


end LeinsterMatrix

namespace LeinsterMatrix

section ZeroSlice
variable {K V W : Type*} [Field K]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

 
def zeroSliceOperator (D : V →ₗ[K] V) (R : V →ₗ[K] W) (S : W →ₗ[K] V) :
    (V × W × W) →ₗ[K] (V × W × W) where
  toFun t := (D t.1 + S t.2.2, R t.1, 0)
  map_add' a b := by
    ext <;> simp [map_add, add_assoc, add_left_comm, add_comm]
  map_smul' c a := by
    ext <;> simp [map_smul, smul_add]

theorem zeroSlice_kernel_iff (D : V →ₗ[K] V) (R : V →ₗ[K] W) (S : W →ₗ[K] V)
    (hR : Function.Injective R) (x : V) (y z : W) :
    zeroSliceOperator D R S (x,y,z) = 0 ↔ x = 0 ∧ S z = 0 := by
  constructor
  · intro ht
    have hRx : R x = 0 := congrArg (fun t : V × W × W => t.2.1) ht
    have hx : x = 0 := hR (by simpa using hRx)
    refine ⟨hx, ?_⟩
    have hfirst : D x + S z = 0 := congrArg (fun t : V × W × W => t.1) ht
    simpa [hx] using hfirst
  · rintro ⟨hx, hz⟩
    simp [zeroSliceOperator, hx, hz]

 
theorem zeroSlice_ker_independent (D E : V →ₗ[K] V) (R : V →ₗ[K] W) (S : W →ₗ[K] V)
    (hR : Function.Injective R) :
    LinearMap.ker (zeroSliceOperator D R S) = LinearMap.ker (zeroSliceOperator E R S) := by
  ext t
  exact (zeroSlice_kernel_iff D R S hR t.1 t.2.1 t.2.2).trans
    (zeroSlice_kernel_iff E R S hR t.1 t.2.1 t.2.2).symm

end ZeroSlice

section CommonZeroSlice
variable {F K V W : Type*} [Field K]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

 
theorem commonZeroSlice_ker_independent (D E : F → (V →ₗ[K] V))
    (R : F → (V →ₗ[K] W)) (S : F → (W →ₗ[K] V))
    (f : F) (hR : Function.Injective (R f)) :
    familyKernel (fun g => zeroSliceOperator (D g) (R g) (S g)) =
      familyKernel (fun g => zeroSliceOperator (E g) (R g) (S g)) := by
  have forward : ∀ (D E : F → (V →ₗ[K] V)) (t : V × W × W),
      t ∈ familyKernel (fun g => zeroSliceOperator (D g) (R g) (S g)) →
      t ∈ familyKernel (fun g => zeroSliceOperator (E g) (R g) (S g)) := by
    intro D E t ht
    have hf := ((Submodule.mem_iInf _).mp ht) f
    have hx := ((zeroSlice_kernel_iff (D f) (R f) (S f) hR t.1 t.2.1 t.2.2).mp hf).1
    apply (Submodule.mem_iInf _).mpr
    intro g
    have hg := ((Submodule.mem_iInf _).mp ht) g
    have hfirst : D g t.1 + S g t.2.2 = 0 := congrArg (fun t : V × W × W => t.1) hg
    have hS : S g t.2.2 = 0 := by simpa [hx] using hfirst
    change (E g t.1 + S g t.2.2, R g t.1, 0) = (0,0,0)
    simp [hx, hS]
  ext t
  exact ⟨forward D E t, forward E D t⟩

end CommonZeroSlice


end LeinsterMatrix

namespace LeinsterMatrix

section LeftBlock
variable {K V W : Type*} [Field K] [CharP K 2]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

 
def leftBlockOperator (D : V →ₗ[K] V) (R : V →ₗ[K] W) (S : W →ₗ[K] V) :
    (V × W × W) →ₗ[K] (V × W × W) where
  toFun t := (D t.1 + S t.2.1, t.2.1, R t.1 + t.2.2)
  map_add' a b := by
    ext <;> simp [map_add, add_assoc, add_left_comm, add_comm]
  map_smul' c a := by
    ext <;> simp [map_smul, smul_add]

theorem leftBlock_kernel_iff (D : V →ₗ[K] V) (R : V →ₗ[K] W) (S : W →ₗ[K] V)
    (x : V) (y z : W) :
    leftBlockOperator D R S (x,y,z) = 0 ↔ D x = 0 ∧ y = 0 ∧ z = R x := by
  have hswap : leftBlockOperator D R S (x,y,z) = 0 ↔ blockOperator D R S (x,z,y) = 0 := by
    change (D x + S y, y, R x + z) = (0,0,0) ↔ (D x + S y, R x + z, y) = (0,0,0)
    simp only [Prod.mk.injEq]
    tauto
  rw [hswap, block_kernel_iff]
  tauto

end LeftBlock

section CommonLeftBlock
variable {F K V W : Type*} [Nonempty F] [Field K] [CharP K 2]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

 
noncomputable def commonLeftBlockKernelEquiv (D : F → (V →ₗ[K] V))
    (R : V →ₗ[K] W) (S : W →ₗ[K] V) :
    familyKernel (fun f => leftBlockOperator (D f) R S) ≃ₗ[K] familyKernel D := by
  classical
  exact {
    toFun := fun t => ⟨t.1.1, by
      apply (Submodule.mem_iInf _).mpr
      intro f
      have ht := ((Submodule.mem_iInf _).mp t.2) f
      exact ((leftBlock_kernel_iff (D f) R S t.1.1 t.1.2.1 t.1.2.2).mp ht).1⟩
    invFun := fun x => ⟨(x.1, 0, R x.1), by
      apply (Submodule.mem_iInf _).mpr
      intro f
      exact (leftBlock_kernel_iff (D f) R S _ _ _).mpr
        ⟨((Submodule.mem_iInf _).mp x.2) f, rfl, rfl⟩⟩
    left_inv := by
      intro t
      apply Subtype.ext
      let f : F := Classical.choice inferInstance
      have ht := (leftBlock_kernel_iff (D f) R S t.1.1 t.1.2.1 t.1.2.2).mp
        (((Submodule.mem_iInf _).mp t.2) f)
      exact Prod.ext rfl (Prod.ext ht.2.1.symm ht.2.2.symm)
    right_inv := by intro x; rfl
    map_add' := by intro a b; rfl
    map_smul' := by intro c a; rfl }

theorem commonLeftBlockKernel_finrank (D : F → (V →ₗ[K] V))
    (R : V →ₗ[K] W) (S : W →ₗ[K] V) :
    Module.finrank K (familyKernel (fun f => leftBlockOperator (D f) R S)) =
      Module.finrank K (familyKernel D) :=
  (commonLeftBlockKernelEquiv D R S).finrank_eq

end CommonLeftBlock


end LeinsterMatrix

namespace LeinsterMatrix

section LeftZero
variable {K V W : Type*} [Field K]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

def swapTail : (V × W × W) ≃ₗ[K] (V × W × W) where
  toFun t := (t.1,t.2.2,t.2.1)
  invFun t := (t.1,t.2.2,t.2.1)
  left_inv _t := rfl
  right_inv _t := rfl
  map_add' _a _b := rfl
  map_smul' _c _a := rfl

 
def leftZeroSliceOperator (D : V →ₗ[K] V) (R : V →ₗ[K] W) (S : W →ₗ[K] V) :
    (V × W × W) →ₗ[K] (V × W × W) :=
  (swapTail (K := K)).toLinearMap ∘ₗ zeroSliceOperator D R S ∘ₗ (swapTail (K := K)).toLinearMap

end LeftZero

section CommonLeftZero
variable {F K V W : Type*} [Field K]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

theorem leftZeroSlice_common_mem_iff (D : F → (V →ₗ[K] V))
    (R : F → (V →ₗ[K] W)) (S : F → (W →ₗ[K] V)) (t : V × W × W) :
    t ∈ familyKernel (fun f => leftZeroSliceOperator (D f) (R f) (S f)) ↔
      swapTail (K := K) t ∈ familyKernel (fun f => zeroSliceOperator (D f) (R f) (S f)) := by
  simp only [familyKernel, Submodule.mem_iInf, LinearMap.mem_ker,
    leftZeroSliceOperator, LinearMap.comp_apply, LinearEquiv.coe_coe]
  apply forall_congr'
  intro f
  exact (swapTail (K := K)).map_eq_zero_iff

theorem commonLeftZeroSlice_ker_independent (D E : F → (V →ₗ[K] V))
    (R : F → (V →ₗ[K] W)) (S : F → (W →ₗ[K] V))
    (f : F) (hR : Function.Injective (R f)) :
    familyKernel (fun g => leftZeroSliceOperator (D g) (R g) (S g)) =
      familyKernel (fun g => leftZeroSliceOperator (E g) (R g) (S g)) := by
  ext t
  rw [leftZeroSlice_common_mem_iff, leftZeroSlice_common_mem_iff,
    commonZeroSlice_ker_independent D E R S f hR]

end CommonLeftZero

section CommonLeftVarying
variable {F K V W : Type*} [Field K] [CharP K 2]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

omit [CharP K 2] in
theorem leftBlock_common_mem_iff (D : F → (V →ₗ[K] V))
    (R : F → (V →ₗ[K] W)) (S : F → (W →ₗ[K] V)) (t : V × W × W) :
    t ∈ familyKernel (fun f => leftBlockOperator (D f) (R f) (S f)) ↔
      swapTail (K := K) t ∈ familyKernel (fun f => blockOperator (D f) (R f) (S f)) := by
  simp only [familyKernel, Submodule.mem_iInf, LinearMap.mem_ker]
  apply forall_congr'
  intro f
  have hswap : leftBlockOperator (D f) (R f) (S f) t =
      swapTail (K := K) (blockOperator (D f) (R f) (S f) (swapTail (K := K) t)) := rfl
  rw [hswap]
  exact (swapTail (K := K)).map_eq_zero_iff

theorem commonLeftBlockKernel_eq_bot_of_injective_sum
    (D : F → (V →ₗ[K] V)) (R : F → (V →ₗ[K] W)) (S : F → (W →ₗ[K] V))
    (f g : F) (hinj : Function.Injective (R f + R g)) :
    familyKernel (fun h => leftBlockOperator (D h) (R h) (S h)) = ⊥ := by
  ext t
  rw [leftBlock_common_mem_iff, commonBlockKernel_eq_bot_of_injective_sum D R S f g hinj]
  simp

end CommonLeftVarying


end LeinsterMatrix


namespace LeinsterMatrix

section PolynomialCode
variable {K : Type*} [Field K]

 
noncomputable def mulDegreeLT (a h : ℕ) (z : Polynomial.degreeLT K h) :
    Polynomial.degreeLT K a →ₗ[K] Polynomial.degreeLT K (a+h) where
  toFun x := ⟨(z.1 * x.1 : Polynomial K), by
    apply Polynomial.mem_degreeLT.mpr
    by_cases hz : z.1 = 0
    · simp [hz]
    by_cases hx : x.1 = 0
    · simp [hx]
    apply (Polynomial.natDegree_lt_iff_degree_lt (mul_ne_zero hz hx)).mp
    have hzdeg := (Polynomial.natDegree_lt_iff_degree_lt hz).mpr
      (Polynomial.mem_degreeLT.mp z.2)
    have hxdeg := (Polynomial.natDegree_lt_iff_degree_lt hx).mpr
      (Polynomial.mem_degreeLT.mp x.2)
    calc
      Polynomial.natDegree (z.1 * x.1) ≤ Polynomial.natDegree z.1 + Polynomial.natDegree x.1 :=
        Polynomial.natDegree_mul_le
      _ < h+a := Nat.add_lt_add hzdeg hxdeg
      _ = a+h := Nat.add_comm _ _⟩
  map_add' x y := by
    apply Subtype.ext
    exact mul_add _ _ _
  map_smul' c x := by
    apply Subtype.ext
    exact mul_smul_comm _ _ _

theorem mulDegreeLT_injective (a h : ℕ) (z : Polynomial.degreeLT K h) (hz : z ≠ 0) :
    Function.Injective (mulDegreeLT a h z) := by
  intro x y hxy
  apply Subtype.ext
  have hz' : (z.1 : Polynomial K) ≠ 0 := by
    intro hzero
    apply hz
    exact Subtype.ext hzero
  exact mul_left_cancel₀ hz' (congrArg (fun p : Polynomial.degreeLT K (a+h) => p.1) hxy)

 
noncomputable def polynomialEncoding (a h : ℕ) (z : Fin h → K) :
    (Fin a → K) →ₗ[K] (Fin (a+h) → K) :=
  (Polynomial.degreeLTEquiv K (a+h)).toLinearMap ∘ₗ
    mulDegreeLT a h ((Polynomial.degreeLTEquiv K h).symm z) ∘ₗ
      (Polynomial.degreeLTEquiv K a).symm.toLinearMap

theorem polynomialEncoding_injective (a h : ℕ) (z : Fin h → K) (hz : z ≠ 0) :
    Function.Injective (polynomialEncoding a h z) := by
  have hz' : (Polynomial.degreeLTEquiv K h).symm z ≠ 0 := by
    intro hzero
    apply hz
    have := congrArg (Polynomial.degreeLTEquiv K h) hzero
    simpa using this
  exact (Polynomial.degreeLTEquiv K (a+h)).injective.comp
    ((mulDegreeLT_injective a h _ hz').comp (Polynomial.degreeLTEquiv K a).symm.injective)

theorem polynomialEncoding_add (a h : ℕ) (z z' : Fin h → K) :
    polynomialEncoding a h (z+z') = polynomialEncoding a h z + polynomialEncoding a h z' := by
  apply LinearMap.ext
  intro x
  apply (Polynomial.degreeLTEquiv K (a+h)).symm.injective
  apply Subtype.ext
  simp [polynomialEncoding, mulDegreeLT, add_mul]

theorem polynomialEncoding_smul (a h : ℕ) (c : K) (z : Fin h → K) :
    polynomialEncoding a h (c • z) = c • polynomialEncoding a h z := by
  apply LinearMap.ext
  intro x
  apply (Polynomial.degreeLTEquiv K (a+h)).symm.injective
  apply Subtype.ext
  simp [polynomialEncoding, mulDegreeLT ]

end PolynomialCode

section DistinctCode
variable {K : Type*} [Field K] [CharP K 2]

 
theorem polynomialEncoding_sum_injective (a h : ℕ) (z z' : Fin h → K) (hne : z ≠ z') :
    Function.Injective (polynomialEncoding a h z + polynomialEncoding a h z') := by
  rw [← polynomialEncoding_add]
  apply polynomialEncoding_injective
  intro hz
  apply hne
  funext i
  apply CharTwo.add_eq_zero.mp
  exact congrFun hz i

end DistinctCode


end LeinsterMatrix

namespace LeinsterMatrix

section EncodedLine
variable {F : Type*} [Nonempty F]

 
theorem encoded_line_right_finrank (N h : ℕ)
    (T : Matrix (Fin N) (Fin N) (ZMod 2)) (hT : StrictLower T) (p q : Fin N)
    (z : Fin h → ZMod 2)
    (S : (Fin (N+h) → ZMod 2) →ₗ[ZMod 2] (Fin N → ZMod 2)) :
    Module.finrank (ZMod 2) (familyKernel (fun _f : F => blockOperator
      (Matrix.mulVecLin (1 + T + endpointUpdate p q)) (polynomialEncoding N h z) S)) =
      (dagPathSum T p q).val := by
  classical
  rw [commonBlockKernel_finrank]
  have hconst : (⨅ _f : F, LinearMap.ker (Matrix.mulVecLin (1 + T + endpointUpdate p q))) =
      LinearMap.ker (Matrix.mulVecLin (1 + T + endpointUpdate p q)) := by
    apply le_antisymm
    · exact iInf_le _ (Classical.choice (inferInstance : Nonempty F))
    · exact le_iInf (fun _ => le_rfl)
  rw [familyKernel, hconst]
  exact dag_ker_finrank N T hT p q

 
theorem encoded_line_left_finrank (N h : ℕ)
    (T : Matrix (Fin N) (Fin N) (ZMod 2)) (hT : StrictLower T) (p q : Fin N)
    (z : Fin h → ZMod 2)
    (S : (Fin (N+h) → ZMod 2) →ₗ[ZMod 2] (Fin N → ZMod 2)) :
    Module.finrank (ZMod 2) (familyKernel (fun _f : F => leftBlockOperator
      (Matrix.mulVecLin (1 + T + endpointUpdate p q)ᵀ) (polynomialEncoding N h z) S)) =
      (dagPathSum T p q).val := by
  classical
  rw [commonLeftBlockKernel_finrank]
  have hconst : (⨅ _f : F, LinearMap.ker (Matrix.mulVecLin (1 + T + endpointUpdate p q)ᵀ)) =
      LinearMap.ker (Matrix.mulVecLin (1 + T + endpointUpdate p q)ᵀ) := by
    apply le_antisymm
    · exact iInf_le _ (Classical.choice (inferInstance : Nonempty F))
    · exact le_iInf (fun _ => le_rfl)
  rw [familyKernel, hconst]
  exact dag_left_ker_finrank N T hT p q

end EncodedLine

section EncodedMixed
variable {F : Type*}

theorem encoded_mixed_right_kernel_zero (N h : ℕ)
    (D : F → ((Fin N → ZMod 2) →ₗ[ZMod 2] (Fin N → ZMod 2)))
    (z : F → (Fin h → ZMod 2))
    (S : F → ((Fin (N+h) → ZMod 2) →ₗ[ZMod 2] (Fin N → ZMod 2)))
    (f g : F) (hne : z f ≠ z g) :
    familyKernel (fun a => blockOperator (D a) (polynomialEncoding N h (z a)) (S a)) = ⊥ :=
  commonBlockKernel_eq_bot_of_injective_sum D _ S f g
    (polynomialEncoding_sum_injective N h _ _ hne)

theorem encoded_mixed_left_kernel_zero (N h : ℕ)
    (D : F → ((Fin N → ZMod 2) →ₗ[ZMod 2] (Fin N → ZMod 2)))
    (z : F → (Fin h → ZMod 2))
    (S : F → ((Fin (N+h) → ZMod 2) →ₗ[ZMod 2] (Fin N → ZMod 2)))
    (f g : F) (hne : z f ≠ z g) :
    familyKernel (fun a => leftBlockOperator (D a) (polynomialEncoding N h (z a)) (S a)) = ⊥ :=
  commonLeftBlockKernel_eq_bot_of_injective_sum D _ S f g
    (polynomialEncoding_sum_injective N h _ _ hne)

theorem encoded_zero_right_independent (N h : ℕ)
    (D E : F → ((Fin N → ZMod 2) →ₗ[ZMod 2] (Fin N → ZMod 2)))
    (z : F → (Fin h → ZMod 2))
    (S : F → ((Fin (N+h) → ZMod 2) →ₗ[ZMod 2] (Fin N → ZMod 2)))
    (f : F) (hz : z f ≠ 0) :
    familyKernel (fun a => zeroSliceOperator (D a) (polynomialEncoding N h (z a)) (S a)) =
      familyKernel (fun a => zeroSliceOperator (E a) (polynomialEncoding N h (z a)) (S a)) :=
  commonZeroSlice_ker_independent D E _ S f (polynomialEncoding_injective N h _ hz)

theorem encoded_zero_left_independent (N h : ℕ)
    (D E : F → ((Fin N → ZMod 2) →ₗ[ZMod 2] (Fin N → ZMod 2)))
    (z : F → (Fin h → ZMod 2))
    (S : F → ((Fin (N+h) → ZMod 2) →ₗ[ZMod 2] (Fin N → ZMod 2)))
    (f : F) (hz : z f ≠ 0) :
    familyKernel (fun a => leftZeroSliceOperator (D a) (polynomialEncoding N h (z a)) (S a)) =
      familyKernel (fun a => leftZeroSliceOperator (E a) (polynomialEncoding N h (z a)) (S a)) :=
  commonLeftZeroSlice_ker_independent D E _ S f (polynomialEncoding_injective N h _ hz)

end EncodedMixed

section SpanParameters
variable {K U V : Type*} [Field K] [AddCommGroup U] [Module K U]
  [AddCommGroup V] [Module K V]

 
theorem span_common_kernel_iff (B : U →ₗ[K] (V →ₗ[K] V)) (S : Set U) (x : V) :
    (∀ a ∈ Submodule.span K S, B a x = 0) ↔ (∀ a ∈ S, B a x = 0) := by
  constructor
  · intro h a ha
    exact h a (Submodule.subset_span ha)
  · intro h a ha
    have hspan : Submodule.span K S ≤ LinearMap.ker (B.flip x) := by
      apply Submodule.span_le.mpr
      intro b hb
      exact h b hb
    exact hspan ha

end SpanParameters


end LeinsterMatrix

namespace LeinsterMatrix

section ExplicitPaths
variable {N : ℕ} {K : Type*} [Field K]

 
noncomputable def weightedWalk (T : Matrix (Fin N) (Fin N) K) : ℕ → Fin N → Fin N → K
  | 0, p, q => if q = p then 1 else 0
  | k+1, p, q => ∑ r : Fin N, T q r * weightedWalk T k p r

theorem weightedWalk_eq_pow (T : Matrix (Fin N) (Fin N) K) (k : ℕ) (p q : Fin N) :
    weightedWalk T k p q = (T ^ k) q p := by
  induction k generalizing p q with
  | zero => simp [weightedWalk, Matrix.one_apply]
  | succ k ih => simp [weightedWalk, pow_succ', Matrix.mul_apply, ih]

 
theorem weightedWalk_step_dag (T : Matrix (Fin N) (Fin N) K) (hT : StrictLower T)
    (k : ℕ) (p q : Fin N) :
    weightedWalk T (k+1) p q =
      ∑ r ∈ Finset.univ.filter (fun r : Fin N => r.val < q.val),
        T q r * weightedWalk T k p r := by
  rw [weightedWalk, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro r hr
  by_cases hrq : r.val < q.val
  · simp [hrq]
  · have hzero := hT q r (by omega)
    simp [hrq, hzero]

theorem dagPathSum_eq_walkSum [CharP K 2] (T : Matrix (Fin N) (Fin N) K) (p q : Fin N) :
    dagPathSum T p q = ∑ k ∈ Finset.range N, weightedWalk T k p q := by
  unfold dagPathSum
  apply Finset.sum_congr rfl
  intro k hk
  exact (weightedWalk_eq_pow T k p q).symm

end ExplicitPaths

theorem encoded_block_ambient_finrank (a h : ℕ) :
    Module.finrank (ZMod 2) ((Fin a → ZMod 2) ×
      (Fin (a+h) → ZMod 2) × (Fin (a+h) → ZMod 2)) = 3*a+2*h := by
  simp only [Module.finrank_prod, Module.finrank_pi, Fintype.card_fin]
  omega


end LeinsterMatrix
