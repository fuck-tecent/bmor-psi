import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.MatrixEncoding
import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.ActualFactors
import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.FiniteFactors

open scoped Matrix Classical
open BigOperators

namespace LeinsterGuard

set_option maxHeartbeats 4000000 in
abbrev F := ZMod 2
set_option maxHeartbeats 4000000 in
abbrev HatIndex (κ ω : Type*) := κ ⊕ (ω ⊕ ω)

set_option maxHeartbeats 4000000 in
def hatMatrix {κ ω : Type*} [DecidableEq ω]
    (ξ : F) (D : Matrix κ κ F) (R : Matrix ω κ F) :
    Matrix (HatIndex κ ω) (HatIndex κ ω) F :=
  Matrix.fromBlocks D (Matrix.fromCols 0 Rᵀ) (Matrix.fromRows R 0) (ξ • 1)

set_option maxHeartbeats 4000000 in
theorem hat_action {κ ω : Type*} [Fintype κ] [Fintype ω] [DecidableEq ω]
    (ξ : F) (D : Matrix κ κ F) (R : Matrix ω κ F)
    (x : κ → F) (y z : ω → F) :
    hatMatrix ξ D R *ᵥ Sum.elim x (Sum.elim y z) =
      Sum.elim (D *ᵥ x + Rᵀ *ᵥ z) (Sum.elim (R *ᵥ x + ξ • y) (ξ • z)) := by
  ext i
  rcases i with i | i | i <;>
    simp [hatMatrix, Matrix.fromBlocks_mulVec, Matrix.fromCols_mulVec,
      Matrix.fromRows_mulVec, Function.comp_def, Matrix.smul_mulVec]

set_option maxHeartbeats 4000000 in
theorem hat_transpose_action {κ ω : Type*} [Fintype κ] [Fintype ω] [DecidableEq ω]
    (ξ : F) (D : Matrix κ κ F) (R : Matrix ω κ F)
    (x : κ → F) (y z : ω → F) :
    (hatMatrix ξ D R)ᵀ *ᵥ Sum.elim x (Sum.elim y z) =
      Sum.elim (Dᵀ *ᵥ x + Rᵀ *ᵥ y) (Sum.elim (ξ • y) (R *ᵥ x + ξ • z)) := by
  ext i
  rcases i with i | i | i <;>
    simp [hatMatrix, Matrix.fromBlocks_transpose, Matrix.transpose_fromCols,
      Matrix.transpose_fromRows, Matrix.fromBlocks_mulVec, Matrix.fromCols_mulVec,
      Matrix.fromRows_mulVec, Function.comp_def, Matrix.smul_mulVec]

set_option maxHeartbeats 4000000 in
theorem sumElim_zero_iff {κ ω : Type*} (x : κ → F) (y z : ω → F) :
    Sum.elim x (Sum.elim y z)=0 ↔ x=0 ∧ y=0 ∧ z=0 := by
  constructor
  · intro h
    exact ⟨congrArg (fun v => v ∘ Sum.inl) h,
      congrArg (fun v => v ∘ Sum.inr ∘ Sum.inl) h,
      congrArg (fun v => v ∘ Sum.inr ∘ Sum.inr) h⟩
  · rintro ⟨rfl,rfl,rfl⟩
    ext i
    rcases i with i | i | i <;> rfl

set_option maxHeartbeats 4000000 in
private theorem add_zero_iff {ι : Type*} (x y : ι → F) : x+y=0 ↔ x=y := by
  rw [add_eq_zero_iff_eq_neg]
  have hneg : -y=y := by ext i; exact CharTwo.neg_eq _
  rw [hneg]

set_option maxHeartbeats 4000000 in
theorem hat_right_kernel_iff {κ ω : Type*} [Fintype κ] [Fintype ω] [DecidableEq ω]
    (D : Matrix κ κ F) (R : Matrix ω κ F) (x : κ → F) (y z : ω → F) :
    hatMatrix 1 D R *ᵥ Sum.elim x (Sum.elim y z)=0 ↔
      D *ᵥ x=0 ∧ y=R *ᵥ x ∧ z=0 := by
  rw [hat_action,sumElim_zero_iff]
  simp only [one_smul]
  constructor
  · rintro ⟨hd,hy,hz⟩
    exact ⟨by simpa [hz] using hd, ((add_zero_iff _ _).mp hy).symm,hz⟩
  · rintro ⟨hd,hy,hz⟩
    exact ⟨by simp [hd,hz], (add_zero_iff _ _).mpr hy.symm,hz⟩

set_option maxHeartbeats 4000000 in
theorem hat_left_kernel_iff {κ ω : Type*} [Fintype κ] [Fintype ω] [DecidableEq ω]
    (D : Matrix κ κ F) (R : Matrix ω κ F) (x : κ → F) (y z : ω → F) :
    (hatMatrix 1 D R)ᵀ *ᵥ Sum.elim x (Sum.elim y z)=0 ↔
      Dᵀ *ᵥ x=0 ∧ y=0 ∧ z=R *ᵥ x := by
  rw [hat_transpose_action,sumElim_zero_iff]
  simp only [one_smul]
  constructor
  · rintro ⟨hd,hy,hz⟩
    exact ⟨by simpa [hy] using hd,hy,((add_zero_iff _ _).mp hz).symm⟩
  · rintro ⟨hd,hy,hz⟩
    exact ⟨by simp [hd,hy],hy,(add_zero_iff _ _).mpr hz.symm⟩

set_option maxHeartbeats 4000000 in
def splitVector {κ ω : Type*} (v : HatIndex κ ω → F) :
    (κ → F) × (ω → F) × (ω → F) :=
  (v ∘ Sum.inl,v ∘ Sum.inr ∘ Sum.inl,v ∘ Sum.inr ∘ Sum.inr)

set_option maxHeartbeats 4000000 in
theorem splitVector_elim {κ ω : Type*} (v : HatIndex κ ω → F) :
    Sum.elim (splitVector v).1 (Sum.elim (splitVector v).2.1 (splitVector v).2.2)=v := by
  ext i
  rcases i with i | i | i <;> rfl

set_option maxHeartbeats 4000000 in
theorem hat_right_kernel_vector {κ ω : Type*} [Fintype κ] [Fintype ω] [DecidableEq ω]
    (D : Matrix κ κ F) (R : Matrix ω κ F) (v : HatIndex κ ω → F) :
    hatMatrix 1 D R *ᵥ v=0 ↔
      D *ᵥ (splitVector v).1=0 ∧ (splitVector v).2.1=R *ᵥ (splitVector v).1 ∧
        (splitVector v).2.2=0 := by
  have h := hat_right_kernel_iff D R (splitVector v).1 (splitVector v).2.1 (splitVector v).2.2
  rw [splitVector_elim] at h
  exact h

set_option maxHeartbeats 4000000 in
theorem hat_left_kernel_vector {κ ω : Type*} [Fintype κ] [Fintype ω] [DecidableEq ω]
    (D : Matrix κ κ F) (R : Matrix ω κ F) (v : HatIndex κ ω → F) :
    (hatMatrix 1 D R)ᵀ *ᵥ v=0 ↔
      Dᵀ *ᵥ (splitVector v).1=0 ∧ (splitVector v).2.1=0 ∧
        (splitVector v).2.2=R *ᵥ (splitVector v).1 := by
  have h := hat_left_kernel_iff D R (splitVector v).1 (splitVector v).2.1 (splitVector v).2.2
  rw [splitVector_elim] at h
  exact h

set_option maxHeartbeats 4000000 in
noncomputable def hatRightKernelEquiv {κ ω : Type*}
    [Fintype κ] [Fintype ω] [DecidableEq ω]
    (D : Matrix κ κ F) (R : Matrix ω κ F) :
    LinearMap.ker (Matrix.mulVecLin (hatMatrix 1 D R)) ≃ₗ[F]
      LinearMap.ker (Matrix.mulVecLin D) where
  toFun v := ⟨(splitVector v.1).1, by
    have h := (hat_right_kernel_vector D R v.1).mp v.2
    exact h.1⟩
  invFun x := ⟨Sum.elim x.1 (Sum.elim (R *ᵥ x.1) 0),
    (hat_right_kernel_iff D R _ _ _).mpr ⟨x.2,rfl,rfl⟩⟩
  left_inv v := by
    apply Subtype.ext
    have h := (hat_right_kernel_vector D R v.1).mp v.2
    change Sum.elim (splitVector v.1).1
      (Sum.elim (R *ᵥ (splitVector v.1).1) 0) = v.1
    rw [← h.2.1,← h.2.2]
    exact splitVector_elim v.1
  right_inv _x := rfl
  map_add' _v _w := rfl
  map_smul' _a _v := rfl

set_option maxHeartbeats 4000000 in
noncomputable def hatLeftKernelEquiv {κ ω : Type*}
    [Fintype κ] [Fintype ω] [DecidableEq ω]
    (D : Matrix κ κ F) (R : Matrix ω κ F) :
    LinearMap.ker (Matrix.mulVecLin (hatMatrix 1 D R)ᵀ) ≃ₗ[F]
      LinearMap.ker (Matrix.mulVecLin Dᵀ) where
  toFun v := ⟨(splitVector v.1).1, by
    have h := (hat_left_kernel_vector D R v.1).mp v.2
    exact h.1⟩
  invFun x := ⟨Sum.elim x.1 (Sum.elim 0 (R *ᵥ x.1)),
    (hat_left_kernel_iff D R _ _ _).mpr ⟨x.2,rfl,rfl⟩⟩
  left_inv v := by
    apply Subtype.ext
    have h := (hat_left_kernel_vector D R v.1).mp v.2
    change Sum.elim (splitVector v.1).1
      (Sum.elim 0 (R *ᵥ (splitVector v.1).1)) = v.1
    rw [← h.2.1,← h.2.2]
    exact splitVector_elim v.1
  right_inv _x := rfl
  map_add' _v _w := rfl
  map_smul' _a _v := rfl

set_option maxHeartbeats 4000000 in
def flattenZ {Z : Type*} : (F × (Z → F)) ≃ₗ[F] ((Unit ⊕ Z) → F) where
  toFun p := Sum.elim (fun _ => p.1) p.2
  invFun y := (y (Sum.inl ()),fun i => y (Sum.inr i))
  left_inv _p := rfl
  right_inv y := by
    ext i
    rcases i with i | i
    · cases i; rfl
    · rfl
  map_add' _p _q := by ext i; cases i <;> rfl
  map_smul' _a _p := by ext i; cases i <;> rfl

set_option maxHeartbeats 4000000 in
noncomputable def projectionEquiv (Z : Type*) [Fintype Z] :
    (F × (Z → F)) ≃ₗ[F] (Fin (Fintype.card (Unit ⊕ Z)) → F) :=
  flattenZ.trans (LinearEquiv.funCongrLeft F F (Fintype.equivFin (Unit ⊕ Z)).symm)

set_option maxHeartbeats 4000000 in
noncomputable def projectionLinear {Z V : Type*} [Fintype Z] :
    LeinsterActual.Parameter Z V →ₗ[F] (Fin (Fintype.card (Unit ⊕ Z)) → F) :=
  (projectionEquiv Z).toLinearMap.comp LeinsterActual.zPart

set_option maxHeartbeats 4000000 in
noncomputable def polynomialLinear (a h : ℕ) :
    (Fin h → F) →ₗ[F] ((Fin a → F) →ₗ[F] (Fin (a+h) → F)) where
  toFun := LeinsterMatrix.polynomialEncoding a h
  map_add' := LeinsterMatrix.polynomialEncoding_add a h
  map_smul' := LeinsterMatrix.polynomialEncoding_smul a h

set_option maxHeartbeats 4000000 in
noncomputable def rLinear {Z V : Type*} [Fintype Z] (a : ℕ) :
    LeinsterActual.Parameter Z V →ₗ[F]
      Matrix (Fin (a+Fintype.card (Unit ⊕ Z))) (Fin a) F :=
  (LinearMap.toMatrix').toLinearMap.comp ((polynomialLinear a _).comp projectionLinear)

set_option maxHeartbeats 4000000 in
theorem rLinear_mulVecLin {Z V : Type*} [Fintype Z] (a : ℕ)
    (y : LeinsterActual.Parameter Z V) :
    Matrix.mulVecLin (rLinear a y) =
      LeinsterMatrix.polynomialEncoding a (Fintype.card (Unit ⊕ Z)) (projectionLinear y) := by
  exact (LinearMap.toMatrix').symm_apply_apply _

set_option maxHeartbeats 4000000 in
noncomputable def rAt {Z : Type*} [Fintype Z] (a : ℕ) (z : Z → F) :
    Matrix (Fin (a+Fintype.card (Unit ⊕ Z))) (Fin a) F :=
  LinearMap.toMatrix' (LeinsterMatrix.polynomialEncoding a (Fintype.card (Unit ⊕ Z))
    (projectionEquiv Z (1,z)))

set_option maxHeartbeats 4000000 in
@[simp] theorem rLinear_point {Z V : Type*} [Fintype Z] (a : ℕ)
    (z : Z → F) (f : V → F) : rLinear a (LeinsterActual.point z f)=rAt a z := rfl

set_option maxHeartbeats 4000000 in
abbrev CoreIndex (Z : Type*) [Fintype Z] (a : ℕ) :=
  HatIndex (Fin a) (Fin (a+Fintype.card (Unit ⊕ Z)))

set_option maxHeartbeats 4000000 in
noncomputable def hatLinear {Z V : Type*} [Fintype Z] {a : ℕ}
    (D : (F × (Z → F)) →ₗ[F] Matrix (Fin a) (Fin a) F) :
    LeinsterActual.Parameter Z V →ₗ[F] Matrix (CoreIndex Z a) (CoreIndex Z a) F where
  toFun y := hatMatrix (y (Sum.inl ())) (D (LeinsterActual.zPart y)) (rLinear a y)
  map_add' x y := by
    ext i j
    rcases i with i | i | i <;> rcases j with j | j | j <;>
      simp [hatMatrix, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr,
        Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, map_add, add_smul]
  map_smul' c y := by
    ext i j
    rcases i with i | i | i <;> rcases j with j | j | j <;>
      simp [hatMatrix, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr,
        Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, map_smul, mul_assoc]

set_option maxHeartbeats 4000000 in
@[simp] theorem hatLinear_point {Z V : Type*} [Fintype Z] {a : ℕ}
    (D : (F × (Z → F)) →ₗ[F] Matrix (Fin a) (Fin a) F)
    (z : Z → F) (f : V → F) :
    hatLinear D (LeinsterActual.point z f)=hatMatrix 1 (D (1,z)) (rAt a z) := rfl

set_option maxHeartbeats 4000000 in
theorem rightFamily_const {P κ : Type*} [Nonempty P] [Fintype κ] [DecidableEq κ]
    (D : Matrix κ κ F) :
    LeinsterGamma.rightFamily (fun _ : P => D)=LinearMap.ker (Matrix.mulVecLin D) := by
  simp [LeinsterGamma.rightFamily]

set_option maxHeartbeats 4000000 in
theorem hatLinear_right_finrank {P Z V : Type*} [Nonempty P] [Fintype Z] {a : ℕ}
    (D : (F × (Z → F)) →ₗ[F] Matrix (Fin a) (Fin a) F)
    (z : Z → F) (f : P → V → F) :
    Module.finrank F (LeinsterGamma.rightFamily
      (fun p => hatLinear D (LeinsterActual.point z (f p)))) =
      Module.finrank F (LinearMap.ker (Matrix.mulVecLin (D (1,z)))) := by
  have heq : (fun p => hatLinear D (LeinsterActual.point z (f p))) =
      (fun _ : P => hatMatrix 1 (D (1,z)) (rAt a z)) := by funext p; exact hatLinear_point D z (f p)
  have hK := (congrArg LeinsterGamma.rightFamily heq).trans (rightFamily_const _)
  exact (congrArg (fun U : Submodule F (CoreIndex Z a → F) => Module.finrank F U) hK).trans
    (hatRightKernelEquiv (D (1,z)) (rAt a z)).finrank_eq

set_option maxHeartbeats 4000000 in
theorem hatLinear_left_finrank {P Z V : Type*} [Nonempty P] [Fintype Z] {a : ℕ}
    (D : (F × (Z → F)) →ₗ[F] Matrix (Fin a) (Fin a) F)
    (z : Z → F) (f : P → V → F) :
    Module.finrank F (LeinsterGamma.rightFamily
      (fun p => (hatLinear D (LeinsterActual.point z (f p)))ᵀ)) =
      Module.finrank F (LinearMap.ker (Matrix.mulVecLin (D (1,z))ᵀ)) := by
  have heq : (fun p => (hatLinear D (LeinsterActual.point z (f p)))ᵀ) =
      (fun _ : P => (hatMatrix 1 (D (1,z)) (rAt a z))ᵀ) := by
    funext p; exact congrArg Matrix.transpose (hatLinear_point D z (f p))
  have hK := (congrArg LeinsterGamma.rightFamily heq).trans (rightFamily_const _)
  exact (congrArg (fun U : Submodule F (CoreIndex Z a → F) => Module.finrank F U) hK).trans
    (hatLeftKernelEquiv (D (1,z)) (rAt a z)).finrank_eq

set_option maxHeartbeats 4000000 in
noncomputable def selectorGuard {Z V : Type*} [Fintype Z] [Fintype V] {a g : ℕ}
    (D : (F × (Z → F)) →ₗ[F] Matrix (Fin a) (Fin a) F)
    (e : (Z ⊕ V) ↪ (Fin g × Fin g)) :
    LeinsterActual.Parameter Z V →ₗ[F]
      Matrix (CoreIndex Z a ⊕ (Fin g ⊕ Fin g)) (CoreIndex Z a ⊕ (Fin g ⊕ Fin g)) F :=
  LeinsterGamma.adjoinLinear (hatLinear D) (LeinsterActual.gammaFactor e)

set_option maxHeartbeats 4000000 in
theorem selectorGuard_injective {Z V : Type*} [Fintype Z] [Fintype V] {a g : ℕ}
    (D : (F × (Z → F)) →ₗ[F] Matrix (Fin a) (Fin a) F)
    (e : (Z ⊕ V) ↪ (Fin g × Fin g)) (hg : 0<g) :
    Function.Injective (selectorGuard D e) :=
  LeinsterGamma.adjoinLinear_injective _ _ (LeinsterActual.gammaFactor_injective hg e)

set_option maxHeartbeats 4000000 in
theorem selectorGuard_right_finrank {P Z V : Type*} [Nonempty P]
    [Fintype Z] [Fintype V] {a g : ℕ}
    (D : (F × (Z → F)) →ₗ[F] Matrix (Fin a) (Fin a) F)
    (e : (Z ⊕ V) ↪ (Fin g × Fin g)) (z : Z → F) (f : P → V → F) :
    Module.finrank F (LeinsterGamma.rightFamily
      (fun p => selectorGuard D e (LeinsterActual.point z (f p)))) =
      Module.finrank F (LinearMap.ker (Matrix.mulVecLin (D (1,z)))) :=
  (LeinsterGamma.adjoin_right_finrank _ _
    (fun p => LeinsterActual.gammaFactor_point_isUnit e z (f p))).trans
      (hatLinear_right_finrank D z f)

set_option maxHeartbeats 4000000 in
theorem selectorGuard_left_finrank {P Z V : Type*} [Nonempty P]
    [Fintype Z] [Fintype V] {a g : ℕ}
    (D : (F × (Z → F)) →ₗ[F] Matrix (Fin a) (Fin a) F)
    (e : (Z ⊕ V) ↪ (Fin g × Fin g)) (z : Z → F) (f : P → V → F) :
    Module.finrank F (LeinsterGamma.rightFamily
      (fun p => (selectorGuard D e (LeinsterActual.point z (f p)))ᵀ)) =
      Module.finrank F (LinearMap.ker (Matrix.mulVecLin (D (1,z))ᵀ)) :=
  (LeinsterGamma.adjoin_left_finrank _ _
    (fun p => LeinsterActual.gammaFactor_point_isUnit e z (f p))).trans
      (hatLinear_left_finrank D z f)

set_option maxHeartbeats 4000000 in
theorem coreIndex_card (Z : Type*) [Fintype Z] (a : ℕ) :
    Fintype.card (CoreIndex Z a)=3*a+2*Fintype.card (Unit ⊕ Z) := by
  simp [CoreIndex,HatIndex]
  omega

set_option maxHeartbeats 4000000 in
theorem selectorGuard_card (Z : Type*) [Fintype Z] (a g : ℕ) :
    Fintype.card (CoreIndex Z a ⊕ (Fin g ⊕ Fin g))=
      3*a+2*Fintype.card (Unit ⊕ Z)+2*g := by
  rw [Fintype.card_sum,coreIndex_card]
  simp
  omega


end LeinsterGuard
