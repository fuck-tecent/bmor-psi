import Mathlib

open BigOperators
open scoped Matrix

namespace LeinsterGamma

abbrev F := ZMod 2

 
def coordinateBlock {J : Type*} [Fintype J] {k : ℕ}
    (e : J ↪ (Fin k × Fin k)) (y : J → F) : Matrix (Fin k) (Fin k) F :=
  fun r c => ∑ j, if e j=(r,c) then y j else 0

@[simp] theorem coordinateBlock_coordinate {J : Type*} [Fintype J] {k : ℕ}
    (e : J ↪ (Fin k × Fin k)) (y : J → F) (j : J) :
    coordinateBlock e y (e j).1 (e j).2 = y j := by
  classical
  simp only [coordinateBlock, Prod.mk.eta, e.injective.eq_iff]
  simp

theorem coordinateBlock_injective {J : Type*} [Fintype J] {k : ℕ}
    (e : J ↪ (Fin k × Fin k)) : Function.Injective (coordinateBlock e) := by
  intro x y h
  funext j
  simpa using congrArg (fun B => B (e j).1 (e j).2) h

def gamma {J : Type*} [Fintype J] {k : ℕ}
    (e : J ↪ (Fin k × Fin k)) (ξ : F) (y : J → F) :
    Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) F :=
  Matrix.fromBlocks (ξ • 1) (coordinateBlock e y) 0 (ξ • 1)

 
theorem gamma_square {J : Type*} [Fintype J] {k : ℕ}
    (e : J ↪ (Fin k × Fin k)) (y : J → F) :
    gamma e 1 y * gamma e 1 y = 1 := by
  have hB : coordinateBlock e y + coordinateBlock e y = 0 := by
    ext r c
    simp [CharTwo.add_self_eq_zero]
  simp only [gamma, one_smul]
  change Matrix.fromBlocks (1 : Matrix (Fin k) (Fin k) F) (coordinateBlock e y) 0
      (1 : Matrix (Fin k) (Fin k) F) *
    Matrix.fromBlocks (1 : Matrix (Fin k) (Fin k) F) (coordinateBlock e y) 0
      (1 : Matrix (Fin k) (Fin k) F) = 1
  rw [Matrix.fromBlocks_multiply]
  simpa only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, hB] using
    (Matrix.fromBlocks_one : Matrix.fromBlocks (1 : Matrix (Fin k) (Fin k) F) 0 0
      (1 : Matrix (Fin k) (Fin k) F) = 1)

theorem gamma_isUnit {J : Type*} [Fintype J] {k : ℕ}
    (e : J ↪ (Fin k × Fin k)) (y : J → F) : IsUnit (gamma e 1 y) := by
  exact ⟨⟨gamma e 1 y, gamma e 1 y, gamma_square e y, gamma_square e y⟩, rfl⟩

theorem gamma_injective {J : Type*} [Fintype J] {k : ℕ} (hk : 0<k)
    (e : J ↪ (Fin k × Fin k)) :
    Function.Injective (fun p : F × (J → F) => gamma e p.1 p.2) := by
  intro x y h
  have hξ : x.1=y.1 := by
    let i : Fin k := ⟨0,hk⟩
    simpa [gamma] using congrArg (fun B => B (Sum.inl i) (Sum.inl i)) h
  have hy : x.2=y.2 := by
    apply coordinateBlock_injective e
    ext i j
    simpa [gamma] using congrArg (fun B => B (Sum.inl i) (Sum.inr j)) h
  exact Prod.ext hξ hy

def coordinateBlockLinear {J : Type*} [Fintype J] {k : ℕ}
    (e : J ↪ (Fin k × Fin k)) : (J → F) →ₗ[F] Matrix (Fin k) (Fin k) F where
  toFun := coordinateBlock e
  map_add' x y := by
    ext r c
    change (∑ j, if e j=(r,c) then x j+y j else 0)=
      (∑ j, if e j=(r,c) then x j else 0) + (∑ j, if e j=(r,c) then y j else 0)
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    split_ifs <;> simp
  map_smul' a y := by
    ext r c
    simp [coordinateBlock, Finset.mul_sum, Pi.smul_apply, smul_eq_mul]

def gammaLinear {J : Type*} [Fintype J] {k : ℕ}
    (e : J ↪ (Fin k × Fin k)) :
    (F × (J → F)) →ₗ[F] Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) F where
  toFun := fun p => gamma e p.1 p.2
  map_add' x y := by
    ext r c
    rcases r with r | r <;> rcases c with c | c <;>
      simp [gamma, show ∀ x y, coordinateBlock e (x+y) =
        coordinateBlock e x + coordinateBlock e y from (coordinateBlockLinear e).map_add, add_smul, Matrix.add_apply]
  map_smul' a y := by
    ext r c
    rcases r with r | r <;> rcases c with c | c <;>
      simp [gamma, show ∀ a y, coordinateBlock e (a • y) =
        a • coordinateBlock e y from (coordinateBlockLinear e).map_smul,
        smul_smul, mul_assoc]

theorem gammaLinear_injective {J : Type*} [Fintype J] {k : ℕ} (hk : 0<k)
    (e : J ↪ (Fin k × Fin k)) : Function.Injective (gammaLinear e) :=
  gamma_injective hk e

 
theorem gamma_ambient_card (k : ℕ) : Fintype.card (Fin k ⊕ Fin k)=2*k := by simp; omega

theorem exists_coordinate_embedding {J : Type*} [Fintype J] (k : ℕ)
    (hJ : Fintype.card J ≤ k*k) : Nonempty (J ↪ (Fin k × Fin k)) := by
  apply Function.Embedding.nonempty_of_card_le
  simpa using hJ

theorem exists_sqrt_coordinate_embedding {J : Type*} [Fintype J] (m : ℕ)
    (hJ : Fintype.card J ≤ m) :
    Nonempty (J ↪ (Fin (Nat.sqrt m+1) × Fin (Nat.sqrt m+1))) := by
  apply exists_coordinate_embedding
  exact hJ.trans (Nat.lt_succ_sqrt m).le

 
theorem linearMap_eq_matrixCombination {γ κ : Type*} [Fintype γ] [DecidableEq γ]
    (L : (γ → F) →ₗ[F] Matrix κ κ F) (y : γ → F) :
    (∑ e, y e • L (Pi.single e 1)) = L y := by
  have hy : (∑ e, y e • (Pi.single e 1 : γ → F)) = y := by
    ext i
    simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  calc
    (∑ e, y e • L (Pi.single e 1)) = ∑ e, L (y e • Pi.single e 1) := by
      simp only [map_smul]
    _ = L (∑ e, y e • Pi.single e 1) := (map_sum L _ _).symm
    _ = L y := congrArg L hy

theorem matrixCombination_injective_of_linearMap {γ κ : Type*}
    [Fintype γ] [DecidableEq γ]
    (L : (γ → F) →ₗ[F] Matrix κ κ F) (hL : Function.Injective L) :
    Function.Injective (fun y : γ → F => ∑ e, y e • L (Pi.single e 1)) := by
  simpa only [linearMap_eq_matrixCombination] using hL

 
def adjoinLinear {Y κ σ : Type*} [AddCommGroup Y] [Module F Y]
    (D : Y →ₗ[F] Matrix κ κ F) (G : Y →ₗ[F] Matrix σ σ F) :
    Y →ₗ[F] Matrix (κ ⊕ σ) (κ ⊕ σ) F where
  toFun y := Matrix.fromBlocks (D y) 0 0 (G y)
  map_add' x y := by
    simp only [map_add, Matrix.fromBlocks_add, zero_add]
  map_smul' a y := by
    simp only [map_smul, Matrix.fromBlocks_smul, smul_zero, RingHom.id_apply]

theorem adjoinLinear_injective {Y κ σ : Type*} [AddCommGroup Y] [Module F Y]
    (D : Y →ₗ[F] Matrix κ κ F) (G : Y →ₗ[F] Matrix σ σ F)
    (hG : Function.Injective G) : Function.Injective (adjoinLinear D G) := by
  intro x y h
  apply hG
  ext i j
  simpa [adjoinLinear] using congrArg (fun B => B (Sum.inr i) (Sum.inr j)) h

def rightFamily {P κ : Type*} [Fintype κ] [DecidableEq κ]
    (D : P → Matrix κ κ F) : Submodule F (κ → F) :=
  ⨅ p, LinearMap.ker (Matrix.mulVecLin (D p))

theorem adjoin_mem_rightFamily {P κ σ : Type*} [Nonempty P]
    [Fintype κ] [DecidableEq κ] [Fintype σ] [DecidableEq σ]
    (D : P → Matrix κ κ F) (G : P → Matrix σ σ F) (hG : ∀ p, IsUnit (G p))
    (x : κ ⊕ σ → F) :
    x ∈ rightFamily (fun p => Matrix.fromBlocks (D p) 0 0 (G p)) ↔
      (x ∘ Sum.inl) ∈ rightFamily D ∧ (x ∘ Sum.inr)=0 := by
  classical
  simp only [rightFamily, Submodule.mem_iInf, LinearMap.mem_ker, Matrix.coe_mulVecLin]
  constructor
  · intro hx
    have hd p : D p *ᵥ (x ∘ Sum.inl)=0 := by
      simpa [Matrix.fromBlocks_mulVec] using congrArg (fun v => v ∘ Sum.inl) (hx p)
    have hg p : G p *ᵥ (x ∘ Sum.inr)=0 := by
      simpa [Matrix.fromBlocks_mulVec] using congrArg (fun v => v ∘ Sum.inr) (hx p)
    refine ⟨hd,?_⟩
    let p : P := Classical.choice inferInstance
    apply Matrix.mulVec_injective_iff_isUnit.mpr (hG p)
    simpa using hg p
  · rintro ⟨hd,hz⟩ p
    rw [Matrix.fromBlocks_mulVec, hz, hd p]
    simp

noncomputable def adjoinCommonKernelEquiv {P κ σ : Type*} [Nonempty P]
    [Fintype κ] [DecidableEq κ] [Fintype σ] [DecidableEq σ]
    (D : P → Matrix κ κ F) (G : P → Matrix σ σ F) (hG : ∀ p, IsUnit (G p)) :
    rightFamily (fun p => Matrix.fromBlocks (D p) 0 0 (G p)) ≃ₗ[F] rightFamily D where
  toFun x := ⟨x.1 ∘ Sum.inl, (adjoin_mem_rightFamily D G hG x.1).mp x.2 |>.1⟩
  invFun x := ⟨Sum.elim x.1 0, (adjoin_mem_rightFamily D G hG _).mpr ⟨x.2,rfl⟩⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    rcases i with i | i
    · rfl
    · have hz := ((adjoin_mem_rightFamily D G hG x.1).mp x.2).2
      exact (congrFun hz i).symm
  right_inv x := by apply Subtype.ext; rfl
  map_add' x y := by apply Subtype.ext; rfl
  map_smul' a x := by apply Subtype.ext; rfl

theorem adjoin_right_finrank {P κ σ : Type*} [Nonempty P]
    [Fintype κ] [DecidableEq κ] [Fintype σ] [DecidableEq σ]
    (D : P → Matrix κ κ F) (G : P → Matrix σ σ F) (hG : ∀ p, IsUnit (G p)) :
    Module.finrank F (rightFamily (fun p => Matrix.fromBlocks (D p) 0 0 (G p))) =
      Module.finrank F (rightFamily D) := (adjoinCommonKernelEquiv D G hG).finrank_eq

theorem adjoin_left_finrank {P κ σ : Type*} [Nonempty P]
    [Fintype κ] [DecidableEq κ] [Fintype σ] [DecidableEq σ]
    (D : P → Matrix κ κ F) (G : P → Matrix σ σ F) (hG : ∀ p, IsUnit (G p)) :
    Module.finrank F (rightFamily (fun p => (Matrix.fromBlocks (D p) 0 0 (G p))ᵀ)) =
      Module.finrank F (rightFamily (fun p => (D p)ᵀ)) := by
  have hg p : IsUnit (G p)ᵀ := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose]
    exact (Matrix.isUnit_iff_isUnit_det _).mp (hG p)
  have heq : rightFamily (fun p => (Matrix.fromBlocks (D p) 0 0 (G p))ᵀ) =
      rightFamily (fun p => Matrix.fromBlocks (D p)ᵀ 0 0 (G p)ᵀ) := by
    congr 1
    funext p
    simp only [Matrix.fromBlocks_transpose, Matrix.transpose_zero]
  exact (congrArg (fun U : Submodule F (κ ⊕ σ → F) => Module.finrank F U) heq).trans
    (adjoin_right_finrank (fun p => (D p)ᵀ) (fun p => (G p)ᵀ) hg)

theorem reindex_mem_rightFamily {P κ σ : Type*}
    [Fintype κ] [DecidableEq κ] [Fintype σ] [DecidableEq σ]
    (D : P → Matrix κ κ F) (e : κ ≃ σ) (x : σ → F) :
    x ∈ rightFamily (fun p => Matrix.reindex e e (D p)) ↔
      LinearEquiv.funCongrLeft F F e x ∈ rightFamily D := by
  simp only [rightFamily, Submodule.mem_iInf, LinearMap.mem_ker,
    Matrix.mulVecLin_reindex, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.map_eq_zero_iff]

noncomputable def reindexCommonKernelEquiv {P κ σ : Type*}
    [Fintype κ] [DecidableEq κ] [Fintype σ] [DecidableEq σ]
    (D : P → Matrix κ κ F) (e : κ ≃ σ) :
    rightFamily (fun p => Matrix.reindex e e (D p)) ≃ₗ[F] rightFamily D where
  toFun x := ⟨LinearEquiv.funCongrLeft F F e x.1,
    (reindex_mem_rightFamily D e x.1).mp x.2⟩
  invFun x := ⟨(LinearEquiv.funCongrLeft F F e).symm x.1,
    (reindex_mem_rightFamily D e _).mpr (by
      rw [LinearEquiv.apply_symm_apply]
      exact x.2)⟩
  left_inv x := by apply Subtype.ext; exact (LinearEquiv.funCongrLeft F F e).symm_apply_apply x.1
  right_inv x := by apply Subtype.ext; exact (LinearEquiv.funCongrLeft F F e).apply_symm_apply x.1
  map_add' x y := by apply Subtype.ext; exact (LinearEquiv.funCongrLeft F F e).map_add x.1 y.1
  map_smul' a x := by apply Subtype.ext; exact (LinearEquiv.funCongrLeft F F e).map_smul a x.1

theorem reindex_right_finrank {P κ σ : Type*}
    [Fintype κ] [DecidableEq κ] [Fintype σ] [DecidableEq σ]
    (D : P → Matrix κ κ F) (e : κ ≃ σ) :
    Module.finrank F (rightFamily (fun p => Matrix.reindex e e (D p))) =
      Module.finrank F (rightFamily D) := (reindexCommonKernelEquiv D e).finrank_eq


end LeinsterGamma
