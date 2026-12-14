import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Data.Matrix.Block
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle007
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle018
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle020

section
open Finset Set
open scoped BigOperators Classical Matrix
noncomputable section
namespace SmoothPred.V2.Intrinsic
open SmoothPred.D5 SmoothPred.V5

variable {K J P : ℕ}

private theorem fixed_square {n : ℕ} (a : Fin n) : fixedCoordinate a * fixedCoordinate a = fixedCoordinate a := by
  ext i j
  by_cases hi : i=a <;> by_cases hj : j=a
  · subst i
    subst j
    simp [Matrix.mul_apply, fixedCoordinate, ite_and, Finset.sum_ite_eq]
  · simp [Matrix.mul_apply, fixedCoordinate, hj]
  · simp [Matrix.mul_apply, fixedCoordinate, hi]
  · simp [Matrix.mul_apply, fixedCoordinate, hi]

private theorem fixed_adjoint {n : ℕ} (a : Fin n) : (fixedCoordinate a)ᴴ = fixedCoordinate a := by
  ext i j
  by_cases hi : i=a <;> by_cases hj : j=a <;> simp [Matrix.conjTranspose_apply, fixedCoordinate,hi,hj]

theorem stateMask_idempotent (u : (D5.PhysicalState K J)) (E : (Finset (PrimeTag P))) : stateMask u E * stateMask u E = stateMask u E := by
  unfold stateMask
  rw [tensorMatrix_mul]
  congr 1
  funext p
  by_cases hE : p ∈ E <;> by_cases hU : p ∈ stateTags u P
  · simp [maskFactor,nonconstFactor,hE,hU]
  · simp [maskFactor,nonconstFactor,hE,hU,V3.centeredProjector_mul_centered _ (Nat.succ_pos _)]
  · simp [maskFactor,constFactor,hE,hU,fixed_square]
  · simp [maskFactor,constFactor,hE,hU,V3.meanProjector_mul_mean _ (Nat.succ_pos _)]

private theorem maskFactor_hermitian (u : (D5.PhysicalState K J)) (E : (Finset (PrimeTag P))) (p : PrimeTag P) :
    (maskFactor tagSize (stateTags u P) (fun p => tagLine p u.1) E p)ᴴ =
      maskFactor tagSize (stateTags u P) (fun p => tagLine p u.1) E p := by
  by_cases hE : p ∈ E <;> by_cases hU : p ∈ stateTags u P
  · simp [maskFactor,nonconstFactor,hE,hU]
  · simp [maskFactor,nonconstFactor,hE,hU,V3.centeredProjector_conjTranspose]
  · simp [maskFactor,constFactor,hE,hU,fixed_adjoint]
  · simp [maskFactor,constFactor,hE,hU,V3.meanProjector_conjTranspose]

theorem stateMask_conjTranspose (u : (D5.PhysicalState K J)) (E : (Finset (PrimeTag P))) : (stateMask u E)ᴴ=stateMask u E := by
  ext x y
  rw [Matrix.conjTranspose_apply]
  unfold stateMask tensorMatrix
  rw [star_prod]
  apply Finset.prod_congr rfl
  intro p _
  exact congrArg (fun A : Matrix (Fin (tagSize p)) (Fin (tagSize p)) ℂ => A (x p) (y p))
    (maskFactor_hermitian u E p)

def heldProjection (u : (D5.PhysicalState K J)) : (Matrix (Draw P) (Draw P) ℂ) :=
  fun x y => if x=y ∧ lineHit x u then 1 else 0

theorem heldProjection_tensor (u : (D5.PhysicalState K J)) :
    tensorMatrix (fun p : PrimeTag P =>
      if p ∈ stateTags u P then fixedCoordinate (tagLine p u.1) else 1) = heldProjection u := by
  ext x y
  have hx : lineHit x u ↔ ∀ p ∈ stateTags u P, x p=tagLine p u.1 := by
    simp only [lineHit,stateTags,Finset.mem_filter,Finset.mem_univ,true_and]
  unfold tensorMatrix heldProjection
  by_cases hxy : x=y
  · subst y
    by_cases hL : lineHit x u
    · rw [ite_eq_left ⟨rfl,hL⟩]
      apply Finset.prod_eq_one
      intro p _
      by_cases hp : p ∈ stateTags u P
      · change ((if p ∈ stateTags u P then fixedCoordinate (tagLine p u.1) else 1) :
            Matrix (Fin (tagSize p)) (Fin (tagSize p)) ℂ) (x p) (x p) = 1
        simp [hp,fixedCoordinate,hx.mp hL p hp]
      · simp [hp,Matrix.one_apply]
    · rw [ite_eq_right (fun h => hL h.2)]
      obtain ⟨p,hp,hbad⟩ : ∃ p ∈ stateTags u P, x p ≠ tagLine p u.1 := by
        by_contra! H
        exact hL (hx.mpr H)
      apply Finset.prod_eq_zero (i:=p) (Finset.mem_univ p)
      simp [hp,fixedCoordinate,hbad]
  · rw [ite_eq_right (fun h => hxy h.1)]
    obtain ⟨p,hp⟩ : ∃ p, x p ≠ y p := by
      by_contra! H
      exact hxy (funext H)
    apply Finset.prod_eq_zero (i:=p) (Finset.mem_univ p)
    by_cases hh : p ∈ stateTags u P
    · have heq : ¬ (x p = tagLine p u.1 ∧ y p = tagLine p u.1) :=
        fun hh' => hp (hh'.1.trans hh'.2.symm)
      simp [hh,fixedCoordinate,heq]
    · simp [hh,Matrix.one_apply,hp]

private theorem mask_univ_eq : (Finset.univ : Finset (Finset (PrimeTag P))) = (Finset.univ : Finset (PrimeTag P)).powerset := by
  ext E
  simp only [Finset.mem_univ,Finset.mem_powerset,Finset.subset_univ]

theorem stateMask_sum (u : (D5.PhysicalState K J)) : (∑ E : (Finset (PrimeTag P)), stateMask u E) = heldProjection u := by
  unfold stateMask
  rw [mask_univ_eq,tensor_mask_expansion,heldProjection_tensor]

theorem stateMask_sum_gram (u : (D5.PhysicalState K J)) :
    (∑ E : (Finset (PrimeTag P)), (stateMask u E)ᴴ * stateMask u E) = heldProjection u := by
  simp only [stateMask_conjTranspose,stateMask_idempotent,stateMask_sum]

theorem stateMask_mul_held (u : (D5.PhysicalState K J)) (E : (Finset (PrimeTag P))) :
    stateMask u E * heldProjection u = stateMask u E := by
  rw [← stateMask_sum,Finset.mul_sum]
  rw [Finset.sum_eq_single E]
  · exact stateMask_idempotent _ _
  · intro F hF hne
    exact tensor_distinct_masks_orthogonal tagSize (fun _ => Nat.succ_pos _)
      (stateTags u P) E F (fun p => tagLine p u.1) hne.symm
  · exact fun h => (h (Finset.mem_univ _)).elim

theorem held_mul_stateMask (u : (D5.PhysicalState K J)) (E : (Finset (PrimeTag P))) :
    heldProjection u * stateMask u E = stateMask u E := by
  rw [← stateMask_sum,Finset.sum_mul]
  rw [Finset.sum_eq_single E]
  · exact stateMask_idempotent _ _
  · intro F hF hne
    exact tensor_distinct_masks_orthogonal tagSize (fun _ => Nat.succ_pos _)
      (stateTags u P) F E (fun p => tagLine p u.1) hne
  · exact fun h => (h (Finset.mem_univ _)).elim

end SmoothPred.V2.Intrinsic
end

end


section
open Finset Set
open scoped BigOperators Classical Matrix
noncomputable section
namespace SmoothPred.V2.Intrinsic
open SmoothPred.D5 SmoothPred.V5 Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K J P : ℕ}

def maskEmbed (u : ι → (D5.PhysicalState K J)) : Matrix (ι × (Finset (PrimeTag P)) × Draw P) (ι × Draw P) ℂ :=
  fun x y => if x.1=y.1 then stateMask (u x.1) x.2.1 x.2.2 y.2 else 0

def heldBlock (u : ι → (D5.PhysicalState K J)) : (Matrix (ι × Draw P) (ι × Draw P) ℂ) :=
  fun x y => if x.1=y.1 then heldProjection (u x.1) x.2 y.2 else 0

def drawDiagonal (A : ι → ι → ℂ) : (Matrix (ι × Draw P) (ι × Draw P) ℂ) :=
  fun x y => if x.2=y.2 then A x.1 y.1 else 0

set_option maxHeartbeats 3000000 in
theorem maskEmbed_gram (u : ι → (D5.PhysicalState K J)) : (maskEmbed (P:=P) u)ᴴ * maskEmbed (P:=P) u = heldBlock (P:=P) u := by
  ext x y
  rcases x with ⟨i,a⟩
  rcases y with ⟨j,b⟩
  by_cases hij : i=j
  · subst j
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have H : (∑ k : ι, ∑ t : (Finset (PrimeTag P)) × Draw P,
       (maskEmbed (P:=P) u)ᴴ (i,a) (k,t) * maskEmbed (P:=P) u (k,t) (i,b)) =
       ∑ k : ι, if k=i then (∑ t : (Finset (PrimeTag P)) × Draw P,
          star (stateMask (u i) t.1 t.2 a) * stateMask (u i) t.1 t.2 b) else 0 := by
      apply Finset.sum_congr rfl
      intro k _
      by_cases h : k=i
      · subst k
        simp [maskEmbed,Matrix.conjTranspose_apply]
      · simp [maskEmbed,Matrix.conjTranspose_apply,h]
    rw [H]
    simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    rw [Fintype.sum_prod_type]
    change (∑ E : (Finset (PrimeTag P)), ((stateMask (u i) E)ᴴ * stateMask (u i) E) a b) =
      heldBlock (P:=P) u (i,a) (i,b)
    rw [← Matrix.sum_apply,stateMask_sum_gram]
    simp [heldBlock]
  · rw [Matrix.mul_apply]
    have hz : heldBlock (P:=P) u (i,a) (j,b) = 0 := by simp [heldBlock,hij]
    rw [hz]
    apply Finset.sum_eq_zero
    rintro ⟨k,E,l⟩ _
    by_cases h : k=i
    · subst k
      simp [maskEmbed,Matrix.conjTranspose_apply,hij]
    · simp [maskEmbed,Matrix.conjTranspose_apply,h]

theorem maskEmbed_mul_heldBlock (u : ι → (D5.PhysicalState K J)) : maskEmbed (P:=P) u * heldBlock (P:=P) u = maskEmbed (P:=P) u := by
  ext x y
  rcases x with ⟨i,E,a⟩
  rcases y with ⟨j,b⟩
  by_cases hij : i=j
  · subst j
    rw [Matrix.mul_apply,Fintype.sum_prod_type]
    have H : (∑ k : ι, ∑ t : Draw P, maskEmbed (P:=P) u (i,E,a) (k,t) * heldBlock (P:=P) u (k,t) (i,b)) =
        ∑ k : ι, if k=i then (∑ t : Draw P, stateMask (u i) E a t * heldProjection (u i) t b) else 0 := by
      apply Finset.sum_congr rfl
      intro k _
      by_cases h : k=i
      · subst k
        simp [maskEmbed,heldBlock]
      · simp [maskEmbed,heldBlock,h]
    rw [H]
    simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    change ((stateMask (u i) E * heldProjection (u i)):Matrix (Draw P) (Draw P) ℂ) a b = maskEmbed (P:=P) u (i,E,a) (i,b)
    rw [stateMask_mul_held]
    simp [maskEmbed]
  · rw [Matrix.mul_apply]
    have hz : maskEmbed (P:=P) u (i,E,a) (j,b) = 0 := by simp [maskEmbed,hij]
    rw [hz]
    apply Finset.sum_eq_zero
    rintro ⟨k,t⟩ _
    by_cases h : i=k
    · subst k
      simp [maskEmbed,heldBlock,hij]
    · simp [maskEmbed,heldBlock,h]

theorem maskEmbed_mul_drawDiagonal (u : ι → (D5.PhysicalState K J)) (A : ι → ι → ℂ)
    (x : (ι × (Finset (PrimeTag P)) × Draw P)) (y : (ι × Draw P)) :
    ((maskEmbed (P:=P) u * drawDiagonal (P:=P) A):Matrix (ι × (Finset (PrimeTag P)) × Draw P) (ι × Draw P) ℂ) x y =
       A x.1 y.1 * stateMask (u x.1) x.2.1 x.2.2 y.2 := by
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  have h : (∑ i : ι, ∑ t : Draw P, maskEmbed (P:=P) u x (i,t) * drawDiagonal (P:=P) A (i,t) y) =
      ∑ i : ι, if i=x.1 then A x.1 y.1 * stateMask (u x.1) x.2.1 x.2.2 y.2 else 0 := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i=x.1
    · subst i
      simp only [maskEmbed,drawDiagonal,ite_eq_left rfl,mul_ite,mul_zero]
      rw [Finset.sum_ite_eq',ite_eq_left (Finset.mem_univ _),mul_comm]
      simp
    · simp [maskEmbed,drawDiagonal,hi,Ne.symm hi]
  rw [h,Finset.sum_ite_eq',ite_eq_left (Finset.mem_univ _)]


theorem maskEmbed_transport_apply (u : ι → (D5.PhysicalState K J)) (A : ι → ι → ℂ)
    (x y : (ι × (Finset (PrimeTag P)) × Draw P)) :
    ((maskEmbed (P:=P) u * drawDiagonal (P:=P) A * (maskEmbed (P:=P) u)ᴴ):(Matrix (ι × (Finset (PrimeTag P)) × Draw P) (ι × (Finset (PrimeTag P)) × Draw P) ℂ)) x y =
      A x.1 y.1 * ((stateMask (u x.1) x.2.1 * stateMask (u y.1) y.2.1):Matrix (Draw P) (Draw P) ℂ) x.2.2 y.2.2 := by
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  have h : (∑ i : ι, ∑ t : Draw P, ((maskEmbed (P:=P) u * drawDiagonal (P:=P) A):Matrix (ι × (Finset (PrimeTag P)) × Draw P) (ι × Draw P) ℂ) x (i,t) *
      (maskEmbed (P:=P) u)ᴴ (i,t) y) =
      ∑ i : ι, if i=y.1 then
        (∑ t : Draw P, (A x.1 y.1*stateMask (u x.1) x.2.1 x.2.2 t) *
          star (stateMask (u y.1) y.2.1 y.2.2 t)) else 0 := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i=y.1
    · subst i
      simp [maskEmbed_mul_drawDiagonal,Matrix.conjTranspose_apply,maskEmbed]
    · simp [maskEmbed_mul_drawDiagonal,Matrix.conjTranspose_apply,maskEmbed,Ne.symm hi,hi]
  rw [h,Finset.sum_ite_eq',ite_eq_left (Finset.mem_univ _),Matrix.mul_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [mul_assoc]
  refine congrArg (fun z => A x.1 y.1 * z) ?_
  refine congrArg (fun z => stateMask (u x.1) x.2.1 x.2.2 t * z) ?_
  exact congrArg (fun M : Matrix (Draw P) (Draw P) ℂ => M t y.2.2)
    (stateMask_conjTranspose (u y.1) y.2.1)



theorem maskEmbed_intertwine (u : ι → (D5.PhysicalState K J)) (A : ι → ι → ℂ) :
    (maskEmbed (P:=P) u * drawDiagonal (P:=P) A * (maskEmbed (P:=P) u)ᴴ) * maskEmbed (P:=P) u =
      maskEmbed (P:=P) u * (heldBlock (P:=P) u * drawDiagonal (P:=P) A * heldBlock (P:=P) u) := by
  let E : Matrix (ι × (Finset (PrimeTag P)) × Draw P) (ι × Draw P) ℂ := maskEmbed (P:=P) u
  let B : (Matrix (ι × Draw P) (ι × Draw P) ℂ) := drawDiagonal (P:=P) A
  let H : (Matrix (ι × Draw P) (ι × Draw P) ℂ) := heldBlock (P:=P) u
  have hGram : Eᴴ*E=H := maskEmbed_gram u
  have hHeld : E*H=E := maskEmbed_mul_heldBlock (P:=P) u
  change E*B*Eᴴ*E = E*(H*B*H)
  calc
    _ = (E*B)*(Eᴴ*E) := Matrix.mul_assoc _ _ _
    _ = (E*B)*H := by rw [hGram]
    _ = ((E*H)*B)*H := by rw [hHeld]
    _ = _ := by simp only [Matrix.mul_assoc]


theorem maskEmbed_inner (u : ι → (D5.PhysicalState K J)) (x y : (ι × Draw P) → ℂ)
    (hy : heldBlock (P:=P) u *ᵥ y = y) :
    star (maskEmbed (P:=P) u *ᵥ x) ⬝ᵥ (maskEmbed (P:=P) u *ᵥ y) = star x ⬝ᵥ y := by
  rw [Matrix.star_mulVec,dotProduct_mulVec,Matrix.vecMul_vecMul,← dotProduct_mulVec,maskEmbed_gram,hy]

end SmoothPred.V2.Intrinsic
end

end


section
open Finset
open scoped BigOperators Classical Matrix Matrix.Norms.L2Operator
noncomputable section

namespace SmoothPred.V4.Register
open SmoothPred.D5 SmoothPred.V2.Intrinsic SmoothPred.V3 SmoothPred.V5

variable {K J P : ℕ}

def actualMode (u : (D5.PhysicalState K J)) (E : (Finset (PrimeTag P))) (p : PrimeTag P) : FrameMode (tagSize p) :=
  if p ∈ stateTags u P then .held (tagLine p u.1)
  else if p ∈ E then .centered
  else .constant ⟨0,Nat.succ_pos _⟩

def localLift (u : (D5.PhysicalState K J)) (E : (Finset (PrimeTag P))) (p : PrimeTag P) : Mat (tagSize p) :=
  if p ∈ stateTags u P ∧ p ∈ E then 0 else frameLift _ (actualMode u E p)

def localSupport (u : (D5.PhysicalState K J)) (E : (Finset (PrimeTag P))) (p : PrimeTag P) : Mat (tagSize p) :=
  if p ∈ stateTags u P ∧ p ∈ E then 0 else frameSupport _ (actualMode u E p)

def synth (u : (D5.PhysicalState K J)) (E : (Finset (PrimeTag P))) : (Matrix (Draw P) (Draw P) ℂ) :=
  tensorMatrix (localLift u E)

def support (u : (D5.PhysicalState K J)) (E : (Finset (PrimeTag P))) : (Matrix (Draw P) (Draw P) ℂ) :=
  tensorMatrix (localSupport u E)

def middle (u v : (D5.PhysicalState K J)) (E F : (Finset (PrimeTag P))) : (Matrix (Draw P) (Draw P) ℂ) :=
  tensorMatrix (fun p => frameMiddle _ (actualMode u E p) (actualMode v F p))

theorem tensor_adjoint {ι : Type*} [Fintype ι] {sizes : ι → ℕ}
    (T : ∀ i, Mat (sizes i)) :
    (tensorMatrix T)ᴴ=tensorMatrix (fun i => (T i)ᴴ) := by
  ext x y
  simp only [Matrix.conjTranspose_apply, tensorMatrix, star_prod]

theorem synth_output (u : (D5.PhysicalState K J)) (E : (Finset (PrimeTag P))) :
    synth u E * (synth u E)ᴴ = stateMask u E := by
  unfold synth stateMask
  rw [tensor_adjoint,tensorMatrix_mul]
  congr 1
  funext p
  by_cases hu : p ∈ stateTags u P <;> by_cases hE : p ∈ E
  · simp [localLift,hu,hE,maskFactor,nonconstFactor]
  · simp [localLift,actualMode,hu,hE,frameLift,maskFactor,constFactor,
      fixed_hermitian,fixed_idempotent]
  · simp [localLift,actualMode,hu,hE,frameLift,maskFactor,nonconstFactor,
      centeredProjector_conjTranspose,centeredProjector_mul_centered _ (Nat.succ_pos _)]
  · simp [localLift,actualMode,hu,hE,frameLift,maskFactor,constFactor,constLift_output]

theorem synth_input (u : (D5.PhysicalState K J)) (E : (Finset (PrimeTag P))) :
    (synth u E)ᴴ * synth u E = support u E := by
  unfold synth support
  rw [tensor_adjoint,tensorMatrix_mul]
  congr 1
  funext p
  by_cases hf : p ∈ stateTags u P ∧ p ∈ E
  · simp [localLift,localSupport,hf]
  · simp [localLift,localSupport,hf,frameSupport_input (Nat.succ_pos _) (actualMode u E p)]

theorem support_hermitian (u : (D5.PhysicalState K J)) (E : (Finset (PrimeTag P))) :
    (support u E)ᴴ=support u E := by
  rw [←synth_input,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]

theorem support_idempotent (u : (D5.PhysicalState K J)) (E : (Finset (PrimeTag P))) :
    support u E * support u E = support u E := by
  unfold support
  rw [tensorMatrix_mul]
  congr 1
  funext p
  by_cases hf : p ∈ stateTags u P ∧ p ∈ E
  · simp [localSupport,hf]
  · simp [localSupport,hf,frameSupport_idempotent (Nat.succ_pos _) (actualMode u E p)]

theorem synth_contracts (u : (D5.PhysicalState K J)) (E : (Finset (PrimeTag P))) : ‖synth u E‖≤1 := by
  have hs := Matrix.l2_opNorm_conjTranspose_mul_self (support u E)
  rw [support_hermitian,support_idempotent] at hs
  have h := Matrix.l2_opNorm_conjTranspose_mul_self (synth u E)
  rw [synth_input] at h
  have h₁ : ‖support u E‖≤1 := by nlinarith [norm_nonneg (support u E)]
  nlinarith [norm_nonneg (synth u E)]

theorem actual_overlap (u v : (D5.PhysicalState K J)) (E F : (Finset (PrimeTag P))) :
    (synth u E)ᴴ * synth v F = support u E * middle u v E F * support v F := by
  unfold synth support middle
  rw [tensor_adjoint,tensorMatrix_mul,tensorMatrix_mul,tensorMatrix_mul]
  congr 1
  funext p
  by_cases hu : p ∈ stateTags u P ∧ p ∈ E <;> by_cases hv : p ∈ stateTags v P ∧ p ∈ F
  · simp [localLift,localSupport,hu,hv]
  · simp [localLift,localSupport,hu,hv]
  · simp [localLift,localSupport,hu,hv]
  · simpa [localLift,localSupport,hu,hv] using frame_overlap (actualMode u E p) (actualMode v F p)

theorem stateMask_factorization (u v : (D5.PhysicalState K J)) (E F : (Finset (PrimeTag P))) :
    stateMask u E*stateMask v F =
      (synth u E*support u E) * middle u v E F * (support v F*(synth v F)ᴴ) := by
  rw [←synth_output,←synth_output]
  calc
    _ = synth u E*((synth u E)ᴴ * synth v F)*(synth v F)ᴴ := by noncomm_ring
    _ = _ := by rw [actual_overlap]; noncomm_ring

theorem middle_norm (u v : (D5.PhysicalState K J)) (E F : (Finset (PrimeTag P))) (x y : Draw P) :
    ‖middle u v E F x y‖ ≤ ∏ p : PrimeTag P,
      middleAmplitude (tagSize p) (actualMode u E p) (actualMode v F p) := by
  unfold middle tensorMatrix
  rw [norm_prod]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
    (fun _ _ => norm_middle_entry _ _ _ _)



def middleDraw (u v : (D5.PhysicalState K J)) (E F : (Finset (PrimeTag P))) (x : Draw P) : Draw P :=
  fun p => middleTarget (actualMode u E p) (actualMode v F p) (x p)

theorem middleDraw_unique (u v : (D5.PhysicalState K J)) (E F : (Finset (PrimeTag P))) (x y : Draw P)
    (h : middle u v E F x y ≠ 0) : y=middleDraw u v E F x := by
  unfold middle tensorMatrix at h
  have h' := Finset.prod_ne_zero_iff.mp h
  funext p
  exact middle_target_of_nonzero _ _ _ _ (h' p (mem_univ _))





end SmoothPred.V4.Register
end

end


section
namespace SmoothPred.V4.Actual
open Finset Real SmoothPred.D2 SmoothPred.D5 SmoothPred.V5 SmoothPred.V2.Intrinsic
open SmoothPred.TransitionMarkFibre SmoothPred.TransitionMarkFibre.MarkBox
open scoped BigOperators Classical
noncomputable section
variable {K J P d : ℕ} {m : MarkBox K}

open SmoothPred.V4.Register
variable {x y : PhysicalState K J} {k : PhysicalChoice K J}
    {E F F' : Finset (PrimeTag P)} {a b b' : Draw P}

def leaving (x : PhysicalState K J) (k : PhysicalChoice K J) (F : Finset (PrimeTag P)) :=
  univ.filter fun i => x.2 i (k i).1 ∈ F.image tagValue

theorem kept_mask (p : PrimeTag P) (hx : p ∉ stateTags x P) (hy : p ∉ stateTags y P)
    (hm : middle x y E F a b ≠ 0) : p ∈ E ↔ p ∈ F := by
  unfold middle tensorMatrix at hm
  have hh := prod_ne_zero_iff.mp hm p (mem_univ _)
  by_cases he : p ∈ E <;> by_cases hf : p ∈ F <;>
    simp [actualMode,frameMiddle,hx,hy,he,hf] at hh ⊢

theorem released_fixed (hk : k ∈ m.fullChoices J d P x y)
    (p : PrimeTag P) (hx : p ∈ stateTags x P) (hy : p ∉ stateTags y P) :
    ∃ i, x.2 i (k i).1 = tagValue p := by
  obtain ⟨i,j,he⟩ := (mem_filter.mp hx).2
  have hL := PhysicalWalk.admissibleChoices_respectsLists P m.bands m.markGate
    (padGate d) x y k hk i
  by_cases h : j = (k i).1
  · exact ⟨i,h ▸ he⟩
  · have hh := congrFun hL j
    rw [Function.update_apply,ite_eq_right h] at hh
    exact (hy (mem_filter.mpr ⟨mem_univ _,i,j,hh.trans he⟩)).elim

theorem free_tag_iff (p : PrimeTag P) : tagValue p ∈ F.image tagValue ↔ p ∈ F :=
  ⟨fun h => by
    obtain ⟨q,hq,he⟩ := mem_image.mp h
    exact tagValue_inj he ▸ hq,mem_image_of_mem _⟩

theorem sparse_unique (hk : k ∈ m.fullChoices J d P x y)
    (hF : Disjoint (stateTags y P) F) (hF' : Disjoint (stateTags y P) F')
    (hm : middle x y E F a b ≠ 0) (hm' : middle x y E F' a b' ≠ 0)
    (hl : leaving x k F = leaving x k F') : F = F' ∧ b = b' := by
  have hEq : F = F' := by
    ext p
    by_cases hy : p ∈ stateTags y P
    · simp [disjoint_left.mp hF hy,disjoint_left.mp hF' hy]
    by_cases hx : p ∈ stateTags x P
    · obtain ⟨i,hi⟩ := released_fixed hk p hx hy
      have hh : i ∈ leaving x k F ↔ i ∈ leaving x k F' := by rw [hl]
      simpa only [leaving,mem_filter,mem_univ,true_and,hi,free_tag_iff] using hh
    · exact (kept_mask p hx hy hm).symm.trans (kept_mask p hx hy hm')
  subst F'
  exact ⟨rfl,(middleDraw_unique _ _ _ _ _ _ hm).trans (middleDraw_unique _ _ _ _ _ _ hm').symm⟩

theorem incoming_tag (hk : k ∈ m.fullChoices J d P x y) (i : Fin K) (p : PrimeTag P)
    (he : (k i).2 = tagValue p) : p ∈ stateTags y P := by
  have hL := PhysicalWalk.admissibleChoices_respectsLists P m.bands m.markGate
    (padGate d) x y k hk i
  have hh := congrFun hL (k i).1
  rw [Function.update_self] at hh
  exact mem_filter.mpr ⟨mem_univ _,i,(k i).1,hh.trans he⟩

theorem sparse_hit (hk : k ∈ m.fullChoices J d P x y)
    (hE : Disjoint (stateTags x P) E)
    (hm : middle x y E F a b ≠ 0)
    (i : Fin K) (hi : i ∈ reused (y,k) (E.image tagValue)) :
    Hit a (incoming (y,k) i) y.1 := by
  obtain ⟨p,hp,he⟩ := mem_image.mp (mem_filter.mp hi).2
  have hy := incoming_tag hk i p he.symm
  have hx : p ∉ stateTags x P := fun h => disjoint_left.mp hE h hp
  unfold middle tensorMatrix at hm
  have hh := prod_ne_zero_iff.mp hm p (mem_univ _)
  simp only [actualMode,hx,hy,hp,ite_true,ite_false,frameMiddle,fixedCoordinate] at hh
  refine ⟨p,he,?_⟩
  by_contra h
  simp [h] at hh


end
end SmoothPred.V4.Actual

end


section
namespace SmoothPred.V4.Actual
open Finset Real SmoothPred.D2 SmoothPred.D5 SmoothPred.V5 SmoothPred.V2.Intrinsic
open SmoothPred.TransitionMarkFibre SmoothPred.TransitionMarkFibre.MarkBox
open scoped BigOperators Classical
noncomputable section
variable {K J P d : ℕ} {m : MarkBox K}

open SmoothPred.V4.Register
variable {x y : PhysicalState K J} {k : PhysicalChoice K J}
    {E F F' : Finset (PrimeTag P)} {a b b' : Draw P}

def newTag (hk : k ∈ m.fullChoices J d P x y) (i : Fin K) : PrimeTag P :=
  tagOf (k i).2 ((PhysicalWalk.mem_admissibleChoices.mp hk).1 i).2
    (m.hp i _ ((PhysicalWalk.mem_admissibleChoices.mp hk).2.1 i).2.2.2.1)

theorem newTag_inj (hd : m.disjoint) (hk : k ∈ m.fullChoices J d P x y) :
    Function.Injective (newTag hk) := by
  intro i j he
  have hb : ∀ i, tagValue (newTag hk i) ∈ m.s i :=
    fun i => ((PhysicalWalk.mem_admissibleChoices.mp hk).2.1 i).2.2.2.1
  exact hd _ _ _ (hb i) (he.symm ▸ hb j)

theorem newTag_unused (hd : m.disjoint) (hk : k ∈ m.fullChoices J d P x y) (i : Fin K) :
    newTag hk i ∉ stateTags x P := by
  intro h
  obtain ⟨j,l,he⟩ := (mem_filter.mp h).2
  let op := decodeSlot (x,y,k)
  have hh : op.Valid m.bands := (PhysicalWalk.mem_admissibleChoices.mp hk).2.1
  have hv := (op.valid_iff_src m.bands).mp hh
  have hs : op.src = x.2 := decoded_src _ _ _
  rw [hs] at hv
  have heq : j = i := hd _ _ _ ((hv j).2.1 l)
    (he.symm ▸ (show tagValue (newTag hk i) ∈ m.s i from (hv i).2.2.1))
  subst j
  exact (hv i).2.2.2 ⟨l,he⟩

theorem fresh_exact (hd : m.disjoint) (hk : k ∈ m.fullChoices J d P x y)
    (hm : middle x y E F a b ≠ 0) :
    ((stateTags y P ∪ F) \ (stateTags x P ∪ E)) =
      (univ \ reused (y,k) (E.image tagValue)).image (newTag hk) := by
  ext p
  constructor
  · intro hp
    obtain ⟨hy,hx⟩ := mem_sdiff.mp hp
    have hx' : p ∉ stateTags x P := fun he => hx (mem_union_left _ he)
    have he : p ∉ E := fun h => hx (mem_union_right _ h)
    have hy' : p ∈ stateTags y P := by
      by_contra hu
      exact he ((kept_mask p hx' hu hm).mpr ((mem_union.mp hy).resolve_left hu))
    obtain ⟨i,j,hj⟩ := (mem_filter.mp hy').2
    have hL := congrFun (PhysicalWalk.admissibleChoices_respectsLists P m.bands
      m.markGate (padGate d) x y k hk i) j
    rw [Function.update_apply] at hL
    by_cases hh : j = (k i).1
    · rw [ite_eq_left hh] at hL
      have hq : tagValue (newTag hk i) = tagValue p := hL.symm.trans hj
      refine mem_image.mpr ⟨i,mem_sdiff.mpr ⟨mem_univ _,?_⟩,tagValue_inj hq⟩
      intro hr
      exact he ((free_tag_iff p).mp (hq ▸
        (show tagValue (newTag hk i) ∈ E.image tagValue from (mem_filter.mp hr).2)))
    · rw [ite_eq_right hh] at hL
      exact (hx' (mem_filter.mpr ⟨mem_univ _,i,j,hL.symm.trans hj⟩)).elim
  · intro hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    refine mem_sdiff.mpr ⟨mem_union_left _ (incoming_tag hk i _ rfl),?_⟩
    intro h
    have hr := (mem_union.mp h).resolve_left (newTag_unused hd hk i)
    exact (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _,mem_image_of_mem tagValue hr⟩)

theorem fresh_product (hd : m.disjoint) (hk : k ∈ m.fullChoices J d P x y)
    (hm : middle x y E F a b ≠ 0) :
    (∏ p ∈ ((stateTags y P ∪ F) \ (stateTags x P ∪ E)), (tagSize p:ℝ)⁻¹) =
      ∏ i ∈ univ \ reused (y,k) (E.image tagValue), ((incoming (y,k) i:ℝ)+1)⁻¹ := by
  rw [fresh_exact hd hk hm,prod_image (newTag_inj hd hk).injOn]
  apply prod_congr rfl
  intro i _
  simp only [tagSize,Nat.cast_succ]
  rfl


end
end SmoothPred.V4.Actual

end


section
namespace SmoothPred.V4.Actual
open Finset Real SmoothPred.D2 SmoothPred.D5 SmoothPred.V5 SmoothPred.V2.Intrinsic
open SmoothPred.TransitionMarkFibre SmoothPred.TransitionMarkFibre.MarkBox
open scoped BigOperators Classical
noncomputable section
variable {K J P d : ℕ} {m : MarkBox K}

open SmoothPred.V4.Register
variable {B : Type*} {pos : B → PhysicalState K J} {mask : B → Finset (PrimeTag P)}
    {x : Draw P × B} {S I : Finset (Fin K)} {s t : ℝ} {w : Point}
    {μ : Fin K → ℕ → ℝ} {V Δ ε : Fin K → ℝ} {Z : Fin K → ℕ}

abbrev Edge (B : Type*) (K J P : ℕ) := (Draw P × B) × PhysicalChoice K J

def forget (pos : B → PhysicalState K J) (u : Edge B K J P) : Step K J :=
  (pos u.1.2,u.2)

def kind (pos : B → PhysicalState K J) (mask : B → Finset (PrimeTag P))
    (x : Draw P × B) (u : Edge B K J P) :=
  (reused (forget pos u) ((mask x.2).image tagValue), leaving (pos x.2) u.2 (mask u.1.2))

def amp (pos : B → PhysicalState K J) (mask : B → Finset (PrimeTag P))
    (x y : Draw P × B) : ℂ :=
  middle (pos x.2) (pos y.2) (mask x.2) (mask y.2) x.1 y.1

structure Domain (m : MarkBox K) (pos : B → PhysicalState K J)
    (mask : B → Finset (PrimeTag P)) (s t : ℝ) : Prop where
  inj : Function.Injective (fun b => (pos b,mask b))
  held : ∀ b, Disjoint (stateTags (pos b) P) (mask b)
  primitive : ∀ b, IsCoprime (pos b).1.1 (pos b).1.2
  lower : ∀ b, 1/16 ≤ rootCoord s t (pos b).1
  upper : ∀ b, rootCoord s t (pos b).1 ≤ 16
  labels : ∀ b, slotListOK m.bands (pos b).2

def supportRow (m : MarkBox K) (d : ℕ) (pos : B → PhysicalState K J)
    (mask : B → Finset (PrimeTag P)) (x : Draw P × B)
    (S I : Finset (Fin K)) (W : Finset (Edge B K J P)) : Prop :=
  ∀ u ∈ W, u.2 ∈ m.fullChoices J d P (pos x.2) (pos u.1.2) ∧
    amp pos mask x u.1 ≠ 0 ∧ kind pos mask x u = (S,I)

variable {W : Finset (Edge B K J P)}
namespace Domain
variable (h : Domain m pos mask s t) (hs : supportRow m d pos mask x S I W)
include h hs
theorem forget_inj : Set.InjOn (forget (P:=P) pos) (↑W : Set (Edge B K J P)) := by
  rintro ⟨⟨b,y⟩,k⟩ hu ⟨⟨b',y'⟩,k'⟩ hv he
  obtain ⟨hk,hm,hc⟩ := hs _ hu
  obtain ⟨_,hm',hc'⟩ := hs _ hv
  change (pos y,k) = (pos y',k') at he
  obtain ⟨hp,rfl⟩ := Prod.mk.inj he
  have hl : leaving (pos x.2) k (mask y) = leaving (pos x.2) k (mask y') :=
    congrArg Prod.snd (hc.trans hc'.symm)
  change middle _ (pos y') _ (mask y') _ b' ≠ 0 at hm'
  have hh := h.held y'
  rw [← hp] at hm' hh
  obtain ⟨hf,hb⟩ := sparse_unique hk (h.held y) hh hm hm' hl
  have hy : y = y' := h.inj (Prod.ext hp hf)
  exact Prod.ext (Prod.ext hb hy) rfl

theorem legal :
    Legal m d (pos x.2) ((mask x.2).image tagValue) x.1 s t S (W.image (forget pos)) := by
  intro u hu
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
  obtain ⟨hk,hm,hc⟩ := hs v hv
  have hh : reused (forget pos v) ((mask x.2).image tagValue) = S := congrArg Prod.fst hc
  refine ⟨hk,h.primitive _,(by norm_num : (0:ℝ)≤1/16).trans (h.lower _),h.upper _,hh,?_⟩
  intro i hi
  exact sparse_hit hk (h.held _) hm i (hh.symm ▸ hi)

theorem sum_le (cost : Edge B K J P → ℝ) (c : ℝ)
    (hc : ∀ u ∈ W, cost u ≤ c*rowFactor V S (forget pos u)) :
    ∑ u ∈ W, cost u ≤ c * ∑ u ∈ W.image (forget pos), rowFactor V S u := by
  rw [sum_image (h.forget_inj hs),mul_sum]
  exact sum_le_sum hc
end Domain


end
end SmoothPred.V4.Actual

end


section
open Finset
open scoped BigOperators Classical Matrix Matrix.Norms.L2Operator
noncomputable section

namespace SmoothPred.V4.Register
open SmoothPred.D5 SmoothPred.V2.Intrinsic SmoothPred.V3 SmoothPred.V5

variable {n K J P : ℕ}

def modeActive (m : FrameMode n) : Bool :=
  match m with
  | .constant _ => false
  | _ => true

def modeWeight (n : ℕ) (m : FrameMode n) : ℝ :=
  if modeActive m then (Real.sqrt (n:ℝ))⁻¹ else 1

def rowProbability (n : ℕ) (m l : FrameMode n) : ℝ :=
  if modeActive l && !modeActive m then (n:ℝ)⁻¹ else 1

theorem local_weight_forward (m l : FrameMode n) (i j : Fin n) :
    ‖frameMiddle n m l i j‖*modeWeight n l ≤ modeWeight n m*rowProbability n m l := by
  have hA : 0≤(Real.sqrt (n:ℝ))⁻¹ := by positivity
  have hS : (Real.sqrt (n:ℝ))⁻¹*(Real.sqrt (n:ℝ))⁻¹=(n:ℝ)⁻¹ := by
    rw [←mul_inv,Real.mul_self_sqrt (Nat.cast_nonneg _)]
  have h := norm_middle_entry m l i j
  cases m <;> cases l
  all_goals simp only [modeWeight,modeActive,rowProbability,middleAmplitude,Bool.not_false,
    Bool.not_true,Bool.true_and,Bool.false_and,ite_true,ite_false,Bool.false_eq_true] at h ⊢
  · simpa using mul_le_mul_of_nonneg_right h hA
  · simpa using h
  · simpa using mul_le_mul_of_nonneg_right h hA
  · simpa [hS] using mul_le_mul_of_nonneg_right h hA
  · simpa using h
  · simp [frameMiddle,Matrix.zero_apply]
  · simpa using mul_le_mul_of_nonneg_right h hA
  · simp [frameMiddle,Matrix.zero_apply,hA]
  · simpa using mul_le_mul_of_nonneg_right h hA

def frameWeight (u : (D5.PhysicalState K J)) (E : (Finset (PrimeTag P))) : ℝ :=
  ∏ p : PrimeTag P, modeWeight (tagSize p) (actualMode u E p)

theorem frameWeight_pos (u : (D5.PhysicalState K J)) (E : (Finset (PrimeTag P))) :
    0<frameWeight u E := by
  unfold frameWeight
  apply Finset.prod_pos
  intro p _
  unfold modeWeight
  split
  · exact inv_pos.mpr (Real.sqrt_pos.mpr (show 0<(tagSize p:ℝ) by
      exact_mod_cast Nat.succ_pos (tagValue p)))
  · norm_num

theorem middle_weighted_row (u v : (D5.PhysicalState K J)) (E F : (Finset (PrimeTag P))) (x y : Draw P) :
    ‖middle u v E F x y‖*frameWeight v F ≤
      frameWeight u E * ∏ p : PrimeTag P,
        rowProbability (tagSize p) (actualMode u E p) (actualMode v F p) := by
  unfold middle tensorMatrix frameWeight
  rw [norm_prod,← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod₀ (fun p _ => mul_nonneg (norm_nonneg _) (by unfold modeWeight; positivity))
    (fun p _ => local_weight_forward _ _ _ _)

theorem frame_active_iff (u : (D5.PhysicalState K J)) (E : (Finset (PrimeTag P))) (p : PrimeTag P) :
    modeActive (actualMode u E p)=true ↔ p∈stateTags u P∪E := by
  by_cases hu:p∈stateTags u P <;> by_cases hE:p∈E <;> simp [actualMode,modeActive,hu,hE]

theorem middle_weighted_row_exact (u v : (D5.PhysicalState K J)) (E F : (Finset (PrimeTag P))) (x y : Draw P) :
    ‖middle u v E F x y‖*frameWeight v F ≤ frameWeight u E*
      ∏ p ∈ ((stateTags v P∪F) \ (stateTags u P∪E)), (tagSize p:ℝ)⁻¹ := by
  refine (middle_weighted_row u v E F x y).trans_eq ?_
  congr 1
  let S := (stateTags v P∪F) \ (stateTags u P∪E)
  have he (p : PrimeTag P) :
      rowProbability (tagSize p) (actualMode u E p) (actualMode v F p) =
      if p∈S then (tagSize p:ℝ)⁻¹ else 1 := by
    have hu : modeActive (actualMode u E p)=decide (p∈stateTags u P∪E) := by
      apply Bool.eq_iff_iff.mpr
      simp [frame_active_iff]
    have hv : modeActive (actualMode v F p)=decide (p∈stateTags v P∪F) := by
      apply Bool.eq_iff_iff.mpr
      simp [frame_active_iff]
    by_cases h₁ : p∈stateTags u P∪E <;> by_cases h₂ : p∈stateTags v P∪F <;>
      simp [rowProbability,hu,hv,S,h₁,h₂]
  simp_rw [he]
  rw [←Finset.prod_filter]
  apply Finset.prod_congr _ (fun _ _ => rfl)
  ext p
  simp [S]




end SmoothPred.V4.Register
end

end


section
namespace SmoothPred.V4.Actual
open Finset Real SmoothPred.D2 SmoothPred.D5 SmoothPred.V5 SmoothPred.V2.Intrinsic
open SmoothPred.TransitionMarkFibre SmoothPred.TransitionMarkFibre.MarkBox
open scoped BigOperators Classical
noncomputable section
variable {K J P d : ℕ} {m : MarkBox K}

open SmoothPred.V4.Register
variable {B : Type*} {pos : B → PhysicalState K J} {mask : B → Finset (PrimeTag P)}
    {x : Draw P × B} {S I : Finset (Fin K)} {s t : ℝ} {w : Point}
    {μ : Fin K → ℕ → ℝ} {V Δ ε : Fin K → ℝ} {Z : Fin K → ℕ}

variable {R : ℕ} {δ : ℝ}
def wt (pos : B → PhysicalState K J) (mask : B → Finset (PrimeTag P)) (x : Draw P × B) :=
  frameWeight (pos x.2) (mask x.2)

def budget (J : ℕ) (V : Fin K → ℝ) (R : ℕ) (δ : ℝ) (S : Finset (Fin K)) :=
  if S = ∅ then 257 else classBound J V S R δ

structure Window (m : MarkBox K) (pos : B → PhysicalState K J)
    (mask : B → Finset (PrimeTag P)) (s t : ℝ)
    (μ : Fin K → ℕ → ℝ) (V : Fin K → ℝ) (Z : Fin K → ℕ)
    (Δ : Fin K → ℝ) (R : ℕ) (δ : ℝ) : Prop extends Domain m pos mask s t where
  disj : m.disjoint
  labels_le : ∀ i p, p ∈ m.s i → p ≤ P
  law : m.Law μ V
  cap : m.lowerCap Z
  margin : m.margin Δ
  rank : ∀ b, (mask b).card ≤ R
  nonneg : 0 ≤ δ
  gate : ∀ b, ∃ w, det (pos b).1 w = 1 ∧ ∀ S : Finset (Fin K), ∀ hi : S.Nonempty,
    m.badMass μ (pos b).2 S (Z (S.max' hi)) (rootCoord s t w/rootCoord s t (pos b).1)
      (Δ (S.max' hi)) ≤ δ

theorem classBound_mono {N : ℕ} (hv : ∀ i, 0 < V i) (hδ : 0 ≤ δ) (hn : N ≤ R) :
    classBound J V S N δ ≤ classBound J V S R δ := by
  have hp : 0 ≤ ∏ i ∈ S, (V i)⁻¹ := prod_nonneg fun i _ => inv_nonneg.mpr (hv i).le
  unfold classBound
  gcongr

theorem budget_nn (hv : ∀ i, 0 < V i) (hδ : 0 ≤ δ) (S : Finset (Fin K)) :
    0 ≤ budget J V R δ S := by
  have hp : 0 ≤ ∏ i ∈ S, (V i)⁻¹ := prod_nonneg fun i _ => inv_nonneg.mpr (hv i).le
  unfold budget classBound
  split <;> positivity

namespace Window
variable (h : Window m pos mask s t μ V Z Δ R δ)
include h

theorem estimate {W : Finset (Edge B K J P)} (hs : supportRow m d pos mask x S I W)
    (cost : Edge B K J P → ℝ)
    (hc : ∀ u ∈ W, cost u ≤ wt pos mask x * rowFactor V S (forget pos u)) :
    ∑ u ∈ W, cost u ≤ budget J V R δ S * wt pos mask x := by
  rw [mul_comm]
  apply (h.toDomain.sum_le hs cost _ hc).trans
  apply mul_le_mul_of_nonneg_left _ (frameWeight_pos _ _).le
  obtain ⟨w,hw,hg⟩ := h.gate x.2
  have hl := h.toDomain.legal hs
  unfold budget
  split
  · rename_i he
    subst S
    exact hl.empty_budget hw (h.lower _) h.law _ (fun _ _ => le_rfl)
  · rename_i he
    have hne := nonempty_iff_ne_empty.mpr he
    apply le_trans _ (classBound_mono h.law.positive h.nonneg (card_image_le.trans (h.rank x.2) :
      ((mask x.2).image tagValue).card ≤ R))
    exact hl.class_budget (ε := fun _ => δ) h.disj (h.labels _) hw (h.lower _)
      hne h.cap h.margin h.law (hg S hne) _ (fun _ _ => le_rfl)

theorem step_cost {u : Edge B K J P} (hk : u.2 ∈ m.fullChoices J d P (pos x.2) (pos u.1.2))
    (hn : amp pos mask x u.1 ≠ 0) (hs : kind pos mask x u = (S,I))
    {c : ℂ} (hc : ‖c‖ ≤ entryScale V J) :
    ‖c*amp pos mask x u.1‖ * wt pos mask u.1 ≤ wt pos mask x * rowFactor V S (forget pos u) := by
  have hh := middle_weighted_row_exact (pos x.2) (pos u.1.2) (mask x.2) (mask u.1.2) x.1 u.1.1
  rw [fresh_product h.disj hk hn] at hh
  have hs' : reused (pos u.1.2,u.2) ((mask x.2).image tagValue) = S := congrArg Prod.fst hs
  rw [hs'] at hh
  rw [norm_mul,mul_assoc]
  apply (mul_le_mul hc hh (mul_nonneg (norm_nonneg _) (frameWeight_pos _ _).le)
    (entryScale_nn h.law.positive J)).trans
  unfold wt rowFactor entryScale forget
  rw [mul_left_comm,div_mul_eq_mul_div]
end Window


end
end SmoothPred.V4.Actual

end


section
namespace SmoothPred.V4.Actual
open Finset Real SmoothPred.D2 SmoothPred.D5 SmoothPred.V5 SmoothPred.V2.Intrinsic
open SmoothPred.TransitionMarkFibre SmoothPred.TransitionMarkFibre.MarkBox
open scoped BigOperators Classical
noncomputable section
variable {K J P d : ℕ} {m : MarkBox K}

open SmoothPred.V4.Register
variable {B : Type*} {pos : B → PhysicalState K J} {mask : B → Finset (PrimeTag P)}
    {x : Draw P × B} {S I : Finset (Fin K)} {s t : ℝ} {w : Point}
    {μ : Fin K → ℕ → ℝ} {V Δ ε : Fin K → ℝ} {Z : Fin K → ℕ}

variable {R : ℕ} {δ : ℝ}
abbrev Weight (K J : ℕ) := PhysicalState K J → PhysicalState K J → PhysicalChoice K J → ℂ

def selectedSlots (m : MarkBox K) (d : ℕ) (pos : B → PhysicalState K J)
    (mask : B → Finset (PrimeTag P)) (S I : Finset (Fin K)) (x y : Draw P × B) :=
  (m.fullChoices J d P (pos x.2) (pos y.2)).filter fun k =>
    amp pos mask x y ≠ 0 ∧ kind pos mask x (y,k) = (S,I)

def sliceMat (m : MarkBox K) (d : ℕ) (pos : B → PhysicalState K J)
    (mask : B → Finset (PrimeTag P)) (c : Weight K J) (S I : Finset (Fin K)) :
    Matrix (Draw P × B) (Draw P × B) ℂ := fun x y =>
  ∑ k ∈ selectedSlots m d pos mask S I x y, c (pos x.2) (pos y.2) k * amp pos mask x y

def rowEntries (m : MarkBox K) (d : ℕ) (pos : B → PhysicalState K J)
    (mask : B → Finset (PrimeTag P)) (S I : Finset (Fin K))
    (x : Draw P × B) (T : Finset (Draw P × B)) :=
  T.biUnion fun y => ({y} ×ˢ selectedSlots m d pos mask S I x y)

theorem entries_iff {u : Edge B K J P} {T : Finset (Draw P × B)} :
    u ∈ rowEntries m d pos mask S I x T ↔
    u.1 ∈ T ∧ u.2 ∈ selectedSlots m d pos mask S I x u.1 := by
  simp only [rowEntries,mem_biUnion,mem_product,mem_singleton]
  constructor
  · rintro ⟨y,hy,he,hk⟩
    rw [he]
    exact ⟨hy,hk⟩
  · exact fun ⟨h1,h2⟩ => ⟨u.1,h1,rfl,h2⟩

theorem entries_sum (T : Finset (Draw P × B)) (f : Edge B K J P → ℝ) :
    (∑ u ∈ rowEntries m d pos mask S I x T, f u) =
    ∑ y ∈ T, ∑ k ∈ selectedSlots m d pos mask S I x y, f (y,k) := by
  unfold rowEntries
  rw [sum_biUnion]
  · apply sum_congr rfl
    intro y _
    rw [sum_product,sum_singleton]
  · intro y _ z _ he
    exact disjoint_left.mpr fun u hu hv => he
      ((mem_singleton.mp (mem_product.mp hu).1).symm.trans (mem_singleton.mp (mem_product.mp hv).1))

def Bounded (m : MarkBox K) (d P : ℕ) (V : Fin K → ℝ) (c : Weight K J) :=
  ∀ x y, ∀ k ∈ m.fullChoices J d P x y, ‖c x y k‖ ≤ entryScale V J

theorem Window.slice_row (h : Window m pos mask s t μ V Z Δ R δ)
    {c : Weight K J} (hc : Bounded m d P V c) (S I : Finset (Fin K)) (x : Draw P × B)
    (T : Finset (Draw P × B)) :
    ∑ y ∈ T, ‖sliceMat m d pos mask c S I x y‖ * wt pos mask y ≤
      budget J V R δ S * wt pos mask x := by
  let f : Edge B K J P → ℝ := fun u =>
    ‖c (pos x.2) (pos u.1.2) u.2 * amp pos mask x u.1‖ * wt pos mask u.1
  have hs : supportRow m d pos mask x S I (rowEntries m d pos mask S I x T) :=
    fun _ hu => mem_filter.mp (entries_iff.mp hu).2
  have hh := h.estimate hs f (fun u hu => h.step_cost (hs _ hu).1
    (hs _ hu).2.1 (hs _ hu).2.2 (hc _ _ _ (hs _ hu).1))
  rw [entries_sum] at hh
  apply le_trans _ hh
  apply sum_le_sum
  intro y _
  unfold f
  simp only [← sum_mul]
  exact mul_le_mul_of_nonneg_right (norm_sum_le _ _) (frameWeight_pos _ _).le


end
end SmoothPred.V4.Actual

end


section
namespace SmoothPred.V4.Actual
open Finset Real SmoothPred.D2 SmoothPred.D5 SmoothPred.V5 SmoothPred.V2.Intrinsic
open SmoothPred.TransitionMarkFibre SmoothPred.TransitionMarkFibre.MarkBox
open scoped BigOperators Classical
noncomputable section
variable {K J P d : ℕ} {m : MarkBox K}

open SmoothPred.V4.Register
variable {B : Type*} {pos : B → PhysicalState K J} {mask : B → Finset (PrimeTag P)}
    {x : Draw P × B} {S I : Finset (Fin K)} {s t : ℝ} {w : Point}
    {μ : Fin K → ℕ → ℝ} {V Δ ε : Fin K → ℝ} {Z : Fin K → ℕ}

open scoped Matrix
variable {R : ℕ} {δ : ℝ} {y : Draw P × B} {k : PhysicalChoice K J}

theorem frame_star {n : ℕ} (m l : FrameMode n) : (frameMiddle n m l)ᴴ = frameMiddle n l m := by
  cases m <;> cases l <;> simp only [frameMiddle]
  · rename_i a b
    by_cases h : a=b
    · subst b; simp [fixed_hermitian]
    · simp [h,Ne.symm h]
  all_goals simp [unitEntry_adjoint,constantCoordinate_star,fixed_hermitian]

theorem amp_star (pos : B → PhysicalState K J) (mask : B → Finset (PrimeTag P))
    (x y : Draw P × B) :
    star (amp pos mask x y) = amp pos mask y x := by
  unfold amp middle
  rw [← Matrix.conjTranspose_apply,tensor_adjoint]
  simp_rw [frame_star]

def rev (c : Weight K J) : Weight K J := fun x y k => star (c y x (back x k))

theorem Bounded.rev_bound {c : Weight K J} (hc : Bounded m d P V c)
    (hp : ∀ i p, p ∈ m.s i → p ≤ P) : Bounded m d P V (rev c) := by
  intro x y k hk
  rw [rev,norm_star]
  exact hc _ _ _ (m.flip_full hp hk).1

theorem reverse_kind (hp : ∀ i p, p ∈ m.s i → p ≤ P)
    (hk : k ∈ m.fullChoices J d P (pos x.2) (pos y.2)) :
    kind pos mask y (x,back (pos x.2) k) =
      (kind pos mask x (y,k)).swap := by
  have he := (m.flip_full hp hk).2.1
  apply Prod.ext
  · rfl
  · change leaving (pos y.2) (back (pos x.2) k) (mask x.2) =
      reused (pos y.2,k) ((mask x.2).image tagValue)
    unfold leaving reused incoming
    apply filter_congr
    intro i _
    have hi := congrArg Prod.snd (congrFun he i)
    change (pos y.2).2 i (back (pos x.2) k i).1 = (k i).2 at hi
    simp only [hi]

theorem reverse_selected (hp : ∀ i p, p ∈ m.s i → p ≤ P)
    (hk : k ∈ selectedSlots m d pos mask S I x y) :
    back (pos x.2) k ∈ selectedSlots m d pos mask I S y x ∧
      back (pos y.2) (back (pos x.2) k) = k := by
  obtain ⟨hh,hn,hk⟩ := mem_filter.mp hk
  obtain ⟨h1,h2,_⟩ := m.flip_full hp hh
  exact ⟨mem_filter.mpr ⟨h1,by rw [← amp_star]; exact star_ne_zero.mpr hn,
    by rw [reverse_kind hp hh,hk];rfl⟩,h2⟩

theorem slice_star (hp : ∀ i p, p ∈ m.s i → p ≤ P) (c : Weight K J) :
    star (sliceMat m d pos mask c S I x y) = sliceMat m d pos mask (rev c) I S y x := by
  unfold sliceMat
  rw [star_sum]
  refine sum_bij' (fun k _ => back (pos x.2) k) (fun k _ => back (pos y.2) k)
    (fun _ hk => (reverse_selected hp hk).1) (fun _ hk => (reverse_selected hp hk).1)
    (fun _ hk => (reverse_selected hp hk).2) (fun _ hk => (reverse_selected hp hk).2) ?_
  intro k hk
  rw [star_mul',amp_star,rev,(reverse_selected hp hk).2]

theorem Window.slice_col (h : Window m pos mask s t μ V Z Δ R δ)
    {c : Weight K J} (hc : Bounded m d P V c) (S I : Finset (Fin K)) (y : Draw P × B)
    (T : Finset (Draw P × B)) :
    ∑ x ∈ T, ‖sliceMat m d pos mask c S I x y‖ * wt pos mask x ≤
      budget J V R δ I * wt pos mask y := by
  refine le_trans (le_of_eq ?_) (h.slice_row (hc.rev_bound h.labels_le) I S y T)
  apply sum_congr rfl
  intro x _
  rw [← slice_star h.labels_le,norm_star]


end
end SmoothPred.V4.Actual

end


section
open Finset
open scoped BigOperators Classical Matrix Matrix.Norms.L2Operator
noncomputable section

namespace SmoothPred.V4.Register
open SmoothPred.D5 SmoothPred.V2.Intrinsic SmoothPred.V3 SmoothPred.V5

variable {K J P : ℕ} {I B : Type*} [Fintype I] [Fintype B]

private theorem block_left (D : B → Matrix I I ℂ) (F : Matrix (I×B) (I×B) ℂ)
    (i j : I) (x y : B) :
    (Matrix.blockDiagonal D*F) (i,x) (j,y)=∑ k : I, D x i k*F (k,x) (j,y) := by
  erw [Matrix.mul_apply,Fintype.sum_prod_type]
  apply Fintype.sum_congr
  intro k
  simp only [Matrix.blockDiagonal_apply,ite_mul,zero_mul]
  rw [Finset.sum_eq_single x (fun b _ hb => ite_eq_right (Ne.symm hb))
    (fun hx => (hx (Finset.mem_univ _)).elim)]
  simp

private theorem block_right (F : Matrix (I×B) (I×B) ℂ) (D : B → Matrix I I ℂ)
    (i j : I) (x y : B) :
    (F*Matrix.blockDiagonal D) (i,x) (j,y)=∑ k : I, F (i,x) (k,y)*D y k j := by
  erw [Matrix.mul_apply,Fintype.sum_prod_type]
  apply Fintype.sum_congr
  intro k
  simp only [Matrix.blockDiagonal_apply,mul_ite,mul_zero]
  rw [Finset.sum_eq_single y (fun b _ hb => ite_eq_right hb) (by simp)]
  simp

section Actual
variable (pos : B → D5.PhysicalState K J) (mask : B → Finset (PrimeTag P))

def projectedFrame : (Matrix (Draw P × B) (Draw P × B) ℂ) :=
  Matrix.blockDiagonal fun b => synth (pos b) (mask b) * support (pos b) (mask b)

def compressed (W : B → B → ℂ) : (Matrix (Draw P × B) (Draw P × B) ℂ) :=
  fun x y => W x.2 y.2 * middle (pos x.2) (pos y.2) (mask x.2) (mask y.2) x.1 y.1

def represented (W : B → B → ℂ) : (Matrix (Draw P × B) (Draw P × B) ℂ) :=
  fun x y => W x.2 y.2 *
    (stateMask (pos x.2) (mask x.2) * stateMask (pos y.2) (mask y.2)) x.1 y.1

theorem projectedFrame_contracts :
    ‖projectedFrame pos mask‖≤1 := by
  let S := Matrix.blockDiagonal fun b => synth (pos b) (mask b)
  let Q := Matrix.blockDiagonal fun b => support (pos b) (mask b)
  have hS : Sᴴ*S=Q := by
    unfold S Q
    rw [Matrix.blockDiagonal_conjTranspose,←Matrix.blockDiagonal_mul]
    congr 1
    funext b
    exact synth_input _ _
  have hQ : Qᴴ*Q=Q := by
    unfold Q
    rw [Matrix.blockDiagonal_conjTranspose,←Matrix.blockDiagonal_mul]
    congr 1
    funext b
    rw [support_hermitian,support_idempotent]
  have hQN := Matrix.l2_opNorm_conjTranspose_mul_self Q
  rw [hQ] at hQN
  have hSn := Matrix.l2_opNorm_conjTranspose_mul_self S
  rw [hS] at hSn
  have hqNorm : ‖Q‖≤1 := by nlinarith [norm_nonneg Q]
  have hsNorm : ‖S‖≤1 := by nlinarith [norm_nonneg S]
  have he : projectedFrame pos mask=S*Q := Matrix.blockDiagonal_mul _ _
  rw [he]
  exact (Matrix.l2_opNorm_mul _ _).trans ((mul_le_mul_of_nonneg_right hsNorm (norm_nonneg Q)).trans (by simpa using hqNorm))

set_option maxHeartbeats 3000000 in



theorem represented_eq (W : B → B → ℂ) :
    represented pos mask W =
      projectedFrame pos mask * compressed pos mask W * (projectedFrame pos mask)ᴴ := by
  unfold projectedFrame
  rw [Matrix.blockDiagonal_conjTranspose]
  ext ⟨i,x⟩ ⟨j,y⟩
  dsimp only [represented]
  rw [stateMask_factorization,block_right]
  simp_rw [block_left,compressed]
  let A := synth (pos x) (mask x) * support (pos x) (mask x)
  let D := middle (pos x) (pos y) (mask x) (mask y)
  let C := support (pos y) (mask y) * (synth (pos y) (mask y))ᴴ
  have hc : (synth (pos y) (mask y)*support (pos y) (mask y))ᴴ=C := by
    unfold C
    rw [Matrix.conjTranspose_mul,support_hermitian]
  rw [hc]
  change W x y * (A*D*C) i j = ∑ u : Draw P,
    (∑ v : Draw P, A i v * (W x y * D v u)) * C u j
  erw [Matrix.mul_apply,Finset.mul_sum]
  apply Fintype.sum_congr
  intro u
  erw [Matrix.mul_apply,Finset.sum_mul,Finset.mul_sum,Finset.sum_mul]
  apply Fintype.sum_congr
  intro v
  ring

theorem represented_norm_le (W : B → B → ℂ) :
    ‖represented pos mask W‖≤‖compressed pos mask W‖ := by
  rw [represented_eq]
  have hc := projectedFrame_contracts pos mask
  calc
    _ ≤ ‖projectedFrame pos mask * compressed pos mask W‖ *
        ‖(projectedFrame pos mask)ᴴ‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖projectedFrame pos mask‖*‖compressed pos mask W‖)*
        ‖(projectedFrame pos mask)ᴴ‖ :=
      mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
    _ ≤ _ := by rw [Matrix.l2_opNorm_conjTranspose]; nlinarith [norm_nonneg (compressed pos mask W),
      mul_le_mul_of_nonneg_right hc (norm_nonneg (compressed pos mask W)),
      mul_le_mul_of_nonneg_right hc (show 0≤‖projectedFrame pos mask‖*‖compressed pos mask W‖ by positivity)]

end Actual




end SmoothPred.V4.Register
end

end


section
namespace SmoothPred.V4.Actual
open Finset Real SmoothPred.D2 SmoothPred.D5 SmoothPred.V5 SmoothPred.V2.Intrinsic
open SmoothPred.TransitionMarkFibre SmoothPred.TransitionMarkFibre.MarkBox
open scoped BigOperators Classical
noncomputable section
variable {K J P d : ℕ} {m : MarkBox K}

open SmoothPred.V4.Register
variable {B : Type*} {pos : B → PhysicalState K J} {mask : B → Finset (PrimeTag P)}
    {x : Draw P × B} {S I : Finset (Fin K)} {s t : ℝ} {w : Point}
    {μ : Fin K → ℕ → ℝ} {V Δ ε : Fin K → ℝ} {Z : Fin K → ℕ}

open scoped Matrix Matrix.Norms.L2Operator
variable [Fintype B] {R : ℕ} {δ : ℝ}

theorem matrix_schur {X : Type*} [Fintype X] (A : Matrix X X ℂ)
    (w : X → ℝ) (hw : ∀ i, 0 < w i)
    (H D : ℝ) (hH : 0 ≤ H) (hD : 0 ≤ D)
    (hr : ∀ i, ∑ j, ‖A i j‖ * w j ≤ H * w i)
    (hc : ∀ j, ∑ i, ‖A i j‖ * w i ≤ D * w j) :
    ‖A‖ ≤ Real.sqrt (H*D) := by
  change ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ ≤ _
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  rw [EuclideanSpace.norm_eq,EuclideanSpace.norm_eq]
  exact weighted_schur_norm univ univ A w w H D hH hD (fun i _ => hw i) (fun i _ => hw i)
    (fun i _ => hr i) (fun i _ => hc i) (WithLp.ofLp v)

theorem Window.slice_op (h : Window m pos mask s t μ V Z Δ R δ)
    {c : Weight K J} (hc : Bounded m d P V c) (S I : Finset (Fin K)) :
    ‖sliceMat m d pos mask c S I‖ ≤ Real.sqrt (budget J V R δ S * budget J V R δ I) := by
  apply matrix_schur _ (wt pos mask) (fun i => frameWeight_pos _ _)
    _ _ (budget_nn h.law.positive h.nonneg S) (budget_nn h.law.positive h.nonneg I)
  · exact fun i => h.slice_row hc S I i univ
  · exact fun i => h.slice_col hc S I i univ

abbrev Kinds (K : ℕ) := Finset (Fin K) × Finset (Fin K)
def changes (K : ℕ) : Finset (Kinds K) := univ.erase (∅,∅)

def posKernel (m : MarkBox K) (d P : ℕ) (pos : B → PhysicalState K J)
    (c : Weight K J) (x y : B) : ℂ :=
  ∑ k ∈ m.fullChoices J d P (pos x) (pos y), c (pos x) (pos y) k

theorem compressed_sum (m : MarkBox K) (d : ℕ) (pos : B → PhysicalState K J)
    (mask : B → Finset (PrimeTag P)) (c : Weight K J) :
    compressed pos mask (posKernel m d P pos c) =
    ∑ u : Kinds K, sliceMat m d pos mask c u.1 u.2 := by
  ext x y
  rw [Matrix.sum_apply]
  change (∑ k ∈ m.fullChoices J d P (pos x.2) (pos y.2), c _ _ k) * amp pos mask x y = _
  rw [sum_mul]
  have h₀ : ∀ k ∈ m.fullChoices J d P (pos x.2) (pos y.2),
      kind pos mask x (y,k) ∈ (univ : Finset (Kinds K)) := fun _ _ => mem_univ _
  rw [← sum_fiberwise_of_maps_to h₀]
  apply sum_congr rfl
  rintro ⟨S,I⟩ _
  unfold sliceMat selectedSlots
  by_cases hn : amp pos mask x y = 0
  · simp [hn]
  · apply sum_congr _ (fun _ _ => rfl)
    ext k
    simp only [mem_filter,ne_eq,hn,not_false_eq_true,true_and]

theorem compressed_split (m : MarkBox K) (d : ℕ) (pos : B → PhysicalState K J)
    (mask : B → Finset (PrimeTag P)) (c : Weight K J) :
    compressed pos mask (posKernel m d P pos c) =
    sliceMat m d pos mask c ∅ ∅ + ∑ u ∈ changes K, sliceMat m d pos mask c u.1 u.2 := by
  rw [compressed_sum]
  exact (add_sum_erase _ _ (mem_univ (∅,∅))).symm


end
end SmoothPred.V4.Actual

end


section
namespace SmoothPred.V4.Actual
open Finset Real SmoothPred.D2 SmoothPred.D5 SmoothPred.V5 SmoothPred.V2.Intrinsic
open SmoothPred.TransitionMarkFibre SmoothPred.TransitionMarkFibre.MarkBox
open scoped BigOperators Classical
noncomputable section
variable {K J P d : ℕ} {m : MarkBox K}

open SmoothPred.V4.Register
variable {B : Type*} {pos : B → PhysicalState K J} {mask : B → Finset (PrimeTag P)}
    {x : Draw P × B} {S I : Finset (Fin K)} {s t : ℝ} {w : Point}
    {μ : Fin K → ℕ → ℝ} {V Δ ε : Fin K → ℝ} {Z : Fin K → ℕ}

open scoped Matrix Matrix.Norms.L2Operator
variable {R : ℕ} {δ v : ℝ}

def decay (K J R : ℕ) (δ : ℝ) :=
  (R:ℝ) / (((J+1)^K:ℕ):ℝ) + ((R:ℝ)+1)^K * δ

def scaleC (K : ℕ) (v : ℝ) := 257 * max 1 v⁻¹ ^ K
def totalC (K : ℕ) (v : ℝ) := (4:ℝ)^K * scaleC K v

theorem decay_nn (hδ : 0 ≤ δ) : 0 ≤ decay K J R δ := by unfold decay; positivity
theorem scaleC_le (K : ℕ) (v : ℝ) : 257 ≤ scaleC K v :=
  le_mul_of_one_le_right (by norm_num) (one_le_pow₀ (le_max_left 1 _))

theorem class_bound (S : Finset (Fin K)) (hv : 0 < v) (hV : ∀ i, v ≤ V i) (hδ : 0 ≤ δ) :
    classBound J V S R δ ≤ scaleC K v * decay K J R δ := by
  have hK : S.card ≤ K := by simpa using card_le_univ S
  have h1 : (∏ i ∈ S, (V i)⁻¹) ≤ max 1 v⁻¹ ^ K := by
    calc
      _ ≤ ∏ _i ∈ S, max 1 v⁻¹ :=
        prod_le_prod₀ (fun i _ => inv_nonneg.mpr (hv.le.trans (hV i))) (fun i _ =>
          (inv_anti₀ hv (hV i)).trans (le_max_right _ _))
      _ ≤ _ := by rw [prod_const];exact pow_le_pow_right₀ (le_max_left _ _) hK
  have h2 : (R:ℝ)^S.card ≤ ((R:ℝ)+1)^K :=
    (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right zero_le_one) _).trans
      (pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg (α:=ℝ) R)]) hK)
  have h3 : 0 ≤ scaleC K v := (by norm_num : (0:ℝ) ≤ 257).trans (scaleC_le _ _)
  exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num))
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right h2 hδ)) (by positivity) h3

theorem budget_cap (S : Finset (Fin K)) (hv : 0 < v) (hV : ∀ i, v ≤ V i)
    (hδ : 0 ≤ δ) (hd : decay K J R δ ≤ 1) :
    budget J V R δ S ≤ scaleC K v := by
  unfold budget
  split
  · exact scaleC_le _ _
  · exact (class_bound S hv hV hδ).trans
      (mul_le_of_le_one_right ((by norm_num : (0:ℝ) ≤ 257).trans (scaleC_le _ _)) hd)

theorem budget_pair {u : Kinds K} (hu : u ∈ changes K)
    (hv : 0 < v) (hV : ∀ i, v ≤ V i)
    (hδ : 0 ≤ δ) (hd : decay K J R δ ≤ 1) :
    Real.sqrt (budget J V R δ u.1 * budget J V R δ u.2) ≤
      scaleC K v * Real.sqrt (decay K J R δ) := by
  have h0 : 0 ≤ scaleC K v := (by norm_num : (0:ℝ) ≤ 257).trans (scaleC_le _ _)
  have hnn : ∀ S, 0 ≤ budget J V R δ S :=
    budget_nn (fun i => hv.trans_le (hV i)) hδ
  rw [← Real.sqrt_sq h0, ← Real.sqrt_mul (sq_nonneg _)]
  apply Real.sqrt_le_sqrt
  by_cases h1 : u.1 = ∅
  · have h2 : u.2 ≠ ∅ := fun h2 => (mem_erase.mp hu).1 (Prod.ext h1 h2)
    rw [sq,mul_assoc]
    exact mul_le_mul (budget_cap _ hv hV hδ hd)
      (by rw [budget,ite_eq_right h2]; exact class_bound _ hv hV hδ) (hnn _) h0
  · rw [mul_comm (budget _ _ _ _ u.1),sq,mul_assoc]
    exact mul_le_mul (budget_cap _ hv hV hδ hd)
      (by rw [budget,ite_eq_right h1]; exact class_bound _ hv hV hδ) (hnn _) h0

theorem changes_count (K : ℕ) : (changes K).card ≤ 4^K := by
  apply (card_le_univ _).trans
  simp only [Kinds,Fintype.card_prod,Fintype.card_finset,Fintype.card_fin,← mul_pow]
  norm_num

variable [Fintype B]
theorem Window.change_norm (h : Window m pos mask s t μ V Z Δ R δ)
    {c : Weight K J} (hc : Bounded m d P V c) (hv : 0 < v) (hV : ∀ i, v ≤ V i)
    (hd : decay K J R δ ≤ 1) :
    ‖compressed pos mask (posKernel m d P pos c) - sliceMat m d pos mask c ∅ ∅‖ ≤
      totalC K v * Real.sqrt (decay K J R δ) := by
  rw [compressed_split,add_sub_cancel_left]
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum (fun u hu => (h.slice_op hc u.1 u.2).trans
    (budget_pair hu hv hV h.nonneg hd))).trans
  rw [sum_const,nsmul_eq_mul,totalC,mul_assoc]
  have h0 : 0 ≤ scaleC K v := (by norm_num : (0:ℝ) ≤ 257).trans (scaleC_le _ _)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast changes_count K) (by positivity)

theorem Window.represented_le (h : Window m pos mask s t μ V Z Δ R δ)
    {c : Weight K J} (hc : Bounded m d P V c) (hv : 0 < v) (hV : ∀ i, v ≤ V i)
    (hd : decay K J R δ ≤ 1) :
    ‖represented pos mask (posKernel m d P pos c)‖ ≤
      ‖sliceMat m d pos mask c ∅ ∅‖ + totalC K v * Real.sqrt (decay K J R δ) := by
  exact (represented_norm_le pos mask _).trans ((norm_le_norm_sub_add _ _).trans
    ((add_le_add (h.change_norm hc hv hV hd) le_rfl).trans_eq (add_comm _ _)))


end
end SmoothPred.V4.Actual

end


section
namespace SmoothPred.TransitionMarkFibre.MarkBox
open Finset SmoothPred.D2 SmoothPred.D5 SmoothPred.D6
open scoped BigOperators Classical
noncomputable section
variable {K J n W P d : ℕ} {m : MarkBox K} {r : ℝ} {j : Fin n}
    {S : Finset (Code n W K (J+1) P)} {c c' : Code n W K (J+1) P}
    {I : Finset (Fin K)} {Z : Fin K → ℕ} {Δ : Fin K → ℝ}

def regular (r : ℝ) (j : Fin n) (Z : Fin K → ℕ) (Δ : Fin K → ℝ)
    (I : Finset (Fin K)) (hi : I.Nonempty) (c : Code n W K (J+1) P) :=
  spaced (keySet (listAt c j.val) (Z (I.max' hi))) (∏ k,arr j Iᶜ c k)
    (rhoStar r (vertex c j.val)) (Δ (I.max' hi))

theorem Row.count_regular (h : Row m d r j S)
    (hz : m.lowerCap Z) (hm : m.margin Δ) (hi : I.Nonempty)
    (hre : ∀ c ∈ S, reuseBands c j = I)
    (hfix : ∀ c ∈ S, ∀ c' ∈ S, arr j Iᶜ c = arr j Iᶜ c')
    (hreg : ∀ c ∈ S, regular r j Z Δ I hi c) :
    S.card ≤ n*545 := by
  by_cases hs : S.Nonempty
  · obtain ⟨x,hx⟩ := hs
    obtain ⟨a,b,hx'⟩ := h.real x hx
    let i := I.max' hi
    have hi' : i ∈ I := I.max'_mem hi
    let key := fun c : Code n W K (J+1) P => ((codeOp c j).new i,coordClass r c j)
    have hsub : S.image key ⊆ retired (rows x i) j.val ×ˢ range 545 := by
      intro p hp
      obtain ⟨c,hc,rfl⟩ := mem_image.mp hp
      have hu : i ∈ reuseBands c j := by rw [hre c hc]; exact hi'
      rw [← (h.past c hc x hx).retired_eq (j := j) i]
      exact mem_product.mpr ⟨(mem_filter.mp hu).2,(h.grid c hc).coord_le j⟩
    have hin : Set.InjOn key ↑S := by
      intro y hy z hz' he
      obtain ⟨a₁,b₁,hy'⟩ := h.real y hy
      obtain ⟨a₂,b₂,hz''⟩ := h.real z hz'
      have hp := congrArg Prod.fst he
      have ht := congrArg Prod.snd he
      have he' := hy'.pivot_unique hz'' h.disj (h.grid y hy) (h.grid z hz')
        (h.past y hy z hz') hz hm hi (hre y hy) hp (hfix y hy z hz') (hreg y hy)
      exact h.key hy hz' (Prod.ext he' ht)
    have he := card_le_card hsub
    rw [card_image_of_injOn hin,card_product,card_range] at he
    exact he.trans (Nat.mul_le_mul_right _
      ((retired_card_le (hx'.valid_rows i) j.isLt.le).trans j.isLt.le))
  · simp [not_nonempty_iff_eq_empty.mp hs]

theorem Row.count_raw (h : Row m d r j S)
    (hre : ∀ c ∈ S, reuseBands c j = I)
    (hfix : ∀ c ∈ S, ∀ c' ∈ S, arr j Iᶜ c = arr j Iᶜ c') :
    S.card ≤ n^K*((J+1)^K*545) := by
  by_cases hs : S.Nonempty
  · obtain ⟨x,hx⟩ := hs
    obtain ⟨a,b,hx'⟩ := h.real x hx
    let key := fun c : Code n W K (J+1) P => (arr j I c,pickKey r j c)
    let B := Fintype.piFinset (fun i : ↥I => retired (rows x i.val) j.val)
    have hsub : S.image key ⊆ B ×ˢ ((univ : Finset (Fin K → Fin (J+1))) ×ˢ range 545) := by
      intro p hp
      obtain ⟨c,hc,rfl⟩ := mem_image.mp hp
      refine mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun i => ?_,mem_product.mpr
        ⟨mem_univ _,(h.grid c hc).coord_le j⟩⟩
      have hu : i.val ∈ reuseBands c j := by rw [hre c hc]; exact i.property
      rw [← (h.past c hc x hx).retired_eq (j := j) i.val]
      exact (mem_filter.mp hu).2
    have hin : Set.InjOn key ↑S := by
      intro y hy z hz he
      have hu := congrArg Prod.fst he
      have hv := congrArg Prod.snd he
      have hp := congrArg Prod.fst hv
      have ht := congrArg Prod.snd hv
      apply h.key hy hz
      refine Prod.ext (Prod.ext hp ?_) ht
      change (codeOp y j).new = (codeOp z j).new
      funext i
      by_cases hi : i ∈ I
      · exact congrFun hu ⟨i,hi⟩
      · exact congrFun (hfix y hy z hz) ⟨i,mem_compl.mpr hi⟩
    have he := card_le_card hsub
    rw [card_image_of_injOn hin,card_product,card_product,card_range,card_univ,
      Fintype.card_fun,Fintype.card_fin,Fintype.card_fin] at he
    apply he.trans
    apply Nat.mul_le_mul_right
    unfold B
    rw [Fintype.card_piFinset]
    calc
      _ ≤ ∏ _i : ↥I, n := prod_le_prod fun i _ =>
        (retired_card_le (hx'.valid_rows i) j.isLt.le).trans j.isLt.le
      _ = n^I.card := by simp
      _ ≤ n^K := Nat.pow_le_pow_right (Nat.zero_le _ |>.trans_lt j.isLt)
        (by simpa using card_le_univ I)
  · simp [not_nonempty_iff_eq_empty.mp hs]

end
end SmoothPred.TransitionMarkFibre.MarkBox

end


section
namespace SmoothPred.TransitionMarkFibre.MarkBox
open Finset SmoothPred.D2 SmoothPred.D5 SmoothPred.D6
open scoped BigOperators Classical
noncomputable section
variable {K J n W P d : ℕ} {m : MarkBox K} {r : ℝ} {j : Fin n}
    {S : Finset (Code n W K (J+1) P)} {c c' : Code n W K (J+1) P}
    {I : Finset (Fin K)} {Z : Fin K → ℕ} {Δ ε : Fin K → ℝ}
    {μ : Fin K → ℕ → ℝ} {V : Fin K → ℝ}

theorem samePast.good_transfer (hp : samePast j.val c c') (hg : m.rowGood μ Z Δ ε r j c) :
    m.rowGood μ Z Δ ε r j c' := by
  intro I hi
  rw [← hp.vertex_eq j.isLt.le,← hp.list_eq j.isLt.le _ le_rfl]
  exact hg I hi

theorem Row.irregular_mass (h : Row m d r j S) (hl : Law m μ V)
    (he : ∀ i, 0 ≤ ε i) (hg : ∀ c ∈ S, m.rowGood μ Z Δ ε r j c)
    (hi : I.Nonempty) (hir : ∀ c ∈ S, ¬ regular r j Z Δ I hi c)
    (hin : Set.InjOn (arr (W := W) (P := P) (J := J) j Iᶜ) ↑S) :
    ∑ c ∈ S, arrW μ (arr j Iᶜ c) ≤ ε (I.max' hi) := by
  by_cases hs : S.Nonempty
  · obtain ⟨x,hx⟩ := hs
    rw [← sum_image hin]
    apply le_trans _ (hg x hx I hi)
    apply sum_le_sum_of_subset_of_nonneg
    · intro t ht
      obtain ⟨c,hc,rfl⟩ := mem_image.mp ht
      obtain ⟨a,b,hr⟩ := h.real c hc
      refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun i => hr.new_mem j i.val),?_⟩
      have hp := h.past x hx c hc
      rw [hp.vertex_eq j.isLt.le,hp.list_eq j.isLt.le _ le_rfl]
      exact hir c hc
    · exact fun t _ _ => hl.arr_nn _
  · rw [not_nonempty_iff_eq_empty.mp hs,sum_empty]; exact he _

theorem row_card_mass (S : Finset (Code n W K (J+1) P)) (μ : Fin K → ℕ → ℝ)
    (j : Fin n) (I : Finset (Fin K)) (hμ : ∀ i p, 0 ≤ μ i p)
    (N : ℕ) {A : ℝ}
    (harr : ∀ R ⊆ S, Set.InjOn (arr (W := W) (P := P) (J := J) j I) ↑R →
      ∑ c ∈ R, arrW μ (arr j I c) ≤ A)
    (hnum : ∀ R ⊆ S, (∀ x ∈ R, ∀ y ∈ R, arr j I x = arr j I y) → R.card ≤ N) :
    ∑ c ∈ S, arrW μ (arr j I c) ≤ A*N := by
  have hh := fibre_product S (arr j I) (fun c => arrW μ (arr j I c)) (fun _ => 1)
    (B := (N:ℝ)) (by positivity) (fun _ _ => prod_nonneg fun _ _ => hμ _ _)
    (fun _ _ => le_rfl.trans zero_le_one) harr
    (fun R hs hc => by simpa using hnum R hs hc)
  simpa using hh

def reuseCost (V : Fin K → ℝ) (ε : Fin K → ℝ) (J n : ℕ) (I : Finset (Fin K)) (hi : I.Nonempty) :=
  (∏ i ∈ I, (V i)⁻¹) * ((n:ℝ)*545 / ((J+1:ℕ):ℝ)^K +
    ε (I.max' hi)*(n:ℝ)^K*545)

theorem Row.reuse_bound (h : Row m d r j S) (hl : Law m μ V)
    (hz : m.lowerCap Z) (hm : m.margin Δ) (he : ∀ i, 0 ≤ ε i)
    (hg : ∀ c ∈ S, m.rowGood μ Z Δ ε r j c)
    (hi : I.Nonempty) (hre : ∀ c ∈ S, reuseBands c j = I) :
    ∑ c ∈ S, draw V j.val c ≤ reuseCost V ε J n I hi := by
  let g := regular (W := W) (P := P) (J := J) r j Z Δ I hi
  let T := S.filter g
  let U := S.filter fun c => ¬ g c
  let w := fun c : Code n W K (J+1) P => arrW μ (arr j Iᶜ c)
  have ht : T ⊆ S := filter_subset _ _
  have hu : U ⊆ S := filter_subset _ _
  have ht₁ : ∑ c ∈ T, w c ≤ 1*(((n*545:ℕ):ℝ)) := by
    apply row_card_mass T μ j Iᶜ hl.nn (n*545)
    · exact fun R hs => (h.sub (hs.trans ht)).arr_mass hl _
    · intro R hs hfix
      exact (h.sub (hs.trans ht)).count_regular hz hm hi (fun c hc => hre _ (ht (hs hc)))
        hfix (fun c hc => (mem_filter.mp (hs hc)).2)
  have hu₁ : ∑ c ∈ U, w c ≤ ε (I.max' hi)*(↑(n^K*((J+1)^K*545):ℕ):ℝ) := by
    apply row_card_mass U μ j Iᶜ hl.nn (n^K*((J+1)^K*545))
    · intro R hs hin
      exact (h.sub (hs.trans hu)).irregular_mass hl he (fun c hc => hg _ (hu (hs hc)))
        hi (fun c hc => (mem_filter.mp (hs hc)).2) hin
    · intro R hs hfix
      exact (h.sub (hs.trans hu)).count_raw (I := I) (fun c hc => hre _ (hu (hs hc))) hfix
  have hall := add_le_add ht₁ hu₁
  rw [show (∑ c ∈ T, w c) + ∑ c ∈ U, w c = ∑ c ∈ S, w c from
    sum_filter_add_sum_filter_not S g w] at hall
  have hp : 0 < ∏ i ∈ I,(V i)⁻¹ := prod_pos fun i _ => inv_pos.mpr (hl.positive i)
  have heq : ∀ c ∈ S, draw V j.val c =
      (((J+1:ℕ):ℝ)^K)⁻¹*(∏ i ∈ I,(V i)⁻¹)*w c := by
    intro c hc
    obtain ⟨a,b,hr⟩ := h.real c hc
    rw [hr.draw_eq h.disj j μ V hl.density,hre c hc]
  rw [sum_congr rfl heq,← mul_sum]
  apply (mul_le_mul_of_nonneg_left hall (by positivity)).trans
  apply le_of_eq
  unfold reuseCost
  push_cast
  field_simp

end
end SmoothPred.TransitionMarkFibre.MarkBox

end


section
namespace SmoothPred.TransitionMarkFibre.MarkBox
open Finset SmoothPred.D2 SmoothPred.D5 SmoothPred.D6
open scoped BigOperators Classical
noncomputable section
variable {K J n W P d Q : ℕ} {m : MarkBox K} {r : ℝ} {j : Fin n}
    {S : Finset (Code n W K (J+1) P)} {Z : Fin K → ℕ} {Δ ε : Fin K → ℝ}
    {μ : Fin K → ℕ → ℝ} {V : Fin K → ℝ} {f l : Fin K} {B δ : ℝ}

structure Numeric (m : MarkBox K) (V : Fin K → ℝ) (Z : Fin K → ℕ) (Δ ε : Fin K → ℝ)
    (J n : ℕ) (f l : Fin K) (B δ : ℝ) : Prop where
  tilt : 1 ≤ B
  narrow_nn : 0 ≤ δ
  residue : m.narrow V f l δ
  forced : 545*((n:ℝ)*δ)*B ≤ 1
  cap : m.lowerCap Z
  margin : m.margin Δ
  bad : ∀ i, 0 ≤ ε i
  reuse : ∀ (I : Finset (Fin K)) (hi : I.Nonempty), reuseCost V ε J n I hi * B ≤ 1

theorem Row.all_bound (h : Row m d r j S) (hl : Law m μ V)
    (hc : m.Numeric V Z Δ ε J n f l B δ)
    (hg : ∀ c ∈ S, m.rowGood μ Z Δ ε r j c) :
    ∑ c ∈ S, tilted V f l B j.val c ≤ 2^K*546 := by
  have hb := zero_le_one.trans hc.tilt
  have hmap : ∀ c ∈ S, reuseBands c j ∈ (univ : Finset (Finset (Fin K))) :=
    fun _ _ => mem_univ _
  rw [← sum_fiberwise_of_maps_to hmap]
  apply le_trans (b := ∑ _I : Finset (Fin K), (546:ℝ)) _ (by simp)
  apply sum_le_sum
  intro I _
  let T := S.filter (fun c => reuseBands c j = I)
  have ht : T ⊆ S := filter_subset _ _
  have he : ∀ c ∈ T, reuseBands c j = I := fun _ hc => (mem_filter.mp hc).2
  by_cases hi : I.Nonempty
  · have hm := (h.sub ht).reuse_bound hl hc.cap hc.margin hc.bad (fun c h' => hg _ (ht h')) hi he
    change ∑ c ∈ T, tilted V f l B j.val c ≤ _
    have hx : ∀ c ∈ T, tilted V f l B j.val c = draw V j.val c * B := by
      intro c hh
      have hq : j.val ∈ chargeSet c f l := mem_union_left _ ((reuse_iff c j).mpr
        (by rw [he c hh]; exact hi.ne_empty))
      rw [tilted,ite_eq_left hq]
    rw [sum_congr rfl hx,← sum_mul]
    exact (mul_le_mul_of_nonneg_right hm hb).trans ((hc.reuse I hi).trans (by norm_num))
  · have hi' := not_nonempty_iff_eq_empty.mp hi
    have he' : ∀ c ∈ T, reuseBands c j = ∅ := fun _ ht => (he _ ht).trans hi'
    let F := fun c : Code n W K (J+1) P => forcedTest c f l j.val
    have hr := (h.sub ht).free_draw hl he'
    have hf := ((h.sub ht).sub (filter_subset F T)).forced_draw hl hc.narrow_nn hc.residue
      (fun c hh => he' c (mem_filter.mp hh).1) (fun c hh => (mem_filter.mp hh).2)
    have hs := add_le_add hr ((mul_le_mul_of_nonneg_right hf hb).trans hc.forced)
    change ∑ c ∈ T, tilted V f l B j.val c ≤ _
    apply le_trans _ (hs.trans (by norm_num))
    conv_rhs => rw [sum_mul,sum_filter F,← sum_add_distrib]
    apply sum_le_sum
    intro c hh
    have hno : j.val ∉ reuseSet c := by rw [reuse_iff,he' c hh]; simp
    have hh' : j.val ∈ chargeSet c f l ↔ F c := by
      rw [chargeSet,mem_union,mem_filter,mem_range,or_iff_right hno,and_iff_right j.isLt]
    unfold tilted
    simp only [hh']
    split
    · exact le_add_of_nonneg_left (draw_nn V hl.positive j c)
    · simp

variable {T : Finset (PhysicalPath.Index n (coordRadius n (m.H d)) K (J+1) P)}

theorem exactIndices.physical_zero (ht : m.exactIndices J d n P (m.spacingGate μ Z Δ ε) T)
    (hd : m.disjoint) (h₀ : 0 < d) (hUV : m.U d ≤ (m.N+1)/2) (hn : 4*(J+1) ≤ n)
    (hQ : 0 < Q) (hw : 32*coordRadius n (m.H d) ≤ Q) (hQU : Q*P^(K*(J+1+n)) ≤ m.U d)
    (α : ℝ) (ξ : ℕ → ℂ) (hx : ∀ i, ‖ξ i‖ ≤ 1) (hl : Law m μ V)
    (hc : m.Numeric V Z Δ ε J n f l B δ) :
    ‖zeroSum T V d α ξ‖ / ((m.U d:ℝ)*(((m.N+1)/2:ℕ):ℝ)) ≤
      4896 * ((2^K*546:ℝ)^n / B^((n+3)/4)) := by
  apply ht.zero_of_rows hd h₀ hUV hn hQ hQU V α ξ hl.positive hx f l μ hl.nn hl.prob
    hl.density (by positivity) hc.tilt
  intro i _ k hk S hs hp hin
  by_cases hne : S.Nonempty
  · obtain ⟨x,hx'⟩ := hne
    obtain ⟨a,b,hx'',ha⟩ := (mem_filter.mp (mem_filter.mp (hs hx')).2.1).2
    let j : Fin n := ⟨k,hk⟩
    have hr : Row m d (rootRatio (rootId a b)) j S := by
      refine ⟨hd,fun c h => ht.code_realized hd (mem_filter.mp (hs h)).1,?_,hp,hin⟩
      exact fun c h => ht.cell_anchored h₀ hQ hw (mem_filter.mp (hs h)).2.1 ha
    exact hr.all_bound hl hc (fun c h =>
      (hp x hx' c h).good_transfer (ht.anchor_good hd hx'' j))
  · rw [not_nonempty_iff_eq_empty.mp hne,sum_empty]
    positivity

end
end SmoothPred.TransitionMarkFibre.MarkBox

end


section
namespace SmoothPred.TransitionMarkFibre.MarkBox
open Finset Real Filter SmoothPred.D2 SmoothPred.D5 SmoothPred.D6
open scoped BigOperators Classical
noncomputable section
variable {K : ℕ} {m : MarkBox K} {θ E v : ℝ}

def scaledBands (m : MarkBox K) (θ L : ℝ) : Prop :=
  ∀ i p, p ∈ m.s i → exp (L^(θ/10)) ≤ p ∧ (p:ℝ) ≤ exp (L^(θ/5))

theorem eventually_narrow (hθ : 0 < θ) (hv : 0 < v) :
    ∀ᶠ L : ℝ in atTop, ∀ (m : MarkBox K) (V : Fin K → ℝ) (f l : Fin K),
      m.scaledBands θ L → (∀ i, v ≤ V i) → m.narrow V f l (exp (-(L^(θ/10)/2))) := by
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  let A := 1+2/log 2
  have ha : 0 ≤ A := by unfold A; positivity
  filter_upwards [eventually_d6_residue_decay hθ ha hv,eventually_ge_atTop (1:ℝ)] with L hh hL
  intro m V f l hs hV
  have hl : 0 < L := zero_lt_one.trans_le hL
  let W := L^(θ/5)
  let B := ⌈exp (L^(θ/10))⌉₊
  let bins := ⌈2*W/log 2⌉₊
  have hw : 0 < W := by unfold W; positivity
  have hb : 0 < B := Nat.ceil_pos.mpr (exp_pos _)
  have hi : (bins:ℝ) ≤ A*(1+W) := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ 2*W/log 2 by positivity)
    unfold A bins
    rw [add_mul,one_mul,mul_add (2/log 2),mul_one,div_mul_eq_mul_div]
    linarith [div_pos (by norm_num : (0:ℝ)<2) h₂]
  refine ⟨B,bins,hb,?_,fun p hp =>
    hh B p bins (V l) (Nat.le_ceil _) (hs f p hp).1 (Nat.cast_nonneg _) hi (hV l)⟩
  intro a ha
  refine ⟨Nat.ceil_le.mpr (hs l a ha).1,?_⟩
  have hnm : W < (bins:ℝ)*log 2 :=
    (show W < 2*W by linarith).trans_le ((div_le_iff₀ h₂).mp (Nat.le_ceil _))
  have hex : exp W < (2:ℝ)^bins := by
    conv_rhs => rw [← exp_log (by norm_num : (0:ℝ)<2)]
    exact (exp_lt_exp.mpr hnm).trans_eq (exp_nat_mul _ _)
  have h2 : (a:ℝ) < (2:ℝ)^bins := (hs l a ha).2.trans_lt hex
  exact lt_of_lt_of_le (by exact_mod_cast h2 : a < 2^bins)
    (Nat.le_mul_of_pos_left _ hb)

theorem eventually_force_tilt (hθ : 0 < θ) (he : 0 ≤ E) :
    ∀ᶠ L : ℝ in atTop,
      545*((d6PathLength θ L:ℝ)*exp (-(L^(θ/10)/2)))*L^(4*(E+2)) ≤ 1 := by
  let a := 4*(E+2)
  have ha : 0 ≤ a := by unfold a; positivity
  have ht := eventually_exp_rpow_le_rpow_neg (β := θ/10) (c := 1/2) (B := θ/2+a+1)
    (by positivity) (by norm_num) (by positivity)
  filter_upwards [ht,eventually_ge_atTop (1635:ℝ)] with L hh hL
  have hl : 1 ≤ L := by linarith
  have hp : 0 < L := by linarith
  rw [one_div,inv_mul_eq_div] at hh
  have hn := (d6_path_scale hl hθ.le).2
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul hn hh (by positivity) (by positivity)) (by norm_num : (0:ℝ) ≤ 545))
    (show 0 ≤ L^a by positivity)).trans
  calc
    _ = 1635 * (L^(θ/2)*L^(-(θ/2+a+1))*L^a) := by ring
    _ = 1635 / L := by
      rw [← rpow_add hp,← rpow_add hp,show θ/2 + -(θ/2+a+1)+a = -1 by ring,
        rpow_neg_one,div_eq_mul_inv]
    _ ≤ 1 := (div_le_one hp).mpr hL

theorem eventually_reuse_tilt (hθ : 0 < θ) (he : 0 ≤ E) (hv : 0 < v)
    (hK : E+3 < d6ReuseExponent θ K / 4) :
    ∀ᶠ L : ℝ in atTop, ∀ (V ε : Fin K → ℝ),
      (∀ i, v ≤ V i) → (∀ i, ε i ≤ exp (-(L^(θ/10)/4))) →
      ∀ I : Finset (Fin K), ∀ hi : I.Nonempty,
      reuseCost V ε (marks θ L) (d6PathLength θ L) I hi * L^(4*(E+2)) ≤ 1 := by
  let C := max 1 v⁻¹
  have hc : 1 ≤ C := le_max_left _ _
  have he' : 0 ≤ E+1 := by linarith
  have hk : E+1+2 < d6ReuseExponent θ K / 4 := by linarith
  filter_upwards [eventually_d6_high_row_sharp hθ he' K hk,
    eventually_ge_atTop (545*C^K),eventually_ge_atTop (1:ℝ)] with L hh hL hl
  intro V ε hV hε I hi
  have hp : 0 < L := zero_lt_one.trans_le hl
  have hu : 0 < C := by linarith
  have hm : (∏ i ∈ I, (V i)⁻¹) ≤ C^K := by
    calc
      _ ≤ ∏ _i ∈ I, C := prod_le_prod₀ (fun i _ => (inv_pos.mpr (hv.trans_le (hV i))).le)
        (fun i _ => (show (V i)⁻¹ ≤ v⁻¹ by simpa only [one_div] using one_div_le_one_div_of_le hv (hV i)).trans (le_max_right _ _))
      _ ≤ _ := by rw [prod_const]; exact pow_le_pow_right₀ hc (by simpa using card_le_univ I)
  have hm₀ : 0 ≤ ∏ i ∈ I, (V i)⁻¹ :=
    prod_nonneg fun i _ => (inv_pos.mpr (hv.trans_le (hV i))).le
  have hn : (d6PathLength θ L:ℝ) ≤ d6CandidateCount θ L := by
    unfold d6CandidateCount; exact le_add_of_nonneg_right (by positivity)
  have ht : reuseCost V ε (marks θ L) (d6PathLength θ L) I hi ≤
      545*C^K * L^(-(4*(E+1+2))) := by
    calc
      _ ≤ (∏ i ∈ I, (V i)⁻¹) * (545*d6HighRow θ K L) := by
        apply mul_le_mul_of_nonneg_left _ hm₀
        unfold d6HighRow
        rw [mul_add,mul_div_assoc',mul_comm 545 (d6CandidateCount θ L)]
        apply add_le_add
        · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hn (by norm_num)) (by positivity)
        · rw [mul_comm 545,mul_comm (d6CandidateCount θ L ^ K)]
          exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right (hε (I.max' hi))
            (by positivity)).trans (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (by positivity) hn _) (by positivity))) (by norm_num)
      _ ≤ C^K * (545*L^(-(4*(E+1+2)))) :=
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh (by norm_num)) hm₀).trans
          (mul_le_mul_of_nonneg_right hm (by positivity))
      _ = _ := by ring
  apply (mul_le_mul_of_nonneg_right ht (by positivity)).trans
  rw [mul_assoc,← rpow_add hp,show -(4*(E+1+2))+4*(E+2) = -4 by ring,rpow_neg hp.le,
      ← div_eq_mul_inv,div_le_one (by positivity)]
  exact hL.trans (by simpa using rpow_le_rpow_of_exponent_le hl (by norm_num : (1:ℝ) ≤ 4))

end
end SmoothPred.TransitionMarkFibre.MarkBox

end


section
namespace SmoothPred.TransitionMarkFibre.MarkBox
open Finset Real Filter SmoothPred.D2 SmoothPred.D5 SmoothPred.D6
open scoped BigOperators Classical Topology
noncomputable section
variable {K : ℕ} {m : MarkBox K} {θ E v C δ : ℝ}

theorem shrink_power {a b C c : ℝ} (hab : a < b) (hc : 0 < c) :
    ∀ᶠ L : ℝ in atTop, C*L^a ≤ c*L^b := by
  have ht : Tendsto (fun L : ℝ => C*L^(a-b)) atTop (𝓝 (0:ℝ)) := by
    simpa only [neg_sub,mul_zero] using
      (tendsto_rpow_neg_atTop (sub_pos.mpr hab)).const_mul C
  filter_upwards [ht.eventually (Iio_mem_nhds hc),eventually_gt_atTop (0:ℝ)] with L hs hL
  have h := mul_le_mul_of_nonneg_right hs.le (rpow_nonneg hL.le b)
  rw [mul_assoc,← rpow_add hL,sub_add_cancel] at h
  exact h

theorem eventually_grid_fits (hθ : 0 < θ) (ht : θ < 1) (hc : 0 ≤ C) (hd : 0 < δ) (K : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ H : ℝ, ∀ P U : ℕ, 0 ≤ H →
      H ≤ exp (C*L^(21*θ/100)) → (P:ℝ) ≤ exp (L^(θ/5)) → exp (δ*L) ≤ U →
      0 < 32*coordRadius (d6PathLength θ L) H ∧
      32*coordRadius (d6PathLength θ L) H*P^(K*(d6SlotCount θ L+d6PathLength θ L)) ≤ U := by
  filter_upwards [eventually_actual_cost hθ ht hc K, eventually_ge_atTop (1:ℝ),
    shrink_power (C := (20+10*(K:ℝ))*(C+1)) (show 72*θ/100 < 1 by linarith) hd]
    with L h hL hh
  intro H P U hH hH' hP hU
  have hp : 0 < L := by linarith
  have ht' := h H 1 P hH hH' (one_le_exp hc) hP
  have hm := ht'.mass_bound (by norm_num)
  rw [one_pow,mul_one,jointCost_rpow hp] at hm
  rw [rpow_one] at hh
  let n := d6PathLength θ L
  let W := coordRadius n H
  have hn : (1:ℝ) ≤ n := (one_le_rpow hL (show 0 ≤ θ/2 by positivity)).trans
    (d6_path_scale hL hθ.le).1
  have hn' : 1 ≤ n := by exact_mod_cast hn
  have hw : 16 ≤ (W:ℝ) := le_trans (le_add_of_nonneg_right (by positivity)) (Nat.le_ceil _)
  have hw' : 0 < W := by exact_mod_cast (show (0:ℝ)<W by linarith)
  refine ⟨Nat.mul_pos (by decide) hw',?_⟩
  have hw₂ : (32:ℝ)*W ≤ (2*(W:ℝ)+1)^(2*n) := by
    calc
      _ ≤ (2*(W:ℝ)+1)^2 := by nlinarith
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by omega)
  have hf := (mul_le_mul_of_nonneg_right hw₂
    (show 0 ≤ (P:ℝ)^(K*(d6SlotCount θ L+n)) by positivity)).trans
      (hm.trans ((exp_le_exp.mpr hh).trans hU))
  exact_mod_cast hf

theorem tilted_decay {L : ℝ} {n : ℕ} (he : 0 ≤ E) (hL : 4896 ≤ L)
    (hk : (2:ℝ)^K*546 ≤ L) (hn : 1 ≤ n) :
    4896 * ((2^K*546:ℝ)^n / (L^(4*(E+2)))^((n+3)/4)) ≤ exp (-(E*n*log L)) := by
  have hl : 1 ≤ L := by linarith
  have hp : 0 < L := by linarith
  have hh := d6_charged_power (C := (2:ℝ)^K*546) (N := n) (d := 4) (q := (n+3)/4)
    (r := L^(-(4*(E+2)))) hl he (by positivity) hk (by positivity) (by norm_num) (by omega)
  rw [rpow_neg hp.le,inv_pow,← div_eq_mul_inv] at hh
  apply (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 4896)).trans
  have hln : 4896 ≤ L^(n:ℝ) := by
    rw [rpow_natCast]
    exact hL.trans (le_self_pow₀ hl (by omega))
  apply (mul_le_mul_of_nonneg_right hln (by positivity)).trans
  rw [← rpow_add hp,rpow_def_of_pos hp]
  apply le_of_eq
  congr 1
  ring

theorem eventually_zero_energy (hθ : 0 < θ) (ht : θ < 1) (hc : 0 ≤ C) (hd : 0 < δ)
    (he : 0 ≤ E) (hv : 0 < v) (hK : E+3 < d6ReuseExponent θ K / 4) :
    ∀ᶠ L : ℝ in atTop, ∀ (m : MarkBox K) (d P : ℕ) (α : ℝ) (ξ : ℕ → ℂ)
      (μ : Fin K → ℕ → ℝ) (V : Fin K → ℝ) (Z : Fin K → ℕ) (Δ ε : Fin K → ℝ),
      0 < d → m.disjoint → m.scaledBands θ L → exp (δ*L) ≤ m.U d →
      m.U d ≤ (m.N+1)/2 → (m.H d:ℝ) ≤ exp (C*L^(21*θ/100)) →
      (P:ℝ) ≤ exp (L^(θ/5)) → (∀ i, ‖ξ i‖ ≤ 1) → Law m μ V → (∀ i, v ≤ V i) →
      m.lowerCap Z → m.margin Δ → (∀ i, 0 ≤ ε i) →
      (∀ i, ε i ≤ exp (-(L^(θ/10)/4))) →
      ∀ T, m.exactIndices (marks θ L) d (d6PathLength θ L) P (m.spacingGate μ Z Δ ε) T →
      ‖zeroSum T V d α ξ‖ / ((m.U d:ℝ)*(((m.N+1)/2:ℕ):ℝ)) ≤
        exp (-(E*d6PathLength θ L*log L)) := by
  filter_upwards [eventually_grid_fits hθ ht hc hd K, eventually_d6_slots_small hθ,
    eventually_narrow (K := K) hθ hv,eventually_force_tilt hθ he,eventually_reuse_tilt hθ he hv hK,
    eventually_ge_atTop (4896:ℝ),eventually_ge_atTop ((2:ℝ)^K*546)] with L hg hs hn hf hr hL hk
  intro m d P α ξ μ V Z Δ ε h₀ hdis hbands hU hUV hH hP hx hl hV hZ hΔ hε hε' T hT
  have hkp : 0 < K := by
    by_contra hh
    unfold d6ReuseExponent at hK
    rw [Nat.eq_zero_of_le_zero (Nat.le_of_not_gt hh),Nat.cast_zero] at hK
    linarith
  let f : Fin K := ⟨0,hkp⟩
  have hc' : m.Numeric V Z Δ ε (marks θ L) (d6PathLength θ L) f f
      (L^(4*(E+2))) (exp (-(L^(θ/10)/2))) :=
    ⟨one_le_rpow (by linarith) (by positivity), (exp_pos _).le, hn m V f f hbands hV,
      hf,hZ,hΔ,hε,hr V ε hV hε'⟩
  obtain ⟨hq,hq'⟩ := hg _ P _ (Nat.cast_nonneg _) hH hP hU
  change 20*(marks θ L+1) ≤ d6PathLength θ L at hs
  exact (hT.physical_zero hdis h₀ hUV (by omega) hq le_rfl hq' α ξ hx hl hc').trans
    (tilted_decay he hL hk (by omega))

end
end SmoothPred.TransitionMarkFibre.MarkBox

end


section
namespace SmoothPred.V4.Actual
open Finset Real SmoothPred.D2 SmoothPred.D5 SmoothPred.V5 SmoothPred.V2.Intrinsic
open SmoothPred.TransitionMarkFibre SmoothPred.TransitionMarkFibre.MarkBox
open scoped BigOperators Classical
noncomputable section
variable {K J P d : ℕ} {m : MarkBox K}


open Filter SmoothPred.D6
variable {v E L : ℝ}

def rankCap (K : ℕ) (L : ℝ) := K * ⌈L^((1:ℝ)/2)/2⌉₊
def smallMass (L : ℝ) := exp (-(L^((1:ℝ)/10)/4))
def multC (K : ℕ) := ((K:ℝ)+1)^(K+1)

theorem decay_scale (K : ℕ) (L : ℝ) :
    decay K (marks 1 L) (rankCap K L) (smallMass L) ≤ multC K * d6HighRow 1 K L := by
  let N := ⌈L^((1:ℝ)/2)/2⌉₊
  let M := d6SlotCount 1 L
  let A := d6CandidateCount 1 L
  have hA : 0 ≤ A := by unfold A d6CandidateCount; positivity
  have h1 : (1:ℝ) ≤ K + (1:ℝ) := by linarith [Nat.cast_nonneg (α:=ℝ) K]
  have h2 : (K:ℝ)+1 ≤ multC K := by
    simpa only [multC,pow_one] using pow_le_pow_right₀ h1 (by omega : 1 ≤ K+1)
  have hR : (rankCap K L:ℝ)+1 ≤ ((K:ℝ)+1)*A := by
    have hm : 1 ≤ (M:ℝ) := by unfold M d6SlotCount; push_cast; linarith [Nat.cast_nonneg (α:=ℝ) ⌊L^((1:ℝ)/100)⌋₊]
    have he : A = 2*(N:ℝ)+(M:ℝ) := by unfold A d6CandidateCount d6PathLength N M; push_cast; rfl
    have hN : (rankCap K L:ℝ) = K*(N:ℝ) := Nat.cast_mul _ _
    have hh : (N:ℝ) ≤ A := by linarith [Nat.cast_nonneg (α:=ℝ) N]
    rw [hN]
    linarith [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) K),
      (Nat.cast_nonneg (α:=ℝ) N)]
  have hR' : (rankCap K L:ℝ) ≤ multC K * A := by
    exact (le_add_of_nonneg_right zero_le_one).trans
      (hR.trans (mul_le_mul_of_nonneg_right h2 hA))
  have hP := (pow_le_pow_left₀ (by positivity) hR K).trans_eq (mul_pow _ _ _)
  have hP' := hP.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ h1 (Nat.le_succ K)) (pow_nonneg hA _))
  unfold decay d6HighRow
  rw [Nat.cast_pow,mul_add,← mul_div_assoc,← mul_assoc]
  exact add_le_add (div_le_div_of_nonneg_right hR' (by positivity))
    (mul_le_mul_of_nonneg_right hP' (exp_pos _).le)

theorem totalC_one (K : ℕ) (v : ℝ) : 1 ≤ totalC K v :=
  one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
    ((by norm_num : (1:ℝ) ≤ 257).trans (scaleC_le K v))

theorem eventually_scale (hE : 0 ≤ E) (hk : 2*E < d6ReuseExponent 1 K) (v : ℝ) :
    ∀ᶠ L : ℝ in atTop, let D := decay K (marks 1 L) (rankCap K L) (smallMass L)
      D ≤ 1 ∧ totalC K v * Real.sqrt D ≤ L^(-E) := by
  let C := totalC K v
  have hC : 1 ≤ C := totalC_one K v
  have hCM : 0 ≤ multC K := by unfold multC; positivity
  filter_upwards [eventually_ge_atTop (1:ℝ),
    eventually_d6_high_row_bound (by norm_num : (0:ℝ)<1) K (by linarith),
    shrink_power (C:= C^2*multC K*6)
      (by linarith : -d6ReuseExponent 1 K < -E + -E) (by norm_num : (0:ℝ)<1)]
    with L hl hr hs
  let D := decay K (marks 1 L) (rankCap K L) (smallMass L)
  have hd : 0 ≤ D := decay_nn (exp_pos _).le
  have hpos : 0 < L := zero_lt_one.trans_le hl
  have hsq : C^2 * D ≤ (L^(-E))^2 := by
    rw [sq (L^(-E)),← rpow_add hpos]
    apply (mul_le_mul_of_nonneg_left ((decay_scale K L).trans
      (mul_le_mul_of_nonneg_left hr hCM)) (sq_nonneg C)).trans
    rw [one_mul] at hs
    exact le_trans (le_of_eq (by ring)) hs
  refine ⟨?_,?_⟩
  · have hh : L^(-E) ≤ 1 := rpow_le_one_of_one_le_of_nonpos hl (by linarith)
    exact (le_mul_of_one_le_left hd (one_le_pow₀ hC)).trans
      (hsq.trans (pow_le_one₀ (by positivity) hh))
  · apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt hd]
    exact hsq


end
end SmoothPred.V4.Actual

end


section
open Finset
open scoped BigOperators Classical Matrix Matrix.Norms.L2Operator
noncomputable section

namespace SmoothPred.V4

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem univ_energy_apply_matrix (A : Matrix κ κ ℂ) (x : κ → ℂ)
    {ε : ℝ} (hA : ‖A‖ ≤ ε) :
    V5.energy univ (A *ᵥ x) ≤ ε^2 * V5.energy univ x := by
  let y := (EuclideanSpace.equiv κ ℂ).symm x
  have hy : (y : κ → ℂ) = x := rfl
  have h := (Matrix.l2_opNorm_mulVec A y).trans
    (mul_le_mul_of_nonneg_right hA (norm_nonneg y))
  have hε := (norm_nonneg A).trans hA
  have hh := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hε (norm_nonneg y))).mpr h
  rw [mul_pow,EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq] at hh
  change (∑ i : κ, ‖(A *ᵥ x) i‖^2) ≤ ε^2 * ∑ i : κ, ‖x i‖^2 at hh
  exact hh



theorem active_energy_of_l2
    (s : Finset ι) (T : ι → ι → ℂ) (e : κ ≃ s)
    (A : Matrix κ κ ℂ) (hAeq : ∀ a b, A a b = T (e a).val (e b).val)
    (hzero : ∀ i j, i ∉ s ∨ j ∉ s → T i j = 0)
    (x : ι → ℂ) {ε : ℝ} (hA : ‖A‖ ≤ ε) :
    V5.energy univ (V3.act univ T x) ≤ ε^2 * V5.energy univ x := by
  let X : κ → ℂ := fun a => x (e a).val
  have hall {R : Type} [AddCommMonoid R] (z : ι → R) : (∑ a ∈ s, z a) = ∑ a : κ, z (e a).val := by
    rw [← Finset.sum_coe_sort s]
    exact (Fintype.sum_equiv e (fun a => z (e a).val) (fun b => z b.val)
      (fun _ => rfl)).symm
  have hact (a : κ) : V3.act univ T x (e a).val = (A *ᵥ X) a := by
    change (∑ i : ι, T (e a).val i*x i) = ∑ b : κ, A a b*X b
    rw [← show (∑ i ∈ s, T (e a).val i*x i) =
      (∑ i : ι, T (e a).val i*x i) from
      Finset.sum_subset (Finset.subset_univ s)
        (fun i _ hi => by rw [hzero _ _ (Or.inr hi),zero_mul])]
    rw [hall (fun i => T (e a).val i * x i)]
    exact Finset.sum_congr rfl fun b _ => by rw [hAeq]
  have hout (i : ι) (hi : i ∉ s) : V3.act univ T x i = 0 :=
    Finset.sum_eq_zero (fun j _ => by rw [hzero _ _ (Or.inl hi),zero_mul])
  have ho : V5.energy univ (V3.act univ T x) = V5.energy univ (A *ᵥ X) := by
    unfold V5.energy
    rw [← show (∑ i ∈ s, ‖V3.act univ T x i‖^2) =
      (∑ i : ι, ‖V3.act univ T x i‖^2) from
      Finset.sum_subset (Finset.subset_univ s)
        (fun i _ hi => by simp [hout i hi])]
    rw [hall (fun i => ‖V3.act univ T x i‖^2)]
    exact Finset.sum_congr rfl fun a _ => by rw [hact]
  have hi : V5.energy univ X ≤ V5.energy univ x := by
    unfold V5.energy
    change (∑ a : κ, ‖x (e a).val‖^2) ≤ (∑ i : ι, ‖x i‖^2)
    rw [← hall (fun i => ‖x i‖^2)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
      (fun i _ _ => sq_nonneg ‖x i‖)
  rw [ho]
  exact (univ_energy_apply_matrix A X hA).trans
    (mul_le_mul_of_nonneg_left hi (sq_nonneg ε))



theorem cut_energy_of_l2 (rank : ι → ℕ) (H : ℕ) (T : ι → ι → ℂ)
    (e : κ ≃ (univ.filter (fun x : ι => rank x ≤ H) : Finset ι))
    (A : Matrix κ κ ℂ) (hAeq : ∀ a b, A a b = T (e a).val (e b).val)
    (x : ι → ℂ) {ε : ℝ} (hA : ‖A‖ ≤ ε) :
    V5.energy univ (V3.act univ (V3.cutKernel rank H T) x) ≤
      ε^2 * V5.energy univ x := by
  apply active_energy_of_l2 _ _ e A _ _ x hA
  · intro a b
    have ha : rank (e a).val ≤ H := (Finset.mem_filter.mp (e a).property).2
    have hb : rank (e b).val ≤ H := (Finset.mem_filter.mp (e b).property).2
    simpa only [V3.cutKernel,ha,hb,true_and,ite_true] using hAeq a b
  · intro i j h
    rcases h with hi | hj
    · have hi' : ¬ rank i ≤ H := by simpa only [Finset.mem_filter,Finset.mem_univ,true_and] using hi
      simp only [V3.cutKernel,hi',false_and,ite_false]
    · have hj' : ¬ rank j ≤ H := by simpa only [Finset.mem_filter,Finset.mem_univ,true_and] using hj
      simp only [V3.cutKernel,hj',and_false,ite_false]

end SmoothPred.V4
end

end


section
open Finset
open scoped Classical Matrix Matrix.Norms.L2Operator
noncomputable section

namespace SmoothPred.V4
open SmoothPred.D5 SmoothPred.V2.Intrinsic

variable {K J P : ℕ}

abbrev LiveStateMask (S : Finset (D5.PhysicalState K J)) (P H : ℕ) :=
  { z : S × Finset (PrimeTag P) // z.2.card ≤ H }

abbrev RankPoint (S : Finset (D5.PhysicalState K J)) (P : ℕ) :=
  S × Finset (PrimeTag P) × Draw P

def rankAt {S : Finset (D5.PhysicalState K J)} (x : RankPoint S P) := x.2.1.card

def liveRankEquiv (S : Finset (D5.PhysicalState K J)) (P H : ℕ) :
    (Draw P × LiveStateMask S P H) ≃
      ((univ : Finset (RankPoint S P)).filter (fun x => rankAt x ≤ H)) where
  toFun x := ⟨(x.2.val.1,x.2.val.2,x.1),Finset.mem_filter.mpr ⟨Finset.mem_univ _,x.2.property⟩⟩
  invFun z := (z.val.2.2,⟨(z.val.1,z.val.2.1),(Finset.mem_filter.mp z.property).2⟩)
  left_inv x := by rcases x with ⟨a,⟨i,E⟩,h⟩; rfl
  right_inv z := by rcases z with ⟨⟨i,E,a⟩,h⟩; rfl



theorem rank_energy_of_l2 (S : Finset (D5.PhysicalState K J)) (P H : ℕ)
    (T : RankPoint S P → RankPoint S P → ℂ)
    (A : Matrix (Draw P × LiveStateMask S P H) (Draw P × LiveStateMask S P H) ℂ)
    (he : ∀ a b, A a b =
      T (a.2.val.1,a.2.val.2,a.1) (b.2.val.1,b.2.val.2,b.1))
    (x : RankPoint S P → ℂ) {ε : ℝ} (hA : ‖A‖ ≤ ε) :
    V5.energy univ (V3.act univ (V3.cutKernel rankAt H T) x) ≤
      ε^2 * V5.energy univ x :=
  cut_energy_of_l2 rankAt H T (liveRankEquiv S P H) A he x hA

end SmoothPred.V4
end

end


section
open Finset
open scoped Classical Matrix Matrix.Norms.L2Operator
noncomputable section

namespace SmoothPred.V4
open SmoothPred.D5 SmoothPred.D2 SmoothPred.V5 SmoothPred.V2.Count Matrix
open SmoothPred.TransitionMarkFibre SmoothPred.TransitionMarkFibre.MarkBox
open SmoothPred.V2.Intrinsic SmoothPred.V4.Register

variable {K J P q : ℕ} [NeZero q]

def livePosition {S : Finset (D5.PhysicalState K J)} {H : ℕ} (x : LiveStateMask S P H) : (D5.PhysicalState K J) :=
  x.val.1.val

def liveMask {S : Finset (D5.PhysicalState K J)} {H : ℕ} (x : LiveStateMask S P H) : Finset (PrimeTag P) :=
  x.val.2

def rankToRegister {S : Finset (D5.PhysicalState K J)} (x : RankPoint S P) : RegisterState K J P :=
  (x.1.val,x.2)

def actualBetween {S : Finset (D5.PhysicalState K J)} {H : ℕ}
    (m : MarkBox K) (d : ℕ) (ν : Fin K → ℝ) (β U V s t ρ : ℝ)
    (a : ℤ) (ξ : ℕ → ℂ) (γ : (DetOneRows (ZMod q)))
    (x y : LiveStateMask S P H) : ℂ :=
  modelMat m.bands m.markGate (padGate d) P ν d β U V s t ρ a ξ γ
    (livePosition x) (livePosition y)

def actualMiddle {S : Finset (D5.PhysicalState K J)} {H : ℕ}
    (m : MarkBox K) (d : ℕ) (ν : Fin K → ℝ) (β U V s t ρ : ℝ)
    (a : ℤ) (ξ : ℕ → ℂ) (γ : (DetOneRows (ZMod q))) :
    Matrix (Draw P × LiveStateMask S P H) (Draw P × LiveStateMask S P H) ℂ :=
  compressed livePosition liveMask (actualBetween m d ν β U V s t ρ a ξ γ)

theorem actual_middle_energy
    (S : Finset (D5.PhysicalState K J)) (H : ℕ)
    (m : MarkBox K) (d : ℕ) (ν : Fin K → ℝ) (β U V s t ρ : ℝ)
    (a : ℤ) (ξ : ℕ → ℂ) (γ : (DetOneRows (ZMod q)))
    {ε : ℝ} (hε : ‖actualMiddle (S:=S) (P:=P) (H:=H) m d ν β U V s t ρ a ξ γ‖ ≤ ε)
    (x : RankPoint S P → ℂ) :
    let T (u v : RankPoint S P) :=
      registeredKernel m d ν β U V s t ρ a ξ γ (rankToRegister u) (rankToRegister v)
    V5.energy univ (V3.act univ (V3.cutKernel rankAt H T) x) ≤ ε^2 * V5.energy univ x := by
  dsimp only
  let W := actualBetween (S:=S) (P:=P) (H:=H) m d ν β U V s t ρ a ξ γ
  exact rank_energy_of_l2 S P H _ (represented livePosition liveMask W)
    (fun _ _ => rfl) x ((represented_norm_le livePosition liveMask W).trans hε)

end SmoothPred.V4
end

end


section
open Finset
open scoped Classical Matrix Matrix.Norms.L2Operator
noncomputable section

namespace SmoothPred.V4
open SmoothPred.D5 SmoothPred.D2 SmoothPred.V5 SmoothPred.V2.Count Matrix
open SmoothPred.TransitionMarkFibre SmoothPred.TransitionMarkFibre.MarkBox
open SmoothPred.V2.Intrinsic SmoothPred.V4.Register

variable {K J P q : ℕ} [NeZero q]

abbrev GoodStateMask (S : Finset (D5.PhysicalState K J)) (P H : ℕ) :=
  { z : S × Finset (PrimeTag P) // z.2.card ≤ H ∧ Disjoint (stateTags z.1.val P) z.2 }

def goodPosition {S : Finset (D5.PhysicalState K J)} {H : ℕ} (x : GoodStateMask S P H) : (D5.PhysicalState K J) :=
  x.val.1.val

def goodMask {S : Finset (D5.PhysicalState K J)} {H : ℕ} (x : GoodStateMask S P H) : Finset (PrimeTag P) :=
  x.val.2

def goodRankPoints (S : Finset (D5.PhysicalState K J)) (P H : ℕ) : Finset (RankPoint S P) :=
  univ.filter fun x => rankAt x ≤ H ∧ Disjoint (stateTags x.1.val P) x.2.1

def goodRankEquiv (S : Finset (D5.PhysicalState K J)) (P H : ℕ) :
    (Draw P × GoodStateMask S P H) ≃ goodRankPoints S P H where
  toFun x := ⟨(x.2.val.1,x.2.val.2,x.1),Finset.mem_filter.mpr ⟨Finset.mem_univ _,x.2.property⟩⟩
  invFun z := (z.val.2.2,⟨(z.val.1,z.val.2.1),(Finset.mem_filter.mp z.property).2⟩)
  left_inv x := by rcases x with ⟨a,⟨i,E⟩,h⟩; rfl
  right_inv z := by rcases z with ⟨⟨i,E,a⟩,h⟩; rfl

private theorem stateMask_eq_zero_of_overlap {u : (D5.PhysicalState K J)} {E : Finset (PrimeTag P)}
    (h : ¬ Disjoint (stateTags u P) E) : stateMask u E = 0 := by
  rw [Finset.disjoint_left] at h
  push Not at h
  obtain ⟨p,hp,hE⟩ := h
  exact stateMask_zero_of_held hp hE

def goodBetween {S : Finset (D5.PhysicalState K J)} {H : ℕ}
    (m : MarkBox K) (d : ℕ) (ν : Fin K → ℝ) (β U V s t ρ : ℝ)
    (a : ℤ) (ξ : ℕ → ℂ) (γ : (DetOneRows (ZMod q)))
    (x y : GoodStateMask S P H) : ℂ :=
  modelMat m.bands m.markGate (padGate d) P ν d β U V s t ρ a ξ γ
    (goodPosition x) (goodPosition y)

def goodMiddle {S : Finset (D5.PhysicalState K J)} {H : ℕ}
    (m : MarkBox K) (d : ℕ) (ν : Fin K → ℝ) (β U V s t ρ : ℝ)
    (a : ℤ) (ξ : ℕ → ℂ) (γ : (DetOneRows (ZMod q))) :
    Matrix (Draw P × GoodStateMask S P H) (Draw P × GoodStateMask S P H) ℂ :=
  compressed goodPosition goodMask (goodBetween m d ν β U V s t ρ a ξ γ)

theorem good_middle_energy
    (S : Finset (D5.PhysicalState K J)) (H : ℕ)
    (m : MarkBox K) (d : ℕ) (ν : Fin K → ℝ) (β U V s t ρ : ℝ)
    (a : ℤ) (ξ : ℕ → ℂ) (γ : (DetOneRows (ZMod q)))
    {ε : ℝ} (hε : ‖goodMiddle (S:=S) (P:=P) (H:=H) m d ν β U V s t ρ a ξ γ‖ ≤ ε)
    (x : RankPoint S P → ℂ) :
    let T (u v : RankPoint S P) :=
      registeredKernel m d ν β U V s t ρ a ξ γ (rankToRegister u) (rankToRegister v)
    V5.energy univ (V3.act univ (V3.cutKernel rankAt H T) x) ≤ ε^2 * V5.energy univ x := by
  dsimp only
  let W := goodBetween (S:=S) (P:=P) (H:=H) m d ν β U V s t ρ a ξ γ
  refine active_energy_of_l2 _ _ (goodRankEquiv S P H) (represented goodPosition goodMask W)
    ?_ ?_ x ((represented_norm_le goodPosition goodMask W).trans hε)
  · intro i j
    have hi : rankAt (goodRankEquiv S P H i).val ≤ H := i.2.property.1
    have hj : rankAt (goodRankEquiv S P H j).val ≤ H := j.2.property.1
    simp only [V3.cutKernel,hi,hj,true_and,ite_true]
    rfl
  · intro i j h
    by_cases hi : rankAt i ≤ H
    · by_cases hj : rankAt j ≤ H
      · simp only [V3.cutKernel,hi,hj,true_and,ite_true]
        rcases h with h | h
        · have hs : ¬ Disjoint (stateTags i.1.val P) i.2.1 := by
            simpa only [goodRankPoints,Finset.mem_filter,Finset.mem_univ,true_and,hi] using h
          unfold registeredKernel rankToRegister
          rw [stateMask_eq_zero_of_overlap hs,zero_mul]
          simp
        · have hs : ¬ Disjoint (stateTags j.1.val P) j.2.1 := by
            simpa only [goodRankPoints,Finset.mem_filter,Finset.mem_univ,true_and,hj] using h
          unfold registeredKernel rankToRegister
          rw [stateMask_eq_zero_of_overlap hs,mul_zero]
          simp
      · simp only [V3.cutKernel,hj,and_false,ite_false]
    · simp only [V3.cutKernel,hi,false_and,ite_false]

end SmoothPred.V4
end

end
