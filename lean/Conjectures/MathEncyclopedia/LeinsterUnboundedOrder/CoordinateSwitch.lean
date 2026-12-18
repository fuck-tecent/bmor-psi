import Mathlib

open scoped Matrix
open scoped Classical
open BigOperators

namespace LeinsterCoordinates

set_option maxHeartbeats 4000000 in
abbrev F := ZMod 2
set_option maxHeartbeats 4000000 in
abbrev Vertex (t : ℕ) := Fin 2 ⊕ (Fin (t+1) ⊕ (Fin t × Fin 4))
set_option maxHeartbeats 4000000 in
def endpoint {t : ℕ} (i : Fin 2) : Vertex t := Sum.inl i
set_option maxHeartbeats 4000000 in
def stage {t : ℕ} (i : Fin (t+1)) : Vertex t := Sum.inr (Sum.inl i)
set_option maxHeartbeats 4000000 in
def auxiliary {t : ℕ} (i : Fin t) (j : Fin 4) : Vertex t := Sum.inr (Sum.inr (i,j))

set_option maxHeartbeats 4000000 in
def edge {t : ℕ} (r c : Vertex t) (a : F) : Matrix (Vertex t) (Vertex t) F :=
  Matrix.vecMulVec (Pi.single r a) (Pi.single c 1)

set_option maxHeartbeats 4000000 in
@[simp] theorem edge_mulVec {t : ℕ} (r c : Vertex t) (a : F) (x : Vertex t → F) :
    edge r c a *ᵥ x = Pi.single r (a * x c) := by
  rw [edge, Matrix.vecMulVec_mulVec, single_dotProduct, one_mul]
  ext i
  simp [Pi.single_apply, mul_comm]

set_option maxHeartbeats 4000000 in
@[simp] theorem edge_transpose {t : ℕ} (r c : Vertex t) (a : F) :
    (edge r c a)ᵀ = edge c r a := by
  ext i j
  simp [edge, Matrix.transpose_apply, Matrix.vecMulVec_apply, Pi.single_apply]
  split_ifs <;> simp_all

 
set_option maxHeartbeats 4000000 in
def switchMatrix {t : ℕ} (ξ l₁ l₂ : F) (α β f : Fin t → F) :
    Matrix (Vertex t) (Vertex t) F :=
  ξ • 1 + edge (endpoint 0) (endpoint 1) ξ +
    edge (stage 0) (endpoint 0) l₁ +
    edge (endpoint 1) (stage (Fin.last t)) l₂ +
    ∑ i, (edge (stage i.succ) (stage i.castSucc) ξ +
      edge (stage i.succ) (auxiliary i 3) (α i) +
      edge (auxiliary i 0) (stage i.castSucc) (α i) +
      edge (auxiliary i 1) (auxiliary i 0) (β i) +
      edge (auxiliary i 2) (auxiliary i 1) (f i) +
      edge (auxiliary i 3) (auxiliary i 2) (β i))

set_option maxHeartbeats 4000000 in
private theorem add_zero_iff (a b : F) : a+b=0 ↔ a=b := by
  rw [add_eq_zero_iff_eq_neg, CharTwo.neg_eq]

set_option maxHeartbeats 4000000 in
@[simp] theorem endpoint_injective {t : ℕ} {i j : Fin 2} :
    (endpoint i : Vertex t) = endpoint j ↔ i=j := by simp [endpoint]
set_option maxHeartbeats 4000000 in
@[simp] theorem stage_injective {t : ℕ} {i j : Fin (t+1)} :
    stage i = stage j ↔ i=j := by simp [stage]
set_option maxHeartbeats 4000000 in
@[simp] theorem auxiliary_injective {t : ℕ} {i j : Fin t} {a b : Fin 4} :
    auxiliary i a = auxiliary j b ↔ i=j ∧ a=b := by simp [auxiliary]

set_option maxHeartbeats 4000000 in
@[simp] theorem mv_endpoint_zero {t : ℕ} (l₁ l₂ : F) (α β f : Fin t → F)
    (x : Vertex t → F) :
    (switchMatrix 1 l₁ l₂ α β f *ᵥ x) (endpoint 0) =
      x (endpoint 0) + x (endpoint 1) := by
  simp [switchMatrix, Matrix.add_mulVec, Matrix.sum_mulVec, endpoint, stage, auxiliary,
    Pi.single_apply, Finset.sum_apply]

set_option maxHeartbeats 4000000 in
@[simp] theorem mv_endpoint_one {t : ℕ} (l₁ l₂ : F) (α β f : Fin t → F)
    (x : Vertex t → F) :
    (switchMatrix 1 l₁ l₂ α β f *ᵥ x) (endpoint 1) =
      x (endpoint 1) + l₂*x (stage (Fin.last t)) := by
  simp [switchMatrix, Matrix.add_mulVec, Matrix.sum_mulVec, endpoint, stage, auxiliary,
    Pi.single_apply, Finset.sum_apply]

set_option maxHeartbeats 4000000 in
@[simp] theorem mv_stage_zero {t : ℕ} (l₁ l₂ : F) (α β f : Fin t → F)
    (x : Vertex t → F) :
    (switchMatrix 1 l₁ l₂ α β f *ᵥ x) (stage 0) =
      x (stage 0) + l₁*x (endpoint 0) := by
  simp [switchMatrix, Matrix.add_mulVec, Matrix.sum_mulVec, endpoint, stage, auxiliary,
    Pi.single_apply, Finset.sum_apply, Fin.succ_ne_zero]

set_option maxHeartbeats 4000000 in
@[simp] theorem mv_stage_succ {t : ℕ} (l₁ l₂ : F) (α β f : Fin t → F)
    (x : Vertex t → F) (i : Fin t) :
    (switchMatrix 1 l₁ l₂ α β f *ᵥ x) (stage i.succ) =
      x (stage i.succ) + x (stage i.castSucc) + α i*x (auxiliary i 3) := by
  simp [switchMatrix, Matrix.add_mulVec, Matrix.sum_mulVec, endpoint, stage, auxiliary,
    Pi.single_apply, Finset.sum_apply, Fin.succ_ne_zero, Finset.sum_add_distrib,
    ← add_assoc]

set_option maxHeartbeats 4000000 in
@[simp] theorem mv_auxiliary {t : ℕ} (l₁ l₂ : F) (α β f : Fin t → F)
    (x : Vertex t → F) (i : Fin t) (j : Fin 4) :
    (switchMatrix 1 l₁ l₂ α β f *ᵥ x) (auxiliary i j) =
      x (auxiliary i j) +
        (if j=0 then α i*x (stage i.castSucc) else
        if j=1 then β i*x (auxiliary i 0) else
        if j=2 then f i*x (auxiliary i 1) else β i*x (auxiliary i 2)) := by
  fin_cases j <;>
    simp [switchMatrix, Matrix.add_mulVec, Matrix.sum_mulVec, endpoint, stage, auxiliary,
      Pi.single_apply, Finset.sum_apply, Finset.sum_add_distrib, ← add_assoc]

set_option maxHeartbeats 4000000 in
@[simp] theorem tmv_endpoint_zero {t : ℕ} (l₁ l₂ : F) (α β f : Fin t → F)
    (x : Vertex t → F) :
    ((switchMatrix 1 l₁ l₂ α β f)ᵀ *ᵥ x) (endpoint 0) =
      x (endpoint 0) + l₁*x (stage 0) := by
  simp [switchMatrix, Matrix.transpose_add, Matrix.transpose_sum,
    Matrix.add_mulVec, Matrix.sum_mulVec, endpoint, stage, auxiliary,
    Pi.single_apply, Finset.sum_apply]

set_option maxHeartbeats 4000000 in
@[simp] theorem tmv_endpoint_one {t : ℕ} (l₁ l₂ : F) (α β f : Fin t → F)
    (x : Vertex t → F) :
    ((switchMatrix 1 l₁ l₂ α β f)ᵀ *ᵥ x) (endpoint 1) =
      x (endpoint 1) + x (endpoint 0) := by
  simp [switchMatrix, Matrix.transpose_add, Matrix.transpose_sum,
    Matrix.add_mulVec, Matrix.sum_mulVec, endpoint, stage, auxiliary,
    Pi.single_apply, Finset.sum_apply]

set_option maxHeartbeats 4000000 in
@[simp] theorem tmv_stage_last {t : ℕ} (l₁ l₂ : F) (α β f : Fin t → F)
    (x : Vertex t → F) :
    ((switchMatrix 1 l₁ l₂ α β f)ᵀ *ᵥ x) (stage (Fin.last t)) =
      x (stage (Fin.last t)) + l₂*x (endpoint 1) := by
  simp [switchMatrix, Matrix.transpose_add, Matrix.transpose_sum,
    Matrix.add_mulVec, Matrix.sum_mulVec, endpoint, stage, auxiliary,
    Pi.single_apply, Finset.sum_apply, Fin.castSucc_ne_last]

set_option maxHeartbeats 4000000 in
@[simp] theorem tmv_stage_castSucc {t : ℕ} (l₁ l₂ : F) (α β f : Fin t → F)
    (x : Vertex t → F) (i : Fin t) :
    ((switchMatrix 1 l₁ l₂ α β f)ᵀ *ᵥ x) (stage i.castSucc) =
      x (stage i.castSucc) + x (stage i.succ) + α i*x (auxiliary i 0) := by
  simp [switchMatrix, Matrix.transpose_add, Matrix.transpose_sum,
    Matrix.add_mulVec, Matrix.sum_mulVec, endpoint, stage, auxiliary,
    Pi.single_apply, Finset.sum_apply, Fin.castSucc_ne_last, Finset.sum_add_distrib,
    ← add_assoc]

set_option maxHeartbeats 4000000 in
@[simp] theorem tmv_auxiliary {t : ℕ} (l₁ l₂ : F) (α β f : Fin t → F)
    (x : Vertex t → F) (i : Fin t) (j : Fin 4) :
    ((switchMatrix 1 l₁ l₂ α β f)ᵀ *ᵥ x) (auxiliary i j) =
      x (auxiliary i j) +
        (if j=0 then β i*x (auxiliary i 1) else
        if j=1 then f i*x (auxiliary i 2) else
        if j=2 then β i*x (auxiliary i 3) else α i*x (stage i.succ)) := by
  fin_cases j <;>
    simp [switchMatrix, Matrix.transpose_add, Matrix.transpose_sum,
      Matrix.add_mulVec, Matrix.sum_mulVec, endpoint, stage, auxiliary,
      Pi.single_apply, Finset.sum_apply, Finset.sum_add_distrib, ← add_assoc]

set_option maxHeartbeats 4000000 in
theorem right_relations {t : ℕ} (l₁ l₂ : F) (α β f : Fin t → F)
    (x : Vertex t → F) (hx : switchMatrix 1 l₁ l₂ α β f *ᵥ x = 0) :
    x (endpoint 0) = x (endpoint 1) ∧
    x (endpoint 1) = l₂*x (stage (Fin.last t)) ∧
    x (stage 0) = l₁*x (endpoint 0) ∧
    (∀ i, x (stage i.succ) = x (stage i.castSucc) + α i*x (auxiliary i 3)) ∧
    (∀ i, x (auxiliary i 0) = α i*x (stage i.castSucc)) ∧
    (∀ i, x (auxiliary i 1) = β i*x (auxiliary i 0)) ∧
    (∀ i, x (auxiliary i 2) = f i*x (auxiliary i 1)) ∧
    (∀ i, x (auxiliary i 3) = β i*x (auxiliary i 2)) := by
  have he (i : Fin 2) := congrFun hx (endpoint i)
  have hs (i : Fin (t+1)) := congrFun hx (stage i)
  have ha (i : Fin t) (j : Fin 4) := congrFun hx (auxiliary i j)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (add_zero_iff _ _).mp (by simpa using he 0)
  · exact (add_zero_iff _ _).mp (by simpa using he 1)
  · exact (add_zero_iff _ _).mp (by simpa using hs 0)
  · intro i
    exact (add_zero_iff _ _).mp (by simpa [add_assoc] using hs i.succ)
  · intro i; exact (add_zero_iff _ _).mp (by simpa using ha i 0)
  · intro i; exact (add_zero_iff _ _).mp (by simpa using ha i 1)
  · intro i; exact (add_zero_iff _ _).mp (by simpa using ha i 2)
  · intro i; exact (add_zero_iff _ _).mp (by simpa using ha i 3)

set_option maxHeartbeats 4000000 in
theorem left_relations {t : ℕ} (l₁ l₂ : F) (α β f : Fin t → F)
    (x : Vertex t → F) (hx : (switchMatrix 1 l₁ l₂ α β f)ᵀ *ᵥ x = 0) :
    x (endpoint 0) = l₁*x (stage 0) ∧
    x (endpoint 1) = x (endpoint 0) ∧
    x (stage (Fin.last t)) = l₂*x (endpoint 1) ∧
    (∀ i, x (stage i.castSucc) = x (stage i.succ) + α i*x (auxiliary i 0)) ∧
    (∀ i, x (auxiliary i 0) = β i*x (auxiliary i 1)) ∧
    (∀ i, x (auxiliary i 1) = f i*x (auxiliary i 2)) ∧
    (∀ i, x (auxiliary i 2) = β i*x (auxiliary i 3)) ∧
    (∀ i, x (auxiliary i 3) = α i*x (stage i.succ)) := by
  have he (i : Fin 2) := congrFun hx (endpoint i)
  have hs (i : Fin (t+1)) := congrFun hx (stage i)
  have ha (i : Fin t) (j : Fin 4) := congrFun hx (auxiliary i j)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (add_zero_iff _ _).mp (by simpa using he 0)
  · exact (add_zero_iff _ _).mp (by simpa using he 1)
  · exact (add_zero_iff _ _).mp (by simpa using hs (Fin.last t))
  · intro i
    exact (add_zero_iff _ _).mp (by simpa [add_assoc] using hs i.castSucc)
  · intro i; exact (add_zero_iff _ _).mp (by simpa using ha i 0)
  · intro i; exact (add_zero_iff _ _).mp (by simpa using ha i 1)
  · intro i; exact (add_zero_iff _ _).mp (by simpa using ha i 2)
  · intro i; exact (add_zero_iff _ _).mp (by simpa using ha i 3)

set_option maxHeartbeats 4000000 in
private theorem f2_self_mul (a : F) : a*a=a := by
  simpa only [ZMod.card, pow_two] using FiniteField.pow_card a

set_option maxHeartbeats 4000000 in
theorem right_stage_recurrence {t : ℕ} (l₁ l₂ : F) (α β f : Fin t → F)
    (x : Vertex t → F) (hx : switchMatrix 1 l₁ l₂ α β f *ᵥ x = 0) (i : Fin t) :
    x (stage i.succ) = (1+α i*β i*f i)*x (stage i.castSucc) := by
  obtain ⟨_, _, _, hs, ha, hb, hc, hd⟩ := right_relations l₁ l₂ α β f x hx
  rw [hs i, hd i, hc i, hb i, ha i]
  have hr : α i*(β i*(f i*(β i*(α i*x (stage i.castSucc))))) =
      (α i*α i)*(β i*β i)*f i*x (stage i.castSucc) := by ring
  rw [hr, f2_self_mul, f2_self_mul]
  ring

 
set_option maxHeartbeats 4000000 in
def rightGenerator {t : ℕ} (α β : Fin t → F) : Vertex t → F
  | Sum.inl _ => 1
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr (i,j)) => if j=0 then α i else if j=1 then β i*α i else 0

set_option maxHeartbeats 4000000 in
def leftGenerator {t : ℕ} (α β : Fin t → F) : Vertex t → F
  | Sum.inl _ => 1
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr (i,j)) => if j=3 then α i else if j=2 then β i*α i else 0

set_option maxHeartbeats 4000000 in
@[simp] theorem rightGenerator_endpoint {t : ℕ} (α β : Fin t → F) (e : Fin 2) :
    rightGenerator α β (endpoint e)=1 := rfl
set_option maxHeartbeats 4000000 in
@[simp] theorem rightGenerator_stage {t : ℕ} (α β : Fin t → F) (i : Fin (t+1)) :
    rightGenerator α β (stage i)=1 := rfl
set_option maxHeartbeats 4000000 in
@[simp] theorem rightGenerator_auxiliary {t : ℕ} (α β : Fin t → F) (i : Fin t) (j : Fin 4) :
    rightGenerator α β (auxiliary i j)=(if j=0 then α i else if j=1 then β i*α i else 0) := rfl
set_option maxHeartbeats 4000000 in
@[simp] theorem leftGenerator_endpoint {t : ℕ} (α β : Fin t → F) (e : Fin 2) :
    leftGenerator α β (endpoint e)=1 := rfl
set_option maxHeartbeats 4000000 in
@[simp] theorem leftGenerator_stage {t : ℕ} (α β : Fin t → F) (i : Fin (t+1)) :
    leftGenerator α β (stage i)=1 := rfl
set_option maxHeartbeats 4000000 in
@[simp] theorem leftGenerator_auxiliary {t : ℕ} (α β : Fin t → F) (i : Fin t) (j : Fin 4) :
    leftGenerator α β (auxiliary i j)=(if j=3 then α i else if j=2 then β i*α i else 0) := rfl

set_option maxHeartbeats 4000000 in
theorem right_good_kernel_iff {t : ℕ} (α β f : Fin t → F)
    (hgood : ∀ i, α i*β i*f i=0) (x : Vertex t → F) :
    switchMatrix 1 1 1 α β f *ᵥ x = 0 ↔
      x = x (endpoint 0) • rightGenerator α β := by
  constructor
  · intro hx
    obtain ⟨he, hv, h0, hs, ha, hb, hc, hd⟩ := right_relations 1 1 α β f x hx
    have hz (i : Fin t) : x (auxiliary i 2)=0 := by
      rw [hc i, hb i, ha i]
      calc
        f i*(β i*(α i*x (stage i.castSucc))) =
            (α i*β i*f i)*x (stage i.castSucc) := by ring
        _ = 0 := by rw [hgood i, zero_mul]
    have hstage (i : Fin (t+1)) : x (stage i)=x (endpoint 0) := by
      induction i using Fin.induction with
      | zero => simpa using h0
      | succ i ih => simpa [hs i, hd i, hz i] using ih
    ext v
    rcases v with e | s | ⟨i,j⟩
    · change x (endpoint e) = (x (endpoint 0) • rightGenerator α β) (endpoint e)
      fin_cases e <;> simp only [Pi.smul_apply, smul_eq_mul, rightGenerator_endpoint, mul_one]
      · rfl
      · exact he.symm
    · change x (stage s) = (x (endpoint 0) • rightGenerator α β) (stage s)
      simpa using hstage s
    · change x (auxiliary i j) = (x (endpoint 0) • rightGenerator α β) (auxiliary i j)
      fin_cases j <;>
        simp [Pi.smul_apply, ha i, hb i, hd i, hz i, hstage,
          mul_comm, mul_left_comm, mul_assoc]
  · intro hx
    rw [hx]
    rw [Matrix.mulVec_smul]
    suffices switchMatrix 1 1 1 α β f *ᵥ rightGenerator α β = 0 by rw [this, smul_zero]
    ext v
    rcases v with e | s | ⟨i,j⟩
    · change (switchMatrix 1 1 1 α β f *ᵥ rightGenerator α β) (endpoint e)=0
      fin_cases e <;> simp [CharTwo.add_self_eq_zero]
    · induction s using Fin.induction with
      | zero => change (switchMatrix 1 1 1 α β f *ᵥ rightGenerator α β) (stage 0)=0
                simp [CharTwo.add_self_eq_zero]
      | succ i ih => change (switchMatrix 1 1 1 α β f *ᵥ rightGenerator α β) (stage i.succ)=0
                     simp [CharTwo.add_self_eq_zero]
    · change (switchMatrix 1 1 1 α β f *ᵥ rightGenerator α β) (auxiliary i j)=0
      fin_cases j <;> simp [CharTwo.add_self_eq_zero]
      have hh := hgood i
      simp only [mul_eq_zero] at hh
      tauto

set_option maxHeartbeats 4000000 in
theorem left_good_kernel_iff {t : ℕ} (α β f : Fin t → F)
    (hgood : ∀ i, α i*β i*f i=0) (x : Vertex t → F) :
    (switchMatrix 1 1 1 α β f)ᵀ *ᵥ x = 0 ↔
      x = x (endpoint 1) • leftGenerator α β := by
  constructor
  · intro hx
    obtain ⟨he, hv, ht, hs, ha, hb, hc, hd⟩ := left_relations 1 1 α β f x hx
    have hz (i : Fin t) : x (auxiliary i 1)=0 := by
      rw [hb i, hc i, hd i]
      calc
        f i*(β i*(α i*x (stage i.succ))) =
            (α i*β i*f i)*x (stage i.succ) := by ring
        _ = 0 := by rw [hgood i, zero_mul]
    have hstage (i : Fin (t+1)) : x (stage i)=x (endpoint 1) := by
      induction i using Fin.reverseInduction with
      | last => simpa using ht
      | cast i ih => simpa [hs i, ha i, hz i] using ih
    ext v
    rcases v with e | s | ⟨i,j⟩
    · change x (endpoint e) = (x (endpoint 1) • leftGenerator α β) (endpoint e)
      fin_cases e <;> simp only [Pi.smul_apply, smul_eq_mul, leftGenerator_endpoint, mul_one]
      · exact hv.symm
      · rfl
    · change x (stage s) = (x (endpoint 1) • leftGenerator α β) (stage s)
      simpa using hstage s
    · change x (auxiliary i j) = (x (endpoint 1) • leftGenerator α β) (auxiliary i j)
      fin_cases j <;>
        simp [Pi.smul_apply, ha i, hc i, hd i, hz i, hstage,
          mul_comm, mul_left_comm, mul_assoc]
  · intro hx
    rw [hx, Matrix.mulVec_smul]
    suffices (switchMatrix 1 1 1 α β f)ᵀ *ᵥ leftGenerator α β = 0 by
      rw [this, smul_zero]
    ext v
    rcases v with e | s | ⟨i,j⟩
    · change ((switchMatrix 1 1 1 α β f)ᵀ *ᵥ leftGenerator α β) (endpoint e)=0
      fin_cases e <;> simp [CharTwo.add_self_eq_zero]
    · induction s using Fin.reverseInduction with
      | last => change ((switchMatrix 1 1 1 α β f)ᵀ *ᵥ leftGenerator α β) (stage (Fin.last t))=0
                simp [CharTwo.add_self_eq_zero]
      | cast i ih => change ((switchMatrix 1 1 1 α β f)ᵀ *ᵥ leftGenerator α β) (stage i.castSucc)=0
                     simp [CharTwo.add_self_eq_zero]
    · change ((switchMatrix 1 1 1 α β f)ᵀ *ᵥ leftGenerator α β) (auxiliary i j)=0
      fin_cases j <;> simp [CharTwo.add_self_eq_zero]
      have hh := hgood i
      simp only [mul_eq_zero] at hh
      tauto

 
set_option maxHeartbeats 4000000 in
theorem right_source_zero {t : ℕ} (l₁ l₂ : F) (α β f : Fin t → F)
    (x : Vertex t → F) (hx : switchMatrix 1 l₁ l₂ α β f *ᵥ x = 0)
    (hsource : x (endpoint 0)=0) : x=0 := by
  obtain ⟨he, _, h0, _, ha, hb, hc, hd⟩ := right_relations l₁ l₂ α β f x hx
  have hstage (i : Fin (t+1)) : x (stage i)=0 := by
    induction i using Fin.induction with
    | zero => simp [h0, hsource]
    | succ i ih => rw [right_stage_recurrence l₁ l₂ α β f x hx i, ih, mul_zero]
  ext v
  rcases v with e | s | ⟨i,j⟩
  · change x (endpoint e)=0
    fin_cases e
    · exact hsource
    · exact he.symm.trans hsource
  · exact hstage s
  · change x (auxiliary i j)=0
    fin_cases j <;> simp [ha i, hb i, hc i, hd i, hstage]

set_option maxHeartbeats 4000000 in
theorem stage_zero_propagates {t : ℕ} (l₁ l₂ : F) (α β f : Fin t → F)
    (x : Vertex t → F) (hx : switchMatrix 1 l₁ l₂ α β f *ᵥ x = 0)
    (i : Fin (t+1)) (hi : x (stage i)=0) :
    ∀ j : Fin (t+1), i ≤ j → x (stage j)=0 := by
  intro j
  induction j using Fin.induction with
  | zero => intro hij; have he : i=0 := le_antisymm hij (by simp)
            simpa only [he] using hi
  | succ j ih =>
      intro hij
      by_cases he : i=j.succ
      · simpa [he] using hi
      · have hij' : i ≤ j.castSucc := by
          have hn : i.val ≠ j.val+1 := by intro hn; apply he; apply Fin.ext; exact hn
          change i.val ≤ j.val+1 at hij
          change i.val ≤ j.val
          omega
        rw [right_stage_recurrence l₁ l₂ α β f x hx j, ih hij', mul_zero]

 
set_option maxHeartbeats 4000000 in
theorem right_bad_kernel {t : ℕ} (l₁ l₂ : F) (α β f : Fin t → F)
    (hbad : l₁*l₂=0 ∨ ∃ i, α i*β i*f i=1) :
    LinearMap.ker (Matrix.mulVecLin (switchMatrix 1 l₁ l₂ α β f)) = ⊥ := by
  apply LinearMap.ker_eq_bot.mpr
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  change switchMatrix 1 l₁ l₂ α β f *ᵥ x=0 at hx
  obtain ⟨he, hv, h0, _, _, _, _, _⟩ := right_relations l₁ l₂ α β f x hx
  apply right_source_zero l₁ l₂ α β f x hx
  rcases hbad with hl | ⟨i,hi⟩
  · rcases mul_eq_zero.mp hl with h1 | h2
    · have hz : x (stage 0)=0 := by simp [h0, h1]
      have ht := stage_zero_propagates l₁ l₂ α β f x hx 0 hz (Fin.last t) (by simp)
      simp [he, hv, ht]
    · simp [he, hv, h2]
  · have hz : x (stage i.succ)=0 := by
      rw [right_stage_recurrence l₁ l₂ α β f x hx i, hi,
        CharTwo.add_self_eq_zero, zero_mul]
    have ht := stage_zero_propagates l₁ l₂ α β f x hx i.succ hz (Fin.last t)
      (by change i.val+1 ≤ t; omega)
    simp [he, hv, ht]

set_option maxHeartbeats 4000000 in
theorem switch_isUnit_of_bad {t : ℕ} (l₁ l₂ : F) (α β f : Fin t → F)
    (hbad : l₁*l₂=0 ∨ ∃ i, α i*β i*f i=1) :
    IsUnit (switchMatrix 1 l₁ l₂ α β f) := by
  apply Matrix.mulVec_injective_iff_isUnit.mp
  exact LinearMap.ker_eq_bot.mp (right_bad_kernel l₁ l₂ α β f hbad)

set_option maxHeartbeats 4000000 in
private theorem f2_zero_one (a : F) : a=0 ∨ a=1 := by
  have ha := a.val_lt
  have hv : a.val=0 ∨ a.val=1 := by omega
  rcases hv with h | h
  · left; calc
      a = (a.val : F) := a.natCast_zmod_val.symm
      _ = 0 := by rw [h]; norm_num
  · right; calc
      a = (a.val : F) := a.natCast_zmod_val.symm
      _ = 1 := by rw [h]; norm_num

set_option maxHeartbeats 4000000 in
theorem factors_eq_one (l₁ l₂ : F) (h : l₁*l₂=1) : l₁=1 ∧ l₂=1 := by
  rcases f2_zero_one l₁ with rfl | rfl <;>
    rcases f2_zero_one l₂ with rfl | rfl <;> simp_all

set_option maxHeartbeats 4000000 in
theorem right_good_kernel_span {t : ℕ} (α β f : Fin t → F)
    (hgood : ∀ i, α i*β i*f i=0) :
    LinearMap.ker (Matrix.mulVecLin (switchMatrix 1 1 1 α β f)) =
      F ∙ rightGenerator α β := by
  ext x
  simp only [LinearMap.mem_ker, Matrix.coe_mulVecLin, Submodule.mem_span_singleton]
  constructor
  · intro hx
    exact ⟨x (endpoint 0), ((right_good_kernel_iff α β f hgood x).mp hx).symm⟩
  · rintro ⟨c,rfl⟩
    apply (right_good_kernel_iff α β f hgood _).mpr
    simp

set_option maxHeartbeats 4000000 in
theorem left_good_kernel_span {t : ℕ} (α β f : Fin t → F)
    (hgood : ∀ i, α i*β i*f i=0) :
    LinearMap.ker (Matrix.mulVecLin (switchMatrix 1 1 1 α β f)ᵀ) =
      F ∙ leftGenerator α β := by
  ext x
  simp only [LinearMap.mem_ker, Matrix.coe_mulVecLin, Submodule.mem_span_singleton]
  constructor
  · intro hx
    exact ⟨x (endpoint 1), ((left_good_kernel_iff α β f hgood x).mp hx).symm⟩
  · rintro ⟨c,rfl⟩
    apply (left_good_kernel_iff α β f hgood _).mpr
    simp

set_option maxHeartbeats 4000000 in
theorem left_bad_kernel {t : ℕ} (l₁ l₂ : F) (α β f : Fin t → F)
    (hbad : l₁*l₂=0 ∨ ∃ i, α i*β i*f i=1) :
    LinearMap.ker (Matrix.mulVecLin (switchMatrix 1 l₁ l₂ α β f)ᵀ) = ⊥ := by
  apply LinearMap.ker_eq_bot.mpr
  apply Matrix.mulVec_injective_iff_isUnit.mpr
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose]
  exact (Matrix.isUnit_iff_isUnit_det _).mp (switch_isUnit_of_bad l₁ l₂ α β f hbad)

set_option maxHeartbeats 4000000 in
def Conditions {P : Type*} {t : ℕ} (l₁ l₂ : F) (α β : Fin t → F)
    (f : P → Fin t → F) : Prop := l₁*l₂=1 ∧ ∀ p i, α i*β i*f p i=0

 
set_option maxHeartbeats 4000000 in
theorem conditions_iff_coordinate_vanishing {P : Type*} {t : ℕ}
    (l₁ l₂ : F) (α β : Fin t → F) (f : P → Fin t → F) :
    Conditions l₁ l₂ α β f ↔
      l₁*l₂=1 ∧ ∀ i, α i*β i=1 → ∀ p, f p i=0 := by
  constructor
  · rintro ⟨hl,hf⟩
    refine ⟨hl,?_⟩
    intro i hi p
    simpa only [hi,one_mul] using hf p i
  · rintro ⟨hl,hf⟩
    refine ⟨hl,?_⟩
    intro p i
    rcases f2_zero_one (α i*β i) with hi | hi
    · rw [hi,zero_mul]
    · rw [hf i hi p,mul_zero]

set_option maxHeartbeats 4000000 in
theorem exists_bad_member {P : Type*} [Nonempty P] {t : ℕ}
    (l₁ l₂ : F) (α β : Fin t → F) (f : P → Fin t → F)
    (h : ¬ Conditions l₁ l₂ α β f) :
    ∃ p, l₁*l₂=0 ∨ ∃ i, α i*β i*f p i=1 := by
  classical
  rcases not_and_or.mp h with hl | hf
  · refine ⟨Classical.choice inferInstance, Or.inl ?_⟩
    exact (f2_zero_one (l₁*l₂)).resolve_right hl
  · push Not at hf
    obtain ⟨p,i,hi⟩ := hf
    exact ⟨p,Or.inr ⟨i,(f2_zero_one (α i*β i*f p i)).resolve_left hi⟩⟩

 
set_option maxHeartbeats 4000000 in
theorem common_right_kernel {P : Type*} [Nonempty P] {t : ℕ}
    (l₁ l₂ : F) (α β : Fin t → F) (f : P → Fin t → F) :
    (⨅ p, LinearMap.ker (Matrix.mulVecLin (switchMatrix 1 l₁ l₂ α β (f p)))) =
      if Conditions l₁ l₂ α β f then F ∙ rightGenerator α β else ⊥ := by
  classical
  by_cases hg : Conditions l₁ l₂ α β f
  · obtain ⟨h1,h2⟩ := factors_eq_one l₁ l₂ hg.1
    rw [ite_eq_left hg, h1,h2]
    simp_rw [right_good_kernel_span α β _ (hg.2 _)]
    simp
  · rw [ite_eq_right hg]
    obtain ⟨p,hp⟩ := exists_bad_member l₁ l₂ α β f hg
    apply bot_unique
    exact (iInf_le _ p).trans (right_bad_kernel l₁ l₂ α β (f p) hp).le

 
set_option maxHeartbeats 4000000 in
theorem common_left_kernel {P : Type*} [Nonempty P] {t : ℕ}
    (l₁ l₂ : F) (α β : Fin t → F) (f : P → Fin t → F) :
    (⨅ p, LinearMap.ker (Matrix.mulVecLin (switchMatrix 1 l₁ l₂ α β (f p))ᵀ)) =
      if Conditions l₁ l₂ α β f then F ∙ leftGenerator α β else ⊥ := by
  classical
  by_cases hg : Conditions l₁ l₂ α β f
  · obtain ⟨h1,h2⟩ := factors_eq_one l₁ l₂ hg.1
    rw [ite_eq_left hg, h1,h2]
    simp_rw [left_good_kernel_span α β _ (hg.2 _)]
    simp
  · rw [ite_eq_right hg]
    obtain ⟨p,hp⟩ := exists_bad_member l₁ l₂ α β f hg
    apply bot_unique
    exact (iInf_le _ p).trans (left_bad_kernel l₁ l₂ α β (f p) hp).le

set_option maxHeartbeats 4000000 in
private theorem conditional_finrank {V : Type*} [AddCommGroup V] [Module F V]
    (U : Submodule F V) (c : Prop) (v : V) (hv : v ≠ 0)
    (hU : U = if c then F ∙ v else ⊥) :
    Module.finrank F U = if c then 1 else 0 := by
  classical
  by_cases hc : c
  · have hu : U=F ∙ v := by simpa only [ite_eq_left hc] using hU
    rw [hu, ite_eq_left hc]
    exact finrank_span_singleton hv
  · have hu : U=⊥ := by simpa only [ite_eq_right hc] using hU
    rw [hu, ite_eq_right hc]
    simp

set_option maxHeartbeats 4000000 in
theorem common_right_finrank {P : Type*} [Nonempty P] {t : ℕ}
    (l₁ l₂ : F) (α β : Fin t → F) (f : P → Fin t → F) :
    Module.finrank F
      ↥((⨅ p, LinearMap.ker (Matrix.mulVecLin (switchMatrix 1 l₁ l₂ α β (f p)))) :
        Submodule F (Vertex t → F)) =
      if Conditions l₁ l₂ α β f then 1 else 0 := by
  classical
  refine conditional_finrank _ (Conditions l₁ l₂ α β f) (rightGenerator α β) ?_
    (common_right_kernel l₁ l₂ α β f)
  intro h
  have := congrFun h (endpoint 0)
  simp at this

set_option maxHeartbeats 4000000 in
theorem common_left_finrank {P : Type*} [Nonempty P] {t : ℕ}
    (l₁ l₂ : F) (α β : Fin t → F) (f : P → Fin t → F) :
    Module.finrank F
      ↥((⨅ p, LinearMap.ker (Matrix.mulVecLin (switchMatrix 1 l₁ l₂ α β (f p))ᵀ)) :
        Submodule F (Vertex t → F)) =
      if Conditions l₁ l₂ α β f then 1 else 0 := by
  classical
  refine conditional_finrank _ (Conditions l₁ l₂ α β f) (leftGenerator α β) ?_
    (common_left_kernel l₁ l₂ α β f)
  intro h
  have := congrFun h (endpoint 1)
  simp at this

set_option maxHeartbeats 4000000 in
@[simp] theorem edge_add {t : ℕ} (r c : Vertex t) (a b : F) :
    edge r c (a+b)=edge r c a + edge r c b := by
  ext i j
  simp [edge, Matrix.vecMulVec_apply, Pi.single_apply]
  split_ifs <;> simp_all [add_mul]

set_option maxHeartbeats 4000000 in
@[simp] theorem edge_smul {t : ℕ} (r c : Vertex t) (a b : F) :
    edge r c (a*b)=a • edge r c b := by
  ext i j
  simp [edge, Matrix.vecMulVec_apply, Pi.single_apply, mul_assoc]

 
set_option maxHeartbeats 4000000 in
def switchLinear {Y : Type*} [AddCommGroup Y] [Module F Y] {t : ℕ}
    (ξ l₁ l₂ : Y →ₗ[F] F) (α β f : Fin t → Y →ₗ[F] F) :
    Y →ₗ[F] Matrix (Vertex t) (Vertex t) F where
  toFun y := switchMatrix (ξ y) (l₁ y) (l₂ y) (fun i => α i y)
    (fun i => β i y) (fun i => f i y)
  map_add' x y := by
    simp only [map_add, switchMatrix, add_smul, edge_add, Finset.sum_add_distrib]
    abel
  map_smul' a y := by
    simp only [map_smul, switchMatrix, smul_eq_mul, edge_smul, smul_smul,
      smul_add, Finset.smul_sum, RingHom.id_apply]

set_option maxHeartbeats 4000000 in
theorem switch_ambient_card (t : ℕ) : Fintype.card (Vertex t)=5*t+3 := by
  simp [Vertex, Fintype.card_sum, Fintype.card_prod]
  omega


end LeinsterCoordinates
