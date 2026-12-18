import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.SelectorInput
import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.LeinsterSuffix
import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.LeinsterWeightAggregation

namespace SelectionLeinster

open BigOperators LeinsterSelector

variable {k b I T U : ℕ}

abbrev ZForm (k b I T U : ℕ) := (ZMod 2 × Input k b I T U) →ₗ[ZMod 2] ZMod 2

def headForm : ZForm k b I T U :=
  LinearMap.fst (ZMod 2) (ZMod 2) (Input k b I T U)

def zForm (i : Coord k b I T U) : ZForm k b I T U :=
  (LinearMap.proj i).comp (LinearMap.snd (ZMod 2) (ZMod 2) (Input k b I T U))

@[simp] theorem headForm_pair (ξ : ZMod 2) (z : Input k b I T U) :
    headForm (ξ,z)=ξ := rfl

@[simp] theorem zForm_pair (i : Coord k b I T U) (ξ : ZMod 2) (z : Input k b I T U) :
    zForm i (ξ,z)=z i := rfl

def gammaForm (η : Fin 2) : ZForm k b I T U :=
  ((1 + ((η:ℕ):ZMod 2)) • headForm) + zForm gammaCoord

def scalarForm (s : Fin I) : ZForm k b I T U :=
  headForm + ∑ i ∈ Finset.univ.filter (fun i : Fin (I+1) => (s:ℕ)<(i:ℕ)), zForm (vCoord i)

def blockFullForm (a : Fin k) : ZForm k b I T U :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin (k+1) => (a:ℕ)<(i:ℕ)), zForm (pCoord i)

def blockTailForm (c : Fin b) : ZForm k b I T U :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin b => c<j), zForm (qCoord j)

def blockSelectorCoordinate (a : Fin k) (i : Fin (2*b)) : Fin k × Fin b :=
  (a,(finProdFinEquiv.symm i).2)

def blockFormsLeft (a : Fin k) (i : Fin (2*b)) : ZForm k b I T U :=
  if (finProdFinEquiv.symm i).1 = 0 then blockFullForm a else zForm (pCoord a.castSucc)

def blockFormsRight (i : Fin (2*b)) : ZForm k b I T U :=
  if (finProdFinEquiv.symm i).1 = 0 then headForm else blockTailForm (finProdFinEquiv.symm i).2

theorem gammaForm_one (η : Fin 2) (z : Input k b I T U) :
    gammaForm η (1,z) = if gamma z = ((η:ℕ):ZMod 2) then 1 else 0 := by
  simpa [gammaForm,gamma,add_comm,add_left_comm,add_assoc] using
    (gammaGate (gamma z) ((η:ℕ):ZMod 2))

private theorem sum_basis_filter {n : ℕ} (a : Fin n) (P : Fin n → Prop) [DecidablePred P] :
    (∑ j ∈ Finset.univ.filter P, basis a j) = if P a then 1 else 0 := by
  simp [basis,Pi.single_apply]

theorem scalarForm_zero_iff (s : Fin I) (i : Fin (I+1))
    (z : Input k b I T U) (hv : v z=basis i) :
    scalarForm s (1,z)=0 ↔ (s:ℕ)<(i:ℕ) := by
  simp only [scalarForm,LinearMap.add_apply,headForm_pair,LinearMap.sum_apply,zForm_pair]
  change 1 + (∑ j ∈ Finset.univ.filter (fun j : Fin (I+1) => (s:ℕ)<(j:ℕ)), v z j)=0 ↔ _
  rw [hv,sum_basis_filter]
  split_ifs with h <;> simp [h,show (1+1:ZMod 2)=0 by decide]

theorem blockForms_active (a : Fin k) (α : Fin (k+1)) (δ : Fin b)
    (z : Input k b I T U) (hp : p z = basis α) (hq : q z = basis δ)
    (p₀ : Fin 2) (c : Fin b) :
    blockFormsLeft a (finProdFinEquiv (p₀,c)) (1,z) *
      blockFormsRight (finProdFinEquiv (p₀,c)) (1,z)=1 ↔
      if p₀=0 then (a:ℕ)<(α:ℕ) else (a:ℕ)=(α:ℕ) ∧ c<δ := by
  unfold blockFormsLeft blockFormsRight
  rw [Equiv.symm_apply_apply]
  by_cases h : p₀=0
  · simp only [h,ite_true,headForm_pair,mul_one,blockFullForm,LinearMap.sum_apply,zForm_pair]
    change (∑ i ∈ Finset.univ.filter (fun i : Fin (k+1) => (a:ℕ)<(i:ℕ)), p z i)=1 ↔ _
    rw [hp,sum_basis_filter]
    split_ifs with h <;> simp [h,show (1+1:ZMod 2)=0 by decide]
  · simp only [h,ite_false,blockTailForm,LinearMap.sum_apply,zForm_pair]
    change p z a.castSucc *
      (∑ j ∈ Finset.univ.filter (fun j : Fin b => c<j), q z j)=1 ↔ _
    rw [hp,hq,sum_basis_filter]
    have he : a.castSucc=α ↔ (a:ℕ)=(α:ℕ) := Fin.ext_iff
    simp only [basis,Pi.single_apply]
    by_cases ha : a.castSucc=α <;> by_cases hδ : c<δ <;> simp [ha,hδ,← he]

theorem blockForms_condition_iff (a : Fin k) (α : Fin (k+1)) (δ : Fin b)
    (z : Input k b I T U) (hp : p z=basis α) (hq : q z=basis δ)
    (hab : (α:ℕ)*b+(δ:ℕ)≤k*b) (hb : 0 < b)
    (L : NonemptyAffineSubspaces (V := Blocks k b)) :
    (∀ i : Fin (2*b), blockFormsLeft a i (1,z)*blockFormsRight i (1,z)=1 →
      ∀ f ∈ L.1, f (blockSelectorCoordinate a i)=0) ↔
    BlockVanishes (cutDigitEquiv k b hb ⟨(α,δ),hab⟩) L a := by
  let j := cutDigitEquiv k b hb ⟨(α,δ),hab⟩
  have hj : k*b-(j:ℕ)=(α:ℕ)*b+(δ:ℕ) := Nat.sub_sub_self hab
  unfold BlockVanishes
  change _ ↔ ∀ c : Fin b, (a:ℕ)*b+(c:ℕ)<k*b-(j:ℕ) → ∀ f ∈ L.1, f (a,c)=0
  rw [hj]
  constructor
  · intro h c hc f hf
    rw [lexicographic_cut c.isLt δ.isLt] at hc
    cases hc with
    | inl hc =>
      have hh := h (finProdFinEquiv ((0:Fin 2),c))
        ((blockForms_active a α δ z hp hq 0 c).2 (by simpa using hc)) f hf
      simpa [blockSelectorCoordinate] using hh
    | inr hc =>
      have hh := h (finProdFinEquiv ((1:Fin 2),c))
        ((blockForms_active a α δ z hp hq 1 c).2 (by simpa using hc)) f hf
      simpa [blockSelectorCoordinate] using hh
  · intro h i hi f hf
    obtain ⟨⟨r,c⟩,rfl⟩ := finProdFinEquiv.surjective i
    have ha := (blockForms_active a α δ z hp hq r c).1 hi
    have hc : (a:ℕ)*b+(c:ℕ)<(α:ℕ)*b+(δ:ℕ) := by
      rw [lexicographic_cut c.isLt δ.isLt]
      by_cases hr : r=0
      · exact Or.inl (by simpa [hr] using ha)
      · exact Or.inr (by simpa [hr] using ha)
    simpa [blockSelectorCoordinate] using h c hc f hf

theorem scalar_weight_product (I : ℕ)
    (i : Fin (I+1)) (R : ℚ) :
    (∏ s : Fin I, if (s:ℕ)<(i:ℕ) then R else 1) = R^(i:ℕ) := by
  rw [← Finset.prod_filter,Finset.prod_const,Fin.card_filter_val_lt,
    min_eq_right (show (i:ℕ)≤I by omega)]

end SelectionLeinster
