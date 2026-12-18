import Conjectures.Cuts.Refute2bbb76cc068fc3542aafd72e.AAWeylUniversal
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

open AlgebraicAnalysis AlgebraicAnalysis.Weyl AlgebraicAnalysis.Weyl.Universal

namespace DixmierTaskBridge

noncomputable section

abbrev I := Fin 2
abbrev Variables := I ⊕ I
abbrev Free := FreeAlgebra ℂ Variables

def boardRel (u v : Free) : Prop :=
  let X := fun i : I => (FreeAlgebra.ι ℂ (Sum.inl i) : Free)
  let Y := fun i : I => (FreeAlgebra.ι ℂ (Sum.inr i) : Free)
  ∃ i j : I, (u = X i * X j ∧ v = X j * X i) ∨
    (u = Y i * Y j ∧ v = Y j * Y i) ∨
    (u = X i * Y j ∧ v = if i = j then Y j * X i + 1 else Y j * X i)

abbrev Board := RingQuot boardRel

def boardGen (v : Variables) : Board :=
  RingQuot.mkAlgHom ℂ boardRel (FreeAlgebra.ι ℂ v)

theorem boardX_comm (i j : I) :
    boardGen (.inl i) * boardGen (.inl j) = boardGen (.inl j) * boardGen (.inl i) := by
  simpa only [boardGen, map_mul] using
    RingQuot.mkAlgHom_rel ℂ (s := boardRel) (show boardRel _ _ from ⟨i, j, Or.inl ⟨rfl, rfl⟩⟩)

theorem boardY_comm (i j : I) :
    boardGen (.inr i) * boardGen (.inr j) = boardGen (.inr j) * boardGen (.inr i) := by
  simpa only [boardGen, map_mul] using
    RingQuot.mkAlgHom_rel ℂ (s := boardRel) (show boardRel _ _ from ⟨i, j, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩)

theorem boardXY (i j : I) :
    boardGen (.inl i) * boardGen (.inr j) =
      (if i = j then boardGen (.inr j) * boardGen (.inl i) + 1
        else boardGen (.inr j) * boardGen (.inl i)) := by
  let X := fun a : I => (FreeAlgebra.ι ℂ (Sum.inl a) : Free)
  let Y := fun a : I => (FreeAlgebra.ι ℂ (Sum.inr a) : Free)
  have rel : boardRel (X i * Y j) (if i = j then Y j * X i + 1 else Y j * X i) :=
    ⟨i, j, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
  have h := RingQuot.mkAlgHom_rel ℂ rel
  by_cases hij : i = j
  · simpa only [hij, if_true, X, Y, map_add, map_mul, map_one, boardGen] using h
  · simpa only [hij, if_false, X, Y, map_mul, boardGen] using h

def sw : Variables → Variables
  | .inl i => .inr i
  | .inr i => .inl i

@[simp] theorem sw_sw (v : Variables) : sw (sw v) = v := by cases v <;> rfl

abbrev W := WeylAlg ℂ 2

def libGen (v : Variables) : W := generator ℂ 2 v

theorem libRel (i j : Variables) :
    libGen i * libGen j - libGen j * libGen i = algebraMap ℂ W (Matrix.J I ℂ i j) := by
  exact freeWeylGenerator_commutator (Matrix.J I ℂ) i j

theorem sameLeft (i j : I) :
    libGen (.inl i) * libGen (.inl j) = libGen (.inl j) * libGen (.inl i) := by
  apply sub_eq_zero.mp
  simpa only [Matrix.J, Matrix.fromBlocks_apply₁₁, Matrix.zero_apply, map_zero]
    using libRel (.inl i) (.inl j)

theorem sameRight (i j : I) :
    libGen (.inr i) * libGen (.inr j) = libGen (.inr j) * libGen (.inr i) := by
  apply sub_eq_zero.mp
  simpa only [Matrix.J, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, map_zero]
    using libRel (.inr i) (.inr j)

theorem libPX (i j : I) :
    libGen (.inr i) * libGen (.inl j) =
      if i = j then libGen (.inl j) * libGen (.inr i) + 1
        else libGen (.inl j) * libGen (.inr i) := by
  have h := libRel (.inr i) (.inl j)
  by_cases hij : i = j
  · simp [Matrix.J, hij] at h
    rw [if_pos hij]
    simpa only [hij, add_comm] using sub_eq_iff_eq_add.mp h
  · simp [Matrix.J, hij] at h
    rw [if_neg hij]
    exact sub_eq_zero.mp h

def boardToFree : Free →ₐ[ℂ] W := FreeAlgebra.lift ℂ (libGen ∘ sw)

theorem boardToFree_rel {u v : Free} (h : boardRel u v) :
    boardToFree u = boardToFree v := by
  rcases h with ⟨i,j,hX|hY|hXY⟩
  · rcases hX with ⟨rfl,rfl⟩
    simpa only [boardToFree, map_mul, FreeAlgebra.lift_ι_apply, Function.comp_apply, sw] using
      sameRight i j
  · rcases hY with ⟨rfl,rfl⟩
    simpa only [boardToFree, map_mul, FreeAlgebra.lift_ι_apply, Function.comp_apply, sw] using
      sameLeft i j
  · rcases hXY with ⟨rfl,rfl⟩
    by_cases hij : i = j
    · simpa only [boardToFree, map_add, map_mul, map_one, FreeAlgebra.lift_ι_apply,
        Function.comp_apply, sw, hij, if_true] using libPX i j
    · simpa only [boardToFree, map_mul, FreeAlgebra.lift_ι_apply, Function.comp_apply,
        sw, hij, if_false] using libPX i j

def boardTo : Board →ₐ[ℂ] W :=
  RingQuot.liftAlgHom ℂ ⟨boardToFree, fun _ _ => boardToFree_rel⟩

@[simp] theorem boardTo_gen (v : Variables) : boardTo (boardGen v) = libGen (sw v) := by
  simp [boardTo, boardGen, boardToFree]

theorem boardForm (i j : Variables) :
    ringCommutator (boardGen (sw i)) (boardGen (sw j)) =
      algebraMap ℂ Board (Matrix.J I ℂ i j) := by
  rcases i with i|i <;> rcases j with j|j
  · simp [sw, Matrix.J, boardY_comm i j]
  · by_cases hij : j = i
    · subst j
      have e : boardGen (.inl i) * boardGen (.inr i) =
          boardGen (.inr i) * boardGen (.inl i) + 1 := by simpa using boardXY i i
      simp [sw, Matrix.J, e]
    · simp [sw, Matrix.J, hij, Ne.symm hij, boardXY j i]
  · by_cases hij : i = j
    · subst j
      have e : boardGen (.inl i) * boardGen (.inr i) =
          boardGen (.inr i) * boardGen (.inl i) + 1 := by simpa using boardXY i i
      simp [sw, Matrix.J, e]
    · simp [sw, Matrix.J, hij, boardXY i j]
  · simp [sw, Matrix.J, boardX_comm i j]

def boardFrom : W →ₐ[ℂ] Board :=
  freeWeylLift (Matrix.J I ℂ) (boardGen ∘ sw) boardForm

@[simp] theorem boardFrom_gen (v : Variables) : boardFrom (libGen v) = boardGen (sw v) := by
  simp [boardFrom, libGen, generator]

theorem board_inv₁ : boardFrom.comp boardTo = AlgHom.id ℂ Board := by
  apply RingQuot.ringQuot_ext' ℂ
  apply FreeAlgebra.hom_ext
  funext v
  change boardFrom (boardTo (boardGen v)) = boardGen v
  simp

theorem board_inv₂ : boardTo.comp boardFrom = AlgHom.id ℂ W := by
  apply freeWeyl_algHom_ext (Matrix.J I ℂ)
  intro v
  change boardTo (boardFrom (libGen v)) = libGen v
  simp

def boardEquiv : Board ≃ₐ[ℂ] W :=
  AlgEquiv.ofAlgHom boardTo boardFrom board_inv₂ board_inv₁

theorem contradict_board
    (hw : ∃ F : W →ₐ[ℂ] W, Function.Injective F ∧ ¬ Function.Surjective F) :
    ¬ (by
      classical
      exact
        ∀ (K : Type) [Field K] [CharZero K],
        let I := Fin 2
        let F := FreeAlgebra K (I ⊕ I)
        let X := fun i : I => (FreeAlgebra.ι K (Sum.inl i) : F)
        let Y := fun i : I => (FreeAlgebra.ι K (Sum.inr i) : F)
        let W := RingQuot (fun u v : F => ∃ i j : I, (u = X i * X j ∧ v = X j * X i) ∨ (u = Y i * Y j ∧ v = Y j * Y i) ∨ (u = X i * Y j ∧ v = if i = j then Y j * X i + 1 else Y j * X i))
        ∀ f : W →ₐ[K] W, Function.Bijective f) := by
  intro h
  have hC := h ℂ
  change (∀ f : Board →ₐ[ℂ] Board, Function.Bijective f) at hC
  obtain ⟨f, _, hns⟩ := hw
  let e := boardEquiv
  let fb := (e.symm.toAlgHom.comp f).comp e.toAlgHom
  have hs := (hC fb).2
  apply hns
  intro y
  obtain ⟨x, hx⟩ := hs (e.symm y)
  refine ⟨e x, e.symm.injective ?_⟩
  exact hx

end

end DixmierTaskBridge
