import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.Slots
import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.Enlarge


namespace FullMoment.Forms.Slots
open TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Action Dwork Finset FullMoment.Germ
open scoped Classical
noncomputable section

variable {L : Type}

def front : Option (Five L) ≃ Fin 6 ⊕ L where
  toFun
    | none => Sum.inl 3
    | some none => Sum.inl 2
    | some (some none) => Sum.inl 0
    | some (some (some none)) => Sum.inl 1
    | some (some (some (some none))) => Sum.inl 4
    | some (some (some (some (some none)))) => Sum.inl 5
    | some (some (some (some (some (some i))))) => Sum.inr i
  invFun
    | Sum.inl 0 => some (some none)
    | Sum.inl 1 => some (some (some none))
    | Sum.inl 2 => some none
    | Sum.inl 3 => none
    | Sum.inl 4 => some (some (some (some none)))
    | Sum.inl 5 => some (some (some (some (some none))))
    | Sum.inr i => some (some (some (some (some (some i)))))
  left_inv z := by
    match z with
    | none | some none | some (some none) | some (some (some none)) |
      some (some (some (some none))) | some (some (some (some (some none)))) |
      some (some (some (some (some (some _))))) => rfl
  right_inv z := by
    rcases z with i|i
    · fin_cases i <;> rfl
    · rfl

def standalone : Slots (Fin 6) Empty := front.trans (Equiv.sumEmpty _ _)

lemma standalone_loc : loc standalone = id := by
  funext i
  fin_cases i <;> rfl

lemma standalone_masks : Masks standalone sixMask ∅ := by
  constructor <;> simp [standalone_loc,sixMask]

lemma standalone_rest : rest standalone = {0,1} := by
  ext i
  fin_cases i <;> simp [rest,afterV,afterY,afterZ,standalone_loc]

def attach (n : ℕ) : (Fin 6 ⊕ Option (ChainBlock n)) ≃ Option (ChainBlock (n+1)) where
  toFun
    | Sum.inl t => some (0,t)
    | Sum.inr none => none
    | Sum.inr (some (i,t)) => some (i.succ,t)
  invFun
    | none => Sum.inr none
    | some (i,t) => Fin.cases (Sum.inl t) (fun j => Sum.inr (some (j,t))) i
  left_inv z := by
    rcases z with t|(_|⟨i,t⟩)
    · rfl
    · rfl
    · simp
  right_inv z := by
    rcases z with _|⟨i,t⟩
    · rfl
    cases i using Fin.cases with
    | zero => rfl
    | succ i => simp

def first (n : ℕ) : Slots (Option (ChainBlock (n+1))) (Option (ChainBlock n)) :=
  front.trans (attach n)

lemma first_loc (n : ℕ) : loc (first n) = blockLoc 0 := by
  funext i
  fin_cases i <;> rfl

lemma first_masks (n : ℕ) : Masks (first n) (chainPlusMask (n+1)) {none} := by
  constructor <;> simp [first_loc,blockLoc,chainPlusMask,chainBodyMask,sixMask]

def noIndex : Unit ≃ Index Empty where
  toFun _ := 0
  invFun _ := ()
  left_inv _ := rfl
  right_inv _ := Subsingleton.elim _ _

lemma noIndex_total (x : Unit) : total (noIndex x) = Affine.noDeg x := by
  simp [total,Affine.noDeg]

end
end FullMoment.Forms.Slots
