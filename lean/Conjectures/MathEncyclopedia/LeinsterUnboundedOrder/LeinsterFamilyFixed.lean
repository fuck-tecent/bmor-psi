import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.LeinsterFamily
import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.LeinsterSemidirectNormal

namespace SelectionLeinster

variable {S : Type*} [Fintype S] [DecidableEq S] (d l : S → ℕ)

lemma familyAction_single (s : S) (g : Matrix.SpecialLinearGroup (Fin (d s)) (ZMod 2))
    (v : PairedModule (Fin (d s)) (Fin (l s))) :
    familyAction d l (Pi.mulSingle s g) (Pi.single s v) =
      Pi.single s (pairedLinearEquiv g v) := by
  funext t
  by_cases ht : t = s
  · subst t
    simp [familyAction, LinearEquiv.piCongrRight_apply]
  · simp [familyAction, LinearEquiv.piCongrRight_apply, Pi.mulSingle_eq_of_ne ht,
      Pi.single_eq_of_ne ht, pairedLinearEquiv]

lemma familyAction_difference_single (s : S)
    (g : Matrix.SpecialLinearGroup (Fin (d s)) (ZMod 2)) (v : FamilyModule d l) :
    familyAction d l (Pi.mulSingle s g) v - v =
      Pi.single s (pairedLinearEquiv g (v s) - v s) := by
  funext t
  by_cases ht : t = s
  · subst t
    simp [familyAction, LinearEquiv.piCongrRight_apply]
  · have he : (Pi.mulSingle s g : FamilyGroup d) t = 1 := by simp [Pi.mulSingle_eq_of_ne ht]
    have hz : (Pi.single s (pairedLinearEquiv g (v s) - v s) : FamilyModule d l) t = 0 := Pi.single_eq_of_ne ht _
    change pairedLinearEquiv ((Pi.mulSingle s g : FamilyGroup d) t) (v t) - v t = _
    rw [he, hz]
    change pairedAction (ι := Fin (d t)) (κ := Fin (l t)) 1 (v t) - v t = 0
    rw [map_one]
    simp

theorem familyAction_noFixed (hd : ∀ s, 3 ≤ d s) :
    NoFixedSubquotients (familyAction d l) := by
  intro W hW v hv
  have hs : ∀ s, Pi.single s (v s) ∈ W := by
    intro s
    letI : Nontrivial (Fin (d s)) :=
      ⟨⟨⟨0,by have := hd s; omega⟩,⟨1,by have := hd s; omega⟩,
        by intro h; have := congrArg Fin.val h; simp at this⟩⟩
    let Ws := W.comap (LinearMap.single (ZMod 2) (fun s =>
      PairedModule (Fin (d s)) (Fin (l s))) s)
    have hWs : ∀ g : Matrix.SpecialLinearGroup (Fin (d s)) (ZMod 2),
        ∀ x ∈ Ws, pairedLinearEquiv g x ∈ Ws := by
      intro g x hx
      change Pi.single s (pairedLinearEquiv g x) ∈ W
      rw [← familyAction_single]
      exact hW _ _ hx
    apply paired_no_fixed_quotient (W := Ws) ⟨0,by have := hd s; omega⟩
      (by simpa using hd s) hWs (v s)
    intro g
    change Pi.single s (pairedLinearEquiv g (v s) - v s) ∈ W
    rw [← familyAction_difference_single]
    exact hv _
  have he : (∑ s, Pi.single s (v s)) = v := by
    funext t
    simp [Finset.sum_apply, Pi.single_apply]
  rw [← he]
  exact W.sum_mem (fun s _ => hs s)

end SelectionLeinster
