import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.LeinsterFamilyClassify
import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.LeinsterPairedCount

namespace SelectionLeinster

variable {S γ : Type*} [Fintype S] [DecidableEq S] [Fintype γ]
    (d l : S → ℕ)

abbrev StableFamilySubmodules :=
  {W : Submodule (ZMod 2) (FamilyModule d l) //
    ∀ g : FamilyGroup d, ∀ v ∈ W, familyAction d l g v ∈ W}

def familyComponent (W : Submodule (ZMod 2) (FamilyModule d l)) (s : S) :=
  W.comap (LinearMap.single (ZMod 2)
    (fun s => PairedModule (Fin (d s)) (Fin (l s))) s)

lemma familyAction_general_single (g : FamilyGroup d) (s : S)
    (v : PairedModule (Fin (d s)) (Fin (l s))) :
    familyAction d l g (Pi.single s v) = Pi.single s (pairedLinearEquiv (g s) v) := by
  funext t
  by_cases ht : t = s
  · subst t
    simp [familyAction,LinearEquiv.piCongrRight_apply]
  · change pairedLinearEquiv (g t) ((Pi.single s v : FamilyModule d l) t) =
      (Pi.single s (pairedLinearEquiv (g s) v) : FamilyModule d l) t
    simp only [Pi.single_eq_of_ne ht,map_zero]

lemma family_stable_single_mem (hd : ∀ s, 3 ≤ d s)
    (W : StableFamilySubmodules d l) (v : FamilyModule d l) (hv : v ∈ W.1) (s : S) :
    Pi.single s (v s) ∈ W.1 := by
  apply familyAction_noFixed d l hd W.1 W.2 (Pi.single s (v s))
  intro g
  have he : familyAction d l g (Pi.single s (v s)) - Pi.single s (v s) =
      familyAction d l (Pi.mulSingle s (g s)) v - v := by
    rw [familyAction_general_single,familyAction_difference_single]
    funext t
    by_cases ht : t = s
    · subst t; simp
    · simp [Pi.single_eq_of_ne ht]
  rw [he]
  exact W.1.sub_mem (W.2 _ _ hv) hv

lemma familyComponent_stable (W : StableFamilySubmodules d l) (s : S) :
    ∀ g : Matrix.SpecialLinearGroup (Fin (d s)) (ZMod 2),
      ∀ v ∈ familyComponent d l W.1 s, pairedLinearEquiv g v ∈ familyComponent d l W.1 s := by
  intro g v hv
  change Pi.single s (pairedLinearEquiv g v) ∈ W.1
  rw [← familyAction_single]
  exact W.2 _ _ hv

def familyPiSubmodule
    (W : ∀ s, StablePairedSubmodules (ι := Fin (d s)) (κ := Fin (l s))) :
    StableFamilySubmodules d l := by
  refine ⟨Submodule.pi Set.univ (fun s => (W s).1),?_⟩
  intro g v hv
  intro s _
  exact (W s).2 (g s) (v s) (hv s (Set.mem_univ s))

def familyPiSubmoduleEquiv
    (W : ∀ s, StablePairedSubmodules (ι := Fin (d s)) (κ := Fin (l s))) :
    (familyPiSubmodule d l W).1 ≃ (∀ s, (W s).1) where
  toFun v s := ⟨v.1 s,v.2 s (Set.mem_univ s)⟩
  invFun v := ⟨fun s => (v s).1,fun s _ => (v s).2⟩
  left_inv v := rfl
  right_inv v := rfl

theorem card_familyPiSubmodule
    (W : ∀ s, StablePairedSubmodules (ι := Fin (d s)) (κ := Fin (l s))) :
    Nat.card (familyPiSubmodule d l W).1 = ∏ s, Nat.card (W s).1 := by
  rw [Nat.card_congr (familyPiSubmoduleEquiv d l W),Nat.card_pi]

def familyStableEquiv (hd : ∀ s, 3 ≤ d s) :
    StableFamilySubmodules d l ≃
      (∀ s, StablePairedSubmodules (ι := Fin (d s)) (κ := Fin (l s))) where
  toFun W s := ⟨familyComponent d l W.1 s,familyComponent_stable d l W s⟩
  invFun := familyPiSubmodule d l
  left_inv W := by
    apply Subtype.ext
    ext v
    constructor
    · intro hv
      have hs : ∀ s, Pi.single s (v s) ∈ W.1 := fun s => hv s (Set.mem_univ s)
      have he : (∑ s, Pi.single s (v s)) = v := by funext t; simp [Finset.sum_apply]
      rw [← he]
      exact W.1.sum_mem (fun s _ => hs s)
    · intro hv s _
      exact family_stable_single_mem d l hd W v hv s
  right_inv W := by
    funext s
    apply Subtype.ext
    ext v
    constructor
    · intro hv
      have h := hv s (Set.mem_univ s)
      simpa using h
    · intro hv t _
      by_cases ht : t = s
      · subst t; simpa using hv
      · change (Pi.single s v : FamilyModule d l) t ∈ (W t).1
        simpa only [Pi.single_eq_of_ne ht] using (W t).1.zero_mem

variable (M : ∀ s, γ → Matrix (Fin (l s)) (Fin (l s)) (ZMod 2))
    (Z : Submodule (ZMod 2) (γ → ZMod 2))

abbrev FamilyPairedWithin := ∀ s,
  {W : StablePairedSubmodules (ι := Fin (d s)) (κ := Fin (l s)) //
    W.1 ≤ pairedSubmodule (commonRightKernel (M s) Z) (commonLeftKernel (M s) Z)}

def familyRadicalComponents (W : FamilyRadicalStable d l M Z) :
    FamilyPairedWithin d l M Z := by
  intro s
  let Ws := familyComponent d l W.1 s
  refine ⟨⟨Ws,familyComponent_stable d l ⟨W.1,W.2.1⟩ s⟩,?_⟩
  intro v hv
  have h : ∀ w, familyBilinear d l M (familySingle d l s v) w -
      familyBilinear d l M w (familySingle d l s v) ∈ Z := by
    intro w
    exact Z.sub_mem (W.2.2 _ hv w).1 (W.2.2 _ hv w).2
  have hc := (family_commutator_radical_eq_common_kernels d l M Z _).mp h s
  simpa [familySingle] using hc

def familyComponentsRadical (W : FamilyPairedWithin d l M Z) :
    FamilyRadicalStable d l M Z := by
  let Wf := familyPiSubmodule d l (fun s => (W s).1)
  refine ⟨Wf.1,Wf.2,?_⟩
  intro v hv w
  have hs : ∀ s, v s ∈ pairedSubmodule (commonRightKernel (M s) Z) (commonLeftKernel (M s) Z) := by
    intro s
    exact (W s).2 (hv s (Set.mem_univ s))
  have hc := (family_commutator_radical_eq_common_kernels d l M Z v).mpr hs
  have hb := (family_commutator_radical_iff d l M Z v).mp hc
  exact ⟨hb.1 w,hb.2 w⟩

def familyRadicalEquiv (hd : ∀ s, 3 ≤ d s) :
    FamilyRadicalStable d l M Z ≃ FamilyPairedWithin d l M Z where
  toFun := familyRadicalComponents d l M Z
  invFun := familyComponentsRadical d l M Z
  left_inv W := by
    apply Subtype.ext
    have h := (familyStableEquiv d l hd).left_inv (⟨W.1,W.2.1⟩ : StableFamilySubmodules d l)
    have he := congrArg (fun A : StableFamilySubmodules d l => A.1) h
    dsimp only [familyComponentsRadical,familyRadicalComponents]
    exact he
  right_inv W := by
    funext s
    apply Subtype.ext
    have h := congrFun ((familyStableEquiv d l hd).right_inv (fun s => (W s).1)) s
    exact h

noncomputable def familyMultiplicityEquiv (hd : ∀ s, 3 ≤ d s) :
    FamilyRadicalStable d l M Z ≃
      (∀ s, {R : Submodule (ZMod 2) (Fin (l s) → ZMod 2) // R ≤ commonRightKernel (M s) Z} ×
        {R : Submodule (ZMod 2) (Fin (l s) → ZMod 2) // R ≤ commonLeftKernel (M s) Z}) := by
  apply Equiv.trans (familyRadicalEquiv d l M Z hd)
  apply Equiv.piCongrRight
  intro s
  letI : Nontrivial (Fin (d s)) :=
    ⟨⟨⟨0,by have := hd s; omega⟩,⟨1,by have := hd s; omega⟩,
      by intro h; have := congrArg Fin.val h; simp at this⟩⟩
  exact stablePairedUnderEquiv ⟨0,by have := hd s; omega⟩ (by simpa using hd s) _ _

noncomputable def familyNormalMultiplicityEquiv (hd : ∀ s, 3 ≤ d s)
    (hM : ∀ s, Function.Injective (matrixCombination (M s))) (hZ : Z ≠ ⊤) :
    FamilyNormalAt d l M Z ≃
      (∀ s, {R : Submodule (ZMod 2) (Fin (l s) → ZMod 2) // R ≤ commonRightKernel (M s) Z} ×
        {R : Submodule (ZMod 2) (Fin (l s) → ZMod 2) // R ≤ commonLeftKernel (M s) Z}) :=
  (familyNormalAtEquiv d l M hd hM Z hZ).trans (familyMultiplicityEquiv d l M Z hd)

end SelectionLeinster
