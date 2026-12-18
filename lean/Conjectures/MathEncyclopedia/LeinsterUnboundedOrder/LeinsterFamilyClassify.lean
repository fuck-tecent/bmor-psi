import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.LeinsterFamilyNormal

namespace SelectionLeinster

variable {S γ : Type*} [Fintype S] [DecidableEq S] [Fintype γ]
    (d l : S → ℕ)
    (M : ∀ s, γ → Matrix (Fin (l s)) (Fin (l s)) (ZMod 2))

abbrev familyCentral (N : Subgroup (familyConstruction d l M)) :=
  CentralExtension.normalCentral (familyBilinear d l M) (familyAction d l)
    (familyBilinear_invariant d l M) N

lemma family_normal_beta (hd : ∀ s, 3 ≤ d s)
    (hM : ∀ s, Function.Injective (matrixCombination (M s)))
    (N : Subgroup (familyConstruction d l M)) [N.Normal]
    (hZ : familyCentral d l M N ≠ ⊤) :
    ∀ x ∈ N, ∀ w : FamilyModule d l,
      familyBilinear d l M x.left.vector w ∈ familyCentral d l M N ∧
      familyBilinear d l M w x.left.vector ∈ familyCentral d l M N := by
  intro x hx w
  have hr := family_normal_right_eq_one d l M hd hM N hZ x hx
  have h := (family_commutator_radical_iff d l M (familyCentral d l M N) x.left.vector).mp
    (normal_construction_radical (familyBilinear d l M) (familyAction d l)
      (familyBilinear_invariant d l M) N x hx hr)
  exact ⟨h.1 w,h.2 w⟩

abbrev FamilyNormalAt (Z : Submodule (ZMod 2) (γ → ZMod 2)) :=
  {N : Subgroup (familyConstruction d l M) // N.Normal ∧ familyCentral d l M N = Z}

instance familyNormalAt_normal (Z : Submodule (ZMod 2) (γ → ZMod 2))
    (N : FamilyNormalAt d l M Z) : N.1.Normal := N.2.1

abbrev FamilyRadicalStable (Z : Submodule (ZMod 2) (γ → ZMod 2)) :=
  {W : Submodule (ZMod 2) (FamilyModule d l) //
    (∀ g : FamilyGroup d, ∀ v ∈ W, familyAction d l g v ∈ W) ∧
    ∀ v ∈ W, ∀ w : FamilyModule d l,
      familyBilinear d l M v w ∈ Z ∧ familyBilinear d l M w v ∈ Z}

lemma familyCentral_split {Z : Submodule (ZMod 2) (γ → ZMod 2)}
    (W : FamilyRadicalStable d l M Z) :
    familyCentral d l M
      (CentralExtension.splitSubgroup (familyBilinear d l M) (familyAction d l)
        (familyBilinear_invariant d l M) W.1 Z (by intro v hv w; exact (W.2.2 v hv w).1)) = Z := by
  ext z
  change (CentralExtension.centralLift (familyBilinear d l M) (familyAction d l)
      (familyBilinear_invariant d l M) z).right = 1 ∧
      (CentralExtension.centralLift (familyBilinear d l M) (familyAction d l)
        (familyBilinear_invariant d l M) z).left.vector ∈ W.1 ∧
      (CentralExtension.centralLift (familyBilinear d l M) (familyAction d l)
        (familyBilinear_invariant d l M) z).left.central ∈ Z ↔ z ∈ Z
  simp

def familyRadicalToNormal (Z : Submodule (ZMod 2) (γ → ZMod 2))
    (W : FamilyRadicalStable d l M Z) : FamilyNormalAt d l M Z :=
  ⟨CentralExtension.splitSubgroup (familyBilinear d l M) (familyAction d l)
    (familyBilinear_invariant d l M) W.1 Z (by intro v hv w; exact (W.2.2 v hv w).1),
    CentralExtension.splitSubgroup_normal _ _ _ _ _
      (by intro v hv w; exact (W.2.2 v hv w).1)
      (by intro v hv w; exact (W.2.2 v hv w).2) W.2.1,
    familyCentral_split d l M W⟩

def familyNormalToRadical (hd : ∀ s, 3 ≤ d s)
    (hM : ∀ s, Function.Injective (matrixCombination (M s)))
    (Z : Submodule (ZMod 2) (γ → ZMod 2)) (hZ : Z ≠ ⊤)
    (N : FamilyNormalAt d l M Z) : FamilyRadicalStable d l M Z := by
  have hNZ : familyCentral d l M N.1 ≠ ⊤ := by rwa [N.2.2]
  have hb : ∀ x ∈ N.1, ∀ w, familyBilinear d l M x.left.vector w ∈ familyCentral d l M N.1 :=
    fun x hx w => (family_normal_beta d l M hd hM N.1 hNZ x hx w).1
  let W := CentralExtension.normalPure (familyBilinear d l M) (familyAction d l)
    (familyBilinear_invariant d l M) N.1 hb
  refine ⟨W,CentralExtension.normalPure_stable _ _ _ _ _,?_⟩
  intro v hv w
  have h := family_normal_beta d l M hd hM N.1 hNZ
    (CentralExtension.pure (familyBilinear d l M) (familyAction d l)
      (familyBilinear_invariant d l M) v) hv w
  simpa only [CentralExtension.pure_vector,N.2.2] using h

def familyNormalAtEquiv (hd : ∀ s, 3 ≤ d s)
    (hM : ∀ s, Function.Injective (matrixCombination (M s)))
    (Z : Submodule (ZMod 2) (γ → ZMod 2)) (hZ : Z ≠ ⊤) :
    FamilyNormalAt d l M Z ≃ FamilyRadicalStable d l M Z where
  toFun := familyNormalToRadical d l M hd hM Z hZ
  invFun := familyRadicalToNormal d l M Z
  left_inv N := by
    apply Subtype.ext
    ext x
    have hNZ : familyCentral d l M N.1 ≠ ⊤ := by rwa [N.2.2]
    have h := CentralExtension.normal_extension_classification
      (familyBilinear d l M) (familyAction d l) (familyBilinear_invariant d l M) N.1
      (fun x hx w => (family_normal_beta d l M hd hM N.1 hNZ x hx w).1)
      (familyAction_noFixed d l hd)
      (family_normal_right_eq_one d l M hd hM N.1 hNZ) x
    dsimp only [familyNormalToRadical]
    change (x.right = 1 ∧ x.left.vector ∈ _ ∧ x.left.central ∈ Z) ↔ x ∈ N.1
    simpa only [N.2.2] using h.symm
  right_inv W := by
    apply Subtype.ext
    ext v
    dsimp only [familyNormalToRadical,familyRadicalToNormal,CentralExtension.normalPure]
    change CentralExtension.pure (familyBilinear d l M) (familyAction d l)
      (familyBilinear_invariant d l M) v ∈
      CentralExtension.splitSubgroup (familyBilinear d l M) (familyAction d l)
        (familyBilinear_invariant d l M) W.1 Z
          (by intro v hv w; exact (W.2.2 v hv w).1) ↔ v ∈ W.1
    change (CentralExtension.pure _ _ _ v).right = 1 ∧
      (CentralExtension.pure _ _ _ v).left.vector ∈ W.1 ∧
      (CentralExtension.pure _ _ _ v).left.central ∈ Z ↔ v ∈ W.1
    simp only [CentralExtension.pure_right,CentralExtension.pure_vector,
      CentralExtension.pure_central,Submodule.zero_mem,true_and,and_true]

end SelectionLeinster
