import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

namespace Ea14Weight

variable {G H : Type} [CommGroup G] [CommGroup H]

private noncomputable def pull (f : G →* H) : (H →* Circleˣ) →* (G →* Circleˣ) where
  toFun χ := χ.comp f
  map_one' := rfl
  map_mul' _ _ := rfl

variable [Finite H]

private theorem pull_iff (f : G →* H) :
    Function.Surjective f ↔ Function.Injective (pull f) := by
  constructor
  · intro hs χ ψ he
    apply MonoidHom.ext
    intro y
    obtain ⟨x, rfl⟩ := hs y
    exact DFunLike.congr_fun he x
  · intro hi y
    change y ∈ f.range
    apply (CommGroup.forall_monoidHom_apply_eq_one_iff Circle f.range y).mp
    intro χ hχ
    have h : pull f χ = pull f 1 := MonoidHom.ext fun x => hχ _ ⟨x, rfl⟩
    exact DFunLike.congr_fun (hi h) y

private noncomputable def pullEquiv (G H : Type) [CommGroup G] [CommGroup H] [Finite G] [Finite H] :
    (G →* H) ≃ ((H →* Circleˣ) →* (G →* Circleˣ)) where
  toFun := pull
  invFun F := (CommGroup.monoidHomMonoidHomEquiv H Circle).toMonoidHom.comp
    ((pull F).comp (CommGroup.monoidHomMonoidHomEquiv G Circle).symm.toMonoidHom)
  left_inv f := by
    apply MonoidHom.ext
    intro x
    apply (CommGroup.forall_apply_eq_apply_iff H (M := Circle)).mp
    intro χ
    rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      CommGroup.apply_monoidHomMonoidHomEquiv]
    rfl
  right_inv F := by
    apply MonoidHom.ext
    intro χ
    apply MonoidHom.ext
    intro x
    change χ (CommGroup.monoidHomMonoidHomEquiv H Circle _) = _
    rw [CommGroup.apply_monoidHomMonoidHomEquiv]
    rfl

private theorem countMul (G H : Type) [CommGroup G] [CommGroup H] [Finite G] [Finite H] :
    Nat.card {f : G →* H // Function.Surjective f} =
    Nat.card {f : H →* G // Function.Injective f} := by
  classical
  let e := (CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity H Circle).some
  let d := (CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity G Circle).some
  let E : ((H →* Circleˣ) →* (G →* Circleˣ)) ≃ (H →* G) :=
    e.monoidHomCongrLeft.toEquiv.trans d.monoidHomCongrRight.toEquiv
  apply Nat.card_congr
  refine ((pullEquiv G H).trans E).subtypeEquiv ?_
  intro f
  rw [pull_iff]
  change Function.Injective (pull f) ↔ Function.Injective (d ∘ pull f ∘ e.symm)
  rw [d.injective.of_comp_iff]
  constructor
  · exact fun hi => hi.comp e.symm.injective
  · intro hi x y he
    apply e.injective
    apply hi
    simpa using he

private theorem countAdd (C : Type) [AddCommGroup C] [Finite C]
    (A : Type) [AddCommGroup A] [Finite A] :
    Nat.card {f : C →+ A // Function.Surjective f} =
    Nat.card {f : A →+ C // Function.Injective f} := by
  refine Eq.trans ?_ ((countMul (Multiplicative C) (Multiplicative A)).trans ?_)
  · exact Nat.card_congr (AddMonoidHom.toMultiplicative.subtypeEquiv fun _ => Iff.rfl)
  · symm
    exact Nat.card_congr (AddMonoidHom.toMultiplicative.subtypeEquiv fun _ => Iff.rfl)
end Ea14Weight

private theorem ea14_inj_card (C : Type) [AddCommGroup C] [Finite C]
    (A : Type) [AddCommGroup A] [Finite A] :
    Nat.card {f : A →+ C // Function.Injective f} =
      Nat.card (A ≃+ A) * Nat.card {B : AddSubgroup C // Nonempty (B ≃+ A)} := by
  classical
  let Copies := {B : AddSubgroup C // Nonempty (B ≃+ A)}
  let e (B : Copies) : A ≃+ B.val := B.property.some.symm
  let F : (A ≃+ A) × Copies → {f : A →+ C // Function.Injective f} :=
    fun ⟨a,B⟩ => ⟨B.val.subtype.comp (a.trans (e B)).toAddMonoidHom,
      B.val.subtype_injective.comp (a.trans (e B)).injective⟩
  have im (a : A ≃+ A) (B : Copies) : (F (a,B)).val.range = B.val := by
    change (B.val.subtype.comp (a.trans (e B)).toAddMonoidHom).range = B.val
    rw [AddMonoidHom.range_comp, AddMonoidHom.range_eq_top.mpr (a.trans (e B)).surjective,
      ← AddMonoidHom.range_eq_map, AddSubgroup.range_subtype]
  rw [← Nat.card_prod]
  symm
  refine Nat.card_congr (Equiv.ofBijective F ⟨?_,?_⟩)
  · rintro ⟨a,B⟩ ⟨b,D⟩ h
    have hB : B = D := Subtype.ext ((im a B).symm.trans (h ▸ im b D))
    subst D
    refine Prod.ext ?_ rfl
    apply AddEquiv.ext
    intro x
    apply (e B).injective
    apply B.val.subtype_injective
    exact congrArg (fun f : {f : A →+ C // Function.Injective f} => f.val x) h
  · rintro ⟨f,hf⟩
    let g : A ≃+ f.range := AddMonoidHom.ofInjective hf
    let B : Copies := ⟨f.range, ⟨g.symm⟩⟩
    refine ⟨(g.trans (e B).symm,B), Subtype.ext ?_⟩
    apply AddMonoidHom.ext
    intro x
    change B.val.subtype (e B ((e B).symm (g x))) = f x
    rw [(e B).apply_symm_apply]
    rfl

theorem Conjectures.Erdos.Ea14CopyWeight : (by
  classical
  exact
    ∀ (C : Type) [AddCommGroup C] [Finite C],
    ∀ (A : Type) [AddCommGroup A] [Finite A],
    Nat.card {f : C →+ A // Function.Surjective f} =
      Nat.card (A ≃+ A) * Nat.card {B : AddSubgroup C // Nonempty (B ≃+ A)}) := by
  intro C _ _ A _ _
  exact (Ea14Weight.countAdd C A).trans (ea14_inj_card C A)
