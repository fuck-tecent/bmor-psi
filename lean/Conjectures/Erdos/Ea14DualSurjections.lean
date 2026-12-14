import Mathlib
namespace Ea14D
open CommGroup Function
variable {G H : Type} [CommGroup G] [CommGroup H]
private noncomputable def pre (f : G →* H) : (H →* Circleˣ) →* (G →* Circleˣ) where
  toFun χ := χ.comp f
  map_one' := rfl
  map_mul' _ _ := rfl

variable [Finite G] [Finite H]
private theorem dualBij : Bijective (pre (G := G) (H := H)) := by
  constructor
  · intro f g h
    apply MonoidHom.ext
    intro x
    apply (forall_apply_eq_apply_iff H (M := Circle)).mp
    intro χ
    exact DFunLike.congr_fun (DFunLike.congr_fun h χ) x
  · intro g
    let f := (monoidHomMonoidHomEquiv H Circle).toMonoidHom.comp
      ((pre g).comp (monoidHomMonoidHomEquiv G Circle).symm.toMonoidHom)
    refine ⟨f, MonoidHom.ext fun χ => MonoidHom.ext fun x => ?_⟩
    change χ (monoidHomMonoidHomEquiv H Circle
      (pre g ((monoidHomMonoidHomEquiv G Circle).symm x))) = g χ x
    rw [apply_monoidHomMonoidHomEquiv]
    rfl

omit [Finite G] in
private theorem test (f : G →* H) : Surjective f ↔ Injective (pre f) := by
  constructor
  · intro hf χ ψ e
    apply MonoidHom.ext
    intro y
    obtain ⟨x,rfl⟩ := hf y
    exact DFunLike.congr_fun e x
  · intro h y
    change y ∈ f.range
    apply (forall_monoidHom_apply_eq_one_iff Circle f.range y).mp
    intro χ hχ
    have he : pre f χ = pre f 1 := MonoidHom.ext fun x => hχ (f x) ⟨x,rfl⟩
    rw [h he]
    rfl

private theorem count (G H : Type) [CommGroup G] [CommGroup H] [Finite G] [Finite H] :
    Nat.card {f : G →* H // Surjective f} = Nat.card {f : H →* G // Injective f} := by
  let a := (monoidHom_mulEquiv_of_hasEnoughRootsOfUnity H Circle).some
  let b := (monoidHom_mulEquiv_of_hasEnoughRootsOfUnity G Circle).some
  let e : (G →* H) ≃ (H →* G) := (Equiv.ofBijective pre dualBij).trans
    (a.monoidHomCongrLeftEquiv.trans b.monoidHomCongrRightEquiv)
  refine Nat.card_congr (Equiv.subtypeEquiv e fun f => ?_)
  rw [test]
  change Injective (pre f) ↔ Injective (b ∘ pre f ∘ a.symm)
  constructor
  · exact fun h => b.injective.comp (h.comp a.symm.injective)
  · intro h x y hxy
    have he := h (a₁ := a x) (a₂ := a y) (by simp [hxy])
    exact a.injective he
end Ea14D

theorem Conjectures.Erdos.Ea14DualSurjections : (by
  classical
  exact
    ∀ (C : Type) [AddCommGroup C] [Finite C],
    ∀ (A : Type) [AddCommGroup A] [Finite A],
    Nat.card {f : C →+ A // Function.Surjective f} =
      Nat.card {f : A →+ C // Function.Injective f}) := by
  intro C _ _ A _ _
  refine Eq.trans ?_ ((Ea14D.count (Multiplicative C) (Multiplicative A)).trans ?_)
  · exact Nat.card_congr (Equiv.subtypeEquiv AddMonoidHom.toMultiplicative (fun _ => Iff.rfl))
  · exact Nat.card_congr (Equiv.subtypeEquiv AddMonoidHom.toMultiplicative.symm (fun _ => Iff.rfl))
