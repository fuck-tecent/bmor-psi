import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.LeinsterPairedModule
import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.LeinsterExtension

namespace SelectionLeinster

variable {S γ : Type*} [Fintype S] [Fintype γ]
    (d l : S → ℕ)

abbrev FamilyModule := ∀ s, PairedModule (Fin (d s)) (Fin (l s))
abbrev FamilyGroup := ∀ s, Matrix.SpecialLinearGroup (Fin (d s)) (ZMod 2)

def familyAction : FamilyGroup d →* (FamilyModule d l ≃ₗ[ZMod 2] FamilyModule d l) where
  toFun g := LinearEquiv.piCongrRight fun s => pairedLinearEquiv (g s)
  map_one' := by
    apply LinearEquiv.ext
    intro v
    funext s
    have h := (pairedAction (ι := Fin (d s)) (κ := Fin (l s))).map_one
    exact congrArg (fun e => e (v s)) h
  map_mul' g h := by
    apply LinearEquiv.ext
    intro v
    funext s
    have heq := (pairedAction (ι := Fin (d s)) (κ := Fin (l s))).map_mul (g s) (h s)
    exact congrArg (fun e => e (v s)) heq

def familyBilinear (M : ∀ s, γ → Matrix (Fin (l s)) (Fin (l s)) (ZMod 2)) :
    FamilyModule d l →ₗ[ZMod 2] FamilyModule d l →ₗ[ZMod 2] (γ → ZMod 2) :=
  LinearMap.mk₂ (ZMod 2)
    (fun v w => ∑ s, pairedBilinear (M s) (v s) (w s))
    (by intro v v' w; simp [map_add, Finset.sum_add_distrib])
    (by intro c v w; simp [map_smul, Finset.smul_sum])
    (by intro v w w'; simp [map_add, Finset.sum_add_distrib])
    (by intro c v w; simp [map_smul, Finset.smul_sum])

lemma familyBilinear_invariant
    (M : ∀ s, γ → Matrix (Fin (l s)) (Fin (l s)) (ZMod 2))
    (g : FamilyGroup d) (v w : FamilyModule d l) :
    familyBilinear d l M (familyAction d l g v) (familyAction d l g w) =
      familyBilinear d l M v w := by
  simp [familyBilinear, familyAction, LinearEquiv.piCongrRight_apply,
    pairedBilinear_invariant]

abbrev familyConstruction
    (M : ∀ s, γ → Matrix (Fin (l s)) (Fin (l s)) (ZMod 2)) :=
  CentralExtension.construction (familyBilinear d l M) (familyAction d l)
    (familyBilinear_invariant d l M)

theorem familyConstruction_card
    (M : ∀ s, γ → Matrix (Fin (l s)) (Fin (l s)) (ZMod 2)) :
    Nat.card (familyConstruction d l M) =
      Nat.card (FamilyModule d l) * Nat.card (γ → ZMod 2) * Nat.card (FamilyGroup d) := by
  classical
  letI (s : S) : Finite (Module.Dual (ZMod 2) (Fin (d s) → ZMod 2)) :=
    Finite.of_injective (fun f => (f : (Fin (d s) → ZMod 2) → ZMod 2)) DFunLike.coe_injective
  letI : Fintype (FamilyGroup d) := Fintype.ofFinite _
  letI : Fintype (FamilyModule d l) := Fintype.ofFinite _
  exact CentralExtension.construction_card _ _ _

end SelectionLeinster
