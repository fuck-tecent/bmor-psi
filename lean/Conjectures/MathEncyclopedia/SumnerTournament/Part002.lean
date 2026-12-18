import Conjectures.MathEncyclopedia.SumnerTournament.Part001

section
open Finset
namespace SumnerCut
variable {W V : Type*}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
structure CopyOn (D : W → W → Prop) (R : V → V → Prop) (S : Finset W) (f : W → V) : Prop where
  inj : Set.InjOn f ↑S
  arcs : ∀ ⦃x y⦄, x ∈ S → y ∈ S → D x y → R (f x) (f y)

variable {D : W → W → Prop} {R : V → V → Prop} {S P : Finset W} {f : W → V}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem CopyOn.restrict (a : CopyOn D R S f) (sub : P ⊆ S) : CopyOn D R P f :=
  ⟨a.inj.mono sub,fun _ _ i j => a.arcs (sub i) (sub j)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem CopyOn.size [DecidableEq V] (a : CopyOn D R S f) :
    (S.image f).card = S.card := card_image_iff.mpr a.inj

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem CopyOn.reverse (a : CopyOn D R S f) : CopyOn (flip D) (flip R) S f :=
  ⟨a.inj,fun _ _ i j => a.arcs j i⟩

end SumnerCut
end
