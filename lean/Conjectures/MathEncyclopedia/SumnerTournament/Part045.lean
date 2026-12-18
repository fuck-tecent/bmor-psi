import Conjectures.MathEncyclopedia.SumnerTournament.Part044

section
open Finset SimpleGraph
open scoped Classical
open Finset SimpleGraph
open scoped Classical
open Finset SimpleGraph
open scoped Classical

open Finset SimpleGraph
open scoped Classical
open Finset SimpleGraph
open scoped Classical
open Finset SimpleGraph
open scoped Classical

open Finset SimpleGraph
open scoped Classical
open Finset SimpleGraph
open scoped Classical
open Finset SimpleGraph
open scoped Classical
open Finset SimpleGraph
open scoped Classical
namespace SumnerCut.Mixed
variable {W V : Type} [Fintype W] [DecidableEq W] [DecidableEq V]
  {T : SimpleGraph W} {B : W → W → Finset W} {N : ℕ}
  {D : W → W → Prop} {R : V → V → Prop} {U A H : Finset V}
  {o u v w : W} {I F E C S X Z : Finset W} {p q e k s m : ℕ} {f : W → V}

omit [DecidableEq W] [Fintype W] [DecidableEq V] in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem winsArc [DecidableRel R] (t : Tournament R U) (sub : A ⊆ U) :
    ∀ x ∈ A, ∀ y ∈ A, x ≠ y →
      (y ∈ wins R U x ∧ x ∉ wins R U y) ∨ (x ∈ wins R U y ∧ y ∉ wins R U x) := by
  intro x i y j n
  have a := t.arc (sub i) (sub j) n
  simp only [wins,mem_filter,sub i,sub j,true_and,a]
  tauto

end SumnerCut.Mixed
end
