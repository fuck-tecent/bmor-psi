import Conjectures.Erdos.P556.SevenBipFinish
import Conjectures.Erdos.P556.SevenBook
import Conjectures.Erdos.P556.SevenExtremalTerminal
import Conjectures.Erdos.P556.SevenPair
-- Adapted from vinnor, proof-ledger, 76eb2acc (MIT). Reorganized for 4.36. See P556.

-- SevenComplete
section
namespace Erdos556.SevenAlt
open Finset SimpleGraph

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem six_split {α : Type} [Fintype α] {G : SimpleGraph α} [DecidableRel G.Adj]
    (small : Fintype.card α ≤ 25) (deg : SixMin G) (seven : ¬ Ring G 7) : Split G := by
  have no : ¬ Nonempty (Quad G) := fun ⟨q⟩ => seven (Quad.seven_of_quad small deg q)
  have cap := fun u v => no_three_book small deg seven no (a:=u) (b:=v)
  apply dense_split small _ seven deg
  intro tri
  exact no_two_book small deg seven no cap (Zone.diamond_of_triangle small deg seven tri)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem allEdges {α : Type} [Fintype α] [DecidableEq α] (G : SimpleGraph α)
    [DecidableRel G.Adj] : Levels.edges G univ = #G.edgeFinset := by
  have eq : (∑ x, Six.d G univ x) = ∑ x, G.degree x := by
    apply sum_congr rfl
    intro x _
    rw [← card_neighborFinset_eq_degree]
    unfold Six.d Six.N
    congr 1
    ext y
    simp
  rw [Levels.hand, sum_degrees_eq_twice_card_edges] at eq
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem twelve_split {α : Type} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj]
    (size : Fintype.card α = 12) (dense : 35 ≤ #G.edgeFinset)
    (seven : ¬ Ring G 7) : Split G := by
  have avoid : ¬Levels.Occurs G univ 7 := by
    rintro ⟨f,fi,_,e⟩
    exact seven ⟨f,fi,e⟩
  obtain ⟨side,h⟩ := SevenExtremal.terminal G (S:=univ) (by rw [card_univ,size]) (by rw [allEdges]; exact dense) avoid
  exact ⟨side,fun x y => h x (mem_univ _) y (mem_univ _)⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem ramsey_seven : RamseyCycle 7 25 := by
  intro c
  by_contra avoid
  obtain ⟨r,U,d,b,m,n,t,seven,cases⟩ := Peel.residual c avoid
  apply Peel.not_bip avoid d b m n t
  rcases cases with bip | ⟨_,size,high⟩ | ⟨_,_,deg,_⟩
  · exact bip
  · exact twelve_split (Peel.coreGraph c r U) ((Fintype.card_coe U).trans size) high seven
  have small : Fintype.card ↥U ≤ 25 := by
    rw [Fintype.card_coe]
    exact (card_le_univ U).trans (by simp)
  exact six_split small deg seven

end Erdos556.SevenAlt
end
