import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.MNodes
-- MNodesLU (agent L6, l6_merge.py; staging): the U node check engine Pilot.NodesLU (stG / cwG / chkG), text of
-- U1_NOTES section 2.1 unchanged (Init only, on NodesU / NodesL of MEngine and MNodes).

namespace Pilot

noncomputable section

namespace NodesLU

open NodesU NodesL

/-- the direct start state of the class slice xs at window lane gb (window base Wb0 + gb): order 1 from the
    order-1 records srcs1 (nW = 0, n1 lanes from base a0), order k = 2 .. 7 from the extract fields srcs[k-2]
    with cs[k-2] + gb lanes below the group window, from base bss[k-2] -/
def stG (TW w nW a0 n1 beta : Nat) (t : Tab) (cs bss : List Nat) (srcs1 : List (Nat × Nat × Nat))
    (srcs : List (List (Nat × Nat × Nat))) (gb : Nat) (xs : List Nat) : Nat :=
  st0L beta t xs
    [n1, cs.getD 0 0 + gb, cs.getD 1 0 + gb, cs.getD 2 0 + gb, cs.getD 3 0 + gb, cs.getD 4 0 + gb,
      cs.getD 5 0 + gb]
    [a0, bss.getD 0 0, bss.getD 1 0, bss.getD 2 0, bss.getD 3 0, bss.getD 4 0, bss.getD 5 0]
    [foldsOf TW w 0 srcs1,
      foldsAt TW w nW (cs.getD 0 0) gb (srcs.getD 0 []), foldsAt TW w nW (cs.getD 1 0) gb (srcs.getD 1 []),
      foldsAt TW w nW (cs.getD 2 0) gb (srcs.getD 2 []), foldsAt TW w nW (cs.getD 3 0) gb (srcs.getD 3 []),
      foldsAt TW w nW (cs.getD 4 0) gb (srcs.getD 4 []), foldsAt TW w nW (cs.getD 5 0) gb (srcs.getD 5 [])]

/-- the class windows of the slice xs in the group window at lane gb (orders 2 .. 7) -/
def cwG (TW w h dd beta nW : Nat) (t : Tab) (srcs : List (List (Nat × Nat × Nat))) (gb : Nat)
    (xs : List Nat) : Nat :=
  classSlice h dd beta t xs (compWins TW w h nW gb (srcs.getD 0 [])) (compWins TW w h nW gb (srcs.getD 1 []))
    (compWins TW w h nW gb (srcs.getD 2 [])) (compWins TW w h nW gb (srcs.getD 3 []))
    (compWins TW w h nW gb (srcs.getD 4 [])) (compWins TW w h nW gb (srcs.getD 5 []))

/-- one U node check: group window at lane gb, class slice xs, threshold words tlW / thW -/
def chkG (TW w h dd beta nW Wb0 a0 n1 : Nat) (t : Tab) (cs bss : List Nat) (srcs1 : List (Nat × Nat × Nat))
    (srcs : List (List (Nat × Nat × Nat))) (gb : Nat) (xs : List Nat) (tlW thW : Nat) : Bool :=
  checkGroup h (Wb0 + gb) (stG TW w nW a0 n1 beta t cs bss srcs1 srcs gb xs)
    (cwG TW w h dd beta nW t srcs gb xs) tlW thW

end NodesLU

end

end Pilot
