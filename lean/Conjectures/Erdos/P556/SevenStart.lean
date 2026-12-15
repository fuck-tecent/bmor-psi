import Conjectures.Erdos.P556.GraphBridge
import Conjectures.Erdos.P556.OddFamilies
import Conjectures.Erdos.P556.OddProfile
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FinCases
-- Adapted from vinnor, proof-ledger, 76eb2acc (MIT). Reorganized for 4.36. See P556.

-- SevenStart
section
namespace Erdos556.Seven
abbrev I := Fin 10
abbrev Edge := I → I → Bool

def ordered (e : Edge) (a b : I) := if a.val ≤ b.val then e a b else e b a
def Avoid (e : Edge) : Prop :=
  ∀ (a b c d f g h : I) (r : Bool), [a,b,c,d,f,g,h].Nodup →
    ordered e a b = r → ordered e b c = r → ordered e c d = r → ordered e d f = r →
    ordered e f g = r → ordered e g h = r → ordered e h a = r → False
def ban (row : Fin 5 → Bool) (k : Bool) : Prop :=
  ∀ (a b c : Fin 5), [a,b,c].Nodup → row a = k → row b = k → row c = k → False
def row (e : Edge) (x : I) (a : Fin 5) := e (Fin.castAdd 5 a) x
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem splitEdge (b k : Bool) (yes : b = k → False)
    (no : b = (!k) → False) : False := by
  cases b <;> cases k <;> first | exact yes rfl | exact no rfl

end Erdos556.Seven
end
