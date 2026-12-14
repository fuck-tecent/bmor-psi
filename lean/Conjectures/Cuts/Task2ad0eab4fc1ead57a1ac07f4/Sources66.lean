import Mathlib.Init

section
namespace Goldbach.SmallCompositeAP.EndpointArithmetic

abbrev scale : Nat := 1461501637330902918203684832716283019655932542976
def one : Nat × Nat := (scale, scale)
def unit (lo : Nat) : Nat × Nat := (lo, lo+1)
def mul (p r : Nat × Nat) : Nat × Nat :=
  (p.1*r.1/scale, (p.2*r.2+scale-1)/scale)

def descend (s : Nat) : Nat → Nat → Nat × Nat
  | 0,_ => one
  | k+1,j =>
    if j=0 then one else
    let p := descend s k (j/2)
    let sq := mul p p
    if Nat.mod j 2=0 then sq else mul sq (unit s)

def bindValue {α : Type} (n : Nat) (f : Nat → α) : α :=
  match n with
  | 0 => f 0
  | k+1 => f (k+1)

def edgeProduct {α : Type} (a b : Nat × Nat) (next : Nat × Nat → α) :=
  bindValue ((a.1*b.1) >>> 160) fun l =>
    bindValue ((a.2*b.2+scale-1) >>> 160) fun h => next (l,h)

def encodeEdges (x y : Nat) :=
  if x < 2^43 ∧ y < 2^43 then x+2^43*y+1 else 0

def lowerEdgePoint (a : Nat × Nat) := max (10^11) ((a.1+scale-1) >>> 160)
def upperEdgePoint (a : Nat × Nat) := min (10^12+1) ((a.2+scale-1) >>> 160)

def firstUpper : Nat → Nat × Nat → Nat
  | 0,a => upperEdgePoint a
  | d+1,a => edgeProduct a a fun even => firstUpper d even

def edgePoints (s d : Nat) : Nat × Nat → Nat → Nat :=
  Nat.rec (motive:=fun _ => Nat × Nat → Nat → Nat)
    (fun a after => upperEdgePoint a + (encodeEdges (lowerEdgePoint a) after <<< 43))
    (fun k previous a after =>
    edgeProduct a a fun even =>
    edgeProduct even (unit s) fun odd =>
    bindValue (previous odd after) fun right =>
      previous even (right &&& 8796093022207) + ((right >>> 43) <<< (43+96*(1<<<k)))) d

def page (s d j : Nat) :=
  edgePoints s (d+2) (descend s 25 j) (firstUpper (d+2) (descend s 25 (j+1))) >>> 43

def savedNatural (n : Nat) (value : {v : Nat // v=n} := by
    refine ⟨?number,?agreement⟩
    case agreement => conv => rhs; whnf) : {v : Nat // v=n} := value

end Goldbach.SmallCompositeAP.EndpointArithmetic

namespace Goldbach.SmallCompositeAP.EndpointArithmetic

def edgeRound (v : Nat) := Nat.shiftRight (Nat.add v 1461501637330902918203684832716283019655932542975) 160

theorem edgeRound_eq (v : Nat) : edgeRound v = (v+scale-1) >>> 160 := by
  unfold edgeRound
  rw [Nat.add_sub_assoc (show 1 ≤ scale by decide)]
  rfl

def fastEncode (x z : Nat) :=
  if x < 8796093022208 then
    if z < 8796093022208 then Nat.succ (Nat.add x (Nat.shiftLeft z 43)) else 0 else 0

theorem fastEncode_eq (x z : Nat) : fastEncode x z = encodeEdges x z := by
  have sh : z <<< 43 = 8796093022208*z := by
    rw [Nat.shiftLeft_eq, Nat.mul_comm z]
  change (if x < 8796093022208 then if z < 8796093022208 then _ else 0 else 0) =
    (if x < 8796093022208 ∧ z < 8796093022208 then x+8796093022208*z+1 else 0)
  by_cases hx : x < 8796093022208 <;> by_cases hz : z < 8796093022208 <;> simp [hx,hz,sh]

def edgeCell (l h z : Nat) :=
  upperEdgePoint (l,h) + (fastEncode (lowerEdgePoint (l,h)) z <<< 43)

theorem edgeCell_eq (l h z : Nat) : edgeCell l h z =
    upperEdgePoint (l,h) + (encodeEdges (lowerEdgePoint (l,h)) z <<< 43) := by
  exact congrArg (fun v : Nat => upperEdgePoint (l,h) + (v <<< 43)) (fastEncode_eq (lowerEdgePoint (l,h)) z)

def standardJoin (s k l h after : Nat) (previous : Nat → Nat → Nat → Nat) : Nat :=
  bindValue ((l*l) >>> 160) fun el =>
      bindValue ((h*h+scale-1) >>> 160) fun eh =>
      bindValue ((el*s) >>> 160) fun ol =>
      bindValue ((eh*(s+1)+scale-1) >>> 160) fun oh =>
      bindValue (previous ol oh after) fun right =>
        previous el eh (right &&& 8796093022207) + ((right >>> 43) <<< (43+96*(1<<<k)))

def primitiveJoin (s k l h after : Nat) (previous : Nat → Nat → Nat → Nat) : Nat :=
  bindValue (Nat.shiftRight (Nat.mul l l) 160) fun el =>
      bindValue (edgeRound (Nat.mul h h)) fun eh =>
      bindValue (Nat.shiftRight (Nat.mul el s) 160) fun ol =>
      bindValue (edgeRound (Nat.mul eh (Nat.succ s))) fun oh =>
      bindValue (previous ol oh after) fun right =>
        Nat.add (previous el eh (Nat.land right 8796093022207)) (Nat.shiftLeft (Nat.shiftRight right 43) (Nat.add 43 (Nat.shiftLeft 96 k)))

theorem primitiveJoin_eq (s k l h w : Nat) (f : Nat → Nat → Nat → Nat) :
    primitiveJoin s k l h w f = standardJoin s k l h w f := by
  have sh : Nat.shiftLeft 96 k = 96*(1<<<k) := by
    change 96 <<< k = 96*(1<<<k)
    simp only [Nat.shiftLeft_eq,Nat.one_mul]
  unfold primitiveJoin standardJoin
  simp only [edgeRound_eq,sh]
  rfl

def pointTree (s d : Nat) : Nat → Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat)
    (fun l h after => edgeCell l h after)
    (fun k previous l h after => primitiveJoin s k l h after previous) d

theorem pointTree_eq (s d l h z : Nat) : pointTree s d l h z = edgePoints s d (l,h) z := by
  induction d generalizing l h z with
  | zero => exact edgeCell_eq l h z
  | succ d ih =>
    change primitiveJoin s d l h z (pointTree s d) = _
    rw [primitiveJoin_eq]
    exact congrArg (standardJoin s d l h z) (show pointTree s d = (fun x y w => edgePoints s d (x,y) w) by
      funext x y w
      exact ih x y w)

def primitivePage (s d j : Nat) : Nat :=
  let a := descend s 25 j
  pointTree s (d+2) a.1 a.2 (firstUpper (d+2) (descend s 25 (j+1))) >>> 43

theorem primitivePage_eq (s d j : Nat) : primitivePage s d j = page s d j := by
  simp only [primitivePage, page, pointTree_eq]

def verifiedPage (s d j : Nat) (v : {x : Nat // x = primitivePage s d j}) :
    {x : Nat // x = page s d j} := ⟨v.val, v.property.trans (primitivePage_eq s d j)⟩

end Goldbach.SmallCompositeAP.EndpointArithmetic
end
