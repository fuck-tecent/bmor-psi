import Mathlib.Data.Int.Basic
import Conjectures.Cuts.Refute2bbb76cc068fc3542aafd72e.Witness

-- Adapted from Daniil Kiselev, A proper self-embedding of the second Weyl algebra, DOI 10.5281/zenodo.24897505, CC BY 4.0.

namespace RankTwo

abbrev Key := Nat × Nat × Nat × Nat
inductive NF where
  | empty
  | node (left : NF) (key : Key) (coeff : Int) (right : NF)

instance : EmptyCollection NF := ⟨.empty⟩

def branchIndex (k : Key) : UInt64 :=
  if k.1 ≤ 5 && k.2.1 ≤ 4 && k.2.2.1 ≤ 1 && k.2.2.2 ≤ 1 then
    (37*k.1 + 97*k.2.1 + 271*k.2.2.1 + 607*k.2.2.2).toUInt64
  else hash k

def bump (out : NF) (k : Key) (c : Int) : NF :=
  if c = 0 then out else
  match out with
  | .empty => .node .empty k c .empty
  | .node l a v r =>
    if k = a then .node l a (v+c) r
    else if branchIndex k < branchIndex a then .node (bump l k c) a v r
    else .node l a v (bump r k c)

def NF.foldl (tree : NF) (f : NF → Key → Int → NF) (init : NF) : NF :=
  match tree with
  | .empty => init
  | .node l k c r =>
    let v := l.foldl f init
    r.foldl f (if c = 0 then v else f v k c)

def NF.isEmpty : NF → Bool
  | .empty => true
  | .node l _ c r => c == 0 && l.isEmpty && r.isEmpty

def oneNF : NF := bump ∅ (0,0,0,0) 1

def addScaled (a : Int) (v out : NF) : NF :=
  v.foldl (fun acc k c => bump acc k (a*c)) out

def coeffMul (p : Terms) (v : NF) (out : NF := ∅) : NF :=
  p.foldl (fun acc (i,j,c) =>
    v.foldl (fun acc (u,w,k,l) a => bump acc (u+i,w+j,k,l) (a*c)) acc) out

def momentum (isX : Bool) (v : NF) : NF :=
  v.foldl (fun acc (i,j,k,l) a =>
    if isX then
      bump (bump acc (i,j,k+1,l) a) (i-1,j,k,l) (a*(i : Int))
    else
      bump (bump acc (i,j,k,l+1) a) (i,j-1,k,l) (a*(j : Int))) ∅

def beta (v : NF) : NF :=
  coeffMul [(2,0,3)] (momentum true v)
    (coeffMul [(0,0,2),(1,1,-6)] (momentum false v) (coeffMul [(0,2,-9)] v))

def twiceD0 (v : NF) : NF :=
  coeffMul [(0,0,1),(1,1,3)] (momentum true v)
    (coeffMul [(0,2,-6)] (momentum false v))

def betaPoly : List Terms → NF → NF → NF
  | [], _, acc => acc
  | [p], v, acc => coeffMul p v acc
  | p :: q :: ps, v, acc => betaPoly (q :: ps) (beta v) (coeffMul p v acc)

def R (v : NF) : NF := coeffMul [(1,0,2),(2,1,-3)] v
def S (v : NF) : NF := betaPoly opS v ∅
def T (v : NF) : NF := betaPoly opT v ∅
def D (v : NF) : NF := addScaled (denL / 2) (twiceD0 v) (betaPoly opL v ∅)

def checkComm (a b : NF → NF) (expected : Int) : Bool :=
  let result := addScaled (-1) (b (a oneNF)) (a (b oneNF))
  (addScaled (-expected) oneNF result).isEmpty


end RankTwo
