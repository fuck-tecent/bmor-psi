import Conjectures.Goldbach.Anon13Eventual.ApCDefs
import Conjectures.Goldbach.Anon13Eventual.ApCondDefs

namespace AP.Q

def same (p q : CP) : Cond :=
  andC (atom (madd p.1 (mneg q.1)) 0) (atom (madd p.2 (mneg q.2)) 0)
def unitC (p : CP) : Cond := atom (madd (norm2 p) (mc (-1))) 0
def lessC (p : CP) (r : MP) : Cond := atom (madd (mmul r r) (mneg (norm2 p))) 1
def nonneg (p : CP) : Cond := notC (atom p.1 (-1))
def posC (r : MP) : Cond := atom r 1
def injC (k : ℕ) (v : Vec) : Cond :=
  allC ((List.range k).map fun i => allC ((List.range i).map fun j =>
    notC (same (getC v i) (getC v j))))

def prodV (k : ℕ) (ve : Vec × List ℕ) : CP :=
  cprod ((List.range k).map fun i => cpow (getC ve.1 i) (ve.2.getD i 0))
def wordsN (k M : ℕ) : List (List ℕ) :=
  Nat.rec (motive := fun _ => List (List ℕ)) [[]]
    (fun _ r => (List.range (M+1)).flatMap fun i => r.map (List.cons i)) k
end AP.Q
