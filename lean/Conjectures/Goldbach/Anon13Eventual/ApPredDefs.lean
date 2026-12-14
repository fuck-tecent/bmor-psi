import Conjectures.Goldbach.Anon13Eventual.ApQuantDefs
import Conjectures.Goldbach.Anon13Eventual.ApModel

namespace AP.Q

def allN (k : ℕ) (f : ℕ → Cond) : Cond := allC ((List.range k).map f)
def anyN (k : ℕ) (f : ℕ → Cond) : Cond := anyC ((List.range k).map f)
def testLE (a b : ℕ) : Cond := if a ≤ b then topC else botC

def relC (km : ℕ × ℕ) (wu : Vec × Vec) : Cond :=
  allC ((wordsN km.1 km.2).map fun r =>
    allC ((wordsN km.1 km.2).map fun s =>
      orC (notC (same (prodV km.1 (wu.1,r)) (prodV km.1 (wu.1,s))))
        (same (prodV km.1 (wu.2,r)) (prodV km.1 (wu.2,s)))))
def passC (km : ℕ × ℕ) (aw : Vec × Vec) : Cond :=
  allN (km.2+1) fun n => nonneg (psum (km.1,n) aw)
def failsC (km : ℕ × ℕ) (awu : Vec × Vec × Vec) : Cond :=
  andC (allN km.1 fun i => unitC (getC awu.2.2 i))
    (andC (relC km awu.2)
      (notC (nonneg (csum ((List.range km.1).map fun i =>
        cmul (getC awu.1 i) (getC awu.2.2 i))))))

def charC (c : List ℤ) (p : CP) : Cond :=
  same (cpow p c.length) (csum ((List.range c.length).map fun i =>
    cmul (cc (c.getD i 0)) (cpow p i)))
def baseC (cv' : List ℤ × List ℤ) (az : Vec × Vec) : Cond :=
  andC (andC (injC cv'.1.length az.2)
    (allN cv'.1.length fun i => charC cv'.1 (getC az.2 i)))
    (allN cv'.1.length fun n => same (psum (cv'.1.length,n) az) (cc (cv'.2.getD n 0)))

abbrev Size := ℕ × ℕ × ℕ × ℕ
abbrev Dats := (Vec × Vec) × MP × (Vec × Vec) × (Vec × Vec)
def blockC (sz : Size) (ds : Dats) : Cond :=
  let (k,m,d,r) := sz
  let (az,t,aw,by') := ds
  andC (posC t) <| andC (orC (testLE 1 m) (testLE d 0)) <|
  andC (injC m aw.2) <| andC (injC d by'.2) <|
  andC (allN m fun i =>
    andC (notC (same (getC aw.1 i) (cc 0))) <| andC (unitC (getC aw.2 i)) <|
      anyN k fun j => same (cmul (co t) (getC aw.2 i)) (cpow (getC az.2 j) (period k))) <|
  andC (allN d fun i => andC (lessC (getC by'.2 i) t) <|
    anyN k fun j => same (getC by'.2 i) (cpow (getC az.2 j) (period k))) <|
  allN (k+m+d) fun n =>
    same (psum (k,1+r+period k*n) az)
      (cadd (cmul (cpow (co t) n) (psum (m,n) aw)) (psum (d,n) by'))

end AP.Q
