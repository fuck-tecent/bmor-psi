import Conjectures.Goldbach.Ogp13DominantTail.OgInput
import Conjectures.Goldbach.Anon13Eventual.ApGateDefs

noncomputable section
namespace OG.Q
open AP.Q Polynomial Finset

def flat {d K : ℕ} (i : Fin d) (j : Fin K) : Fin (d*K) :=
  ⟨i.val*K+j.val, lt_of_lt_of_le
    (show i.val*K + j.val < (i.val+1)*K by rw [Nat.succ_mul]; omega)
    (Nat.mul_le_mul_right K i.isLt)⟩

def unpack (d K : ℕ) (v : Fin (d*K) → ℂ) (i : Fin d) : Polynomial ℂ :=
  ∑ j : Fin K, C (v (flat i j)) * X ^ j.val

def readSeq (e : Env) (n : ℕ) := readAt e (1+n)

def valC (z : CP) (l : List ℤ) : CP :=
  csum ((List.range l.length).map fun i => cmul (cc (l.getD i 0)) (cpow z i))

def rootC (x : List ℤ × ℤ × ℤ × ℕ) (t : MP) : Cond :=
  let (P,l,r,d) := x
  let td := mmul t (mc d)
  andC (same (valC (co t) P) (cc 0))
    (andC (posC (madd td (mneg (mc l)))) (posC (madd (mc r) (mneg td))))

def preC (x : Input) : Cond :=
  let (P,l,r,d,c,v) := x
  let t := (cv 0).1
  let k := c.length
  andC (rootC (P,l,r,d) t) <|
  andC (allN k fun i => same (cmul (cc d) (cv (1+i))) (valC (co t) (v.getD i []))) <|
  allN (cap (width P c) - k) fun n =>
    same (cmul (cc d) (cv (1+(n+k)))) (csum ((List.range k).map fun i =>
      cmul (valC (co t) (c.getD i [])) (cv (1+(n+i)))))

def polyAt (kin : ℕ × ℕ × ℕ) (b : Vec) : CP :=
  let (K,i,n) := kin
  csum ((List.range K).map fun j =>
    cmul (getC b (i*K+j)) (cpow (cc n) j))

def expC (kn : ℕ × ℕ × ℕ) (by' : Vec × Vec) : CP :=
  let (K,d,n) := kn
  csum ((List.range d).map fun i =>
    cmul (polyAt (K,i,n) by'.1) (cpow (getC by'.2 i) n))

def lowC (kd : ℕ × ℕ) (s : MP × Vec × Vec) : Cond :=
  let (K,d) := kd
  let (t,b,y) := s
  allN d fun i => andC (notC (same (getC y i) (cc 0))) <|
    andC (lessC (getC y i) t) <|
    anyN K fun j => notC (same (getC b (i*K+j)) (cc 0))

abbrev Dats := MP × (Vec × Vec) × (Vec × Vec)

def groupC (sz : Size) (ds : Dats) : Cond :=
  let (K,m,d,r) := sz
  let (t,aw,by') := ds
  andC (posC t) <| andC (orC (testLE 1 m) (testLE d 0)) <|
  andC (injC m aw.2) <| andC (injC d by'.2) <|
  andC (allN m fun i => andC (notC (same (getC aw.1 i) (cc 0))) (unitC (getC aw.2 i))) <|
  andC (lowC (K,d) (t,by')) <|
    allN (bound K) fun n =>
      same (cv (1 + idx K r n))
        (cadd (cmul (cpow (co t) n) (psum (m,n) aw)) (expC (K,d,n) by'))

def gateC (mode : ℕ) (x : Size × ℕ) : Cond :=
  let ((K,m,d,r),M) := x
  let z := 1+cap K
  let i := z+1
  let t := (cv z).1
  someV (z,1) <| someV (i,m) <| someV (i+m,m) <|
  someV (i+m+m,d*K) <| someV (i+m+m+d*K,d) <|
    andC (groupC (K,m,d,r) (t,(vars i m,vars (i+m) m),
      (vars (i+m+m) (d*K), vars (i+m+m+d*K) d)))
      (if mode = 0 then topC else testC (decide (mode = 1)) (i,i+m+m+d*K+d,m,M))

def chooseC (mode : ℕ) (x : ℕ × ℕ × ℕ) : Cond :=
  let (K,M,r) := x
  anyN (K+1) fun m => anyN (K+1) fun d => gateC mode ((K,m,d,r),M)

def matchC (mode : ℕ) (x : ℕ × ℕ) : Cond :=
  let (K,M) := x
  if mode = 2 then anyN (AP.period K) fun r => chooseC mode (K,M,r)
  else allN (AP.period K) fun r => chooseC mode (K,M,r)

def hasC (mode : ℕ) (p : Input × ℕ) : Cond :=
  let (P,_,_,_,c,_) := p.1
  let K := width P c
  someV (0,1) <| someV (1,cap K) <|
    andC (preC p.1) (matchC mode (K,p.2))

end OG.Q
