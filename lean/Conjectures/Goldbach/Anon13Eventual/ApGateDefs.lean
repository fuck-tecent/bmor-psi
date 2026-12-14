import Conjectures.Goldbach.Anon13Eventual.ApPredDefs
import Conjectures.Goldbach.Anon13Eventual.ApElimDefs

namespace AP.Q

def Test (pos : Bool) {m : ℕ} (a w : Fin m → ℂ) (M : ℕ) : Prop :=
  if pos then Good a w M else ¬ Pass a w M

def testC (pos : Bool) (x : ℕ × ℕ × ℕ × ℕ) : Cond :=
  let (i,j,m,M) := x
  let a := vars i m
  let w := vars (i+m) m
  if pos then notC (someV (j,m) (failsC (m,M) (a,w,vars j m)))
  else notC (passC (m,M) (a,w))

def gateC (pos : Bool) (x : Size × ℕ) : Cond :=
  let ((k,m,d,r),M) := x
  let z := k+k
  let i := z+1
  let t := (cv z).1
  someV (z,1) <| someV (i,m) <| someV (i+m,m) <|
  someV (i+m+m,d) <| someV (i+m+m+d,d) <|
    andC (blockC (k,m,d,r) ((vars 0 k,vars k k),t,
      (vars i m,vars (i+m) m),(vars (i+m+m) d,vars (i+m+m+d) d)))
      (testC pos (i,i+m+m+d+d,m,M))

def choiceC (pos : Bool) (x : ℕ × ℕ × ℕ) : Cond :=
  let (k,M,r) := x
  anyN (k+1) fun m => anyN (k+1) fun d => gateC pos ((k,m,d,r),M)

def validC (l : List ℤ × List ℤ) : Cond :=
  let k := l.1.length
  someV (0,k) <| someV (k,k) <| baseC l (vars 0 k, vars k k)

def classifyC (pos : Bool) (x : (List ℤ × List ℤ) × ℕ) : Cond :=
  let k := x.1.1.length
  someV (0,k) <| someV (k,k) <| andC (baseC x.1 (vars 0 k, vars k k))
    (if pos then allN (period k) fun r => choiceC true (k,x.2,r)
     else anyN (period k) fun r => choiceC false (k,x.2,r))

end AP.Q
