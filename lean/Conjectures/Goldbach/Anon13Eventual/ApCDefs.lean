import Conjectures.Goldbach.Anon13Eventual.ApMDefs

namespace AP.Q

abbrev CP := MP × MP
abbrev Vec := List CP
noncomputable def ce (e : Env) (p : CP) : ℂ := ⟨ev e p.1, ev e p.2⟩

def cc (z : ℤ) : CP := (mc z, mc 0)
def co (p : MP) : CP := (p, mc 0)
def cv (i : ℕ) : CP := (mv (2*i), mv (2*i+1))
def cadd (p q : CP) : CP := (madd p.1 q.1, madd p.2 q.2)
def cneg (p : CP) : CP := (mneg p.1, mneg p.2)
def cmul (p q : CP) : CP :=
  (madd (mmul p.1 q.1) (mneg (mmul p.2 q.2)), madd (mmul p.1 q.2) (mmul p.2 q.1))
def cpow (p : CP) (n : ℕ) : CP :=
  Nat.rec (motive := fun _ => CP) (cc 1) (fun _ r => cmul r p) n
def norm2 (p : CP) : MP := madd (mmul p.1 p.1) (mmul p.2 p.2)
def getC (v : Vec) (i : ℕ) : CP := v.getD i (cc 0)
noncomputable def arr (e : Env) (k : ℕ) (v : Vec) (i : Fin k) : ℂ := ce e (getC v i.val)
def vars (i n : ℕ) : Vec := (List.range n).map fun j => cv (i+j)
def readAt (e : Env) (i : ℕ) : ℂ := ⟨e (2*i), e (2*i+1)⟩
def readV (e : Env) (i n : ℕ) (j : Fin n) : ℂ := readAt e (i+j.val)

def setV (e : Env) (i n : ℕ) (f : Fin n → ℂ) (l : ℕ) : ℝ :=
  if h : i ≤ l/2 ∧ l/2 < i+n then
    let z := f ⟨l/2-i, by omega⟩
    if l % 2 = 0 then z.re else z.im
  else e l

def csum (l : Vec) : CP := l.foldr cadd (cc 0)
def cprod (l : Vec) : CP := l.foldr cmul (cc 1)
def psum (kn : ℕ × ℕ) (az : Vec × Vec) : CP :=
  csum ((List.range kn.1).map fun j => cmul (getC az.1 j) (cpow (getC az.2 j) kn.2))

end AP.Q
