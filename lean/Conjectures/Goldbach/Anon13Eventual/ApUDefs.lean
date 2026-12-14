import Conjectures.Goldbach.Anon13Eventual.ApMDefs

namespace AP.Q

def uadd (p q : UP) : UP := p ++ q

def umul (p q : UP) : UP :=
  p.flatMap fun t => q.map fun s => (mmul t.1 s.1, t.2 + s.2)

def uneg (p : UP) : UP := p.map fun t => (mneg t.1, t.2)

def uder (p : UP) : UP := p.map fun t => (mmul t.1 (mc t.2), t.2 - 1)

def uc (a : MP) : UP := [(a,0)]

def ux (n : ℕ) : UP := [(oneM,n)]

end AP.Q
