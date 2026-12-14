import Conjectures.Goldbach.Anon13Eventual.ApQDefs

namespace AP.Q

def topC : Cond := [[]]

def botC : Cond := []

def orC (p q : Cond) : Cond := p ++ q

def andC (p q : Cond) : Cond := p.flatMap fun c => q.map fun d => c ++ d

def atom (p : MP) (t : ℤ) : Cond := [[(p,t)]]

def allC (ps : List Cond) : Cond := ps.foldr andC topC

def anyC (ps : List Cond) : Cond := ps.foldr orC botC

def notC (p : Cond) : Cond :=
  allC (p.map fun c => c.flatMap fun t =>
    [(0 : ℤ), 1, -1].flatMap fun s => if s = t.2 then botC else atom t.1 s)

end AP.Q
