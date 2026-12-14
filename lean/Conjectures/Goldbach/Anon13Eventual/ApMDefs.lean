import Conjectures.Goldbach.Anon13Eventual.ApQDefs

namespace AP.Q

def mneg (p : MP) : MP := p.map fun t => (-t.1, t.2)

def madd (p q : MP) : MP := p ++ q

def mmul (p q : MP) : MP :=
  p.flatMap fun s => q.map fun t => (s.1 * t.1, s.2 ++ t.2)

def mc (z : ℤ) : MP := [(z, [])]

def mv (i : ℕ) : MP := [(1, [i])]

def mpow (p : MP) (n : ℕ) : MP :=
  Nat.rec (motive := fun _ => MP) oneM (fun _ acc => mmul acc p) n

end AP.Q
