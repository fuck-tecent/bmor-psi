import Conjectures.Goldbach.Anon13Eventual.ApCDefs
import Conjectures.Goldbach.Anon13Eventual.ApProject
import Conjectures.Goldbach.Anon13Eventual.ApQEOneDefs

namespace AP.Q

def existsC (i : ℕ) (p : Cond) : Cond :=
  p.flatMap fun c => qeOne (project i c)

/-- Eliminate the consecutive real and imaginary coordinates of a complex vector. -/
def someV (in_ : ℕ × ℕ) (p : Cond) : Cond :=
  ((List.range (2 * in_.2)).map fun j => 2 * in_.1 + j).foldr existsC p

end AP.Q
