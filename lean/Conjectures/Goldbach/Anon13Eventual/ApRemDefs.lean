import Conjectures.Goldbach.Anon13Eventual.ApUDefs
import Conjectures.Goldbach.Anon13Eventual.ApCoeff

namespace AP.Q

/-- Cancel the coefficient at index i using the coefficient of q at d.
The outer factor makes the scaling of p a square. -/
def remStep (p q : UP) (d i : ℕ) : UP :=
  let a := uc (ucoef q d)
  umul a (uadd (umul a p) (uneg (umul (uc (ucoef p i)) (umul (ux (i-d)) q))))

/-- Perform k cancellation steps, starting at the stored degree bound. -/
def remSteps (p q : UP) (d k : ℕ) : UP :=
  Nat.rec (motive := fun _ => UP) p (fun j r => remStep r q d (ubound p - j)) k

def urem (p : UP) (qd : UP × ℕ) : UP :=
  remSteps p qd.1 qd.2 (ubound p + 1 - qd.2)

end AP.Q
