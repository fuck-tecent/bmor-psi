import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.ShortDefs

/-! Lossless compression of a word with an unused half in each lane.
The check in encode keeps the identity valid for arbitrary words. -/
namespace PrimeAP.Half

noncomputable section

def restore (shift mask v : Nat) : Nat :=
  let lo := v &&& mask
  lo + ((v - lo) <<< shift)

def encode (shift mask x : Nat) : Nat :=
  let v := (x >>> shift) + (x &&& Pilot.lowMask shift)
  if restore shift mask v = x then 2*v else 2*x+1

def decode (shift mask v : Nat) : Nat :=
  if v % 2 = 0 then restore shift mask (v/2) else v/2

theorem identity (shift mask x : Nat) :
    decode shift mask (encode shift mask x) = x := by
  unfold encode
  dsimp only
  split
  · rename_i h
    unfold decode
    rw [ite_eq_left (by omega), show ∀ v : Nat, 2*v / 2 = v from by intro; omega]
    exact h
  · unfold decode
    rw [ite_eq_right (by omega)]
    omega

def gap (m u : Nat) := (2*(m/2)+1)*u
def hiMask (m u : Nat) := Pilot.ones (2*u) (m/2) * (Pilot.lowMask u <<< u)
def pack (m u x : Nat) := encode (gap m u) (hiMask m u) x
def unpack (m u v : Nat) := decode (gap m u) (hiMask m u) v
theorem sound {v m u x : Nat} (e : v = pack m u x) : unpack m u v = x := by
  subst v
  exact identity (gap m u) (hiMask m u) x

end
end PrimeAP.Half
