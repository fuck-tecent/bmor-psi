import Conjectures.FiveFlow.ElevenCycleFarkasCertificate.Lit
-- Adapted to eleven edges from @finn-fengming’s TenCycleFarkasCertificate (Apache-2.0).
namespace Conjectures.FiveFlow.ElevenCycleFarkasCertificateAux
def piece (go : Nat → List Nat → Bool) (rem m0 fb : Nat) (acc : List Nat) : Nat → Nat → Bool
  | 0, _ => true
  | _ + 1, 0 => true
  | fuel + 1, b =>
    let ok :=
      if !Nat.beq (Nat.land b fb) 0 && decide (2 ≤ popK b) && decide (m0 ≤ zGet minDihTree b) then
        let rem' := rem - b
        if Nat.beq rem' 0 || decide (2 ≤ popK rem') then go rem' (b :: acc) else true
      else true
    match ok with
    | true => piece go rem m0 fb acc fuel (Nat.land (b - 1) rem)
    | false => false


def advance (rem : Nat) : Nat → Nat → Nat
  | 0, b => b
  | n+1, b => advance rem n (Nat.land (b-1) rem)

theorem stitch (go : Nat → List Nat → Bool) (rem m fb : Nat) (acc : List Nat)
    (fuel k b : Nat)
    (h : piece go rem m fb acc k b = true)
    (t : checkSubMask go rem m fb acc fuel (advance rem k b) = true) :
    checkSubMask go rem m fb acc (fuel+k) b = true := by
  induction k generalizing b with
  | zero => exact t
  | succ k ih =>
    cases b with
    | zero => rfl
    | succ b =>
      simp only [piece, advance, Nat.add_succ, checkSubMask] at h t ⊢
      split at h <;> simp_all only [Bool.false_eq_true]

def runPiece (m k b : Nat) :=
  piece (fun r a => checkRemFast zTreeLit wTreeLit fullRayMask 6 r m a)
    (2047-m) m (Nat.shiftLeft 1 (firstBitK (2047-m))) [m] k b

def runRest (m fuel b : Nat) :=
  checkSubMask (fun r a => checkRemFast zTreeLit wTreeLit fullRayMask 6 r m a)
    (2047-m) m (Nat.shiftLeft 1 (firstBitK (2047-m))) [m] fuel b

theorem joinRest (m fuel k b b' : Nat) (e : advance (2047-m) k b = b')
    (h : runPiece m k b = true) (t : runRest m fuel b' = true) :
    runRest m (fuel+k) b = true := by
  subst b'
  exact stitch _ _ _ _ _ _ _ _ h t

theorem topRange (lo n : Nat)
    (h : checkRemFast zTreeLit wTreeLit fullRayMask 7 (2047-(lo+n)) (lo+n) [lo+n] = true)
    (t : checkRangeFast zTreeLit wTreeLit fullRayMask lo n = true) :
    checkRangeFast zTreeLit wTreeLit fullRayMask lo (n+1) = true := by
  rw [checkRangeFast, h, t]
  simp

end Conjectures.FiveFlow.ElevenCycleFarkasCertificateAux
