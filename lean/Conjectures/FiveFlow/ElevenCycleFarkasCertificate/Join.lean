import Conjectures.FiveFlow.ElevenCycleFarkasCertificate.Pieces
-- Adapted to eleven edges from @finn-fengming’s TenCycleFarkasCertificate (Apache-2.0).
namespace Conjectures.FiveFlow.ElevenCycleFarkasCertificateAux

theorem assemble (lo n m r : Nat) (hm : lo+n=m) (hr : 2047-m=r+1)
    (h : runRest m (r+2) (r+1) = true)
    (t : checkRangeFast zTreeLit wTreeLit fullRayMask lo n = true) :
    checkRangeFast zTreeLit wTreeLit fullRayMask lo (n+1) = true := by
  refine topRange lo n ?_ t
  rw [hm, hr]
  unfold runRest at h
  rw [hr] at h
  exact h

theorem combine (m f fuel k b b' : Nat) (ef : fuel+k=f)
    (e : advance (2047-m) k b = b')
    (h : runPiece m k b = true) (t : runRest m fuel b' = true) :
    runRest m f b = true := by
  rw [← ef]
  exact joinRest m fuel k b b' e h t

end Conjectures.FiveFlow.ElevenCycleFarkasCertificateAux
