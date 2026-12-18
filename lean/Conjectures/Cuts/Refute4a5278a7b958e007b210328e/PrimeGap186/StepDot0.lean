import Conjectures.ArxivProblems.DittertMaximum.PrimeGap186.StepDotCheck0
import Conjectures.TriangleLogSaving.SM24.PrimeGap186.StepDotCheck1
import Conjectures.TriangleLogSaving.SM12.PrimeGap186.StepDotCheck2
import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.PrimeGap186.StepDotCheck3

section
namespace Physical186.FaceMatrix
open PrimeGap186 Finset

theorem capParts0 :
    (clipped 2 (FaceCache.quickSeed FaceCache.rho35265) 87195 89525 =
    934545883098269981594072954707280723804300726756219141627815680717400657305816060860311) ∧
    (clipped 2 (FaceCache.quickSeed FaceCache.rho35419) 87250 89915 =
    1026702369894219973710620273990800715347795408970074976904047324990421766293085052750107) ∧
    (clipped 2 (FaceCache.quickSeed FaceCache.rho44781) 84931 87195 =
    1331936224238239854394201142464554567698975080050275881583609465026006602946531036243514) ∧
    (clipped 2 (FaceCache.quickSeed FaceCache.rho44976) 85162 87250 =
    1205332573121046941635998731836788081516180552527893731666745105218572581725824712788737) :=
  ⟨clippedPart00, clippedPart01, clippedPart02, clippedPart03⟩

theorem fastBlock35265_2_87195 : full (inflate Raw192.strip2) (FaceCache.quickSeed FaceCache.rho35265) 87195 89525 =
    934545883098269981594072954707280723804300726756219141627815680717400657305816060860311 :=
  (clipped_eq_full (by decide) FaceCache.rawSeed35265 2 (by decide : 87195 < 89525)
    (by decide : 89525 ≤ N)).symm.trans capParts0.1

theorem fastBlock35419_2_87250 : full (inflate Raw192.strip2) (FaceCache.quickSeed FaceCache.rho35419) 87250 89915 =
    1026702369894219973710620273990800715347795408970074976904047324990421766293085052750107 :=
  (clipped_eq_full (by decide) FaceCache.rawSeed35419 2 (by decide : 87250 < 89915)
    (by decide : 89915 ≤ N)).symm.trans capParts0.2.1

theorem fastBlock44781_2_84931 : full (inflate Raw192.strip2) (FaceCache.quickSeed FaceCache.rho44781) 84931 87195 =
    1331936224238239854394201142464554567698975080050275881583609465026006602946531036243514 :=
  (clipped_eq_full (by decide) FaceCache.rawSeed44781 2 (by decide : 84931 < 87195)
    (by decide : 87195 ≤ N)).symm.trans capParts0.2.2.1

theorem fastBlock44976_2_85162 : full (inflate Raw192.strip2) (FaceCache.quickSeed FaceCache.rho44976) 85162 87250 =
    1205332573121046941635998731836788081516180552527893731666745105218572581725824712788737 :=
  (clipped_eq_full (by decide) FaceCache.rawSeed44976 2 (by decide : 85162 < 87250)
    (by decide : 87250 ≤ N)).symm.trans capParts0.2.2.2

end Physical186.FaceMatrix
end
