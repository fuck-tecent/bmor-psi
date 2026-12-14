import Conjectures.Goldbach.FctCube15.Quadratics
import Conjectures.Goldbach.FctCube15.Plus
import Conjectures.Goldbach.FctCube15.Cycle
import Conjectures.Goldbach.FctCube15.ReduceG
import Conjectures.Goldbach.FctCube15.ToGolden
import Conjectures.Goldbach.FctCube15.GoldenDescent

namespace FctCube15

theorem excludeAB {s t σ h Y : ℤ} (ha : ABCandidate s t σ h Y) : False := by
  obtain ⟨v,w,hst,hs3,hc,h3,hv,hw,hy,hcases⟩ := reduceAB ha
  have hn : w ≠ 0 := by
    rintro rfl
    have hu := Int.isUnit_iff.mp (hc.isUnit_of_dvd (dvd_zero v))
    rcases hu with rfl|rfl <;> norm_num at hy
  rcases hcases with ⟨m,r,hm,hr,ht,hs⟩|⟨m,r,hm,hr,_,ht⟩|⟨hs,ht⟩
  · exact hn (HDescent.closeH hst hc h3 hs3 hv hm hr ht hs)
  · obtain ⟨a,c,d,hcd,ho,he,hd,h3c,h5c,ha,hm'⟩ := reduceG hc h3 hm hr ht hv hw hn
    exact Golden.no_point ho he hd (Golden.to_Golden hcd ho he h3c h5c ha hm')
  · exact no_plus_four hc h3 hv hw hs ht

end FctCube15
