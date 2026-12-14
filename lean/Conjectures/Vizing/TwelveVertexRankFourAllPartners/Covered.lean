import Conjectures.Vizing.TwelveVertexRankFourAllPartners.ForwardSmall
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.Forward7
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.Forward8
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.Backwards
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.Initial
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.Transfer

namespace Vizing12

theorem covered (G : SimpleGraph V) (m : ℕ) (hm : 4 ≤ m) (hx : m ≤ 8)
    (hg : Good G) (hn : Normal G m) : Transfer G := by
  obtain ⟨a,ha,hk⟩ := initial G m hm hx hg hn
  interval_cases m
  · exact done4.complete (by decide) G hg hn (sends4 a ha G hg hn hk)
  · exact done5.complete (by decide) G hg hn (sends5 a ha G hg hn hk)
  · exact done6.complete (by decide) G hg hn (sends6 a ha G hg hn hk)
  · exact done7.complete (by decide) G hg hn (sends7 a ha G hg hn hk)
  · exact done8.complete (by decide) G hg hn (sends8 a ha G hg hn hk)

end Vizing12
