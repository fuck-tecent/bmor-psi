import Conjectures.Goldbach.Anon16Fermat7p5.Part5C3Data00
import Conjectures.Goldbach.Anon16Fermat7p5.Part5C3Data01
import Conjectures.Goldbach.Anon16Fermat7p5.Part5C3Data02
import Conjectures.Goldbach.Anon16Fermat7p5.Part5C3Data03
import Conjectures.Goldbach.Anon16Fermat7p5.Part5C3Data04
import Conjectures.Goldbach.Anon16Fermat7p5.Part5C3Data05
import Conjectures.Goldbach.Anon16Fermat7p5.Part5C3Data06
import Conjectures.Goldbach.Anon16Fermat7p5.Part5C3Data07
import Conjectures.Goldbach.Anon16Fermat7p5.Part5C3Data08
import Conjectures.Goldbach.Anon16Fermat7p5.Part5C3Data09
import Conjectures.Goldbach.Anon16Fermat7p5.Part5C3Data10
import Conjectures.Goldbach.Anon16Fermat7p5.Part5C3Data11
import Conjectures.Goldbach.Anon16Fermat7p5.Part5C3Data12
import Conjectures.Goldbach.Anon16Fermat7p5.Part5C3Data13
import Conjectures.Goldbach.Anon16Fermat7p5.Part5C3Data14
import Conjectures.Goldbach.Anon16Fermat7p5.Part5C3Data15
import Conjectures.Goldbach.Anon16Fermat7p5.Part5C3Data16
import Conjectures.Goldbach.Anon16Fermat7p5.Part5C3Data17
import Conjectures.Goldbach.Anon16Fermat7p5.Part5C3Data18
import Conjectures.Goldbach.Anon16Fermat7p5.Part5C3Data19
import Conjectures.Goldbach.Anon16Fermat7p5.Part5C3Data20
import Conjectures.Goldbach.Anon16Fermat7p5.Part5C3Data21
import Conjectures.Goldbach.Anon16Fermat7p5.Part5C3Data22
import Conjectures.Goldbach.Anon16Fermat7p5.Part5C3Data23
import Conjectures.Goldbach.Anon16Fermat7p5.Part5C3Data24
import Conjectures.Goldbach.Anon16Fermat7p5.Part5C3Data25
import Conjectures.Goldbach.Anon16Fermat7p5.Part5C3Data26
import Conjectures.Goldbach.Anon16Fermat7p5.Part5C3Data27
import Conjectures.Goldbach.Anon16Fermat7p5.Part5C3Data28
import Conjectures.Goldbach.Anon16Fermat7p5.Part5C3Data29
import Conjectures.Goldbach.Anon16Fermat7p5.Part5C3Data30
import Conjectures.Goldbach.Anon16Fermat7p5.Part5C3Data31
import Conjectures.Goldbach.Anon16Fermat7p5.Part5C3Data32
import Conjectures.Goldbach.Anon16Fermat7p5.Part5C3Data33
import Conjectures.Goldbach.Anon16Fermat7p5.Part5C3Data34
import Conjectures.Goldbach.Anon16Fermat7p5.Part5C3Data35
import Conjectures.Goldbach.Anon16Fermat7p5.Part5C3Data36
import Conjectures.Goldbach.Anon16Fermat7p5.Part5C3Data37
import Conjectures.Goldbach.Anon16Fermat7p5.Part5C3Data38
import Conjectures.Goldbach.Anon16Fermat7p5.Part5C3Data39
import Conjectures.Goldbach.Anon16Fermat7p5.Part5C3Data40
import Conjectures.Goldbach.Anon16Fermat7p5.Part5C3Data41
import Conjectures.Goldbach.Anon16Fermat7p5.Part5C3Data42
import Conjectures.Goldbach.Anon16Fermat7p5.Part5C3Data43
import Conjectures.Goldbach.Anon16Fermat7p5.Part5C3Data44
import Conjectures.Goldbach.Anon16Fermat7p5.Part5C3Data45
import Conjectures.Goldbach.Anon16Fermat7p5.Part5C3Data46
import Conjectures.Goldbach.Anon16Fermat7p5.Part5C3Data47
import Conjectures.Goldbach.Anon16Fermat7p5.Part5C3Data48

/- The 88,708 generators in these batches were computed with PARI/GP
using idealprimedec and bnfisprincipal, then converted into the basis
T^i * betaO^j for 0 ≤ i < 3 and 0 ≤ j < 5. The kernel verifies each batch
from its natural-number data. The range composition and packed digit
encoding follow the approach of kkkkkkyle, Anon16Fermat5p17.NRows. -/
namespace Fermat75.C3.Cert

theorem all_rows : Joined 0 327292 := by
  intro P step link
  exact (link (link (link (link (link (group0 P step link)
    (link (group1 P step link)
    (group2 P step link)))
    (link (group3 P step link)
    (link (group4 P step link)
    (group5 P step link))))
    (link (link (group6 P step link)
    (link (group7 P step link)
    (group8 P step link)))
    (link (group9 P step link)
    (link (group10 P step link)
    (group11 P step link)))))
    (link (link (link (group12 P step link)
    (link (group13 P step link)
    (group14 P step link)))
    (link (group15 P step link)
    (link (group16 P step link)
    (group17 P step link))))
    (link (link (group18 P step link)
    (link (group19 P step link)
    (group20 P step link)))
    (link (group21 P step link)
    (link (group22 P step link)
    (group23 P step link))))))
    (link (link (link (link (group24 P step link)
    (link (group25 P step link)
    (group26 P step link)))
    (link (group27 P step link)
    (link (group28 P step link)
    (group29 P step link))))
    (link (link (group30 P step link)
    (link (group31 P step link)
    (group32 P step link)))
    (link (group33 P step link)
    (link (group34 P step link)
    (group35 P step link)))))
    (link (link (link (group36 P step link)
    (link (group37 P step link)
    (group38 P step link)))
    (link (group39 P step link)
    (link (group40 P step link)
    (group41 P step link))))
    (link (link (group42 P step link)
    (link (group43 P step link)
    (group44 P step link)))
    (link (link (group45 P step link)
    (group46 P step link))
    (link (group47 P step link)
    (group48 P step link)))))))

end Fermat75.C3.Cert
