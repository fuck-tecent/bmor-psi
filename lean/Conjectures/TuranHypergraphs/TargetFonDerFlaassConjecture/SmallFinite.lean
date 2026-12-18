import Conjectures.TuranHypergraphs.TargetFonDerFlaassConjecture.SmallNumA
import Conjectures.TuranHypergraphs.TargetFonDerFlaassConjecture.SmallNumB
import Conjectures.TuranHypergraphs.TargetFonDerFlaassConjecture.SmallNumC
import Conjectures.TuranHypergraphs.TargetFonDerFlaassConjecture.SmallNumD
import Conjectures.TuranHypergraphs.TargetFonDerFlaassConjecture.SmallNumE
import Conjectures.TuranHypergraphs.TargetFonDerFlaassConjecture.SmallNumF
import Conjectures.TuranHypergraphs.TargetFonDerFlaassConjecture.SmallNumG
import Conjectures.TuranHypergraphs.TargetFonDerFlaassConjecture.SmallNumH
import Conjectures.TuranHypergraphs.TargetFonDerFlaassConjecture.SmallNumI
import Conjectures.TuranHypergraphs.TargetFonDerFlaassConjecture.SmallNumJ
import Conjectures.TuranHypergraphs.TargetFonDerFlaassConjecture.SmallNumK

namespace Fdf

theorem smallRFastChecked (r : ℕ) (hr : 2 ≤ r) (hR : r < 40) :
    smallRFast r = true := by
  by_cases h0 : r ≤ 22
  · exact smallNumA r (by omega) h0
  by_cases h1 : r ≤ 26
  · exact smallNumB r (by omega) h1
  by_cases h2 : r ≤ 29
  · exact smallNumC r (by omega) h2
  by_cases h3 : r ≤ 31
  · exact smallNumD r (by omega) h3
  by_cases h4 : r ≤ 33
  · exact smallNumE r (by omega) h4
  by_cases h5 : r ≤ 34
  · exact smallNumF r (by omega) h5
  by_cases h6 : r ≤ 35
  · exact smallNumG r (by omega) h6
  by_cases h7 : r ≤ 36
  · exact smallNumH r (by omega) h7
  by_cases h8 : r ≤ 37
  · exact smallNumI r (by omega) h8
  by_cases h9 : r ≤ 38
  · exact smallNumJ r (by omega) h9
  exact smallNumK r (by omega) (by omega)

end Fdf
