import Conjectures.Goldbach.BuchstabD1a1717GrhThreshold.Cert2
import Conjectures.Goldbach.BuchstabD1a1717GrhThreshold.Cert3
import Conjectures.Goldbach.BuchstabD1a1717GrhThreshold.Cert4
import Conjectures.Goldbach.BuchstabD1a1717GrhThreshold.Cert5
import Conjectures.Goldbach.BuchstabD1a1717GrhThreshold.Cert6
import Conjectures.Goldbach.BuchstabD1a1717GrhThreshold.Cert7
import Conjectures.Goldbach.BuchstabD1a1717GrhThreshold.Cert8
import Conjectures.Goldbach.BuchstabD1a1717GrhThreshold.Cert9
import Conjectures.Goldbach.BuchstabD1a1717GrhThreshold.Cert10
import Conjectures.Goldbach.BuchstabD1a1717GrhThreshold.Entries

namespace Wedge717.Pack

theorem paid : (∑ c ∈ patterns, fee (c.1-1) c.2) = 23685652 := by
  rw [total_fee]
  have hh (f : ℕ → ℕ) : ((List.range 9).map fun k => f (k+2)).sum = f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 + (f 9 + (f 10 + 0)))))))) := by
    rw [show List.range 9 = [0,1,2,3,4,5,6,7,8] by rfl]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  rw [hh]
  change cost 2 + (cost 3 + (cost 4 + (cost 5 + (cost 6 + (cost 7 + (cost 8 + (cost 9 + (cost 10 + 0)))))))) = _
  simp only [cert2,cert3,cert4,cert5,cert6,cert7,cert8,cert9,cert10]

end Wedge717.Pack
