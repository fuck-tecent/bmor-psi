import Conjectures.TriangleLogSaving.X10.InnerX
import Conjectures.TriangleLogSaving.X10.ParamX
import Conjectures.TriangleLogSaving.X10.CoreX
import Conjectures.TriangleLogSaving.X10.Parity

namespace X10
open Filter

theorem lower : ∀ᶠ r : ℕ in Filter.atTop,
    ∃ E, Lifted (2^(10*r)) (2*r) (2^(2*r)/2^30) E := by
  filter_upwards [param] with r hr
  obtain ⟨L,m,t,h,G,hM,hL',hm',hL,hm,h32,ht,htq,hh,hhg,hg,hR,hsize,hbudget⟩ := hr
  have ht1 : 1 ≤ t := by omega
  have hpos : 0 < L := by
    obtain ⟨k,rfl⟩ := hL'
    positivity
  obtain ⟨E,hE⟩ := core m t h ht1 hh hm
  obtain ⟨F,hF⟩ := parity_array L r m t h ht1 hh hm hL hm' E hE
  obtain ⟨G',hG'⟩ := interior L (2*r) (2^(2*r)/2^30) t h G hpos h32 ht htq
    hh hhg hg hR hsize hbudget F hF
  exact outer (2^(10*r)) L (2*r) (2^(2*r)/2^30) hM hL' G' hG'

end X10
