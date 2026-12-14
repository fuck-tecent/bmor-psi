import Conjectures.Tfc.RadiusTraceCertificateLow.FixedDefs
import Conjectures.Tfc.RadiusTraceCertificateLow.KernelDefs

namespace LowCaps
open LowFixed
structure Caps where
  bM : ℚ
  L : ℚ
  H : ℚ
  yl : ℚ

def M : ℚ := 24322993/10000000
def xmin : ℚ := 14953487/10000000
def ok (r : Row) (p : Caps) : Bool :=
  decide (5 ≤ Q r.B ∧ 0 ≤ p.yl ∧ p.yl^4 ≤ Q r.B ∧
    p.L ≤ (Q r.B+132287565/10000000)/(81521478/10000000) ∧
    Q r.C ≤ p.H^2 ∧
    ((r.small = false ∧ 917/800 ≤ p.bM) ∨ 1+(M-p.yl)/xmin ≤ p.bM^3) ∧
    1 ≤ p.bM ∧ 0 ≤ p.L ∧ 0 ≤ p.H ∧
    rowOK r = true ∧ 1/100 ≤ CertBox.D (vec r) (303/1000) 0)

end LowCaps
