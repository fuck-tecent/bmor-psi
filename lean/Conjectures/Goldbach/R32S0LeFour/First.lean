import Conjectures.Goldbach.R32S0LeFour.Raw

namespace FourPrime.Raw

private def dataFirstx0 : List Nat := [
  0x108401c0118151028000301a80270220096002c096020413b0128057008c040005002401b427501f57]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
private theorem ckFirstx0 : RangeOK 8388614 24641542 :=
  checked dataFirstx0 (by decide +kernel) (by decide) (by decide +kernel)

theorem rangeFirst : RangeOK 8388614 24641542 :=
  ckFirstx0

end FourPrime.Raw
