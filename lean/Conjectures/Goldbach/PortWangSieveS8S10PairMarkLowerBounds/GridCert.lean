import Conjectures.Goldbach.PortWangSieveS8S10PairMarkLowerBounds.CertAA0
import Conjectures.Goldbach.PortWangSieveS8S10PairMarkLowerBounds.CertAC0
import Conjectures.Goldbach.PortWangSieveS8S10PairMarkLowerBounds.CertAB0
import Conjectures.Goldbach.PortWangSieveS8S10PairMarkLowerBounds.CertAB16
import Conjectures.Goldbach.PortWangSieveS8S10PairMarkLowerBounds.CertAB32
import Conjectures.Goldbach.PortWangSieveS8S10PairMarkLowerBounds.CertAB48
import Conjectures.Goldbach.PortWangSieveS8S10PairMarkLowerBounds.CertAB64
import Conjectures.Goldbach.PortWangSieveS8S10PairMarkLowerBounds.CertAB80
import Conjectures.Goldbach.PortWangSieveS8S10PairMarkLowerBounds.CertAB96
import Conjectures.Goldbach.PortWangSieveS8S10PairMarkLowerBounds.CertAB112
import Conjectures.Goldbach.PortWangSieveS8S10PairMarkLowerBounds.CertAB128
import Conjectures.Goldbach.PortWangSieveS8S10PairMarkLowerBounds.CertAB144
import Conjectures.Goldbach.PortWangSieveS8S10PairMarkLowerBounds.CertAB160
import Conjectures.Goldbach.PortWangSieveS8S10PairMarkLowerBounds.CertAB176
import Conjectures.Goldbach.PortWangSieveS8S10PairMarkLowerBounds.CertAB192
import Conjectures.Goldbach.PortWangSieveS8S10PairMarkLowerBounds.CertAB208
import Conjectures.Goldbach.PortWangSieveS8S10PairMarkLowerBounds.CertAB224
import Conjectures.Goldbach.PortWangSieveS8S10PairMarkLowerBounds.CertAB240

/-! Exact integer totals. -/
namespace PM.Grid

theorem aa_total : aa.total = 1764763524815 :=
  (total_rows aa).trans aa_block_0

theorem ac_total : ac.total = 730514585379 :=
  (total_rows ac).trans ac_block_0

private theorem join {s n m a b : ℕ}
    (hl : rows ab s n = a) (hr : rows ab (s+n) m = b) :
    rows ab s (n+m) = a+b := by
  rw [rows_split, hl, hr]

private theorem part_0_32 : rows ab 0 32 = 233522406986 :=
  join (s := 0) (n := 16) (m := 16) ab_block_0 ab_block_16

private theorem part_32_32 : rows ab 32 32 = 212007622301 :=
  join (s := 32) (n := 16) (m := 16) ab_block_32 ab_block_48

private theorem part_0_64 : rows ab 0 64 = 445530029287 :=
  join (s := 0) (n := 32) (m := 32) part_0_32 part_32_32

private theorem part_64_32 : rows ab 64 32 = 193337178090 :=
  join (s := 64) (n := 16) (m := 16) ab_block_64 ab_block_80

private theorem part_96_32 : rows ab 96 32 = 176919475387 :=
  join (s := 96) (n := 16) (m := 16) ab_block_96 ab_block_112

private theorem part_64_64 : rows ab 64 64 = 370256653477 :=
  join (s := 64) (n := 32) (m := 32) part_64_32 part_96_32

private theorem part_0_128 : rows ab 0 128 = 815786682764 :=
  join (s := 0) (n := 64) (m := 64) part_0_64 part_64_64

private theorem part_128_32 : rows ab 128 32 = 162317123021 :=
  join (s := 128) (n := 16) (m := 16) ab_block_128 ab_block_144

private theorem part_160_32 : rows ab 160 32 = 149202795021 :=
  join (s := 160) (n := 16) (m := 16) ab_block_160 ab_block_176

private theorem part_128_64 : rows ab 128 64 = 311519918042 :=
  join (s := 128) (n := 32) (m := 32) part_128_32 part_160_32

private theorem part_192_32 : rows ab 192 32 = 137275857272 :=
  join (s := 192) (n := 16) (m := 16) ab_block_192 ab_block_208

private theorem part_224_32 : rows ab 224 32 = 125732976662 :=
  join (s := 224) (n := 16) (m := 16) ab_block_224 ab_block_240

private theorem part_192_64 : rows ab 192 64 = 263008833934 :=
  join (s := 192) (n := 32) (m := 32) part_192_32 part_224_32

private theorem part_128_128 : rows ab 128 128 = 574528751976 :=
  join (s := 128) (n := 64) (m := 64) part_128_64 part_192_64

private theorem part_0_256 : rows ab 0 256 = 1390315434740 :=
  join (s := 0) (n := 128) (m := 128) part_0_128 part_128_128

theorem ab_total : ab.total = 1390315434740 :=
  (total_rows ab).trans part_0_256

end PM.Grid
