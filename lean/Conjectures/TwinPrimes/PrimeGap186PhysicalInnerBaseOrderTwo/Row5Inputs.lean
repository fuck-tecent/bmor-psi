import Conjectures.TwinPrimes.PrimeGap186PhysicalInnerBaseOrderTwo.Row5Logs3
open PrimeGap186 Physical186 Physical186.SourceCertificate
open Physical186.SourceCertificate.Jets Physical186.SourceCertificate.Symbols Physical186.Coarse
namespace Inner186BaseOrderTwo.Row5
noncomputable section
def literal : RankData := ⟨⟨218671032351789, 689056987511000, by decide, by decide⟩, ⟨40944716219, 86015639552, by decide, by decide⟩, ⟨656013097055367, 689056987511000, by decide, by decide⟩, ⟨2, 1, by decide, by decide⟩, 29854, 44781, 22391, 29855⟩
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
theorem literal_eq : literal = pData := by
  unfold literal pData RankData.ofRow
  congr 1 <;> decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
def d0 : {v : Row // v = Swift.direct pData grid 0 0 34989} := by
  refine ⟨?x,?_⟩
  swap
  conv =>
    rhs
    rw [← literal_eq]
    reduce

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
def d1 : {v : Row // v = Swift.direct pData grid 1 29854 34989} := by
  refine ⟨?x,?_⟩
  swap
  conv =>
    rhs
    unfold Swift.direct Swift.baseFast
    rw [lg1_eq]
    rw [← literal_eq]
    reduce

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
def d2 : {v : Row // v = Swift.direct pData grid 2 22391 34989} := by
  have ht : Swift.threshold pData = 22391 := by decide +kernel
  refine ⟨?x,?_⟩
  swap
  conv =>
    rhs
    unfold Swift.direct Swift.baseFast Swift.otherFast
    rw [ht]
    rw [← literal_eq]
    reduce

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
def d3 : {v : Row // v = Swift.direct pData grid 3 59708 27526} := by
  refine ⟨?x,?_⟩
  swap
  conv =>
    rhs
    unfold Swift.direct Swift.baseFast
    rw [lg3_eq]
    rw [← literal_eq]
    reduce

