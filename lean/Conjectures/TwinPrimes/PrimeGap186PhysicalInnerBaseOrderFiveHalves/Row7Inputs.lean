import Conjectures.TwinPrimes.PrimeGap186PhysicalInnerBaseOrderFiveHalves.Row7Logs3
open PrimeGap186 Physical186 Physical186.SourceCertificate
open Physical186.SourceCertificate.Jets Physical186.SourceCertificate.Symbols Physical186.Coarse
namespace Inner186BaseOrderFiveHalves.Row7
noncomputable section
def literal : RankData := ⟨⟨656012965805917, 2411699456288500, by decide, by decide⟩, ⟨12780057613451366439, 39513283891830784000, by decide, by decide⟩, ⟨656012965805917, 689056987511000, by decide, by decide⟩, ⟨5, 2, by decide, by decide⟩, 25589, 30428, 23654, 25590⟩
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
theorem literal_eq : literal = pData := by
  unfold literal pData RankData.ofRow
  congr 1 <;> decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
def d0 : {v : Row // v = Swift.direct pData grid 0 0 40282} := by
  refine ⟨?x,?_⟩
  swap
  conv =>
    rhs
    rw [← literal_eq]
    reduce

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
def d1 : {v : Row // v = Swift.direct pData grid 1 25589 40282} := by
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
def d2 : {v : Row // v = Swift.direct pData grid 2 23654 40282} := by
  have ht : Swift.threshold pData = 23654 := by decide +kernel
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
def d3 : {v : Row // v = Swift.direct pData grid 3 51179 38346} := by
  refine ⟨?x,?_⟩
  swap
  conv =>
    rhs
    unfold Swift.direct Swift.baseFast
    rw [lg3_eq]
    rw [← literal_eq]
    reduce

