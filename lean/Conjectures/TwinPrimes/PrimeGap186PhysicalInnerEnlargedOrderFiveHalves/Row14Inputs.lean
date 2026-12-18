import Conjectures.TwinPrimes.PrimeGap186PhysicalInnerEnlargedOrderFiveHalves.Row14Logs3
open PrimeGap186 Physical186 Physical186.SourceCertificate
open Physical186.SourceCertificate.Jets Physical186.SourceCertificate.Symbols Physical186.Coarse
namespace Inner186EnlargedOrderFiveHalves.Row14
noncomputable section
def literal : RankData := ⟨⟨1540299052396995823, 4741594067019694080, by decide, by decide⟩, ⟨1108500291334956271, 3161062711346462720, by decide, by decide⟩, ⟨13177452424989, 13781139750220, by decide, by decide⟩, ⟨5, 2, by decide, by decide⟩, 30560, 32990, 22785, 23758⟩
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
theorem literal_eq : literal = pData := by
  unfold literal pData RankData.ofRow
  congr 1 <;> decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
def d0 : {v : Row // v = Swift.direct pData grid 0 0 36570} := by
  refine ⟨?x,?_⟩
  swap
  conv =>
    rhs
    rw [← literal_eq]
    reduce

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
def d1 : {v : Row // v = Swift.direct pData grid 1 30560 36570} := by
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
def d2 : {v : Row // v = Swift.direct pData grid 2 22785 36570} := by
  have ht : Swift.threshold pData = 22785 := by decide +kernel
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
def d3 : {v : Row // v = Swift.direct pData grid 3 54317 35598} := by
  refine ⟨?x,?_⟩
  swap
  conv =>
    rhs
    unfold Swift.direct Swift.baseFast
    rw [lg3_eq]
    rw [← literal_eq]
    reduce

