import Conjectures.TwinPrimes.PrimeGap186PhysicalInnerEnlargedOrderFiveHalves.Row12Logs3
open PrimeGap186 Physical186 Physical186.SourceCertificate
open Physical186.SourceCertificate.Jets Physical186.SourceCertificate.Symbols Physical186.Coarse
namespace Inner186EnlargedOrderFiveHalves.Row12
noncomputable section
def literal : RankData := ⟨⟨775212557422193113, 2709482324011253760, by decide, by decide⟩, ⟨394419562691807075, 1264425084538585088, by decide, by decide⟩, ⟨13177452424989, 13781139750220, by decide, by decide⟩, ⟨5, 2, by decide, by decide⟩, 26915, 29346, 24243, 25216⟩
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
theorem literal_eq : literal = pData := by
  unfold literal pData RankData.ofRow
  congr 1 <;> decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
def d0 : {v : Row // v = Swift.direct pData grid 0 0 38757} := by
  refine ⟨?x,?_⟩
  swap
  conv =>
    rhs
    rw [← literal_eq]
    reduce

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
def d1 : {v : Row // v = Swift.direct pData grid 1 26915 38757} := by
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
def d2 : {v : Row // v = Swift.direct pData grid 2 24243 38757} := by
  have ht : Swift.threshold pData = 24243 := by decide +kernel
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
def d3 : {v : Row // v = Swift.direct pData grid 3 52131 37784} := by
  refine ⟨?x,?_⟩
  swap
  conv =>
    rhs
    unfold Swift.direct Swift.baseFast
    rw [lg3_eq]
    rw [← literal_eq]
    reduce

