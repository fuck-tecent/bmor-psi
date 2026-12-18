import Conjectures.TwinPrimes.PrimeGap186PhysicalInnerEnlargedOrderTwo.Row6Logs3
open PrimeGap186 Physical186 Physical186.SourceCertificate
open Physical186.SourceCertificate.Jets Physical186.SourceCertificate.Symbols Physical186.Coarse
namespace InnerEnlarged186.Row6
noncomputable section
def literal : RankData := ⟨⟨6588727524989, 20671709625330, by decide, by decide⟩, ⟨8770872473861669, 25401396787605504, by decide, by decide⟩, ⟨6588727524989, 6890569875110, by decide, by decide⟩, ⟨2, 1, by decide, by decide⟩, 29984, 32484, 28735, 29985⟩
set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
theorem literal_eq : literal = pData := by
  unfold literal pData RankData.ofRow
  congr 1 <;> decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
def d0 : {v : Row // v = Swift.direct pData grid 0 0 28570} := by
  refine ⟨?x,?_⟩
  swap
  conv =>
    rhs
    rw [← literal_eq]
    reduce

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
def d1 : {v : Row // v = Swift.direct pData grid 1 29984 28570} := by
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
def d2 : {v : Row // v = Swift.direct pData grid 2 28735 28570} := by
  have ht : Swift.threshold pData = 28735 := by decide +kernel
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
def d3 : {v : Row // v = Swift.direct pData grid 3 59969 27320} := by
  refine ⟨?x,?_⟩
  swap
  conv =>
    rhs
    unfold Swift.direct Swift.baseFast
    rw [lg3_eq]
    rw [← literal_eq]
    reduce

