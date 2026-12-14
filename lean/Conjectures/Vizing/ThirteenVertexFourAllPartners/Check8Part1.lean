import Conjectures.Vizing.ThirteenVertexFourAllPartners.EngineC1
import Conjectures.Vizing.ThirteenVertexFourAllPartners.WitnessGen2

namespace Vizing13

def batch_818 : List (ℕ × List (List ℕ)) := [(16395,[[0,1,2,3,4,5,7,6],[0,1,2,3,5,4,6,7],[0,1,3,2,4,5,6,7],[0,2,1,3,4,5,6,7],[0,3,2,1,4,5,6,7],[0,2,3,1,4,5,6,7],[0,3,1,2,4,5,6,7],[0,1,2,3,5,4,7,6],[0,1,3,2,4,5,7,6],[0,1,3,2,5,4,6,7],[0,2,1,3,4,5,7,6],[0,2,1,3,5,4,6,7],[0,3,2,1,4,5,7,6],[0,3,2,1,5,4,6,7],[0,2,3,1,4,5,7,6],[0,2,3,1,5,4,6,7],[0,3,1,2,4,5,7,6],[0,3,1,2,5,4,6,7],[0,1,3,2,5,4,7,6],[0,2,1,3,5,4,7,6],[0,3,2,1,5,4,7,6],[0,2,3,1,5,4,7,6],[0,3,1,2,5,4,7,6]]),(16399,[[0,1,2,3,4,5,7,6],[0,1,2,3,5,4,6,7],[0,2,1,3,4,5,6,7],[0,1,2,3,5,4,7,6],[0,2,1,3,4,5,7,6],[0,2,1,3,5,4,6,7],[0,2,1,3,5,4,7,6]]),(16403,[[0,1,2,3,4,5,7,6],[0,1,2,3,5,4,6,7],[0,1,2,3,5,4,7,6],[1,0,3,2,4,5,6,7],[1,0,3,2,4,5,7,6],[1,0,3,2,5,4,6,7],[1,0,3,2,5,4,7,6]]),(16415,[[0,1,2,3,4,5,7,6],[0,1,2,3,5,4,6,7],[0,1,3,2,4,5,6,7],[1,0,2,3,4,5,6,7],[0,1,2,3,5,4,7,6],[0,1,3,2,4,5,7,6],[0,1,3,2,5,4,6,7],[1,0,2,3,4,5,7,6],[1,0,2,3,5,4,6,7],[1,0,3,2,4,5,6,7],[0,1,3,2,5,4,7,6],[1,0,2,3,5,4,7,6],[1,0,3,2,4,5,7,6],[1,0,3,2,5,4,6,7],[1,0,3,2,5,4,7,6]]),(16417,[[0,1,2,3,4,5,7,6],[0,1,2,3,5,4,6,7],[0,1,3,2,4,5,6,7],[1,0,2,3,4,5,6,7],[0,1,2,3,5,4,7,6],[0,1,3,2,4,5,7,6],[0,1,3,2,5,4,6,7],[0,1,4,5,2,3,6,7],[0,1,4,5,3,2,6,7],[0,1,5,4,2,3,6,7],[0,1,5,4,3,2,6,7],[1,0,2,3,4,5,7,6],[1,0,2,3,5,4,6,7],[1,0,3,2,4,5,6,7],[2,3,0,1,4,5,6,7],[2,3,1,0,4,5,6,7],[3,2,0,1,4,5,6,7],[3,2,1,0,4,5,6,7],[4,5,2,3,0,1,6,7],[4,5,2,3,1,0,6,7],[5,4,2,3,0,1,6,7],[5,4,2,3,1,0,6,7],[0,1,3,2,5,4,7,6],[0,1,4,5,2,3,7,6]]),(16435,[[0,1,2,3,4,5,7,6],[0,1,2,3,5,4,6,7],[0,2,1,3,4,5,6,7],[3,1,2,0,4,5,6,7],[0,1,2,3,5,4,7,6],[0,2,1,3,4,5,7,6],[0,2,1,3,5,4,6,7],[1,0,3,2,4,5,6,7],[1,3,0,2,4,5,6,7],[2,0,3,1,4,5,6,7],[2,3,0,1,4,5,6,7],[3,1,2,0,4,5,7,6],[3,1,2,0,5,4,6,7],[3,2,1,0,4,5,6,7],[0,2,1,3,5,4,7,6],[1,0,3,2,4,5,7,6],[1,0,3,2,5,4,6,7],[1,3,0,2,4,5,7,6],[1,3,0,2,5,4,6,7],[2,0,3,1,4,5,7,6],[2,0,3,1,5,4,6,7],[2,3,0,1,4,5,7,6],[2,3,0,1,5,4,6,7],[3,1,2,0,5,4,7,6]]),(16447,[[0,1,2,3,4,5,7,6],[0,1,2,3,5,4,6,7],[0,1,3,2,4,5,6,7],[0,2,1,3,4,5,6,7],[0,3,2,1,4,5,6,7],[1,0,2,3,4,5,6,7],[2,1,0,3,4,5,6,7],[3,1,2,0,4,5,6,7],[0,2,3,1,4,5,6,7],[0,3,1,2,4,5,6,7],[1,2,0,3,4,5,6,7],[1,3,2,0,4,5,6,7],[2,0,1,3,4,5,6,7],[2,1,3,0,4,5,6,7],[3,0,2,1,4,5,6,7],[3,1,0,2,4,5,6,7],[0,1,2,3,5,4,7,6],[0,1,3,2,4,5,7,6],[0,1,3,2,5,4,6,7],[0,2,1,3,4,5,7,6],[0,2,1,3,5,4,6,7],[0,3,2,1,4,5,7,6],[0,3,2,1,5,4,6,7],[1,0,2,3,4,5,7,6]]),(16479,[[0,1,2,3,4,5,7,6],[0,1,3,2,4,5,6,7],[0,1,3,2,4,5,7,6]]),(16511,[[0,1,2,3,4,5,7,6],[0,1,3,2,4,5,6,7],[0,2,1,3,4,5,6,7],[0,3,2,1,4,5,6,7],[0,2,3,1,4,5,6,7],[0,3,1,2,4,5,6,7],[0,1,3,2,4,5,7,6],[0,2,1,3,4,5,7,6],[0,3,2,1,4,5,7,6],[0,2,3,1,4,5,7,6],[0,3,1,2,4,5,7,6]]),(16523,[[0,1,2,3,4,5,7,6],[0,1,3,2,4,5,6,7],[0,1,3,2,4,5,7,6]]),(16639,[[0,1,2,3,4,5,7,6],[0,1,3,2,4,5,6,7],[1,0,2,3,4,5,6,7],[0,1,3,2,4,5,7,6],[1,0,2,3,4,5,7,6],[1,0,3,2,4,5,6,7],[1,0,3,2,4,5,7,6]]),(16671,[[0,1,2,3,4,5,7,6],[1,0,2,3,4,5,6,7],[1,0,2,3,4,5,7,6]]),(16779,[[0,1,2,3,4,5,7,6],[0,2,1,3,4,5,6,7],[0,2,1,3,4,5,7,6],[4,1,2,5,0,3,6,7],[4,1,2,5,0,3,7,6],[4,2,1,5,0,3,6,7],[4,2,1,5,0,3,7,6]]),(16911,[[0,1,2,3,4,5,7,6],[0,2,1,3,4,5,6,7],[0,2,1,3,4,5,7,6]]),(17183,[[0,1,2,3,4,5,7,6],[0,1,3,2,4,5,6,7],[1,0,2,3,4,5,6,7],[0,1,3,2,4,5,7,6],[1,0,2,3,4,5,7,6],[1,0,3,2,4,5,6,7],[1,0,3,2,4,5,7,6]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_818 : PLift (∀ p ∈ batch_818, SeedCov 8 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 8 batch_818 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

def batch_819 : List (ℕ × List (List ℕ)) := [(18527,[[0,1,2,3,4,5,7,6],[0,1,3,2,4,5,6,7],[0,1,3,2,4,5,7,6],[1,0,2,3,5,4,6,7],[1,0,2,3,5,4,7,6],[1,0,3,2,5,4,6,7],[1,0,3,2,5,4,7,6]]),(18559,[[0,1,2,3,4,5,7,6],[0,1,3,2,4,5,6,7],[0,1,3,2,4,5,7,6],[1,0,2,3,5,4,6,7],[1,0,2,3,5,4,7,6],[1,0,3,2,5,4,6,7],[1,0,3,2,5,4,7,6]]),(18783,[[0,1,2,3,4,5,7,6]]),(19295,[[0,1,2,3,4,5,7,6],[0,1,3,2,4,5,6,7],[0,4,2,3,1,5,6,7],[0,1,3,2,4,5,7,6],[0,4,2,3,1,5,7,6],[0,4,3,2,1,5,6,7],[0,4,3,2,1,5,7,6]]),(20575,[[0,1,2,3,4,5,7,6]]),(20619,[[0,1,2,3,4,5,7,6],[0,2,1,3,5,4,6,7],[0,2,1,3,5,4,7,6]]),(20735,[[0,1,2,3,4,5,7,6],[1,0,2,3,4,5,6,7],[1,0,2,3,4,5,7,6]]),(24655,[[0,1,2,3,4,5,7,6],[0,1,2,4,3,5,6,7],[0,2,1,3,4,5,6,7],[0,1,2,4,3,5,7,6],[0,2,1,3,4,5,7,6],[0,2,1,4,3,5,6,7],[0,2,1,4,3,5,7,6]]),(24719,[[0,1,2,3,4,5,7,6],[1,0,2,4,3,5,6,7],[1,0,2,4,3,5,7,6]]),(24851,[[0,1,2,3,4,5,7,6],[0,2,1,4,3,5,6,7],[3,1,5,0,4,2,6,7],[4,5,2,3,0,1,6,7],[0,2,1,4,3,5,7,6],[1,0,3,2,5,4,6,7],[1,3,0,5,2,4,6,7],[2,0,4,1,5,3,6,7],[2,4,0,5,1,3,6,7],[3,1,5,0,4,2,7,6],[3,5,1,4,0,2,6,7],[4,2,5,0,3,1,6,7],[4,5,2,3,0,1,7,6],[5,3,4,1,2,0,6,7],[5,4,3,2,1,0,6,7],[1,0,3,2,5,4,7,6],[1,3,0,5,2,4,7,6],[2,0,4,1,5,3,7,6],[2,4,0,5,1,3,7,6],[3,5,1,4,0,2,7,6],[4,2,5,0,3,1,7,6],[5,3,4,1,2,0,7,6],[5,4,3,2,1,0,7,6]]),(24863,[[0,1,2,3,4,5,7,6],[1,0,2,3,4,5,6,7],[0,1,3,2,5,4,6,7],[1,0,2,3,4,5,7,6],[0,1,3,2,5,4,7,6],[1,0,3,2,5,4,6,7],[1,0,3,2,5,4,7,6]]),(24927,[[0,1,2,3,4,5,7,6],[0,2,1,4,3,5,6,7],[0,2,1,4,3,5,7,6]]),(24971,[[0,1,2,3,4,5,7,6],[0,2,1,3,4,5,6,7],[0,2,1,3,4,5,7,6],[4,1,2,5,0,3,6,7],[4,1,2,5,0,3,7,6],[4,2,1,5,0,3,6,7],[4,2,1,5,0,3,7,6]]),(25087,[[0,1,2,3,4,5,7,6],[0,1,2,4,3,5,6,7],[0,2,1,3,4,5,6,7],[1,0,2,3,4,5,6,7],[2,1,0,3,4,5,6,7],[1,2,0,3,4,5,6,7],[2,0,1,3,4,5,6,7],[0,1,2,4,3,5,7,6],[0,2,1,3,4,5,7,6],[0,2,1,4,3,5,6,7],[1,0,2,3,4,5,7,6],[1,0,2,4,3,5,6,7],[2,1,0,3,4,5,7,6],[2,1,0,4,3,5,6,7],[1,2,0,3,4,5,7,6],[1,2,0,4,3,5,6,7],[2,0,1,3,4,5,7,6],[2,0,1,4,3,5,6,7],[0,2,1,4,3,5,7,6],[1,0,2,4,3,5,7,6],[2,1,0,4,3,5,7,6],[1,2,0,4,3,5,7,6],[2,0,1,4,3,5,7,6]]),(25095,[[0,1,2,3,4,5,7,6],[0,1,2,3,5,4,6,7],[0,1,2,4,3,5,6,7],[0,1,2,5,4,3,6,7],[0,2,1,3,4,5,6,7],[1,0,2,3,4,5,6,7],[2,1,0,3,4,5,6,7],[0,1,2,4,5,3,6,7],[0,1,2,5,3,4,6,7],[1,2,0,3,4,5,6,7],[2,0,1,3,4,5,6,7],[0,1,2,3,5,4,7,6],[0,1,2,4,3,5,7,6],[0,1,2,5,4,3,7,6],[0,2,1,3,4,5,7,6],[0,2,1,3,5,4,6,7],[0,2,1,4,3,5,6,7],[0,2,1,5,4,3,6,7],[1,0,2,3,4,5,7,6],[1,0,2,3,5,4,6,7],[1,0,2,4,3,5,6,7],[1,0,2,5,4,3,6,7],[2,1,0,3,4,5,7,6],[2,1,0,3,5,4,6,7]]),(25103,[[0,1,2,3,4,5,7,6],[0,1,2,3,5,4,6,7],[0,2,1,3,4,5,6,7],[0,1,2,3,5,4,7,6],[0,2,1,3,4,5,7,6],[0,2,1,3,5,4,6,7],[0,2,1,3,5,4,7,6],[3,4,5,0,1,2,6,7],[3,4,5,0,2,1,6,7],[3,5,4,0,1,2,6,7],[3,5,4,0,2,1,6,7],[3,4,5,0,1,2,7,6],[3,4,5,0,2,1,7,6],[3,5,4,0,1,2,7,6],[3,5,4,0,2,1,7,6]]),(25231,[[0,1,2,3,4,5,7,6],[1,0,2,4,3,5,6,7],[1,0,2,4,3,5,7,6],[3,4,5,0,1,2,6,7],[4,3,5,1,0,2,6,7],[3,4,5,0,1,2,7,6],[4,3,5,1,0,2,7,6]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_819 : PLift (∀ p ∈ batch_819, SeedCov 8 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 8 batch_819 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

def batch_825 : List (ℕ × List (List ℕ)) := [(530827,[[0,2,1,3,4,5,6,7],[4,1,2,6,0,5,3,7],[4,2,1,6,0,5,3,7]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_825 : PLift (∀ p ∈ batch_825, SeedCov 8 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 8 batch_825 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

def batch_829 : List (ℕ × List (List ℕ)) := [(540735,[[0,1,2,3,4,6,5,7],[0,1,3,2,4,5,6,7],[0,2,1,3,4,5,6,7],[0,3,2,1,4,5,6,7],[1,0,2,3,4,5,6,7],[2,1,0,3,4,5,6,7],[3,1,2,0,4,5,6,7],[0,2,3,1,4,5,6,7],[0,3,1,2,4,5,6,7],[1,2,0,3,4,5,6,7],[1,3,2,0,4,5,6,7],[2,0,1,3,4,5,6,7],[2,1,3,0,4,5,6,7],[3,0,2,1,4,5,6,7],[3,1,0,2,4,5,6,7],[0,1,3,2,4,6,5,7],[0,2,1,3,4,6,5,7],[0,3,2,1,4,6,5,7],[1,0,2,3,4,6,5,7],[1,0,3,2,4,5,6,7],[1,2,3,0,4,5,6,7],[1,3,0,2,4,5,6,7],[2,0,3,1,4,5,6,7],[2,1,0,3,4,6,5,7]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_829 : PLift (∀ p ∈ batch_829, SeedCov 8 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 8 batch_829 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

def batch_832 : List (ℕ × List (List ℕ)) := [(551263,[]),(553055,[[0,1,3,2,4,5,6,7]]),(553215,[[0,1,3,2,4,5,6,7],[1,0,2,3,4,5,6,7],[1,0,3,2,4,5,6,7]]),(600143,[[0,1,2,4,3,6,5,7],[1,0,2,5,6,3,4,7],[1,0,2,6,5,4,3,7]]),(600655,[[0,1,2,4,3,6,5,7]]),(604235,[[0,1,3,2,4,5,6,7]]),(657503,[]),(657547,[[1,0,4,5,2,3,6,7]]),(665679,[[0,2,1,4,3,6,5,7]]),(665951,[[0,2,1,4,3,6,5,7]]),(666191,[[0,3,4,1,2,5,6,7],[0,2,1,4,3,6,5,7],[0,4,3,2,1,6,5,7]]),(667743,[]),(667871,[[1,0,2,3,4,5,6,7],[0,1,2,4,3,6,5,7],[1,0,2,4,3,6,5,7]]),(673887,[]),(673919,[[0,2,1,3,4,6,5,7]]),(675935,[[0,1,2,3,4,6,5,7]]),(684127,[]),(735307,[[0,2,1,3,4,5,6,7],[0,1,2,4,3,6,5,7],[0,2,1,4,3,6,5,7]]),(788559,[[0,1,2,4,3,5,6,7]]),(788831,[]),(790671,[[1,0,2,4,3,5,6,7]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_832 : PLift (∀ p ∈ batch_832, SeedCov 8 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 8 batch_832 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

def batch_833 : List (ℕ × List (List ℕ)) := [(791183,[[1,0,2,4,3,5,6,7]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_833 : PLift (∀ p ∈ batch_833, SeedCov 8 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 8 batch_833 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

def batch_836 : List (ℕ × List (List ℕ)) := [(811151,[[0,1,2,3,4,6,5,7],[1,0,2,4,3,5,6,7],[1,0,2,4,3,6,5,7]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_836 : PLift (∀ p ∈ batch_836, SeedCov 8 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 8 batch_836 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

def batch_837 : List (ℕ × List (List ℕ)) := [(811359,[[0,1,2,3,4,6,5,7],[0,2,1,4,3,5,6,7],[0,2,1,4,3,6,5,7]]),(813135,[[0,1,2,4,3,5,6,7]]),(817231,[[0,1,2,4,3,5,6,7],[0,2,1,3,4,5,6,7],[5,1,2,3,4,0,6,7],[0,2,1,4,3,5,6,7],[5,1,2,4,3,0,6,7],[5,2,1,3,4,0,6,7],[5,2,1,4,3,0,6,7]]),(878671,[[0,1,2,3,4,6,5,7],[0,1,2,4,3,5,6,7],[0,1,2,4,3,6,5,7],[1,0,2,5,6,3,4,7],[1,0,2,5,6,4,3,7],[1,0,2,6,5,3,4,7],[1,0,2,6,5,4,3,7]]),(919647,[[0,1,3,2,4,5,6,7]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_837 : PLift (∀ p ∈ batch_837, SeedCov 8 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 8 batch_837 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

def batch_845 : List (ℕ × List (List ℕ)) := [(1190479,[]),(1192031,[]),(1192159,[[1,0,2,3,4,5,6,7]]),(1200223,[]),(1206351,[[0,1,2,4,3,5,6,7]]),(1206623,[]),(1208415,[]),(1208543,[[0,1,2,4,3,5,6,7],[1,0,2,3,4,5,6,7],[1,0,2,4,3,5,6,7]]),(1251403,[[0,1,2,3,4,6,5,7],[0,1,2,4,3,5,6,7],[0,2,1,3,4,5,6,7],[0,1,2,4,3,6,5,7],[0,2,1,3,4,6,5,7],[0,2,1,4,3,5,6,7],[0,2,1,4,3,6,5,7]]),(1312847,[]),(1313119,[]),(1313163,[[1,0,4,5,2,3,6,7]]),(1313359,[[0,3,4,1,2,6,5,7]]),(1314911,[[0,1,3,2,4,6,5,7]]),(1315039,[[1,0,2,3,4,5,6,7],[0,1,3,2,4,6,5,7],[1,0,3,2,4,6,5,7]]),(1315071,[[1,0,2,3,4,5,6,7],[0,1,3,2,4,6,5,7],[1,0,3,2,4,6,5,7]]),(1315471,[]),(1316939,[[0,2,1,3,4,5,6,7]]),(1316943,[[0,2,1,3,4,5,6,7]]),(1317455,[[0,2,1,3,4,5,6,7]]),(1317727,[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_845 : PLift (∀ p ∈ batch_845, SeedCov 8 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 8 batch_845 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

def batch_858 : List (ℕ × List (List ℕ)) := [(1597727,[[1,0,2,3,4,5,6,7],[0,1,3,2,5,4,6,7],[1,0,3,2,5,4,6,7]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_858 : PLift (∀ p ∈ batch_858, SeedCov 8 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 8 batch_858 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

def batch_859 : List (ℕ × List (List ℕ)) := [(1599839,[[1,0,3,2,5,4,6,7]]),(1601631,[[0,1,3,2,4,5,6,7]]),(1601791,[[0,1,3,2,4,5,6,7],[1,0,2,3,4,5,6,7],[1,0,3,2,4,5,6,7],[2,3,0,1,5,4,6,7],[2,3,1,0,5,4,6,7],[3,2,0,1,5,4,6,7],[3,2,1,0,5,4,6,7]]),(1649231,[[0,1,2,4,3,6,5,7],[1,0,2,5,6,3,4,7],[1,0,2,6,5,4,3,7]]),(1706079,[[1,0,2,3,5,4,6,7]]),(1714255,[[0,2,1,4,3,6,5,7]]),(1714527,[[0,2,1,4,3,6,5,7]]),(1714767,[[0,3,4,1,2,5,6,7],[0,2,1,4,3,6,5,7],[0,4,3,2,1,6,5,7]]),(1716319,[]),(1716447,[[1,0,2,3,4,5,6,7],[0,1,2,4,3,6,5,7],[1,0,2,4,3,6,5,7]]),(1722463,[[1,0,2,3,5,4,6,7]]),(1722495,[[0,2,1,3,4,6,5,7],[1,0,2,3,5,4,6,7],[2,1,0,3,6,5,4,7],[1,2,0,3,5,6,4,7],[2,0,1,3,6,4,5,7]]),(1724511,[[0,1,2,3,4,6,5,7]]),(1732703,[[5,6,2,4,3,0,1,7]]),(1837135,[[0,1,2,4,3,5,6,7]]),(1837407,[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_859 : PLift (∀ p ∈ batch_859, SeedCov 8 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 8 batch_859 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

def batch_860 : List (ℕ × List (List ℕ)) := [(1839247,[[0,2,1,3,5,4,6,7],[1,0,2,4,3,5,6,7],[2,1,0,5,4,3,6,7],[1,2,0,4,5,3,6,7],[2,0,1,5,3,4,6,7]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_860 : PLift (∀ p ∈ batch_860, SeedCov 8 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 8 batch_860 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

def batch_864 : List (ℕ × List (List ℕ)) := [(8521867,[[0,1,2,3,4,5,7,6],[0,1,2,3,5,4,6,7],[0,1,2,3,5,4,7,6],[0,2,1,3,6,7,4,5],[0,2,1,3,6,7,5,4],[0,2,1,3,7,6,4,5],[0,2,1,3,7,6,5,4]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_864 : PLift (∀ p ∈ batch_864, SeedCov 8 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 8 batch_864 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

def batch_867 : List (ℕ × List (List ℕ)) := [(9062495,[]),(9267279,[[0,1,2,3,4,6,5,7],[0,1,2,4,3,5,6,7],[0,1,2,4,3,6,5,7],[1,0,2,5,6,3,4,7],[1,0,2,5,6,4,3,7],[1,0,2,6,5,3,4,7],[1,0,2,6,5,4,3,7]]),(9308255,[]),(9324639,[]),(9504843,[[0,1,2,3,4,6,5,7],[0,1,2,4,3,5,6,7],[0,1,2,4,3,6,5,7]]),(9505359,[[0,1,2,3,4,6,5,7],[0,1,2,4,3,5,6,7],[0,1,2,4,3,6,5,7],[1,0,2,5,6,3,4,7],[1,0,2,5,6,4,3,7],[1,0,2,6,5,3,4,7],[1,0,2,6,5,4,3,7]]),(9508939,[[0,1,2,4,3,5,6,7]]),(9513551,[[1,0,2,5,6,3,4,7]]),(9771083,[]),(10037839,[[0,1,2,4,3,6,5,7],[1,0,2,5,6,3,4,7],[1,0,2,6,5,4,3,7]]),(10094687,[[1,0,2,3,5,4,6,7]]),(10111071,[[1,0,2,3,5,4,6,7]]),(16844879,[[0,1,2,3,4,6,5,7]]),(16848971,[]),(16853071,[]),(16910411,[[0,1,3,2,4,5,7,6],[0,2,1,3,4,6,5,7],[0,3,2,1,4,7,6,5],[0,2,3,1,4,6,7,5],[0,3,1,2,4,7,5,6]]),(16910415,[[0,2,1,3,4,6,5,7]]),(16910431,[[0,1,3,2,4,5,7,6],[1,0,2,3,5,4,6,7],[1,0,3,2,5,4,7,6]]),(16910463,[[0,1,3,2,4,5,7,6],[0,2,1,3,4,6,5,7],[0,3,2,1,4,7,6,5],[1,0,2,3,5,4,6,7],[2,1,0,3,6,5,4,7],[3,1,2,0,7,5,6,4],[0,2,3,1,4,6,7,5],[0,3,1,2,4,7,5,6],[1,2,0,3,5,6,4,7],[1,3,2,0,5,7,6,4],[2,0,1,3,6,4,5,7],[2,1,3,0,6,5,7,4],[3,0,2,1,7,4,6,5],[3,1,0,2,7,5,4,6],[1,0,3,2,5,4,7,6],[1,2,3,0,5,6,7,4],[1,3,0,2,5,7,4,6],[2,0,3,1,6,4,7,5],[2,3,0,1,6,7,4,5],[2,3,1,0,6,7,5,4],[3,0,1,2,7,4,5,6],[3,2,0,1,7,6,4,5],[3,2,1,0,7,6,5,4]]),(16910475,[[0,1,2,3,5,4,6,7],[0,1,3,2,4,5,7,6],[0,1,3,2,5,4,7,6]]),(16910687,[]),(16910731,[[0,2,1,3,4,6,5,7]]),(16910927,[[0,2,1,3,4,6,5,7]]),(16911199,[[0,1,3,2,4,5,7,6]]),(16912479,[[0,1,2,3,4,6,5,7]]),(16912607,[[0,1,2,3,4,6,5,7],[1,0,2,3,4,5,6,7],[1,0,2,3,4,6,5,7]]),(16918607,[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_867 : PLift (∀ p ∈ batch_867, SeedCov 8 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 8 batch_867 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

def batch_871 : List (ℕ × List (List ℕ)) := [(17043599,[[0,1,2,3,4,5,7,6],[0,2,1,3,5,4,6,7],[0,2,1,3,5,4,7,6]]),(17045583,[[0,1,2,3,4,5,7,6],[0,2,1,3,4,5,6,7],[0,2,1,3,4,5,7,6]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_871 : PLift (∀ p ∈ batch_871, SeedCov 8 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 8 batch_871 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

def batch_876 : List (ℕ × List (List ℕ)) := [(18090379,[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_876 : PLift (∀ p ∈ batch_876, SeedCov 8 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 8 batch_876 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

def batch_885 : List (ℕ × List (List ℕ)) := [(33822795,[[0,2,1,3,4,5,6,7],[0,1,2,4,3,5,7,6],[0,2,1,4,3,5,7,6]]),(33822799,[[0,2,1,3,4,5,6,7],[0,1,2,4,3,5,7,6],[0,2,1,4,3,5,7,6]]),(33823071,[[0,2,1,4,3,5,7,6]]),(33823115,[[0,2,1,3,4,5,6,7]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_885 : PLift (∀ p ∈ batch_885, SeedCov 8 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 8 batch_885 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

def batch_891 : List (ℕ × List (List ℕ)) := [(34087439,[[0,1,2,3,4,5,7,6],[0,2,1,3,4,5,6,7],[0,2,1,3,4,5,7,6]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_891 : PLift (∀ p ∈ batch_891, SeedCov 8 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 8 batch_891 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

def batch_892 : List (ℕ × List (List ℕ)) := [(34089039,[[0,1,2,3,4,5,7,6]]),(34091103,[[0,1,2,3,4,5,7,6],[0,1,3,2,4,5,6,7],[0,1,3,2,4,5,7,6]]),(34222175,[]),(34351183,[]),(34738271,[[0,1,2,3,4,6,5,7]]),(34744399,[]),(34744911,[]),(34746463,[]),(34754655,[]),(34762847,[]),(34867279,[]),(34867551,[]),(34869343,[[0,1,3,2,4,6,5,7]]),(34869471,[[1,0,2,3,4,5,6,7],[0,1,3,2,4,6,5,7],[1,0,3,2,4,6,5,7]]),(34869503,[[1,0,2,3,4,5,6,7],[0,1,3,2,4,6,5,7],[1,0,3,2,4,6,5,7]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_892 : PLift (∀ p ∈ batch_892, SeedCov 8 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 8 batch_892 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

def batch_896 : List (ℕ × List (List ℕ)) := [(34875471,[]),(34885727,[]),(34889807,[[0,2,1,3,4,5,6,7]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_896 : PLift (∀ p ∈ batch_896, SeedCov 8 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 8 batch_896 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

def batch_897 : List (ℕ × List (List ℕ)) := [(34889871,[[3,5,6,0,4,1,2,7]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_897 : PLift (∀ p ∈ batch_897, SeedCov 8 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 8 batch_897 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

def batch_900 : List (ℕ × List (List ℕ)) := [(35137615,[]),(35139679,[[0,1,3,2,4,5,6,7]]),(35270751,[]),(35399759,[]),(42018895,[]),(42276939,[[0,2,1,4,3,5,7,6]]),(42281039,[[0,1,2,3,4,6,5,7]]),(42297423,[]),(42338399,[]),(42354783,[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_900 : PLift (∀ p ∈ batch_900, SeedCov 8 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 8 batch_900 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

def batch_902 : List (ℕ × List (List ℕ)) := [(43325515,[]),(50403403,[[0,1,2,4,3,5,6,7]]),(50464847,[[0,1,2,4,3,5,6,7],[0,2,1,3,4,6,5,7],[0,2,1,4,3,6,5,7]]),(50465119,[[0,2,1,4,3,6,5,7]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_902 : PLift (∀ p ∈ batch_902, SeedCov 8 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 8 batch_902 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

def batch_903 : List (ℕ × List (List ℕ)) := [(50465163,[[0,2,1,3,4,6,5,7],[4,1,2,7,0,5,6,3],[4,2,1,7,0,6,5,3]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_903 : PLift (∀ p ∈ batch_903, SeedCov 8 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 8 batch_903 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

def batch_904 : List (ℕ × List (List ℕ)) := [(50473039,[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_904 : PLift (∀ p ∈ batch_904, SeedCov 8 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 8 batch_904 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

def batch_908 : List (ℕ × List (List ℕ)) := [(51124303,[[0,1,2,3,4,5,7,6],[0,1,2,4,3,5,6,7],[0,2,1,3,4,5,6,7],[0,1,2,4,3,5,7,6],[0,2,1,3,4,5,7,6],[0,2,1,4,3,5,6,7],[0,2,1,4,3,5,7,6]]),(51451979,[[0,1,2,4,3,5,6,7]]),(51513423,[[0,1,2,4,3,5,6,7],[0,2,1,3,4,6,5,7],[0,2,1,4,3,6,5,7]]),(51513695,[[0,2,1,4,3,6,5,7]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_908 : PLift (∀ p ∈ batch_908, SeedCov 8 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 8 batch_908 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

def batch_909 : List (ℕ × List (List ℕ)) := [(51513739,[[0,2,1,3,4,6,5,7],[4,1,2,7,0,5,6,3],[1,0,4,5,2,3,7,6],[1,4,0,5,2,7,3,6],[2,0,4,6,1,3,7,5],[2,4,0,6,1,7,3,5],[4,2,1,7,0,6,5,3]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_909 : PLift (∀ p ∈ batch_909, SeedCov 8 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 8 batch_909 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

def batch_912 : List (ℕ × List (List ℕ)) := [(51537999,[[0,1,2,4,3,5,6,7]]),(51583051,[[0,1,2,3,4,6,5,7],[0,1,2,4,3,5,6,7],[0,2,1,3,4,5,6,7],[0,1,2,4,3,6,5,7],[0,2,1,3,4,6,5,7],[0,2,1,4,3,5,6,7],[0,2,1,4,3,6,5,7]]),(51775839,[]),(52045903,[[0,2,1,4,3,6,5,7]]),(52168783,[[0,1,2,4,3,5,6,7]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_912 : PLift (∀ p ∈ batch_912, SeedCov 8 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 8 batch_912 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

def batch_913 : List (ℕ × List (List ℕ)) := [(52170895,[[1,0,2,4,3,5,6,7]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_913 : PLift (∀ p ∈ batch_913, SeedCov 8 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 8 batch_913 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

def batch_919 : List (ℕ × List (List ℕ)) := [(67395727,[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_919 : PLift (∀ p ∈ batch_919, SeedCov 8 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 8 batch_919 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

def batch_924 : List (ℕ × List (List ℕ)) := [(67641695,[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_924 : PLift (∀ p ∈ batch_924, SeedCov 8 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 8 batch_924 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

def batch_926 : List (ℕ × List (List ℕ)) := [(67641863,[[0,2,1,3,4,5,6,7],[1,0,2,3,4,5,6,7],[2,1,0,3,4,5,6,7],[1,2,0,3,4,5,6,7],[2,0,1,3,4,5,6,7],[0,1,2,3,5,4,7,6],[0,2,1,3,5,4,7,6],[1,0,2,3,5,4,7,6],[2,1,0,3,5,4,7,6],[1,2,0,3,5,4,7,6],[2,0,1,3,5,4,7,6]]),(67641871,[[0,2,1,3,4,5,6,7],[0,1,2,3,5,4,7,6],[0,2,1,3,5,4,7,6]]),(67641999,[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_926 : PLift (∀ p ∈ batch_926, SeedCov 8 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 8 batch_926 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

def batch_932 : List (ℕ × List (List ℕ)) := [(67661919,[[0,1,3,2,4,5,6,7]]),(67709519,[]),(67766367,[]),(67774543,[]),(67775055,[[0,3,4,1,2,5,6,7]]),(67776607,[]),(67782751,[]),(67784799,[]),(67897423,[[0,1,2,4,3,5,6,7]]),(67897695,[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_932 : PLift (∀ p ∈ batch_932, SeedCov 8 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 8 batch_932 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

def batch_939 : List (ℕ × List (List ℕ)) := [(67920223,[[0,2,1,4,3,5,6,7]]),(67921999,[[0,1,2,4,3,5,6,7]]),(68028511,[[0,1,3,2,4,5,6,7]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_939 : PLift (∀ p ∈ batch_939, SeedCov 8 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 8 batch_939 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

def batch_942 : List (ℕ × List (List ℕ)) := [(68157727,[[0,1,2,3,4,5,7,6],[1,0,2,3,4,5,6,7],[1,0,2,3,4,5,7,6]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_942 : PLift (∀ p ∈ batch_942, SeedCov 8 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 8 batch_942 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

def batch_946 : List (ℕ × List (List ℕ)) := [(68158347,[[0,1,2,3,4,5,7,6],[0,1,3,2,4,5,6,7],[0,2,1,3,4,5,6,7],[0,3,2,1,4,5,6,7],[4,1,2,3,0,5,6,7],[0,2,3,1,4,5,6,7],[0,3,1,2,4,5,6,7],[0,1,3,2,4,5,7,6],[0,2,1,3,4,5,7,6],[0,3,2,1,4,5,7,6],[4,1,2,3,0,5,7,6],[4,1,3,2,0,5,6,7],[4,2,1,3,0,5,6,7],[4,3,2,1,0,5,6,7],[0,2,3,1,4,5,7,6],[0,3,1,2,4,5,7,6],[4,2,3,1,0,5,6,7],[4,3,1,2,0,5,6,7],[4,1,3,2,0,5,7,6],[4,2,1,3,0,5,7,6],[4,3,2,1,0,5,7,6],[4,2,3,1,0,5,7,6],[4,3,1,2,0,5,7,6]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_946 : PLift (∀ p ∈ batch_946, SeedCov 8 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 8 batch_946 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

def batch_956 : List (ℕ × List (List ℕ)) := [(84019791,[]),(84021343,[]),(84021471,[[1,0,2,3,4,5,6,7]]),(84027471,[]),(84037727,[]),(84088907,[[0,2,1,3,4,5,6,7]]),(84486223,[[1,0,2,5,6,3,4,7]]),(84543583,[[1,0,3,2,5,4,7,6]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_956 : PLift (∀ p ∈ batch_956, SeedCov 8 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 8 batch_956 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

def batch_958 : List (ℕ × List (List ℕ)) := [(84551759,[]),(84559967,[[1,0,3,2,5,4,7,6]]),(84562015,[]),(84674639,[]),(84674911,[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_958 : PLift (∀ p ∈ batch_958, SeedCov 8 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 8 batch_958 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

def batch_959 : List (ℕ × List (List ℕ)) := [(84676751,[[0,2,1,3,5,4,7,6]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_959 : PLift (∀ p ∈ batch_959, SeedCov 8 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 8 batch_959 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

def batch_965 : List (ℕ × List (List ℕ)) := [(100929675,[[0,2,1,3,5,4,6,7]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_965 : PLift (∀ p ∈ batch_965, SeedCov 8 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 8 batch_965 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

def batch_968 : List (ℕ × List (List ℕ)) := [(100935759,[]),(100939855,[[0,2,1,3,4,5,6,7],[5,1,2,3,7,0,6,4],[5,2,1,3,7,0,6,4]]),(100997195,[]),(101001295,[]),(101058655,[[0,1,3,2,4,5,6,7],[1,0,2,3,5,4,6,7],[1,0,3,2,5,4,6,7]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_968 : PLift (∀ p ∈ batch_968, SeedCov 8 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 8 batch_968 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

def batch_972 : List (ℕ × List (List ℕ)) := [(102244879,[[0,1,2,3,4,5,7,6],[0,1,2,3,5,4,6,7],[0,2,1,3,4,5,6,7],[0,1,2,3,5,4,7,6],[0,2,1,3,4,5,7,6],[0,2,1,3,5,4,6,7],[0,2,1,3,5,4,7,6]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_972 : PLift (∀ p ∈ batch_972, SeedCov 8 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 8 batch_972 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

def batch_973 : List (ℕ × List (List ℕ)) := [(109389903,[]),(117512267,[[0,1,2,4,3,5,6,7]]),(117643339,[[0,1,2,4,3,5,6,7],[0,2,1,3,4,5,6,7],[0,2,1,4,3,5,6,7]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_973 : PLift (∀ p ∈ batch_973, SeedCov 8 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 8 batch_973 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

def batch_977 : List (ℕ × List (List ℕ)) := [(134220367,[[0,1,2,3,4,5,7,6],[0,1,2,4,3,5,6,7],[0,1,2,4,3,5,7,6]]),(134220639,[[0,1,2,3,4,5,7,6],[0,1,3,2,4,5,6,7],[0,1,3,2,4,5,7,6]]),(134221919,[[0,1,2,3,4,5,7,6]]),(134221963,[[0,1,2,3,4,5,7,6],[0,2,1,3,5,4,6,7],[0,2,1,3,5,4,7,6]]),(134221967,[[0,1,2,3,4,5,7,6],[0,2,1,3,5,4,6,7],[1,0,2,4,3,5,6,7],[2,1,0,5,4,3,6,7],[0,2,1,3,5,4,7,6],[1,0,2,4,3,5,7,6],[1,2,0,4,5,3,6,7],[2,0,1,5,3,4,6,7],[2,1,0,5,4,3,7,6],[1,2,0,4,5,3,7,6],[2,0,1,5,3,4,7,6]]),(134222047,[[0,1,2,3,4,5,7,6],[0,1,2,4,3,5,6,7],[1,0,2,3,4,5,6,7],[0,1,2,4,3,5,7,6],[1,0,2,3,4,5,7,6],[1,0,2,4,3,5,6,7],[1,0,2,4,3,5,7,6]]),(134222079,[[0,1,2,3,4,5,7,6],[1,0,2,3,4,5,6,7],[1,0,2,3,4,5,7,6]]),(134222479,[[0,1,2,3,4,5,7,6],[1,0,2,4,3,5,6,7],[1,0,2,4,3,5,7,6]]),(134223947,[[0,1,2,3,4,5,7,6],[0,1,2,4,3,5,6,7],[0,2,1,3,4,5,6,7],[0,1,2,4,3,5,7,6],[0,2,1,3,4,5,7,6],[0,2,1,4,3,5,6,7],[0,2,1,4,3,5,7,6]]),(134223951,[[0,1,2,3,4,5,7,6],[0,1,2,4,3,5,6,7],[0,2,1,3,4,5,6,7],[0,1,2,4,3,5,7,6],[0,2,1,3,4,5,7,6],[0,2,1,4,3,5,6,7],[0,2,1,4,3,5,7,6]]),(134224223,[[0,1,2,3,4,5,7,6],[0,2,1,4,3,5,6,7],[1,0,2,3,5,4,6,7],[2,1,0,5,4,3,6,7],[0,2,1,4,3,5,7,6],[1,0,2,3,5,4,7,6],[1,2,0,5,3,4,6,7],[2,0,1,4,5,3,6,7],[2,1,0,5,4,3,7,6],[1,2,0,5,3,4,7,6],[2,0,1,4,5,3,7,6]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_977 : PLift (∀ p ∈ batch_977, SeedCov 8 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 8 batch_977 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

def batch_978 : List (ℕ × List (List ℕ)) := [(134224267,[[0,1,2,3,4,5,7,6],[0,1,2,3,5,4,6,7],[0,2,1,3,4,5,6,7],[0,1,2,3,5,4,7,6],[0,2,1,3,4,5,7,6],[0,2,1,3,5,4,6,7],[0,2,1,3,5,4,7,6]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_978 : PLift (∀ p ∈ batch_978, SeedCov 8 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 8 batch_978 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

def batch_979 : List (ℕ × List (List ℕ)) := [(134224463,[[0,1,2,3,4,5,7,6],[0,1,2,4,3,5,6,7],[0,2,1,3,4,5,6,7],[0,1,2,4,3,5,7,6],[0,2,1,3,4,5,7,6],[0,2,1,4,3,5,6,7],[0,2,1,4,3,5,7,6]]),(134224735,[[0,1,2,3,4,5,7,6],[0,2,1,4,3,5,6,7],[0,2,1,4,3,5,7,6]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_979 : PLift (∀ p ∈ batch_979, SeedCov 8 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 8 batch_979 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

def batch_985 : List (ℕ × List (List ℕ)) := [(134228363,[[0,1,2,3,4,5,7,6],[0,1,3,2,5,4,6,7],[0,1,3,2,5,4,7,6],[1,0,4,5,2,3,6,7],[1,0,5,4,3,2,6,7],[1,0,4,5,2,3,7,6],[1,0,5,4,3,2,7,6]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_985 : PLift (∀ p ∈ batch_985, SeedCov 8 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 8 batch_985 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

def batch_986 : List (ℕ × List (List ℕ)) := [(134228559,[[0,1,2,3,4,5,7,6],[0,3,4,1,2,5,6,7],[0,3,4,1,2,5,7,6]]),(134230111,[[0,1,2,3,4,5,7,6],[0,1,3,2,4,5,6,7],[0,1,3,2,4,5,7,6]]),(134230239,[[0,1,2,3,4,5,7,6],[0,1,3,2,4,5,6,7],[1,0,2,3,4,5,6,7],[0,1,3,2,4,5,7,6],[1,0,2,3,4,5,7,6],[1,0,3,2,4,5,6,7],[1,0,3,2,4,5,7,6]]),(134230271,[[0,1,2,3,4,5,7,6],[0,1,3,2,4,5,6,7],[1,0,2,3,4,5,6,7],[0,1,3,2,4,5,7,6],[1,0,2,3,4,5,7,6],[1,0,3,2,4,5,6,7],[1,0,3,2,4,5,7,6],[2,3,0,1,5,4,6,7],[2,3,1,0,5,4,6,7],[3,2,0,1,5,4,6,7],[3,2,1,0,5,4,6,7],[2,3,0,1,5,4,7,6],[2,3,1,0,5,4,7,6],[3,2,0,1,5,4,7,6],[3,2,1,0,5,4,7,6]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_986 : PLift (∀ p ∈ batch_986, SeedCov 8 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 8 batch_986 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

def batch_992 : List (ℕ × List (List ℕ)) := [(134234911,[[0,1,2,3,4,5,7,6],[0,1,3,2,4,5,6,7],[1,0,2,3,4,5,6,7],[0,1,3,2,4,5,7,6],[1,0,2,3,4,5,7,6],[1,0,3,2,4,5,6,7],[1,0,3,2,4,5,7,6]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_992 : PLift (∀ p ∈ batch_992, SeedCov 8 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 8 batch_992 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

def batch_998 : List (ℕ × List (List ℕ)) := [(134242823,[[0,1,2,3,4,5,7,6],[0,1,2,3,5,4,6,7],[0,1,2,4,3,5,6,7],[0,1,2,5,4,3,6,7],[0,2,1,3,4,5,6,7],[1,0,2,3,4,5,6,7],[2,1,0,3,4,5,6,7],[0,1,2,4,5,3,6,7],[0,1,2,5,3,4,6,7],[1,2,0,3,4,5,6,7],[2,0,1,3,4,5,6,7],[0,1,2,3,5,4,7,6],[0,1,2,4,3,5,7,6],[0,1,2,5,4,3,7,6],[0,2,1,3,4,5,7,6],[0,2,1,3,5,4,6,7],[0,2,1,4,3,5,6,7],[0,2,1,5,4,3,6,7],[1,0,2,3,4,5,7,6],[1,0,2,3,5,4,6,7],[1,0,2,4,3,5,6,7],[1,0,2,5,4,3,6,7],[2,1,0,3,4,5,7,6],[2,1,0,3,5,4,6,7]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_998 : PLift (∀ p ∈ batch_998, SeedCov 8 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 8 batch_998 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

def batch_1010 : List (ℕ × List (List ℕ)) := [(134486411,[[0,1,2,3,5,4,6,7],[0,2,1,3,4,5,6,7],[0,2,1,3,5,4,6,7]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_1010 : PLift (∀ p ∈ batch_1010, SeedCov 8 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 8 batch_1010 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

def batch_1013 : List (ℕ × List (List ℕ)) := [(134490191,[]),(134494287,[[0,2,1,3,4,5,6,7]]),(134498655,[]),(134500447,[]),(134500491,[[0,2,1,3,5,4,6,7]]),(134500607,[[1,0,2,3,4,5,6,7]]),(134504527,[[0,2,1,3,4,5,6,7]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_1013 : PLift (∀ p ∈ batch_1013, SeedCov 8 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 8 batch_1013 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

def batch_1016 : List (ℕ × List (List ℕ)) := [(134750495,[[1,0,2,3,4,5,6,7]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_1016 : PLift (∀ p ∈ batch_1016, SeedCov 8 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 8 batch_1016 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

def batch_1021 : List (ℕ × List (List ℕ)) := [(134766879,[[1,0,2,3,4,5,6,7]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_1021 : PLift (∀ p ∈ batch_1021, SeedCov 8 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 8 batch_1021 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

def batch_1026 : List (ℕ × List (List ℕ)) := [(135275151,[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_1026 : PLift (∀ p ∈ batch_1026, SeedCov 8 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 8 batch_1026 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

def batch_1030 : List (ℕ × List (List ℕ)) := [(135291023,[[1,0,2,4,3,5,6,7]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_1030 : PLift (∀ p ∈ batch_1030, SeedCov 8 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 8 batch_1030 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

def batch_1035 : List (ℕ × List (List ℕ)) := [(151128203,[[0,1,2,3,5,4,6,7],[0,1,3,2,4,5,7,6],[0,1,3,2,5,4,7,6]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_1035 : PLift (∀ p ∈ batch_1035, SeedCov 8 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 8 batch_1035 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

def batch_1043 : List (ℕ × List (List ℕ)) := [(167913867,[[1,0,4,5,2,3,7,6],[2,4,0,6,1,7,3,5],[4,2,1,7,0,6,5,3]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_1043 : PLift (∀ p ∈ batch_1043, SeedCov 8 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 8 batch_1043 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

def batch_1050 : List (ℕ × List (List ℕ)) := [(168054923,[[4,1,5,7,0,2,6,3]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_1050 : PLift (∀ p ∈ batch_1050, SeedCov 8 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 8 batch_1050 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

def batch_1058 : List (ℕ × List (List ℕ)) := [(185739659,[[0,1,3,2,5,4,7,6],[1,0,5,4,3,2,6,7],[6,7,2,5,4,3,0,1],[7,6,4,3,2,5,1,0],[1,0,4,5,2,3,7,6],[2,4,0,6,1,7,3,5],[2,4,6,0,7,1,5,3],[3,5,0,7,1,6,2,4],[3,5,7,0,6,1,4,2],[4,2,1,7,0,6,5,3],[4,2,7,1,6,0,3,5],[5,3,1,6,0,7,4,2],[5,3,6,1,7,0,2,4],[6,7,5,2,3,4,1,0],[7,6,3,4,5,2,0,1]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_1058 : PLift (∀ p ∈ batch_1058, SeedCov 8 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 8 batch_1058 false 0 0x3 0 #[] g_1058 [] = true by decide +kernel)⟩

def batch_1064 : List (ℕ × List (List ℕ)) := [(201855115,[[0,2,1,3,5,4,7,6]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_1064 : PLift (∀ p ∈ batch_1064, SeedCov 8 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 8 batch_1064 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

def batch_1068 : List (ℕ × List (List ℕ)) := [(201859467,[[0,2,1,3,4,5,6,7],[4,1,2,6,0,7,3,5],[4,2,1,6,0,7,3,5]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_1068 : PLift (∀ p ∈ batch_1068, SeedCov 8 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 8 batch_1068 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

def batch_1072 : List (ℕ × List (List ℕ)) := [(201863823,[[0,2,1,3,5,4,7,6]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_1072 : PLift (∀ p ∈ batch_1072, SeedCov 8 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 8 batch_1072 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

def batch_1074 : List (ℕ × List (List ℕ)) := [(201867551,[[0,1,2,3,4,6,5,7],[1,0,2,3,4,5,6,7],[1,0,2,3,4,6,5,7]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_1074 : PLift (∀ p ∈ batch_1074, SeedCov 8 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 8 batch_1074 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

def batch_1076 : List (ℕ × List (List ℕ)) := [(201875743,[[1,0,2,3,4,5,6,7],[0,1,3,2,5,4,7,6],[1,0,3,2,5,4,7,6]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_1076 : PLift (∀ p ∈ batch_1076, SeedCov 8 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 8 batch_1076 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

def batch_1080 : List (ℕ × List (List ℕ)) := [(202375695,[[0,1,2,3,4,5,7,6],[0,1,2,3,4,6,5,7],[0,1,2,3,4,7,6,5],[0,2,1,3,4,5,6,7],[0,1,2,3,4,6,7,5],[0,1,2,3,4,7,5,6],[0,2,1,3,4,5,7,6],[0,2,1,3,4,6,5,7],[0,2,1,3,4,7,6,5],[0,2,1,3,4,6,7,5],[0,2,1,3,4,7,5,6]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_1080 : PLift (∀ p ∈ batch_1080, SeedCov 8 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 8 batch_1080 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

def batch_1084 : List (ℕ × List (List ℕ)) := [(202379919,[[0,1,2,3,4,5,7,6],[1,0,2,4,3,5,6,7],[1,0,2,4,3,5,7,6]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_1084 : PLift (∀ p ∈ batch_1084, SeedCov 8 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 8 batch_1084 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

end Vizing13
