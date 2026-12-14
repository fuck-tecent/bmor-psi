import Conjectures.Vizing.ThirteenVertexFourAllPartners.EngineC1
import Conjectures.Vizing.ThirteenVertexFourAllPartners.WitnessReg40

namespace Vizing13

def batch_827 : List (ℕ × List (List ℕ)) := [(534607,[]),(534879,[]),(536671,[[0,1,3,2,4,5,6,7]]),(536799,[[0,1,3,2,4,5,6,7],[1,0,2,3,4,5,6,7],[1,0,3,2,4,5,6,7]]),(536831,[[0,1,3,2,4,5,6,7],[1,0,2,3,4,5,6,7],[1,0,3,2,4,5,6,7]]),(537231,[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_827 : PLift (∀ p ∈ batch_827, SeedCov 8 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 8 batch_827 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

def batch_828 : List (ℕ × List (List ℕ)) := [(538699,[[0,1,3,2,4,5,6,7],[0,2,1,3,4,5,6,7],[0,3,2,1,4,5,6,7],[0,2,3,1,4,5,6,7],[0,3,1,2,4,5,6,7]]),(538703,[[0,2,1,3,4,5,6,7]]),(539215,[[0,2,1,3,4,5,6,7]]),(539487,[[0,1,3,2,4,5,6,7]]),(540683,[[0,1,2,3,4,6,5,7],[0,1,3,2,4,5,6,7],[0,2,1,3,4,5,6,7],[0,3,2,1,4,5,6,7],[0,2,3,1,4,5,6,7],[0,3,1,2,4,5,6,7],[0,1,3,2,4,6,5,7],[0,2,1,3,4,6,5,7],[0,3,2,1,4,6,5,7],[0,2,3,1,4,6,5,7],[0,3,1,2,4,6,5,7]]),(540687,[[0,1,2,3,4,6,5,7],[0,2,1,3,4,5,6,7],[0,2,1,3,4,6,5,7]]),(540691,[[0,1,2,3,4,6,5,7],[1,0,3,2,4,5,6,7],[1,0,3,2,4,6,5,7]]),(540703,[[0,1,2,3,4,6,5,7],[0,1,3,2,4,5,6,7],[1,0,2,3,4,5,6,7],[0,1,3,2,4,6,5,7],[1,0,2,3,4,6,5,7],[1,0,3,2,4,5,6,7],[1,0,3,2,4,6,5,7]]),(540723,[[0,1,2,3,4,6,5,7],[0,2,1,3,4,5,6,7],[3,1,2,0,4,5,6,7],[0,2,1,3,4,6,5,7],[1,0,3,2,4,5,6,7],[1,3,0,2,4,5,6,7],[2,0,3,1,4,5,6,7],[2,3,0,1,4,5,6,7],[3,1,2,0,4,6,5,7],[3,2,1,0,4,5,6,7],[1,0,3,2,4,6,5,7],[1,3,0,2,4,6,5,7],[2,0,3,1,4,6,5,7],[2,3,0,1,4,6,5,7],[3,2,1,0,4,6,5,7]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_828 : PLift (∀ p ∈ batch_828, SeedCov 8 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 8 batch_828 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

def batch_830 : List (ℕ × List (List ℕ)) := [(540767,[[0,1,2,3,4,6,5,7],[0,1,3,2,4,5,6,7],[0,1,3,2,4,6,5,7]]),(540799,[[0,1,2,3,4,6,5,7],[0,1,3,2,4,5,6,7],[0,2,1,3,4,5,6,7],[0,3,2,1,4,5,6,7],[0,2,3,1,4,5,6,7],[0,3,1,2,4,5,6,7],[0,1,3,2,4,6,5,7],[0,2,1,3,4,6,5,7],[0,3,2,1,4,6,5,7],[0,2,3,1,4,6,5,7],[0,3,1,2,4,6,5,7]]),(540811,[[0,1,2,3,4,6,5,7],[0,1,3,2,4,5,6,7],[0,1,3,2,4,6,5,7],[4,1,5,6,0,2,3,7],[4,1,5,6,0,3,2,7],[4,1,6,5,0,2,3,7],[4,1,6,5,0,3,2,7]]),(540927,[[0,1,2,3,4,6,5,7],[0,1,3,2,4,5,6,7],[1,0,2,3,4,5,6,7],[0,1,3,2,4,6,5,7],[1,0,2,3,4,6,5,7],[1,0,3,2,4,5,6,7],[1,0,3,2,4,6,5,7]]),(540959,[[0,1,2,3,4,6,5,7],[1,0,2,3,4,5,6,7],[1,0,2,3,4,6,5,7]]),(541199,[[0,1,2,3,4,6,5,7],[0,2,1,3,4,5,6,7],[0,2,1,3,4,6,5,7]]),(542815,[[0,1,3,2,4,5,6,7]]),(542847,[[0,1,3,2,4,5,6,7]]),(543071,[]),(544863,[]),(544907,[[4,1,5,6,0,2,3,7]]),(545023,[[1,0,2,3,4,5,6,7]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_830 : PLift (∀ p ∈ batch_830, SeedCov 8 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 8 batch_830 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

def batch_838 : List (ℕ × List (List ℕ)) := [(919691,[[0,1,3,2,4,5,6,7]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_838 : PLift (∀ p ∈ batch_838, SeedCov 8 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 8 batch_838 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

def batch_840 : List (ℕ × List (List ℕ)) := [(1065759,[[0,1,3,2,4,5,6,7],[1,0,2,3,4,5,6,7],[1,0,3,2,4,5,6,7]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_840 : PLift (∀ p ∈ batch_840, SeedCov 8 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 8 batch_840 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

def batch_842 : List (ℕ × List (List ℕ)) := [(1073295,[[1,0,2,4,3,5,6,7]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_842 : PLift (∀ p ∈ batch_842, SeedCov 8 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 8 batch_842 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

def batch_843 : List (ℕ × List (List ℕ)) := [(1073503,[[0,2,1,4,3,5,6,7]]),(1073663,[[0,1,2,4,3,5,6,7],[0,2,1,3,4,5,6,7],[1,0,2,3,4,5,6,7],[2,1,0,3,4,5,6,7],[1,2,0,3,4,5,6,7],[2,0,1,3,4,5,6,7],[0,2,1,4,3,5,6,7],[1,0,2,4,3,5,6,7],[2,1,0,4,3,5,6,7],[1,2,0,4,3,5,6,7],[2,0,1,4,3,5,6,7]]),(1075279,[[0,1,2,4,3,5,6,7]]),(1077343,[[0,1,3,2,4,5,6,7]]),(1077471,[[0,1,2,4,3,5,6,7],[0,1,3,2,4,5,6,7],[0,1,4,3,2,5,6,7],[1,0,2,3,4,5,6,7],[0,1,3,4,2,5,6,7],[0,1,4,2,3,5,6,7],[1,0,2,4,3,5,6,7],[1,0,3,2,4,5,6,7],[1,0,4,3,2,5,6,7],[1,0,3,4,2,5,6,7],[1,0,4,2,3,5,6,7]]),(1116235,[[0,1,2,3,4,6,5,7],[0,1,2,4,3,5,6,7],[0,1,3,2,4,5,6,7],[0,1,4,3,2,5,6,7],[0,1,3,4,2,5,6,7],[0,1,4,2,3,5,6,7],[0,1,2,4,3,6,5,7],[0,1,3,2,4,6,5,7],[0,1,4,3,2,6,5,7],[0,1,3,4,2,6,5,7],[0,1,4,2,3,6,5,7]]),(1116751,[[0,1,2,3,4,6,5,7],[0,1,2,4,3,5,6,7],[0,1,2,4,3,6,5,7],[1,0,2,5,6,3,4,7],[1,0,2,5,6,4,3,7],[1,0,2,6,5,3,4,7],[1,0,2,6,5,4,3,7]]),(1120331,[[0,1,2,4,3,5,6,7]]),(1124943,[[1,0,2,5,6,3,4,7]]),(1181771,[[0,1,2,4,3,5,6,7],[0,2,1,3,4,6,5,7],[0,2,1,4,3,6,5,7]]),(1181775,[[0,1,2,4,3,5,6,7],[0,2,1,3,4,6,5,7],[0,2,1,4,3,6,5,7]]),(1182047,[[0,2,1,4,3,6,5,7]]),(1182091,[[0,2,1,3,4,6,5,7]]),(1182287,[[0,1,2,4,3,5,6,7],[0,2,1,3,4,6,5,7],[0,2,1,4,3,6,5,7]]),(1182559,[[0,2,1,4,3,6,5,7]]),(1183839,[[0,1,2,3,4,6,5,7]]),(1183967,[[0,1,2,3,4,6,5,7],[0,1,2,4,3,5,6,7],[1,0,2,3,4,5,6,7],[0,1,2,4,3,6,5,7],[1,0,2,3,4,6,5,7],[1,0,2,4,3,5,6,7],[1,0,2,4,3,6,5,7]]),(1189967,[]),(1190239,[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_843 : PLift (∀ p ∈ batch_843, SeedCov 8 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 8 batch_843 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

def batch_848 : List (ℕ × List (List ℕ)) := [(1335439,[[3,5,6,0,4,1,2,7]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_848 : PLift (∀ p ∈ batch_848, SeedCov 8 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 8 batch_848 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

def batch_852 : List (ℕ × List (List ℕ)) := [(1581711,[[1,0,2,4,3,6,5,7]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_852 : PLift (∀ p ∈ batch_852, SeedCov 8 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 8 batch_852 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

def batch_854 : List (ℕ × List (List ℕ)) := [(1585807,[[0,2,1,3,5,4,6,7]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_854 : PLift (∀ p ∈ batch_854, SeedCov 8 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 8 batch_854 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

def batch_866 : List (ℕ × List (List ℕ)) := [(9046155,[[0,2,1,3,6,7,4,5]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_866 : PLift (∀ p ∈ batch_866, SeedCov 8 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 8 batch_866 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

def batch_869 : List (ℕ × List (List ℕ)) := [(16920671,[[0,1,3,2,4,5,7,6]]),(16920799,[[1,0,2,3,4,5,6,7],[0,1,3,2,4,5,7,6],[1,0,3,2,4,5,7,6]]),(16926815,[[0,1,3,2,4,5,7,6],[1,0,2,3,5,4,6,7],[1,0,3,2,5,4,7,6]]),(16926847,[[0,1,3,2,4,5,7,6],[1,0,2,3,5,4,6,7],[1,0,3,2,5,4,7,6]]),(16928863,[]),(16934991,[]),(16937055,[[0,1,3,2,4,5,7,6]]),(16937183,[[1,0,2,3,4,5,6,7],[0,1,3,2,4,5,7,6],[1,0,3,2,4,5,7,6]]),(16980043,[[0,1,2,3,4,6,5,7],[0,2,1,3,4,5,6,7],[0,2,1,3,4,6,5,7]]),(16988235,[[0,2,1,3,4,5,6,7]]),(17004619,[[0,2,1,3,4,5,6,7],[5,1,2,3,4,0,6,7],[5,2,1,3,4,0,6,7]]),(17041487,[[0,1,2,3,4,5,7,6]]),(17041759,[[0,1,2,3,4,5,7,6]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_869 : PLift (∀ p ∈ batch_869, SeedCov 8 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 8 batch_869 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

def batch_872 : List (ℕ × List (List ℕ)) := [(17045899,[[0,1,2,3,4,5,7,6],[0,1,2,3,5,4,6,7],[0,2,1,3,4,5,6,7],[0,1,2,3,5,4,7,6],[0,2,1,3,4,5,7,6],[0,2,1,3,5,4,6,7],[0,2,1,3,5,4,7,6]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_872 : PLift (∀ p ∈ batch_872, SeedCov 8 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 8 batch_872 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

def batch_875 : List (ℕ × List (List ℕ)) := [(17897547,[]),(17958987,[[0,2,1,3,4,6,5,7]]),(17958991,[[0,2,1,3,4,6,5,7]]),(17959263,[]),(17959307,[[0,2,1,3,4,6,5,7]]),(17959503,[[0,2,1,3,4,6,5,7]]),(17961055,[[0,1,2,3,4,6,5,7]]),(17961183,[[0,1,2,3,4,6,5,7],[1,0,2,3,4,5,6,7],[1,0,2,3,4,6,5,7]]),(17967183,[]),(17969247,[]),(17969375,[[1,0,2,3,4,5,6,7]]),(17983567,[]),(18028619,[[0,1,2,3,4,6,5,7],[0,2,1,3,4,5,6,7],[0,2,1,3,4,6,5,7]]),(18090063,[]),(18090335,[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_875 : PLift (∀ p ∈ batch_875, SeedCov 8 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 8 batch_875 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

def batch_878 : List (ℕ × List (List ℕ)) := [(18616463,[[0,2,1,3,5,4,6,7]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_878 : PLift (∀ p ∈ batch_878, SeedCov 8 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 8 batch_878 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

def batch_879 : List (ℕ × List (List ℕ)) := [(18618447,[[0,2,1,3,4,5,6,7]]),(25233483,[[0,1,2,3,4,6,5,7],[0,1,3,2,4,5,6,7],[0,1,3,2,4,6,5,7]]),(25233487,[[0,1,2,3,4,6,5,7]]),(25241679,[]),(25499723,[[0,1,3,2,4,6,5,7],[0,2,1,3,4,5,7,6],[0,3,2,1,4,7,6,5],[0,2,3,1,4,7,5,6],[0,3,1,2,4,6,7,5]]),(25561183,[[0,1,2,3,4,5,7,6],[0,1,3,2,4,5,6,7],[0,1,3,2,4,5,7,6],[1,0,2,3,5,4,6,7],[1,0,2,3,5,4,7,6],[1,0,3,2,5,4,6,7],[1,0,3,2,5,4,7,6]]),(25577567,[[0,1,2,3,4,5,7,6],[0,1,3,2,4,5,6,7],[0,1,3,2,4,5,7,6],[1,0,2,3,5,4,6,7],[1,0,2,3,5,4,7,6],[1,0,3,2,5,4,6,7],[1,0,3,2,5,4,7,6]]),(25765967,[]),(26085471,[[0,1,3,2,4,5,6,7]]),(26101855,[[0,1,3,2,4,5,6,7]]),(26282059,[[0,1,2,3,4,6,5,7],[0,1,3,2,4,5,6,7],[0,1,3,2,4,6,5,7]]),(26548299,[[0,1,3,2,4,6,5,7]]),(33630287,[]),(33634379,[[0,1,3,2,4,5,6,7]]),(33687647,[]),(33687679,[[0,2,1,3,4,6,5,7]]),(33687691,[[1,0,4,5,2,3,7,6]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_879 : PLift (∀ p ∈ batch_879, SeedCov 8 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 8 batch_879 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

def batch_882 : List (ℕ × List (List ℕ)) := [(33696139,[[1,0,4,5,2,3,7,6]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_882 : PLift (∀ p ∈ batch_882, SeedCov 8 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 8 batch_882 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

def batch_883 : List (ℕ × List (List ℕ)) := [(33696335,[[0,3,4,1,2,5,7,6]]),(33697887,[]),(33698015,[[1,0,2,3,4,5,6,7]]),(33704031,[]),(33706079,[]),(33712479,[]),(33714271,[]),(33765451,[[0,2,1,3,4,5,6,7]]),(33818703,[[0,1,2,4,3,5,7,6]]),(33818975,[]),(33820767,[[0,1,3,2,4,6,5,7]]),(33820811,[[0,1,3,2,4,6,5,7]]),(33820815,[[1,0,2,4,3,5,7,6]]),(33820895,[[1,0,2,3,4,5,6,7],[0,1,2,4,3,5,7,6],[0,1,3,2,4,6,5,7],[0,1,4,3,2,7,6,5],[0,1,3,4,2,6,7,5],[0,1,4,2,3,7,5,6],[1,0,2,4,3,5,7,6],[1,0,3,2,4,6,5,7],[1,0,4,3,2,7,6,5],[1,0,3,4,2,6,7,5],[1,0,4,2,3,7,5,6]]),(33820927,[[1,0,2,3,4,5,6,7],[0,1,3,2,4,6,5,7],[1,0,3,2,4,6,5,7]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_883 : PLift (∀ p ∈ batch_883, SeedCov 8 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 8 batch_883 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

def batch_888 : List (ℕ × List (List ℕ)) := [(33826895,[]),(33830991,[[0,2,1,3,4,5,6,7]]),(33837151,[]),(33837195,[]),(33841231,[[0,2,1,3,4,5,6,7],[0,1,2,4,3,5,7,6],[0,2,1,4,3,5,7,6]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_888 : PLift (∀ p ∈ batch_888, SeedCov 8 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 8 batch_888 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

def batch_890 : List (ℕ × List (List ℕ)) := [(33843279,[[0,1,2,4,3,5,7,6]]),(33847375,[[0,2,1,3,4,5,6,7],[5,1,2,3,4,0,6,7],[0,1,2,4,3,5,7,6],[5,2,1,3,4,0,6,7],[0,2,1,4,3,5,7,6],[5,1,2,4,3,0,7,6],[5,2,1,4,3,0,7,6]]),(33888331,[[0,1,3,2,4,6,5,7]]),(33892431,[[0,1,2,3,4,6,5,7]]),(33908815,[]),(33949791,[[0,1,3,2,4,5,6,7]]),(33949835,[[0,1,3,2,4,5,6,7]]),(33950047,[]),(33950559,[[0,1,3,2,4,5,6,7],[0,4,2,3,1,7,6,5],[0,4,3,2,1,7,6,5]]),(33957967,[[0,2,1,3,4,6,5,7]]),(33960031,[[0,1,2,3,4,6,5,7],[0,1,3,2,4,5,6,7],[0,1,3,2,4,6,5,7]]),(33960159,[[0,1,2,3,4,6,5,7],[0,1,3,2,4,5,6,7],[1,0,2,3,4,5,6,7],[0,1,3,2,4,6,5,7],[1,0,2,3,4,6,5,7],[1,0,3,2,4,5,6,7],[1,0,3,2,4,6,5,7]]),(33966175,[[0,1,3,2,4,5,6,7]]),(33974351,[]),(33976415,[[0,1,3,2,4,5,6,7]]),(34027595,[[0,1,2,3,4,6,5,7],[0,1,3,2,4,5,6,7],[0,2,1,3,4,5,6,7],[0,3,2,1,4,5,6,7],[0,2,3,1,4,5,6,7],[0,3,1,2,4,5,6,7],[0,1,3,2,4,6,5,7],[0,2,1,3,4,6,5,7],[0,3,2,1,4,6,5,7],[0,2,3,1,4,6,5,7],[0,3,1,2,4,6,5,7]]),(34082911,[[0,1,2,3,4,5,7,6]]),(34082955,[[0,1,2,3,4,5,7,6]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_890 : PLift (∀ p ∈ batch_890, SeedCov 8 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 8 batch_890 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

def batch_893 : List (ℕ × List (List ℕ)) := [(34869903,[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_893 : PLift (∀ p ∈ batch_893, SeedCov 8 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 8 batch_893 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

def batch_899 : List (ℕ × List (List ℕ)) := [(35136015,[[0,2,1,3,4,5,6,7]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_899 : PLift (∀ p ∈ batch_899, SeedCov 8 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 8 batch_899 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

def batch_920 : List (ℕ × List (List ℕ)) := [(67395935,[]),(67397711,[]),(67442763,[]),(67446863,[]),(67447375,[[0,3,4,1,2,5,6,7]]),(67504479,[]),(67504991,[[0,1,3,2,4,5,6,7]]),(67512399,[]),(67514463,[[0,1,3,2,4,5,6,7]]),(67514591,[[0,1,3,2,4,5,6,7],[1,0,2,3,4,5,6,7],[1,0,3,2,4,5,6,7]]),(67520863,[]),(67521375,[[0,1,3,2,4,5,6,7],[0,4,2,3,1,5,6,7],[0,4,3,2,1,5,6,7]]),(67582027,[[0,1,3,2,4,5,6,7],[0,2,1,3,4,5,6,7],[0,3,2,1,4,5,6,7],[0,2,3,1,4,5,6,7],[0,3,1,2,4,5,6,7],[5,1,2,3,7,0,6,4],[5,1,3,2,7,0,6,4],[5,2,1,3,7,0,6,4],[5,3,2,1,7,0,6,4],[5,2,3,1,7,0,6,4],[5,3,1,2,7,0,6,4]]),(67635295,[[0,1,3,2,4,5,6,7],[1,0,2,3,5,4,7,6],[1,0,3,2,5,4,7,6]]),(67635327,[[0,1,3,2,4,5,6,7],[1,0,2,3,5,4,7,6],[1,0,3,2,5,4,7,6]]),(67635551,[]),(67637343,[]),(67637387,[[0,2,1,3,5,4,7,6]]),(67637503,[[1,0,2,3,4,5,6,7]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_920 : PLift (∀ p ∈ batch_920, SeedCov 8 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 8 batch_920 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

def batch_925 : List (ℕ × List (List ℕ)) := [(67641739,[[0,2,1,3,4,5,6,7]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_925 : PLift (∀ p ∈ batch_925, SeedCov 8 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 8 batch_925 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

def batch_928 : List (ℕ × List (List ℕ)) := [(67646095,[[0,2,1,3,5,4,7,6]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_928 : PLift (∀ p ∈ batch_928, SeedCov 8 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 8 batch_928 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

def batch_931 : List (ℕ × List (List ℕ)) := [(67658015,[[1,0,2,3,4,5,6,7],[0,1,3,2,5,4,7,6],[1,0,3,2,5,4,7,6]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_931 : PLift (∀ p ∈ batch_931, SeedCov 8 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 8 batch_931 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

def batch_937 : List (ℕ × List (List ℕ)) := [(67905615,[]),(67914079,[]),(67919951,[[0,1,2,4,3,5,6,7],[0,2,1,3,4,5,6,7],[0,2,1,4,3,5,6,7]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_937 : PLift (∀ p ∈ batch_937, SeedCov 8 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 8 batch_937 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

def batch_940 : List (ℕ × List (List ℕ)) := [(68028555,[[0,1,3,2,4,5,6,7]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_940 : PLift (∀ p ∈ batch_940, SeedCov 8 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 8 batch_940 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

def batch_941 : List (ℕ × List (List ℕ)) := [(68044895,[[0,1,3,2,4,5,6,7]]),(68157579,[[0,1,2,3,4,5,7,6],[0,1,3,2,4,5,6,7],[0,1,3,2,4,5,7,6]]),(68157583,[[0,1,2,3,4,5,7,6],[1,0,2,4,3,5,6,7],[1,0,2,4,3,5,7,6]]),(68157715,[[0,1,2,3,4,5,7,6],[0,2,1,4,3,5,6,7],[0,2,1,4,3,5,7,6]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_941 : PLift (∀ p ∈ batch_941, SeedCov 8 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 8 batch_941 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

def batch_943 : List (ℕ × List (List ℕ)) := [(68157835,[[0,1,2,3,4,5,7,6],[0,2,1,3,4,5,6,7],[0,2,1,3,4,5,7,6]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_943 : PLift (∀ p ∈ batch_943, SeedCov 8 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 8 batch_943 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

def batch_950 : List (ℕ × List (List ℕ)) := [(68690315,[[0,2,1,3,4,5,6,7],[4,1,2,6,0,5,3,7],[4,2,1,6,0,5,3,7]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_950 : PLift (∀ p ∈ batch_950, SeedCov 8 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 8 batch_950 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

def batch_951 : List (ℕ × List (List ℕ)) := [(68948623,[[1,0,2,4,3,5,6,7],[3,4,6,0,1,5,2,7],[4,3,6,1,0,5,2,7]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_951 : PLift (∀ p ∈ batch_951, SeedCov 8 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 8 batch_951 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

def batch_952 : List (ℕ × List (List ℕ)) := [(75565131,[[0,1,2,4,3,5,6,7]]),(75565647,[[0,1,2,4,3,5,6,7]]),(75573839,[]),(75831371,[]),(75835471,[]),(76098127,[]),(76154975,[[1,0,2,3,5,4,7,6]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_952 : PLift (∀ p ∈ batch_952, SeedCov 8 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 8 batch_952 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

def batch_954 : List (ℕ × List (List ℕ)) := [(76171359,[[1,0,2,3,5,4,7,6]]),(76417119,[]),(76433503,[]),(83953743,[[1,0,2,5,6,3,4,7]]),(83957835,[]),(83961935,[[1,0,2,5,6,3,4,7]]),(84019279,[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_954 : PLift (∀ p ∈ batch_954, SeedCov 8 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 8 batch_954 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

def batch_955 : List (ℕ × List (List ℕ)) := [(84019595,[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_955 : PLift (∀ p ∈ batch_955, SeedCov 8 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 8 batch_955 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

def batch_961 : List (ℕ × List (List ℕ)) := [(84679051,[[0,2,1,3,4,5,6,7],[0,1,2,3,5,4,7,6],[0,2,1,3,5,4,7,6]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_961 : PLift (∀ p ∈ batch_961, SeedCov 8 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 8 batch_961 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

def batch_967 : List (ℕ × List (List ℕ)) := [(100933775,[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_967 : PLift (∀ p ∈ batch_967, SeedCov 8 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 8 batch_967 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

def batch_974 : List (ℕ × List (List ℕ)) := [(119279759,[[0,1,2,3,4,5,7,6],[0,2,1,3,5,4,6,7],[1,0,2,4,3,5,6,7],[2,1,0,5,4,3,6,7],[0,2,1,3,5,4,7,6],[1,0,2,4,3,5,7,6],[1,2,0,4,5,3,6,7],[2,0,1,5,3,4,6,7],[2,1,0,5,4,3,7,6],[1,2,0,4,5,3,7,6],[2,0,1,5,3,4,7,6]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_974 : PLift (∀ p ∈ batch_974, SeedCov 8 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 8 batch_974 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

def batch_980 : List (ℕ × List (List ℕ)) := [(134224779,[[0,1,2,3,4,5,7,6],[0,2,1,3,4,5,6,7],[4,1,2,3,0,5,6,7],[0,2,1,3,4,5,7,6],[4,1,2,3,0,5,7,6],[4,2,1,3,0,5,6,7],[1,0,4,5,2,3,6,7],[1,4,0,5,2,3,6,7],[2,0,4,5,1,3,6,7],[2,4,0,5,1,3,6,7],[4,2,1,3,0,5,7,6],[1,0,4,5,2,3,7,6],[1,4,0,5,2,3,7,6],[2,0,4,5,1,3,7,6],[2,4,0,5,1,3,7,6]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_980 : PLift (∀ p ∈ batch_980, SeedCov 8 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 8 batch_980 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

def batch_981 : List (ℕ × List (List ℕ)) := [(134225999,[[0,1,2,3,4,5,7,6],[0,2,1,3,4,5,6,7],[0,2,1,3,4,5,7,6]]),(134226063,[[0,1,2,3,4,5,7,6]]),(134226195,[[0,1,2,3,4,5,7,6],[1,0,3,2,5,4,6,7],[1,0,3,2,5,4,7,6]]),(134226207,[[0,1,2,3,4,5,7,6],[1,0,2,3,4,5,6,7],[0,1,3,2,5,4,6,7],[1,0,2,3,4,5,7,6],[0,1,3,2,5,4,7,6],[1,0,3,2,5,4,6,7],[1,0,3,2,5,4,7,6]]),(134226271,[[0,1,2,3,4,5,7,6]]),(134226315,[[0,1,2,3,4,5,7,6],[0,2,1,3,4,5,6,7],[0,2,1,3,4,5,7,6]]),(134226431,[[0,1,2,3,4,5,7,6],[0,2,1,3,4,5,6,7],[1,0,2,3,4,5,6,7],[2,1,0,3,4,5,6,7],[1,2,0,3,4,5,6,7],[2,0,1,3,4,5,6,7],[0,2,1,3,4,5,7,6],[1,0,2,3,4,5,7,6],[2,1,0,3,4,5,7,6],[1,2,0,3,4,5,7,6],[2,0,1,3,4,5,7,6]]),(134226435,[[0,1,2,3,4,5,7,6],[0,1,2,3,5,4,6,7],[0,2,1,3,4,5,6,7],[0,1,2,3,5,4,7,6],[0,2,1,3,4,5,7,6],[0,2,1,3,5,4,6,7],[0,2,1,3,5,4,7,6],[3,4,5,0,1,2,6,7],[3,4,5,0,2,1,6,7],[3,5,4,0,1,2,6,7],[3,5,4,0,2,1,6,7],[3,4,5,0,1,2,7,6],[3,4,5,0,2,1,7,6],[3,5,4,0,1,2,7,6],[3,5,4,0,2,1,7,6]]),(134226439,[[0,1,2,3,4,5,7,6],[0,1,2,3,5,4,6,7],[0,2,1,3,4,5,6,7],[1,0,2,3,4,5,6,7],[2,1,0,3,4,5,6,7],[1,2,0,3,4,5,6,7],[2,0,1,3,4,5,6,7],[0,1,2,3,5,4,7,6],[0,2,1,3,4,5,7,6],[0,2,1,3,5,4,6,7],[1,0,2,3,4,5,7,6],[1,0,2,3,5,4,6,7],[2,1,0,3,4,5,7,6],[2,1,0,3,5,4,6,7],[1,2,0,3,4,5,7,6],[1,2,0,3,5,4,6,7],[2,0,1,3,4,5,7,6],[2,0,1,3,5,4,6,7],[0,2,1,3,5,4,7,6],[1,0,2,3,5,4,7,6],[2,1,0,3,5,4,7,6],[1,2,0,3,5,4,7,6],[2,0,1,3,5,4,7,6]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_981 : PLift (∀ p ∈ batch_981, SeedCov 8 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 8 batch_981 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

def batch_984 : List (ℕ × List (List ℕ)) := [(134228047,[[0,1,2,3,4,5,7,6]]),(134228319,[[0,1,2,3,4,5,7,6],[1,0,3,2,5,4,6,7],[1,0,3,2,5,4,7,6]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_984 : PLift (∀ p ∈ batch_984, SeedCov 8 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 8 batch_984 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

def batch_987 : List (ℕ × List (List ℕ)) := [(134230671,[[0,1,2,3,4,5,7,6],[0,2,1,3,5,4,6,7],[0,2,1,3,5,4,7,6]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_987 : PLift (∀ p ∈ batch_987, SeedCov 8 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 8 batch_987 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

def batch_994 : List (ℕ × List (List ℕ)) := [(134242447,[[0,1,2,3,4,5,7,6],[1,0,2,4,3,5,6,7],[1,0,2,4,3,5,7,6]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_994 : PLift (∀ p ∈ batch_994, SeedCov 8 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 8 batch_994 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

def batch_997 : List (ℕ × List (List ℕ)) := [(134242655,[[0,1,2,3,4,5,7,6],[0,2,1,4,3,5,6,7],[0,2,1,4,3,5,7,6]]),(134242699,[[0,1,2,3,4,5,7,6],[0,2,1,3,4,5,6,7],[0,2,1,3,4,5,7,6],[4,1,2,5,0,3,6,7],[4,1,2,5,0,3,7,6],[4,2,1,5,0,3,6,7],[4,2,1,5,0,3,7,6]]),(134242815,[[0,1,2,3,4,5,7,6],[0,1,2,4,3,5,6,7],[0,2,1,3,4,5,6,7],[1,0,2,3,4,5,6,7],[2,1,0,3,4,5,6,7],[1,2,0,3,4,5,6,7],[2,0,1,3,4,5,6,7],[0,1,2,4,3,5,7,6],[0,2,1,3,4,5,7,6],[0,2,1,4,3,5,6,7],[1,0,2,3,4,5,7,6],[1,0,2,4,3,5,6,7],[2,1,0,3,4,5,7,6],[2,1,0,4,3,5,6,7],[1,2,0,3,4,5,7,6],[1,2,0,4,3,5,6,7],[2,0,1,3,4,5,7,6],[2,0,1,4,3,5,6,7],[0,2,1,4,3,5,7,6],[1,0,2,4,3,5,7,6],[2,1,0,4,3,5,7,6],[1,2,0,4,3,5,7,6],[2,0,1,4,3,5,7,6]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_997 : PLift (∀ p ∈ batch_997, SeedCov 8 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 8 batch_997 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

def batch_999 : List (ℕ × List (List ℕ)) := [(134242831,[[0,1,2,3,4,5,7,6],[0,1,2,3,5,4,6,7],[0,2,1,3,4,5,6,7],[0,1,2,3,5,4,7,6],[0,2,1,3,4,5,7,6],[0,2,1,3,5,4,6,7],[0,2,1,3,5,4,7,6],[3,4,5,0,1,2,6,7],[3,4,5,0,2,1,6,7],[3,5,4,0,1,2,6,7],[3,5,4,0,2,1,6,7],[3,4,5,0,1,2,7,6],[3,4,5,0,2,1,7,6],[3,5,4,0,1,2,7,6],[3,5,4,0,2,1,7,6]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_999 : PLift (∀ p ∈ batch_999, SeedCov 8 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 8 batch_999 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

def batch_1001 : List (ℕ × List (List ℕ)) := [(134244431,[[0,1,2,3,4,5,7,6],[0,1,2,4,3,5,6,7],[0,1,2,4,3,5,7,6]]),(134244703,[[0,1,2,3,4,5,7,6],[1,0,3,2,5,4,6,7],[1,0,3,2,5,4,7,6]]),(134246495,[[0,1,2,3,4,5,7,6],[0,1,3,2,4,5,6,7],[0,1,3,2,4,5,7,6]]),(134246623,[[0,1,2,3,4,5,7,6],[0,1,2,4,3,5,6,7],[0,1,3,2,4,5,6,7],[0,1,4,3,2,5,6,7],[1,0,2,3,4,5,6,7],[0,1,3,4,2,5,6,7],[0,1,4,2,3,5,6,7],[0,1,2,4,3,5,7,6],[0,1,3,2,4,5,7,6],[0,1,4,3,2,5,7,6],[1,0,2,3,4,5,7,6],[1,0,2,4,3,5,6,7],[1,0,3,2,4,5,6,7],[1,0,4,3,2,5,6,7],[0,1,3,4,2,5,7,6],[0,1,4,2,3,5,7,6],[1,0,3,4,2,5,6,7],[1,0,4,2,3,5,6,7],[1,0,2,4,3,5,7,6],[1,0,3,2,4,5,7,6],[1,0,4,3,2,5,7,6],[1,0,3,4,2,5,7,6],[1,0,4,2,3,5,7,6]]),(134246655,[[0,1,2,3,4,5,7,6],[0,1,3,2,4,5,6,7],[1,0,2,3,4,5,6,7],[0,1,3,2,4,5,7,6],[1,0,2,3,4,5,7,6],[1,0,3,2,4,5,6,7],[1,0,3,2,4,5,7,6],[2,3,0,1,5,4,6,7],[2,3,1,0,5,4,6,7],[3,2,0,1,5,4,6,7],[3,2,1,0,5,4,6,7],[2,3,0,1,5,4,7,6],[2,3,1,0,5,4,7,6],[3,2,0,1,5,4,7,6],[3,2,1,0,5,4,7,6]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_1001 : PLift (∀ p ∈ batch_1001, SeedCov 8 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 8 batch_1001 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

def batch_1003 : List (ℕ × List (List ℕ)) := [(134248523,[[0,1,2,3,4,5,7,6],[0,1,2,4,3,5,6,7],[0,1,3,2,4,5,6,7],[0,1,4,3,2,5,6,7],[0,2,1,3,4,5,6,7],[0,3,2,1,4,5,6,7],[0,4,2,3,1,5,6,7],[5,1,2,3,4,0,6,7],[0,1,3,4,2,5,6,7],[0,1,4,2,3,5,6,7],[0,2,3,1,4,5,6,7],[0,2,4,3,1,5,6,7],[0,3,1,2,4,5,6,7],[0,3,2,4,1,5,6,7],[0,4,1,3,2,5,6,7],[0,4,2,1,3,5,6,7],[0,1,2,4,3,5,7,6],[0,1,3,2,4,5,7,6],[0,1,4,3,2,5,7,6],[0,2,1,3,4,5,7,6],[0,2,1,4,3,5,6,7],[0,2,3,4,1,5,6,7],[0,2,4,1,3,5,6,7],[0,3,1,4,2,5,6,7]]),(134248527,[[0,1,2,3,4,5,7,6],[0,1,2,4,3,5,6,7],[0,2,1,3,4,5,6,7],[5,1,2,3,4,0,6,7],[0,1,2,4,3,5,7,6],[0,2,1,3,4,5,7,6],[0,2,1,4,3,5,6,7],[5,1,2,3,4,0,7,6],[5,1,2,4,3,0,6,7],[5,2,1,3,4,0,6,7],[0,2,1,4,3,5,7,6],[5,1,2,4,3,0,7,6],[5,2,1,3,4,0,7,6],[5,2,1,4,3,0,6,7],[5,2,1,4,3,0,7,6]]),(134249039,[[0,1,2,3,4,5,7,6],[0,1,2,4,3,5,6,7],[0,2,1,3,4,5,6,7],[5,1,2,3,4,0,6,7],[0,1,2,4,3,5,7,6],[0,2,1,3,4,5,7,6],[0,2,1,4,3,5,6,7],[0,3,4,1,2,5,6,7],[0,3,4,2,1,5,6,7],[0,4,3,1,2,5,6,7],[0,4,3,2,1,5,6,7],[5,1,2,3,4,0,7,6],[5,1,2,4,3,0,6,7],[5,2,1,3,4,0,6,7],[0,2,1,4,3,5,7,6],[0,3,4,1,2,5,7,6],[0,3,4,2,1,5,7,6],[0,4,3,1,2,5,7,6],[0,4,3,2,1,5,7,6],[5,1,2,4,3,0,7,6],[5,2,1,3,4,0,7,6],[5,2,1,4,3,0,6,7],[5,3,4,1,2,0,6,7],[5,3,4,2,1,0,6,7]]),(134249311,[[0,1,2,3,4,5,7,6],[0,1,3,2,4,5,6,7],[0,4,2,3,1,5,6,7],[5,1,2,3,4,0,6,7],[0,1,3,2,4,5,7,6],[0,2,1,4,3,5,6,7],[0,2,4,1,3,5,6,7],[0,3,1,4,2,5,6,7],[0,3,4,1,2,5,6,7],[0,4,2,3,1,5,7,6],[0,4,3,2,1,5,6,7],[1,0,2,3,5,4,6,7],[1,5,2,3,0,4,6,7],[2,1,0,5,4,3,6,7],[2,1,5,0,4,3,6,7],[3,1,0,5,4,2,6,7],[3,1,5,0,4,2,6,7],[4,0,2,3,5,1,6,7],[4,5,2,3,0,1,6,7],[5,1,2,3,4,0,7,6],[5,1,3,2,4,0,6,7],[5,4,2,3,1,0,6,7],[0,2,1,4,3,5,7,6],[0,2,4,1,3,5,7,6]]),(134289483,[[0,1,2,4,3,5,6,7]]),(134294095,[]),(134297675,[[0,1,3,2,4,5,6,7]]),(134310479,[[0,1,2,4,3,5,6,7]]),(134314059,[[0,1,2,4,3,5,6,7],[0,1,3,2,4,5,6,7],[0,1,4,3,2,5,6,7],[5,1,2,3,4,0,6,7],[0,1,3,4,2,5,6,7],[0,1,4,2,3,5,6,7],[5,1,2,4,3,0,6,7],[5,1,3,2,4,0,6,7],[5,1,4,3,2,0,6,7],[5,1,3,4,2,0,6,7],[5,1,4,2,3,0,6,7]]),(134350943,[[1,0,2,3,5,4,6,7]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_1003 : PLift (∀ p ∈ batch_1003, SeedCov 8 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 8 batch_1003 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

def batch_1006 : List (ℕ × List (List ℕ)) := [(134359435,[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_1006 : PLift (∀ p ∈ batch_1006, SeedCov 8 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 8 batch_1006 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

def batch_1011 : List (ℕ × List (List ℕ)) := [(134486607,[[0,2,1,3,4,5,6,7]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_1011 : PLift (∀ p ∈ batch_1011, SeedCov 8 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 8 batch_1011 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

def batch_1015 : List (ℕ × List (List ℕ)) := [(134504799,[]),(134506575,[]),(134510671,[[0,2,1,3,4,5,6,7],[5,1,2,3,4,0,6,7],[5,2,1,3,4,0,6,7]]),(134613087,[[0,1,3,2,4,5,6,7],[1,0,2,3,5,4,6,7],[1,0,3,2,5,4,6,7]]),(134613343,[]),(134613855,[[0,1,3,2,4,5,6,7]]),(134621535,[[1,0,3,2,5,4,6,7]]),(134629471,[[0,1,3,2,4,5,6,7],[1,0,2,3,5,4,6,7],[1,0,3,2,5,4,6,7]]),(134637647,[]),(134637919,[[1,0,3,2,5,4,6,7]]),(134639711,[[0,1,3,2,4,5,6,7]]),(134746207,[]),(134746251,[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_1015 : PLift (∀ p ∈ batch_1015, SeedCov 8 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 8 batch_1015 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

def batch_1019 : List (ℕ × List (List ℕ)) := [(134754959,[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_1019 : PLift (∀ p ∈ batch_1019, SeedCov 8 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 8 batch_1019 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

def batch_1023 : List (ℕ × List (List ℕ)) := [(134875275,[[1,0,4,5,2,3,6,7]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_1023 : PLift (∀ p ∈ batch_1023, SeedCov 8 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 8 batch_1023 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

def batch_1027 : List (ℕ × List (List ℕ)) := [(135282827,[[0,1,3,2,4,5,6,7]]),(135282975,[[1,0,2,3,4,5,6,7]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_1027 : PLift (∀ p ∈ batch_1027, SeedCov 8 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 8 batch_1027 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

def batch_1031 : List (ℕ × List (List ℕ)) := [(135408011,[[1,0,5,4,3,2,6,7]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_1031 : PLift (∀ p ∈ batch_1031, SeedCov 8 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 8 batch_1031 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

def batch_1040 : List (ℕ × List (List ℕ)) := [(151660623,[]),(159459407,[]),(159778911,[[0,1,2,3,4,5,7,6],[0,1,3,2,4,5,6,7],[0,1,3,2,4,5,7,6],[1,0,2,3,5,4,6,7],[1,0,2,3,5,4,7,6],[1,0,3,2,5,4,6,7],[1,0,3,2,5,4,7,6]]),(159795295,[[0,1,2,3,4,5,7,6],[0,1,3,2,4,5,6,7],[0,1,3,2,4,5,7,6],[1,0,2,3,5,4,6,7],[1,0,2,3,5,4,7,6],[1,0,3,2,5,4,6,7],[1,0,3,2,5,4,7,6]]),(159983695,[[1,0,2,6,5,4,3,7]]),(167848015,[[1,0,2,5,6,3,4,7]]),(167852107,[[0,1,3,2,4,5,6,7]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_1040 : PLift (∀ p ∈ batch_1040, SeedCov 8 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 8 batch_1040 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

def batch_1042 : List (ℕ × List (List ℕ)) := [(167913551,[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_1042 : PLift (∀ p ∈ batch_1042, SeedCov 8 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 8 batch_1042 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

def batch_1045 : List (ℕ × List (List ℕ)) := [(168038543,[[1,0,2,4,3,5,7,6]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_1045 : PLift (∀ p ∈ batch_1045, SeedCov 8 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 8 batch_1045 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

def batch_1047 : List (ℕ × List (List ℕ)) := [(168040523,[[0,2,1,3,4,5,6,7],[0,1,2,4,3,5,7,6],[0,2,1,4,3,5,7,6]]),(168040527,[[0,2,1,3,4,5,6,7],[0,1,2,4,3,5,7,6],[0,2,1,4,3,5,7,6]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_1047 : PLift (∀ p ∈ batch_1047, SeedCov 8 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 8 batch_1047 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

def batch_1052 : List (ℕ × List (List ℕ)) := [(168059023,[[1,0,2,4,3,5,7,6]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_1052 : PLift (∀ p ∈ batch_1052, SeedCov 8 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 8 batch_1052 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

def batch_1053 : List (ℕ × List (List ℕ)) := [(168061007,[[0,1,2,4,3,5,7,6]]),(168065103,[[0,2,1,3,4,5,6,7],[5,1,2,3,4,0,6,7],[0,1,2,4,3,5,7,6],[5,2,1,3,4,0,6,7],[0,2,1,4,3,5,7,6],[5,1,2,4,3,0,7,6],[5,2,1,4,3,0,7,6]]),(168126543,[[1,0,2,5,6,3,4,7]]),(168192079,[]),(168194143,[[0,1,3,2,4,5,6,7]]),(168300639,[[0,1,2,3,4,5,7,6]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_1053 : PLift (∀ p ∈ batch_1053, SeedCov 8 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 8 batch_1053 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

def batch_1057 : List (ℕ × List (List ℕ)) := [(184760395,[[0,2,1,3,4,5,6,7]]),(184776779,[[0,1,2,4,3,5,6,7],[0,2,1,3,4,5,6,7],[5,1,2,3,4,0,6,7],[0,2,1,4,3,5,6,7],[5,1,2,4,3,0,6,7],[5,2,1,3,4,0,6,7],[0,3,4,1,2,5,7,6],[0,3,4,2,1,5,7,6],[0,4,3,1,2,5,7,6],[0,4,3,2,1,5,7,6],[5,2,1,4,3,0,6,7],[5,3,4,1,2,0,7,6],[5,3,4,2,1,0,7,6],[5,4,3,1,2,0,7,6],[5,4,3,2,1,0,7,6]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_1057 : PLift (∀ p ∈ batch_1057, SeedCov 8 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 8 batch_1057 false 0x1 0 0 r_1057 #[] [] = true by decide +kernel)⟩

def batch_1059 : List (ℕ × List (List ℕ)) := [(201460107,[[0,2,1,3,4,6,5,7]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_1059 : PLift (∀ p ∈ batch_1059, SeedCov 8 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 8 batch_1059 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

def batch_1061 : List (ℕ × List (List ℕ)) := [(201593487,[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_1061 : PLift (∀ p ∈ batch_1061, SeedCov 8 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 8 batch_1061 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

def batch_1065 : List (ℕ × List (List ℕ)) := [(201859215,[[1,0,2,4,3,6,5,7]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_1065 : PLift (∀ p ∈ batch_1065, SeedCov 8 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 8 batch_1065 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

def batch_1069 : List (ℕ × List (List ℕ)) := [(201859591,[[0,2,1,3,4,5,6,7],[1,0,2,3,4,5,6,7],[2,1,0,3,4,5,6,7],[1,2,0,3,4,5,6,7],[2,0,1,3,4,5,6,7],[0,1,2,3,5,4,7,6],[0,1,2,4,3,6,5,7],[0,1,2,5,7,3,6,4],[0,1,2,6,4,7,3,5],[0,1,2,7,6,5,4,3],[0,1,2,4,6,3,7,5],[0,1,2,5,3,7,4,6],[0,1,2,6,7,4,5,3],[0,1,2,7,5,6,3,4],[0,2,1,3,5,4,7,6],[0,2,1,4,3,6,5,7],[0,2,1,5,7,3,6,4],[0,2,1,6,4,7,3,5],[0,2,1,7,6,5,4,3],[1,0,2,3,5,4,7,6],[1,0,2,4,3,6,5,7],[1,0,2,5,7,3,6,4],[1,0,2,6,4,7,3,5],[1,0,2,7,6,5,4,3]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_1069 : PLift (∀ p ∈ batch_1069, SeedCov 8 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 8 batch_1069 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

def batch_1073 : List (ℕ × List (List ℕ)) := [(201867275,[[0,1,2,3,4,6,5,7],[0,1,2,3,7,5,6,4],[0,1,3,2,4,5,6,7],[0,2,1,3,4,5,6,7],[0,3,2,1,4,5,6,7],[0,2,3,1,4,5,6,7],[0,3,1,2,4,5,6,7],[0,1,2,3,5,4,7,6],[0,1,2,3,5,7,4,6],[0,1,2,3,6,4,7,5],[0,1,2,3,6,7,4,5],[0,1,2,3,7,6,5,4],[0,1,3,2,4,6,5,7],[0,1,3,2,7,5,6,4],[0,2,1,3,4,6,5,7],[0,2,1,3,7,5,6,4],[0,3,2,1,4,6,5,7],[0,3,2,1,7,5,6,4],[0,2,3,1,4,6,5,7],[0,2,3,1,7,5,6,4],[0,3,1,2,4,6,5,7],[0,3,1,2,7,5,6,4],[0,1,3,2,5,4,7,6],[0,1,3,2,5,7,4,6]]),(201867279,[[0,1,2,3,4,6,5,7],[0,1,2,3,7,5,6,4],[0,2,1,3,4,5,6,7],[0,1,2,3,5,4,7,6],[0,1,2,3,5,7,4,6],[0,1,2,3,6,4,7,5],[0,1,2,3,6,7,4,5],[0,1,2,3,7,6,5,4],[0,2,1,3,4,6,5,7],[0,2,1,3,7,5,6,4],[0,2,1,3,5,4,7,6],[0,2,1,3,5,7,4,6],[0,2,1,3,6,4,7,5],[0,2,1,3,6,7,4,5],[0,2,1,3,7,6,5,4]]),(201867295,[[0,1,2,3,4,6,5,7],[0,1,2,3,7,5,6,4],[0,1,3,2,4,5,6,7],[1,0,2,3,4,5,6,7],[0,1,2,3,5,4,7,6],[0,1,2,3,5,7,4,6],[0,1,2,3,6,4,7,5],[0,1,2,3,6,7,4,5],[0,1,2,3,7,6,5,4],[0,1,3,2,4,6,5,7],[0,1,3,2,7,5,6,4],[1,0,2,3,4,6,5,7],[1,0,2,3,7,5,6,4],[1,0,3,2,4,5,6,7],[0,1,3,2,5,4,7,6],[0,1,3,2,5,7,4,6],[0,1,3,2,6,4,7,5],[0,1,3,2,6,7,4,5],[0,1,3,2,7,6,5,4],[1,0,2,3,5,4,7,6],[1,0,2,3,5,7,4,6],[1,0,2,3,6,4,7,5],[1,0,2,3,6,7,4,5],[1,0,2,3,7,6,5,4]]),(201867315,[[0,1,2,3,4,6,5,7],[0,1,2,3,7,5,6,4],[0,2,1,3,4,5,6,7],[3,1,2,0,4,5,6,7],[0,1,2,3,5,4,7,6],[0,1,2,3,5,7,4,6],[0,1,2,3,6,4,7,5],[0,1,2,3,6,7,4,5],[0,1,2,3,7,6,5,4],[0,2,1,3,4,6,5,7],[0,2,1,3,7,5,6,4],[1,0,3,2,4,5,6,7],[1,3,0,2,4,5,6,7],[2,0,3,1,4,5,6,7],[2,3,0,1,4,5,6,7],[3,1,2,0,4,6,5,7],[3,1,2,0,7,5,6,4],[3,2,1,0,4,5,6,7],[0,2,1,3,5,4,7,6],[0,2,1,3,5,7,4,6],[0,2,1,3,6,4,7,5],[0,2,1,3,6,7,4,5],[0,2,1,3,7,6,5,4],[1,0,3,2,4,6,5,7]]),(201867327,[[0,1,2,3,4,6,5,7],[0,1,2,3,7,5,6,4],[0,1,3,2,4,5,6,7],[0,2,1,3,4,5,6,7],[0,3,2,1,4,5,6,7],[1,0,2,3,4,5,6,7],[2,1,0,3,4,5,6,7],[3,1,2,0,4,5,6,7],[0,2,3,1,4,5,6,7],[0,3,1,2,4,5,6,7],[1,2,0,3,4,5,6,7],[1,3,2,0,4,5,6,7],[2,0,1,3,4,5,6,7],[2,1,3,0,4,5,6,7],[3,0,2,1,4,5,6,7],[3,1,0,2,4,5,6,7],[0,1,2,3,5,4,7,6],[0,1,2,3,5,7,4,6],[0,1,2,3,6,4,7,5],[0,1,2,3,6,7,4,5],[0,1,2,3,7,6,5,4],[0,1,3,2,4,6,5,7],[0,1,3,2,7,5,6,4],[0,2,1,3,4,6,5,7]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_1073 : PLift (∀ p ∈ batch_1073, SeedCov 8 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 8 batch_1073 false 0x3 0 0 r_1073 #[] [] = true by decide +kernel)⟩

def batch_1077 : List (ℕ × List (List ℕ)) := [(202137743,[[0,1,2,3,4,6,5,7],[1,0,2,4,3,5,6,7],[1,0,2,4,3,6,5,7]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_1077 : PLift (∀ p ∈ batch_1077, SeedCov 8 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 8 batch_1077 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

def batch_1081 : List (ℕ × List (List ℕ)) := [(202375823,[[0,1,2,3,4,5,7,6],[0,1,2,3,4,6,5,7],[0,1,2,3,4,7,6,5],[0,1,2,3,4,6,7,5],[0,1,2,3,4,7,5,6],[1,0,2,4,3,5,6,7],[1,0,2,4,3,5,7,6],[1,0,2,4,3,6,5,7],[1,0,2,4,3,7,6,5],[1,0,2,4,3,6,7,5],[1,0,2,4,3,7,5,6]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_1081 : PLift (∀ p ∈ batch_1081, SeedCov 8 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 8 batch_1081 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

def batch_1085 : List (ℕ × List (List ℕ)) := [(218237323,[[0,2,1,3,4,6,5,7]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_1085 : PLift (∀ p ∈ batch_1085, SeedCov 8 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 8 batch_1085 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

end Vizing13
