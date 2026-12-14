import Conjectures.Vizing.ThirteenVertexFourAllPartners.EngineC1
import Conjectures.Vizing.ThirteenVertexFourAllPartners.WitnessReg40
import Conjectures.Vizing.ThirteenVertexFourAllPartners.WitnessGen2

namespace Vizing13

def batch_432 : List (ℕ × List (List ℕ)) := [(0,[[0,1,2,3,4,6,5],[0,1,2,3,5,4,6],[0,1,2,3,6,5,4],[0,1,2,4,3,5,6],[0,1,2,5,4,3,6],[0,1,2,6,4,5,3],[0,1,3,2,4,5,6],[0,1,4,3,2,5,6],[0,1,5,3,4,2,6],[0,1,6,3,4,5,2],[0,2,1,3,4,5,6],[0,3,2,1,4,5,6],[0,4,2,3,1,5,6],[0,5,2,3,4,1,6],[0,6,2,3,4,5,1],[1,0,2,3,4,5,6],[2,1,0,3,4,5,6],[3,1,2,0,4,5,6],[4,1,2,3,0,5,6],[5,1,2,3,4,0,6],[6,1,2,3,4,5,0],[0,1,2,3,5,6,4],[0,1,2,3,6,4,5],[0,1,2,4,5,3,6]]),(1,[[0,1,2,3,4,6,5],[0,1,2,3,5,4,6],[0,1,2,3,6,5,4],[0,1,2,4,3,5,6],[0,1,2,5,4,3,6],[0,1,2,6,4,5,3],[0,1,3,2,4,5,6],[0,1,4,3,2,5,6],[0,1,5,3,4,2,6],[0,1,6,3,4,5,2],[1,0,2,3,4,5,6],[0,1,2,3,5,6,4],[0,1,2,3,6,4,5],[0,1,2,4,5,3,6],[0,1,2,4,6,5,3],[0,1,2,5,3,4,6],[0,1,2,5,4,6,3],[0,1,2,6,3,5,4],[0,1,2,6,4,3,5],[0,1,3,4,2,5,6],[0,1,3,5,4,2,6],[0,1,3,6,4,5,2],[0,1,4,2,3,5,6],[0,1,4,3,5,2,6]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_432 : PLift (∀ p ∈ batch_432, SeedCov 7 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 7 batch_432 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

def batch_468 : List (ℕ × List (List ℕ)) := [(1049095,[[0,1,2,3,4,6,5],[0,1,2,4,3,5,6],[0,2,1,3,4,5,6],[1,0,2,3,4,5,6],[2,1,0,3,4,5,6],[1,2,0,3,4,5,6],[2,0,1,3,4,5,6],[0,1,2,4,3,6,5],[0,1,2,5,6,3,4],[0,1,2,5,6,4,3],[0,1,2,6,5,3,4],[0,1,2,6,5,4,3],[0,2,1,3,4,6,5],[0,2,1,4,3,5,6],[1,0,2,3,4,6,5],[1,0,2,4,3,5,6],[2,1,0,3,4,6,5],[2,1,0,4,3,5,6],[1,2,0,3,4,6,5],[1,2,0,4,3,5,6],[2,0,1,3,4,6,5],[2,0,1,4,3,5,6],[0,2,1,4,3,6,5],[0,2,1,5,6,3,4]])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_468 : PLift (∀ p ∈ batch_468, SeedCov 7 p.1) :=
  ⟨checkSeedBatch_sound (by omega) (by omega) (show checkSeedBatch 7 batch_468 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_472 : PLift (SeedCov 7 3) :=
  ⟨checkSeedFull_sound (by omega) (by omega) (show checkSeedFull 7 3 [[0,1,2,3,4,6,5],[0,1,2,3,5,4,6],[0,1,2,3,6,5,4],[0,1,2,4,3,5,6],[0,1,2,5,4,3,6],[0,1,2,6,4,5,3],[0,2,1,3,4,5,6],[0,1,2,3,5,6,4],[0,1,2,3,6,4,5],[0,1,2,4,5,3,6],[0,1,2,4,6,5,3],[0,1,2,5,3,4,6],[0,1,2,5,4,6,3],[0,1,2,6,3,5,4],[0,1,2,6,4,3,5],[0,1,2,4,3,6,5],[0,1,2,4,5,6,3],[0,1,2,4,6,3,5],[0,1,2,5,3,6,4],[0,1,2,5,6,3,4],[0,1,2,5,6,4,3],[0,1,2,6,3,4,5],[0,1,2,6,5,3,4],[0,1,2,6,5,4,3]] false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_480 : PLift (C0SliceCovered 7 143 [[0,1,2,3,4,6,5],[1,0,2,4,3,5,6],[1,0,2,4,3,6,5]] 0 10) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 143 [[0,1,2,3,4,6,5],[1,0,2,4,3,5,6],[1,0,2,4,3,6,5]] false 0 10 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_486 : PLift (C0SliceCovered 7 287 [[0,1,2,3,4,6,5],[1,0,2,3,4,5,6],[1,0,2,3,4,6,5]] 12 47) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 287 [[0,1,2,3,4,6,5],[1,0,2,3,4,5,6],[1,0,2,3,4,6,5]] false 12 47 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_490 : PLift (C0SliceCovered 7 515 [[0,1,2,3,4,6,5],[0,1,2,4,3,5,6],[0,2,1,3,4,5,6],[0,1,2,4,3,6,5],[0,2,1,3,4,6,5],[0,2,1,4,3,5,6],[0,2,1,4,3,6,5]] 5 14) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 515 [[0,1,2,3,4,6,5],[0,1,2,4,3,5,6],[0,2,1,3,4,5,6],[0,1,2,4,3,6,5],[0,2,1,3,4,6,5],[0,2,1,4,3,5,6],[0,2,1,4,3,6,5]] false 5 14 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_501 : PLift (SeedCov 7 2187) :=
  ⟨checkSeedFull_sound (by omega) (by omega) (show checkSeedFull 7 2187 [[0,1,2,3,5,4,6],[0,1,3,2,4,5,6],[0,1,3,2,5,4,6],[1,0,4,5,2,3,6],[1,0,4,5,3,2,6],[1,0,5,4,2,3,6],[1,0,5,4,3,2,6]] false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_507 : PLift (C0SliceCovered 7 4235 [[0,2,1,3,5,4,6]] 3 8) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 4235 [[0,2,1,3,5,4,6]] false 3 8 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_533 : PLift (C0SliceCovered 7 8587 [[0,2,1,3,4,5,6]] 28 66) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 8587 [[0,2,1,3,4,5,6]] false 28 66 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_546 : PLift (C0SliceCovered 7 10319 [] 35 77) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 10319 [] false 35 77 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_573 : PLift (C0SliceCovered 7 16911 [[0,2,1,3,4,5,6]] 0 4) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 16911 [[0,2,1,3,4,5,6]] false 0 4 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_575 : PLift (C0SliceCovered 7 16911 [[0,2,1,3,4,5,6]] 9 18) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 16911 [[0,2,1,3,4,5,6]] false 9 18 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_578 : PLift (SeedCov 7 20575) :=
  ⟨checkSeedFull_sound (by omega) (by omega) (show checkSeedFull 7 20575 [] false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_606 : PLift (C1SliceCovered 7 264587 [] 104 12 85) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 7 264587 [] false 104 12 85 0x1 0 0 r_606 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_617 : PLift (SeedCov 7 268363) :=
  ⟨checkSeedFull_sound (by omega) (by omega) (show checkSeedFull 7 268363 [[0,2,1,3,4,5,6]] false 0x1f 0 0 r_617 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_625 : PLift (C0SliceCovered 7 282763 [[0,2,1,3,5,4,6]] 3 5) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 282763 [[0,2,1,3,5,4,6]] false 3 5 0x1ff 0x600 0 r_625 g_625 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_635 : PLift (C0SliceCovered 7 411743 [[0,1,3,2,4,5,6],[1,0,2,3,5,4,6],[1,0,3,2,5,4,6]] 6 29) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 411743 [[0,1,3,2,4,5,6],[1,0,2,3,5,4,6],[1,0,3,2,5,4,6]] false 6 29 0x3ffffffffffffff 0 0 r_635 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_637 : PLift (C0SliceCovered 7 528523 [] 0 3) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 528523 [] false 0 3 0x1 0 0 r_637 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_650 : PLift (C0SliceCovered 7 532623 [[1,0,2,4,3,6,5]] 12 49) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 532623 [[1,0,2,4,3,6,5]] false 12 49 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_681 : PLift (C0SliceCovered 7 657547 [[1,0,4,5,2,3,6]] 2 7) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 7 657547 [[1,0,4,5,2,3,6]] false 2 7 0x1ff 0 0 r_681 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_687 : PLift (C1SliceCovered 7 665679 [[0,2,1,4,3,6,5]] 82 0 17) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 7 665679 [[0,2,1,4,3,6,5]] false 82 0 17 0x77ff7ffffffdf1fed553e5effe7fffbf3bdfff7cdfbffffff7ffdbbfffcbf1befbfffff2f3bffffedefffbea7f7ffff 0x80080000002060028ac121001800040842000822040000008002440003406410000000d0c400000200004148080000 0x8010200080000000000400000010000000000000000000008000400000000000001010000010000000 r_687 g_687 [(46,[7,6,4,1,12,2,10,5,11,0,8,9,3]),(60,[0,2,1,4,3,6,5,11,10,8,9,7,12]),(208,[0,2,1,4,3,6,5,9,7,8,10,11,12]),(150,[0,2,1,4,3,6,5,9,10,8,7,11,12]),(50,[10,12,9,4,5,7,3,0,8,1,11,6,2]),(55,[0,2,1,4,3,6,5,10,11,8,7,9,12]),(48,[1,0,2,7,5,4,11,12,9,10,6,3,8]),(92,[0,2,1,4,3,6,5,9,10,8,7,11,12]),(172,[0,2,1,4,3,6,5,9,7,8,11,10,12]),(143,[0,2,1,4,3,6,5,9,8,7,10,11,12]),(54,[0,2,1,4,3,6,5,9,10,8,7,11,12])] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_710 : PLift (C1SliceCovered 7 792971 [[0,2,1,3,4,5,6],[4,1,2,6,0,5,3],[4,2,1,6,0,5,3]] 97 18 49) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 7 792971 [[0,2,1,3,4,5,6],[4,1,2,6,0,5,3],[4,2,1,6,0,5,3]] false 97 18 49 0x7ffffffebfbefffffffff 0x10001000000000 0x4040000000000 r_710 g_710 [(127,[7,11,5,6,0,9,3,8,1,2,12,4,10]),(81,[2,0,4,9,1,7,6,3,5,12,10,11,8])] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_802 : PLift (C1SliceCovered 7 1313163 [[1,0,4,5,2,3,6]] 66 33 57) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 7 1313163 [[1,0,4,5,2,3,6]] false 66 33 57 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_803 : PLift (C1SliceCovered 7 1313163 [[1,0,4,5,2,3,6]] 64 0 7) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 7 1313163 [[1,0,4,5,2,3,6]] false 64 0 7 0x1fffffff 0 0 r_803 #[] [] = true by decide +kernel)⟩

end Vizing13
