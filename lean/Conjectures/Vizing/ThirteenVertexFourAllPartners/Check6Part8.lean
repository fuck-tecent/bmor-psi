import Conjectures.Vizing.ThirteenVertexFourAllPartners.EngineC1
import Conjectures.Vizing.ThirteenVertexFourAllPartners.WitnessReg36
import Conjectures.Vizing.ThirteenVertexFourAllPartners.WitnessReg37
import Conjectures.Vizing.ThirteenVertexFourAllPartners.WitnessGen2

namespace Vizing13

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_272 : PLift (SeedCov 6 63) :=
  ⟨checkSeedFull_sound (by omega) (by omega) (show checkSeedFull 6 63 [[0,1,2,3,5,4],[0,1,3,2,4,5],[0,2,1,3,4,5],[0,3,2,1,4,5],[1,0,2,3,4,5],[2,1,0,3,4,5],[3,1,2,0,4,5],[0,2,3,1,4,5],[0,3,1,2,4,5],[1,2,0,3,4,5],[1,3,2,0,4,5],[2,0,1,3,4,5],[2,1,3,0,4,5],[3,0,2,1,4,5],[3,1,0,2,4,5],[0,1,3,2,5,4],[0,2,1,3,5,4],[0,3,2,1,5,4],[1,0,2,3,5,4],[1,0,3,2,4,5],[1,2,3,0,4,5],[1,3,0,2,4,5],[2,0,3,1,4,5],[2,1,0,3,5,4]] false 0x1fffffffffeebffff 0x1140000 0 r_272 g_272 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_277 : PLift (C0SliceCovered 6 139 [[0,1,3,2,4,5]] 3 31) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 6 139 [[0,1,3,2,4,5]] false 3 31 0x1fffffffffffffffffffdbff 0x2400 0 r_277 g_277 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_292 : PLift (C1SliceCovered 6 275 [[0,2,1,4,3,5]] 48 5 40) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 6 275 [[0,2,1,4,3,5]] false 48 5 40 0x3effffffff7ffffffff7ef 0x100000000800000000810 0 r_292 g_292 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_295 : PLift (MidRangeCovered 6 (collectMidC1Slice 6 395 [[0,2,1,3,4,5]] 40 0 1).1 0 5000) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 6 (collectMidC1Slice 6 395 [[0,2,1,3,4,5]] 40 0 1).1 0 5000 false 0x3ffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffd7ffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffff 0x400000000000000000000000000000000000000000000000000004000000000000000000000000002800000000000000000000000000000000000000001000000000000000000000000000000 0 r_295 g_295 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_302 : PLift (MidRangeCovered 6 (collectMidC1Slice 6 395 [[0,2,1,3,4,5]] 40 3 4).1 10000 10189) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 6 (collectMidC1Slice 6 395 [[0,2,1,3,4,5]] 40 3 4).1 10000 189 false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_307 : PLift (MidRangeCovered 6 (collectMidC1Slice 6 395 [[0,2,1,3,4,5]] 40 5 6).1 5000 6437) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 6 (collectMidC1Slice 6 395 [[0,2,1,3,4,5]] 40 5 6).1 5000 1437 false 0xffffffffffff7f 0x80 0 r_307 g_307 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_309 : PLift (C0SliceCovered 6 395 [[0,2,1,3,4,5]] 1 30) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 6 395 [[0,2,1,3,4,5]] false 1 30 0x1fffffffffffffffffffd7fbffffffefffffefffffffffffffffffffffeffffffffffffbfff7fffffff6ffffffff7ffffffffffffffffffeffffff 0x28040000001000001000000000000000000000100000000000040008000000090000000080000000000000000001000000 0 r_309 g_309 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_310 : PLift (C0SliceCovered 6 515 [[0,1,2,4,3,5],[0,2,1,3,4,5],[0,2,1,4,3,5]] 0 1) :=
  ⟨checkC0Slice_sound (by omega) (by omega) (show checkC0Slice 6 515 [[0,1,2,4,3,5],[0,2,1,3,4,5],[0,2,1,4,3,5]] false 0 1 0xffffffff 0 0 r_310 #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_329 : PLift (MidRangeCovered 6 (collectMidC1Slice 6 655 [[1,0,2,4,3,5]] 36 2 3).1 5000 10000) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 6 (collectMidC1Slice 6 655 [[1,0,2,4,3,5]] 36 2 3).1 5000 5000 false 0x1ffffffffffffffffffffff7fffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffeffffffdfeffffffffffffffdfffffffffffffff 0x8000000000000000200000000000000000000000000000000000000000000000020000000001000000201000000000000002000000000000000 0 r_329 g_329 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_334 : PLift (C1SliceCovered 6 787 [[0,2,1,4,3,5],[1,0,3,2,4,5],[2,4,0,3,1,5],[3,1,4,0,2,5],[4,3,2,1,0,5],[1,3,0,4,2,5],[2,0,4,1,3,5],[3,4,1,2,0,5],[4,2,3,0,1,5]] 50 0 1) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 6 787 [[0,2,1,4,3,5],[1,0,3,2,4,5],[2,4,0,3,1,5],[3,1,4,0,2,5],[4,3,2,1,0,5],[1,3,0,4,2,5],[2,0,4,1,3,5],[3,4,1,2,0,5],[4,2,3,0,1,5]] false 50 0 1 0x5ffbfffffffffffffffffffffff7effdf7ffffffffffeffffffffdffd7efc7fffffffffffffffefffffffefffdfffffffffffff7ffffffffffe7bffffffefffffffffffff7fff71ffffffffdfffffffffffefffffeffffffffeffbfffffff7fffbfffdffffffbdfffff7ffffffffffffffffffffdffffef3fffdfbffffffffffffffffffffffff7ffffffffffffbfffffffffffff 0x2004000000000000000000000008000200000000000010000000000028001800000000000000010000000000000000000000000800000000001840000000000000000000080008e0000000020000000000010000010000000000000000000800040002000000420000080000000000000000000000000104000204000000000000000000000000800000000000040000000000000 0x10000800000000000000000002000010200000000000000000000000010002000000000000000000000000000000000100000000000000000000000000000000000000000000000000000010040000000000000000000000000000000000000000000000000020000008000000000000000000000000000000000000000000000000000000000 r_334 g_334 [(200,[3,4,1,2,0,5,10,9,7,6,8,11,12]),(108,[3,4,1,2,0,5,9,8,10,6,7,11,12]),(40,[2,0,4,1,3,5,6,7,9,8,11,10,12]),(34,[7,5,1,9,11,2,0,8,4,12,6,3,10]),(199,[3,1,4,0,2,5,8,9,6,7,11,10,12]),(198,[3,4,1,2,0,5,8,9,6,7,10,11,12]),(236,[3,4,9,6,5,0,1,2,10,8,7,12,11]),(122,[3,1,4,0,2,5,8,9,6,7,10,11,12]),(115,[3,1,4,0,2,5,8,9,7,6,10,11,12]),(205,[3,4,1,2,0,5,8,6,7,9,10,11,12]),(99,[3,1,4,0,2,10,11,6,7,12,5,8,9]),(18,[3,1,4,0,2,5,6,7,8,9,11,10,12])] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_335 : PLift (MidRangeCovered 6 (collectMidC1Slice 6 787 [[0,2,1,4,3,5],[1,0,3,2,4,5],[2,4,0,3,1,5],[3,1,4,0,2,5],[4,3,2,1,0,5],[1,3,0,4,2,5],[2,0,4,1,3,5],[3,4,1,2,0,5],[4,2,3,0,1,5]] 50 1 2).1 0 2717) :=
  ⟨checkMidChunk_sound (by omega) (by omega) (show checkMidChunk 6 (collectMidC1Slice 6 787 [[0,2,1,4,3,5],[1,0,3,2,4,5],[2,4,0,3,1,5],[3,1,4,0,2,5],[4,3,2,1,0,5],[1,3,0,4,2,5],[2,0,4,1,3,5],[3,4,1,2,0,5],[4,2,3,0,1,5]] 50 1 2).1 0 2717 false 0xffffffe973ffffddefffbffe9fffdfffffffeffbffb7ffffffb7fefffffd7dffffdfdf5fffbafffffffbfffffeffdbfff7fffdfeffbbffbf7f3ff77ffe5fffbfffffebbfcefe267fffffbfffff8fffffffff37efff9ffffefffcff7efdfffffffffefbfffffffbffffffffffe7feffffff7fffffefff7f7fffff7ffffffffffffffffffdff7afff77fabffdfeffedffffffdfdda7ffffffb97bfffffffc7bfedfefffffffbffdfe9ffffedfffffefffedfffdfff7f8bffbffffeffffffffffffffffffffeff5fdffffffff7fffdffffff7e3fcfffffbfffbbbfffbefffbffffffcbfffeffeffff7ffcfffffbf7ffcffffffffffffffbffffff73ff7ffffffffbdffffaffefffffffffffefffffffefffffffefffffffffffffefbfffffffffffffffffefffffffffeefffffffffffffffffffffffffffffff 0x168c0000220000400100002000000010000040000000080100000000000000008000400000000400000100240008000201004400008040088000800040000014402100d10000004000003000000000880000000001000300800200000000010400000004000000000018010000000000001000008000008000000000000000000200800008805000200001200000020205800000004040000000184010010000000400201600001000000100012000200080740040000100000000000000000000100802000000008000200000001c0100000400004400041000400000034000100100008003000004080030000000000000040000000c00000000000020000500100000000000100000001000000010000000000000104000000000000000001000000000010000000000000000000000000000000 0x100000006000000000000004000800000040000000028200002020200005000000000000000000000000000000000040008000000120000000000000100108800000000000400000000040100060000000000001000000000000000000000000000000000000000000800000000080000000000000000000000000000005000000040000100000000000002000000004280000000020000200000000000000000000020000000000000000000000000000000000000000000000000000020000000000000000000008000200000000040000000000000000000000000000000000000000000000000000000000000000008000800000000400000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000 r_335 g_335 [(101,[1,3,0,4,2,5,11,7,6,8,9,10,12]),(38,[3,1,4,0,2,5,7,8,6,9,11,10,12]),(203,[3,1,4,0,2,5,8,7,9,6,10,11,12]),(161,[4,3,2,1,0,5,7,6,9,8,11,10,12]),(206,[4,3,2,1,0,5,7,6,9,8,10,11,12]),(203,[4,2,3,0,1,5,6,9,7,8,10,11,12]),(135,[3,1,4,0,2,5,8,7,10,6,9,11,12]),(189,[4,3,2,1,0,5,7,6,9,8,11,10,12]),(121,[4,3,2,1,0,5,7,6,8,9,11,10,12]),(213,[4,3,2,1,0,5,7,6,8,9,10,11,12]),(202,[4,3,2,1,0,5,7,6,10,8,9,11,12]),(82,[3,1,4,0,2,5,7,6,9,8,10,11,12]),(80,[3,1,4,0,2,5,9,7,6,8,10,11,12]),(218,[4,3,2,1,0,5,7,6,8,9,11,10,12]),(167,[3,1,4,0,2,5,9,7,6,8,10,11,12]),(114,[4,3,2,1,0,5,7,6,8,9,11,10,12]),(160,[7,0,11,2,9,3,10,4,1,8,12,5,6]),(212,[4,3,2,1,0,5,7,6,8,9,11,10,12]),(240,[6,4,1,7,0,9,12,5,10,3,11,2,8]),(134,[4,3,2,1,0,5,7,6,10,8,9,11,12]),(112,[7,0,10,5,11,3,8,1,4,6,2,12,9]),(119,[4,7,2,11,10,1,0,3,6,12,5,8,9]),(226,[4,2,3,0,1,5,6,9,7,8,10,11,12]),(204,[3,1,4,0,2,5,8,10,7,9,6,11,12]),(201,[4,7,2,5,8,1,3,6,9,0,12,11,10]),(225,[4,3,2,1,0,5,7,6,8,10,11,9,12]),(201,[4,3,2,1,0,5,7,6,9,8,10,11,12]),(120,[6,1,11,3,8,2,4,0,10,9,12,5,7]),(163,[3,1,4,0,2,5,8,7,9,6,10,11,12]),(238,[4,2,7,8,11,1,3,0,6,12,10,5,9]),(162,[3,1,4,0,2,5,8,7,9,6,10,11,12]),(188,[4,3,2,1,0,5,7,6,8,9,10,11,12]),(211,[4,3,2,1,0,5,7,6,8,9,11,10,12]),(181,[4,2,3,0,1,5,6,9,7,8,11,10,12]),(163,[4,2,3,0,1,5,6,9,7,8,10,11,12]),(144,[4,3,2,1,0,5,7,6,10,8,9,11,12]),(39,[1,3,0,4,2,5,7,6,8,9,10,11,12]),(246,[3,1,11,6,10,2,4,0,9,12,5,8,7]),(237,[4,3,2,1,0,5,7,6,8,9,10,11,12]),(241,[4,3,2,1,0,5,7,6,8,9,11,10,12]),(23,[4,2,7,9,11,1,6,0,3,12,10,5,8]),(131,[0,7,2,5,9,3,8,4,1,11,12,6,10]),(140,[0,7,2,5,9,3,8,4,1,6,11,12,10]),(247,[3,1,4,0,2,5,7,9,6,8,11,10,12]),(162,[4,2,3,0,1,5,6,9,7,8,10,11,12]),(185,[1,6,3,11,9,2,10,4,0,12,5,8,7]),(221,[4,6,3,5,9,0,7,1,2,12,11,8,10]),(17,[6,4,1,2,0,9,3,12,11,5,7,10,8]),(233,[4,3,2,1,0,5,7,6,8,9,11,10,12])] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_342 : PLift (C1SliceCovered 6 787 [[0,2,1,4,3,5],[1,0,3,2,4,5],[2,4,0,3,1,5],[3,1,4,0,2,5],[4,3,2,1,0,5],[1,3,0,4,2,5],[2,0,4,1,3,5],[3,4,1,2,0,5],[4,2,3,0,1,5]] 50 5 24) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 6 787 [[0,2,1,4,3,5],[1,0,3,2,4,5],[2,4,0,3,1,5],[3,1,4,0,2,5],[4,3,2,1,0,5],[1,3,0,4,2,5],[2,0,4,1,3,5],[3,4,1,2,0,5],[4,2,3,0,1,5]] false 50 5 24 0x3ffffffffe6fff7fffffffffffffffffdffffffffffffffffffffffffffffef7ff3ffffff3fffffffdffff3fffffffffffffbffffffffffeffbfff7ffffff7fffffffffffff7efbfffffff7c7feefffffffffffdaffff7ffffffffffffffffffffefffffffeffbffffdf7f7ffff7ffffffffffeffff9fcf7fffffe6feefffffffffffffffffffbff 0x90008000000000000000000000000000000000000000000000010000c000000c000000000000800000000000004000000000010040008000000800000000000008104000000082001100000000000240000800000000000000000000100000000004000020808000080000000000100002000800000190110000000000000000000400 0x10000000000000000000000200000000000000000000000000000080000000000000000020000400000000000000000000000000000000000000000000000000000000000000001800000000000000010000000000000000000000000000000001000000000000000000000000000000004030000000000000000000000000000000000 r_342 g_342 [(31,[2,0,4,1,3,5,6,8,7,11,9,10,12]),(28,[2,0,4,1,3,5,6,8,7,11,10,9,12]),(35,[2,0,4,1,3,5,6,8,7,11,10,9,12]),(33,[2,0,4,1,3,5,6,8,7,10,9,11,12]),(32,[0,2,1,4,3,5,6,7,8,9,10,11,12]),(37,[2,0,4,1,3,5,6,9,7,8,11,10,12]),(36,[2,0,4,1,3,5,6,9,7,8,11,10,12]),(29,[2,0,4,1,3,5,6,8,7,10,11,9,12]),(27,[2,0,4,1,3,5,6,8,7,11,9,10,12]),(30,[2,0,4,1,3,5,6,8,7,10,11,9,12]),(26,[2,0,4,1,3,5,6,8,7,10,9,11,12]),(25,[2,0,4,1,3,5,6,8,7,10,9,11,12])] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_356 : PLift (C1SliceCovered 6 4235 [[0,2,1,3,5,4]] 42 6 8) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 6 4235 [[0,2,1,3,5,4]] false 42 6 8 0x3ffffffffffffffffffffffffffffffffffffffffffffbfffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffeffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffff7efffbffbffbffbfffffffffffffffbffffffffbffffffffffffffffffffffffffffffd7fffffffdffffffffeeffffffdfffffffffdefffffffdffffffffffffffffffff 0x400000000000800000000000000000000000000000000000800000000010000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000008100040040040040000000000000000000000004000000000000000000000000000000280000000200000000110000002000000000210000000200000000000000000000 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 r_356 g_356 [(155,[0,2,1,3,5,4,10,11,6,8,7,9,12])] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_368 : PLift (SeedCov 6 4239) :=
  ⟨checkSeedFull_sound (by omega) (by omega) (show checkSeedFull 6 4239 [[0,2,1,3,5,4],[1,0,2,4,3,5],[2,1,0,5,4,3],[1,2,0,4,5,3],[2,0,1,5,3,4]] false 0 0 0 #[] #[] [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_388 : PLift (C1SliceCovered 6 16403 [[0,1,2,3,5,4],[1,0,3,2,4,5],[1,0,3,2,5,4]] 44 5 7) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 6 16403 [[0,1,2,3,5,4],[1,0,3,2,4,5],[1,0,3,2,5,4]] false 44 5 7 0xffffffffffffffffeffffbffffffffffffffffffffffffffffbffffffbffefffffffffffffffffffffffffffffffffffffffffffff77fffffffffffffffffffffffffbffffffffffffffbfffffffbfffff 0x10000400000000000000000000000000004000000400100000000000000000000000000000000000000000000088000000000000000000000000040000000000000000000000400000 0x40000000000000 r_388 g_388 [(148,[1,0,3,2,5,4,10,9,8,6,7,11,12])] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_390 : PLift (C1SliceCovered 6 16403 [[0,1,2,3,5,4],[1,0,3,2,4,5],[1,0,3,2,5,4]] 44 10 23) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 6 16403 [[0,1,2,3,5,4],[1,0,3,2,4,5],[1,0,3,2,5,4]] false 44 10 23 0xfffffff7ffffffff 0x10000000800000000 0 r_390 g_390 [] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_415 : PLift (C1SliceCovered 6 16435 [[0,1,2,3,5,4],[0,2,1,3,4,5],[3,1,2,0,4,5],[0,2,1,3,5,4],[1,0,3,2,4,5],[1,3,0,2,4,5],[2,0,3,1,4,5],[2,3,0,1,4,5],[3,1,2,0,5,4],[3,2,1,0,4,5],[1,0,3,2,5,4],[1,3,0,2,5,4],[2,0,3,1,5,4],[2,3,0,1,5,4],[3,2,1,0,5,4]] 44 0 2) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 6 16435 [[0,1,2,3,5,4],[0,2,1,3,4,5],[3,1,2,0,4,5],[0,2,1,3,5,4],[1,0,3,2,4,5],[1,3,0,2,4,5],[2,0,3,1,4,5],[2,3,0,1,4,5],[3,1,2,0,5,4],[3,2,1,0,4,5],[1,0,3,2,5,4],[1,3,0,2,5,4],[2,0,3,1,5,4],[2,3,0,1,5,4],[3,2,1,0,5,4]] false 44 0 2 0xfffffffbffffffff7fffffbf7fffeffffffbffffffffffffffe7fffffffffffff7fdffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffb7ffffffffffff7fffffffffffef 0x4000000008000004080001000000400000000000000180000000000000802000000000000000000100000000000000000000000000000000000000000000800000000000000000000000010 0x4000000000000080000000000000 r_415 g_415 [(124,[12,8,10,5,4,0,1,11,2,9,6,7,3]),(168,[3,2,1,0,4,5,8,6,7,9,10,11,12])] = true by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
def chk_424 : PLift (C1SliceCovered 6 16435 [[0,1,2,3,5,4],[0,2,1,3,4,5],[3,1,2,0,4,5],[0,2,1,3,5,4],[1,0,3,2,4,5],[1,3,0,2,4,5],[2,0,3,1,4,5],[2,3,0,1,4,5],[3,1,2,0,5,4],[3,2,1,0,4,5],[1,0,3,2,5,4],[1,3,0,2,5,4],[2,0,3,1,5,4],[2,3,0,1,5,4],[3,2,1,0,5,4]] 44 9 11) :=
  ⟨checkC1Slice_sound (by omega) (by omega) (show checkC1Slice 6 16435 [[0,1,2,3,5,4],[0,2,1,3,4,5],[3,1,2,0,4,5],[0,2,1,3,5,4],[1,0,3,2,4,5],[1,3,0,2,4,5],[2,0,3,1,4,5],[2,3,0,1,4,5],[3,1,2,0,5,4],[3,2,1,0,4,5],[1,0,3,2,5,4],[1,3,0,2,5,4],[2,0,3,1,5,4],[2,3,0,1,5,4],[3,2,1,0,5,4]] false 44 9 11 0x3fffffffff 0 0 r_424 #[] [] = true by decide +kernel)⟩

end Vizing13
