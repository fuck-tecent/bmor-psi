import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.PrimeCompact
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Cyclic
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Hadamard
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.HistogramTools
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.NodeBoxes
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Rank
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Seventh
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.SlabData

namespace AP3361.Q11Hist
open AP3361.PrimeHist PrimePowerAP

private theorem aligned (t i : ℕ) :
    HistTile.e 9 (HistBank.startBinAt 9 t+i) =
      PrimeGeometry.e 11 (PrimeGeometry.startBinAt 11 t+i) := by
  rfl

private theorem gaps (j : ℕ) :
    PrimeGeometry.e 11 (j+1) - PrimeGeometry.e 11 j ≤ 250*11 :=
  PrimeGeometry.gap (q:=11) (by decide) j

private noncomputable def loadBand {d t : ℕ}
    (a : SharedBand.Block (8+d) (fun i => HistTile.e 9 (HistBank.startBinAt 9 t+i)))
    (fit : SharedBand.ncycles 11 a.width ≤ 256)
    (v : {x : ℕ // x = Nat.mul (bandWord 11 a) 1}) : Block 11 d t :=
  fromBand (by decide) gaps a (aligned t) fit v

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b0x7 : Block 11 7 0 := by
  refine loadBand CommonBands.b0k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b128x7 : Block 11 7 128 := by
  refine loadBand CommonBands.b128k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b0x8 : Block 11 8 0 := join b0x7 b128x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b256x7 : Block 11 7 256 := by
  refine loadBand CommonBands.b256k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b384x7 : Block 11 7 384 := by
  refine loadBand CommonBands.b384k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b256x8 : Block 11 8 256 := join b256x7 b384x7
noncomputable def b0x9 : Block 11 9 0 := join b0x8 b256x8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b512x7 : Block 11 7 512 := by
  refine loadBand CommonBands.b512k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b640x7 : Block 11 7 640 := by
  refine loadBand CommonBands.b640k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b512x8 : Block 11 8 512 := join b512x7 b640x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b768x7 : Block 11 7 768 := by
  refine loadBand CommonBands.b768k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b896x7 : Block 11 7 896 := by
  refine loadBand CommonBands.b896k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b768x8 : Block 11 8 768 := join b768x7 b896x7
noncomputable def b512x9 : Block 11 9 512 := join b512x8 b768x8
noncomputable def b0x10 : Block 11 10 0 := join b0x9 b512x9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b1024x7 : Block 11 7 1024 := by
  refine loadBand CommonBands.b1024k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b1152x7 : Block 11 7 1152 := by
  refine loadBand CommonBands.b1152k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b1024x8 : Block 11 8 1024 := join b1024x7 b1152x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b1280x7 : Block 11 7 1280 := by
  refine loadBand CommonBands.b1280k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b1408x7 : Block 11 7 1408 := by
  refine loadBand CommonBands.b1408k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b1280x8 : Block 11 8 1280 := join b1280x7 b1408x7
noncomputable def b1024x9 : Block 11 9 1024 := join b1024x8 b1280x8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b1536x7 : Block 11 7 1536 := by
  refine loadBand CommonBands.b1536k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b1664x7 : Block 11 7 1664 := by
  refine loadBand CommonBands.b1664k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b1536x8 : Block 11 8 1536 := join b1536x7 b1664x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b1792x7 : Block 11 7 1792 := by
  refine loadBand CommonBands.b1792k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b1920x7 : Block 11 7 1920 := by
  refine loadBand CommonBands.b1920k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b1792x8 : Block 11 8 1792 := join b1792x7 b1920x7
noncomputable def b1536x9 : Block 11 9 1536 := join b1536x8 b1792x8
noncomputable def b1024x10 : Block 11 10 1024 := join b1024x9 b1536x9
noncomputable def b0x11 : Block 11 11 0 := join b0x10 b1024x10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b2048x7 : Block 11 7 2048 := by
  refine loadBand CommonBands.b2048k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b2176x7 : Block 11 7 2176 := by
  refine loadBand CommonBands.b2176k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b2048x8 : Block 11 8 2048 := join b2048x7 b2176x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b2304x7 : Block 11 7 2304 := by
  refine loadBand CommonBands.b2304k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b2432x7 : Block 11 7 2432 := by
  refine loadBand CommonBands.b2432k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b2304x8 : Block 11 8 2304 := join b2304x7 b2432x7
noncomputable def b2048x9 : Block 11 9 2048 := join b2048x8 b2304x8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b2560x7 : Block 11 7 2560 := by
  refine loadBand CommonBands.b2560k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b2688x7 : Block 11 7 2688 := by
  refine loadBand CommonBands.b2688k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b2560x8 : Block 11 8 2560 := join b2560x7 b2688x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b2816x7 : Block 11 7 2816 := by
  refine loadBand CommonBands.b2816k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b2944x7 : Block 11 7 2944 := by
  refine loadBand CommonBands.b2944k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b2816x8 : Block 11 8 2816 := join b2816x7 b2944x7
noncomputable def b2560x9 : Block 11 9 2560 := join b2560x8 b2816x8
noncomputable def b2048x10 : Block 11 10 2048 := join b2048x9 b2560x9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b3072x7 : Block 11 7 3072 := by
  refine loadBand CommonBands.b3072k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b3200x7 : Block 11 7 3200 := by
  refine loadBand CommonBands.b3200k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b3072x8 : Block 11 8 3072 := join b3072x7 b3200x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b3328x7 : Block 11 7 3328 := by
  refine loadBand CommonBands.b3328k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b3456x7 : Block 11 7 3456 := by
  refine loadBand CommonBands.b3456k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b3328x8 : Block 11 8 3328 := join b3328x7 b3456x7
noncomputable def b3072x9 : Block 11 9 3072 := join b3072x8 b3328x8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b3584x7 : Block 11 7 3584 := by
  refine loadBand CommonBands.b3584k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b3712x7 : Block 11 7 3712 := by
  refine loadBand CommonBands.b3712k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b3584x8 : Block 11 8 3584 := join b3584x7 b3712x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b3840x7 : Block 11 7 3840 := by
  refine loadBand CommonBands.b3840k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b3968x7 : Block 11 7 3968 := by
  refine loadBand CommonBands.b3968k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b3840x8 : Block 11 8 3840 := join b3840x7 b3968x7
noncomputable def b3584x9 : Block 11 9 3584 := join b3584x8 b3840x8
noncomputable def b3072x10 : Block 11 10 3072 := join b3072x9 b3584x9
noncomputable def b2048x11 : Block 11 11 2048 := join b2048x10 b3072x10
noncomputable def b0x12 : Block 11 12 0 := join b0x11 b2048x11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b4096x7 : Block 11 7 4096 := by
  refine loadBand CommonBands.b4096k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b4224x7 : Block 11 7 4224 := by
  refine loadBand CommonBands.b4224k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b4096x8 : Block 11 8 4096 := join b4096x7 b4224x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b4352x7 : Block 11 7 4352 := by
  refine loadBand CommonBands.b4352k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b4480x7 : Block 11 7 4480 := by
  refine loadBand CommonBands.b4480k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b4352x8 : Block 11 8 4352 := join b4352x7 b4480x7
noncomputable def b4096x9 : Block 11 9 4096 := join b4096x8 b4352x8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b4608x7 : Block 11 7 4608 := by
  refine loadBand CommonBands.b4608k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b4736x7 : Block 11 7 4736 := by
  refine loadBand CommonBands.b4736k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b4608x8 : Block 11 8 4608 := join b4608x7 b4736x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b4864x7 : Block 11 7 4864 := by
  refine loadBand CommonBands.b4864k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b4992x7 : Block 11 7 4992 := by
  refine loadBand CommonBands.b4992k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b4864x8 : Block 11 8 4864 := join b4864x7 b4992x7
noncomputable def b4608x9 : Block 11 9 4608 := join b4608x8 b4864x8
noncomputable def b4096x10 : Block 11 10 4096 := join b4096x9 b4608x9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b5120x7 : Block 11 7 5120 := by
  refine loadBand CommonBands.b5120k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b5248x7 : Block 11 7 5248 := by
  refine loadBand CommonBands.b5248k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b5120x8 : Block 11 8 5120 := join b5120x7 b5248x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b5376x7 : Block 11 7 5376 := by
  refine loadBand CommonBands.b5376k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b5504x7 : Block 11 7 5504 := by
  refine loadBand CommonBands.b5504k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b5376x8 : Block 11 8 5376 := join b5376x7 b5504x7
noncomputable def b5120x9 : Block 11 9 5120 := join b5120x8 b5376x8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b5632x7 : Block 11 7 5632 := by
  refine loadBand CommonBands.b5632k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b5760x7 : Block 11 7 5760 := by
  refine loadBand CommonBands.b5760k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b5632x8 : Block 11 8 5632 := join b5632x7 b5760x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b5888x7 : Block 11 7 5888 := by
  refine loadBand CommonBands.b5888k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b6016x7 : Block 11 7 6016 := by
  refine loadBand CommonBands.b6016k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b5888x8 : Block 11 8 5888 := join b5888x7 b6016x7
noncomputable def b5632x9 : Block 11 9 5632 := join b5632x8 b5888x8
noncomputable def b5120x10 : Block 11 10 5120 := join b5120x9 b5632x9
noncomputable def b4096x11 : Block 11 11 4096 := join b4096x10 b5120x10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b6144x7 : Block 11 7 6144 := by
  refine loadBand CommonBands.b6144k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b6272x7 : Block 11 7 6272 := by
  refine loadBand CommonBands.b6272k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b6144x8 : Block 11 8 6144 := join b6144x7 b6272x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b6400x7 : Block 11 7 6400 := by
  refine loadBand CommonBands.b6400k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b6528x7 : Block 11 7 6528 := by
  refine loadBand CommonBands.b6528k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b6400x8 : Block 11 8 6400 := join b6400x7 b6528x7
noncomputable def b6144x9 : Block 11 9 6144 := join b6144x8 b6400x8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b6656x7 : Block 11 7 6656 := by
  refine loadBand CommonBands.b6656k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b6784x7 : Block 11 7 6784 := by
  refine loadBand CommonBands.b6784k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b6656x8 : Block 11 8 6656 := join b6656x7 b6784x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b6912x7 : Block 11 7 6912 := by
  refine loadBand CommonBands.b6912k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b7040x7 : Block 11 7 7040 := by
  refine loadBand CommonBands.b7040k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b6912x8 : Block 11 8 6912 := join b6912x7 b7040x7
noncomputable def b6656x9 : Block 11 9 6656 := join b6656x8 b6912x8
noncomputable def b6144x10 : Block 11 10 6144 := join b6144x9 b6656x9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b7168x7 : Block 11 7 7168 := by
  refine loadBand CommonBands.b7168k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b7296x7 : Block 11 7 7296 := by
  refine loadBand CommonBands.b7296k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b7168x8 : Block 11 8 7168 := join b7168x7 b7296x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b7424x7 : Block 11 7 7424 := by
  refine loadBand CommonBands.b7424k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b7552x7 : Block 11 7 7552 := by
  refine loadBand CommonBands.b7552k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b7424x8 : Block 11 8 7424 := join b7424x7 b7552x7
noncomputable def b7168x9 : Block 11 9 7168 := join b7168x8 b7424x8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b7680x7 : Block 11 7 7680 := by
  refine loadBand CommonBands.b7680k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b7808x7 : Block 11 7 7808 := by
  refine loadBand CommonBands.b7808k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b7680x8 : Block 11 8 7680 := join b7680x7 b7808x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b7936x7 : Block 11 7 7936 := by
  refine loadBand CommonBands.b7936k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b8064x7 : Block 11 7 8064 := by
  refine loadBand CommonBands.b8064k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b7936x8 : Block 11 8 7936 := join b7936x7 b8064x7
noncomputable def b7680x9 : Block 11 9 7680 := join b7680x8 b7936x8
noncomputable def b7168x10 : Block 11 10 7168 := join b7168x9 b7680x9
noncomputable def b6144x11 : Block 11 11 6144 := join b6144x10 b7168x10
noncomputable def b4096x12 : Block 11 12 4096 := join b4096x11 b6144x11
noncomputable def b0x13 : Block 11 13 0 := join b0x12 b4096x12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b8192x7 : Block 11 7 8192 := by
  refine loadBand CommonBands.b8192k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b8320x7 : Block 11 7 8320 := by
  refine loadBand CommonBands.b8320k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b8192x8 : Block 11 8 8192 := join b8192x7 b8320x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b8448x7 : Block 11 7 8448 := by
  refine loadBand CommonBands.b8448k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b8576x7 : Block 11 7 8576 := by
  refine loadBand CommonBands.b8576k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b8448x8 : Block 11 8 8448 := join b8448x7 b8576x7
noncomputable def b8192x9 : Block 11 9 8192 := join b8192x8 b8448x8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b8704x7 : Block 11 7 8704 := by
  refine loadBand CommonBands.b8704k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b8832x7 : Block 11 7 8832 := by
  refine loadBand CommonBands.b8832k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b8704x8 : Block 11 8 8704 := join b8704x7 b8832x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b8960x7 : Block 11 7 8960 := by
  refine loadBand CommonBands.b8960k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b9088x7 : Block 11 7 9088 := by
  refine loadBand CommonBands.b9088k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b8960x8 : Block 11 8 8960 := join b8960x7 b9088x7
noncomputable def b8704x9 : Block 11 9 8704 := join b8704x8 b8960x8
noncomputable def b8192x10 : Block 11 10 8192 := join b8192x9 b8704x9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b9216x7 : Block 11 7 9216 := by
  refine loadBand CommonBands.b9216k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b9344x7 : Block 11 7 9344 := by
  refine loadBand CommonBands.b9344k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b9216x8 : Block 11 8 9216 := join b9216x7 b9344x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b9472x7 : Block 11 7 9472 := by
  refine loadBand CommonBands.b9472k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b9600x7 : Block 11 7 9600 := by
  refine loadBand CommonBands.b9600k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b9472x8 : Block 11 8 9472 := join b9472x7 b9600x7
noncomputable def b9216x9 : Block 11 9 9216 := join b9216x8 b9472x8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b9728x7 : Block 11 7 9728 := by
  refine loadBand CommonBands.b9728k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b9856x7 : Block 11 7 9856 := by
  refine loadBand CommonBands.b9856k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b9728x8 : Block 11 8 9728 := join b9728x7 b9856x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b9984x7 : Block 11 7 9984 := by
  refine loadBand CommonBands.b9984k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b10112x7 : Block 11 7 10112 := by
  refine loadBand CommonBands.b10112k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b9984x8 : Block 11 8 9984 := join b9984x7 b10112x7
noncomputable def b9728x9 : Block 11 9 9728 := join b9728x8 b9984x8
noncomputable def b9216x10 : Block 11 10 9216 := join b9216x9 b9728x9
noncomputable def b8192x11 : Block 11 11 8192 := join b8192x10 b9216x10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b10240x7 : Block 11 7 10240 := by
  refine loadBand CommonBands.b10240k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b10368x7 : Block 11 7 10368 := by
  refine loadBand CommonBands.b10368k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b10240x8 : Block 11 8 10240 := join b10240x7 b10368x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b10496x7 : Block 11 7 10496 := by
  refine loadBand CommonBands.b10496k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b10624x7 : Block 11 7 10624 := by
  refine loadBand CommonBands.b10624k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b10496x8 : Block 11 8 10496 := join b10496x7 b10624x7
noncomputable def b10240x9 : Block 11 9 10240 := join b10240x8 b10496x8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b10752x7 : Block 11 7 10752 := by
  refine loadBand CommonBands.b10752k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b10880x7 : Block 11 7 10880 := by
  refine loadBand CommonBands.b10880k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b10752x8 : Block 11 8 10752 := join b10752x7 b10880x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b11008x7 : Block 11 7 11008 := by
  refine loadBand CommonBands.b11008k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b11136x7 : Block 11 7 11136 := by
  refine loadBand CommonBands.b11136k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b11008x8 : Block 11 8 11008 := join b11008x7 b11136x7
noncomputable def b10752x9 : Block 11 9 10752 := join b10752x8 b11008x8
noncomputable def b10240x10 : Block 11 10 10240 := join b10240x9 b10752x9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b11264x7 : Block 11 7 11264 := by
  refine loadBand CommonBands.b11264k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b11392x7 : Block 11 7 11392 := by
  refine loadBand CommonBands.b11392k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b11264x8 : Block 11 8 11264 := join b11264x7 b11392x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b11520x7 : Block 11 7 11520 := by
  refine loadBand CommonBands.b11520k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b11648x7 : Block 11 7 11648 := by
  refine loadBand CommonBands.b11648k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b11520x8 : Block 11 8 11520 := join b11520x7 b11648x7
noncomputable def b11264x9 : Block 11 9 11264 := join b11264x8 b11520x8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b11776x7 : Block 11 7 11776 := by
  refine loadBand CommonBands.b11776k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b11904x7 : Block 11 7 11904 := by
  refine loadBand CommonBands.b11904k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b11776x8 : Block 11 8 11776 := join b11776x7 b11904x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b12032x7 : Block 11 7 12032 := by
  refine loadBand CommonBands.b12032k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b12160x7 : Block 11 7 12160 := by
  refine loadBand CommonBands.b12160k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b12032x8 : Block 11 8 12032 := join b12032x7 b12160x7
noncomputable def b11776x9 : Block 11 9 11776 := join b11776x8 b12032x8
noncomputable def b11264x10 : Block 11 10 11264 := join b11264x9 b11776x9
noncomputable def b10240x11 : Block 11 11 10240 := join b10240x10 b11264x10
noncomputable def b8192x12 : Block 11 12 8192 := join b8192x11 b10240x11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b12288x7 : Block 11 7 12288 := by
  refine loadBand CommonBands.b12288k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b12416x7 : Block 11 7 12416 := by
  refine loadBand CommonBands.b12416k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b12288x8 : Block 11 8 12288 := join b12288x7 b12416x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b12544x7 : Block 11 7 12544 := by
  refine loadBand CommonBands.b12544k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b12672x7 : Block 11 7 12672 := by
  refine loadBand CommonBands.b12672k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b12544x8 : Block 11 8 12544 := join b12544x7 b12672x7
noncomputable def b12288x9 : Block 11 9 12288 := join b12288x8 b12544x8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b12800x7 : Block 11 7 12800 := by
  refine loadBand CommonBands.b12800k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b12928x7 : Block 11 7 12928 := by
  refine loadBand CommonBands.b12928k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b12800x8 : Block 11 8 12800 := join b12800x7 b12928x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b13056x7 : Block 11 7 13056 := by
  refine loadBand CommonBands.b13056k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b13184x7 : Block 11 7 13184 := by
  refine loadBand CommonBands.b13184k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b13056x8 : Block 11 8 13056 := join b13056x7 b13184x7
noncomputable def b12800x9 : Block 11 9 12800 := join b12800x8 b13056x8
noncomputable def b12288x10 : Block 11 10 12288 := join b12288x9 b12800x9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b13312x7 : Block 11 7 13312 := by
  refine loadBand CommonBands.b13312k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b13440x7 : Block 11 7 13440 := by
  refine loadBand CommonBands.b13440k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b13312x8 : Block 11 8 13312 := join b13312x7 b13440x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b13568x7 : Block 11 7 13568 := by
  refine loadBand CommonBands.b13568k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b13696x7 : Block 11 7 13696 := by
  refine loadBand CommonBands.b13696k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b13568x8 : Block 11 8 13568 := join b13568x7 b13696x7
noncomputable def b13312x9 : Block 11 9 13312 := join b13312x8 b13568x8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b13824x7 : Block 11 7 13824 := by
  refine loadBand CommonBands.b13824k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b13952x7 : Block 11 7 13952 := by
  refine loadBand CommonBands.b13952k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b13824x8 : Block 11 8 13824 := join b13824x7 b13952x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b14080x7 : Block 11 7 14080 := by
  refine loadBand CommonBands.b14080k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b14208x7 : Block 11 7 14208 := by
  refine loadBand CommonBands.b14208k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b14080x8 : Block 11 8 14080 := join b14080x7 b14208x7
noncomputable def b13824x9 : Block 11 9 13824 := join b13824x8 b14080x8
noncomputable def b13312x10 : Block 11 10 13312 := join b13312x9 b13824x9
noncomputable def b12288x11 : Block 11 11 12288 := join b12288x10 b13312x10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b14336x7 : Block 11 7 14336 := by
  refine loadBand CommonBands.b14336k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b14464x7 : Block 11 7 14464 := by
  refine loadBand CommonBands.b14464k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b14336x8 : Block 11 8 14336 := join b14336x7 b14464x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b14592x7 : Block 11 7 14592 := by
  refine loadBand CommonBands.b14592k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b14720x7 : Block 11 7 14720 := by
  refine loadBand CommonBands.b14720k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b14592x8 : Block 11 8 14592 := join b14592x7 b14720x7
noncomputable def b14336x9 : Block 11 9 14336 := join b14336x8 b14592x8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b14848x7 : Block 11 7 14848 := by
  refine loadBand CommonBands.b14848k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b14976x7 : Block 11 7 14976 := by
  refine loadBand CommonBands.b14976k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b14848x8 : Block 11 8 14848 := join b14848x7 b14976x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b15104x7 : Block 11 7 15104 := by
  refine loadBand CommonBands.b15104k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b15232x7 : Block 11 7 15232 := by
  refine loadBand CommonBands.b15232k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b15104x8 : Block 11 8 15104 := join b15104x7 b15232x7
noncomputable def b14848x9 : Block 11 9 14848 := join b14848x8 b15104x8
noncomputable def b14336x10 : Block 11 10 14336 := join b14336x9 b14848x9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b15360x7 : Block 11 7 15360 := by
  refine loadBand CommonBands.b15360k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b15488x7 : Block 11 7 15488 := by
  refine loadBand CommonBands.b15488k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b15360x8 : Block 11 8 15360 := join b15360x7 b15488x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b15616x7 : Block 11 7 15616 := by
  refine loadBand CommonBands.b15616k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b15744x7 : Block 11 7 15744 := by
  refine loadBand CommonBands.b15744k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b15616x8 : Block 11 8 15616 := join b15616x7 b15744x7
noncomputable def b15360x9 : Block 11 9 15360 := join b15360x8 b15616x8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b15872x7 : Block 11 7 15872 := by
  refine loadBand CommonBands.b15872k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b16000x7 : Block 11 7 16000 := by
  refine loadBand CommonBands.b16000k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b15872x8 : Block 11 8 15872 := join b15872x7 b16000x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b16128x7 : Block 11 7 16128 := by
  refine loadBand CommonBands.b16128k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b16256x7 : Block 11 7 16256 := by
  refine loadBand CommonBands.b16256k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b16128x8 : Block 11 8 16128 := join b16128x7 b16256x7
noncomputable def b15872x9 : Block 11 9 15872 := join b15872x8 b16128x8
noncomputable def b15360x10 : Block 11 10 15360 := join b15360x9 b15872x9
noncomputable def b14336x11 : Block 11 11 14336 := join b14336x10 b15360x10
noncomputable def b12288x12 : Block 11 12 12288 := join b12288x11 b14336x11
noncomputable def b8192x13 : Block 11 13 8192 := join b8192x12 b12288x12
noncomputable def b0x14 : Block 11 14 0 := join b0x13 b8192x13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b16384x7 : Block 11 7 16384 := by
  refine loadBand CommonBands.b16384k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b16512x7 : Block 11 7 16512 := by
  refine loadBand CommonBands.b16512k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b16384x8 : Block 11 8 16384 := join b16384x7 b16512x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b16640x7 : Block 11 7 16640 := by
  refine loadBand CommonBands.b16640k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b16768x7 : Block 11 7 16768 := by
  refine loadBand CommonBands.b16768k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b16640x8 : Block 11 8 16640 := join b16640x7 b16768x7
noncomputable def b16384x9 : Block 11 9 16384 := join b16384x8 b16640x8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b16896x7 : Block 11 7 16896 := by
  refine loadBand CommonBands.b16896k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b17024x7 : Block 11 7 17024 := by
  refine loadBand CommonBands.b17024k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b16896x8 : Block 11 8 16896 := join b16896x7 b17024x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b17152x7 : Block 11 7 17152 := by
  refine loadBand CommonBands.b17152k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b17280x7 : Block 11 7 17280 := by
  refine loadBand CommonBands.b17280k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b17152x8 : Block 11 8 17152 := join b17152x7 b17280x7
noncomputable def b16896x9 : Block 11 9 16896 := join b16896x8 b17152x8
noncomputable def b16384x10 : Block 11 10 16384 := join b16384x9 b16896x9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b17408x7 : Block 11 7 17408 := by
  refine loadBand CommonBands.b17408k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b17536x7 : Block 11 7 17536 := by
  refine loadBand CommonBands.b17536k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b17408x8 : Block 11 8 17408 := join b17408x7 b17536x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b17664x7 : Block 11 7 17664 := by
  refine loadBand CommonBands.b17664k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b17792x7 : Block 11 7 17792 := by
  refine loadBand CommonBands.b17792k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b17664x8 : Block 11 8 17664 := join b17664x7 b17792x7
noncomputable def b17408x9 : Block 11 9 17408 := join b17408x8 b17664x8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b17920x7 : Block 11 7 17920 := by
  refine loadBand CommonBands.b17920k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b18048x7 : Block 11 7 18048 := by
  refine loadBand CommonBands.b18048k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b17920x8 : Block 11 8 17920 := join b17920x7 b18048x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b18176x7 : Block 11 7 18176 := by
  refine loadBand CommonBands.b18176k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b18304x7 : Block 11 7 18304 := by
  refine loadBand CommonBands.b18304k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b18176x8 : Block 11 8 18176 := join b18176x7 b18304x7
noncomputable def b17920x9 : Block 11 9 17920 := join b17920x8 b18176x8
noncomputable def b17408x10 : Block 11 10 17408 := join b17408x9 b17920x9
noncomputable def b16384x11 : Block 11 11 16384 := join b16384x10 b17408x10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b18432x7 : Block 11 7 18432 := by
  refine loadBand CommonBands.b18432k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b18560x7 : Block 11 7 18560 := by
  refine loadBand CommonBands.b18560k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b18432x8 : Block 11 8 18432 := join b18432x7 b18560x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b18688x7 : Block 11 7 18688 := by
  refine loadBand CommonBands.b18688k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b18816x7 : Block 11 7 18816 := by
  refine loadBand CommonBands.b18816k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b18688x8 : Block 11 8 18688 := join b18688x7 b18816x7
noncomputable def b18432x9 : Block 11 9 18432 := join b18432x8 b18688x8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b18944x7 : Block 11 7 18944 := by
  refine loadBand CommonBands.b18944k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b19072x7 : Block 11 7 19072 := by
  refine loadBand CommonBands.b19072k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b18944x8 : Block 11 8 18944 := join b18944x7 b19072x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b19200x7 : Block 11 7 19200 := by
  refine loadBand CommonBands.b19200k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b19328x7 : Block 11 7 19328 := by
  refine loadBand CommonBands.b19328k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b19200x8 : Block 11 8 19200 := join b19200x7 b19328x7
noncomputable def b18944x9 : Block 11 9 18944 := join b18944x8 b19200x8
noncomputable def b18432x10 : Block 11 10 18432 := join b18432x9 b18944x9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b19456x7 : Block 11 7 19456 := by
  refine loadBand CommonBands.b19456k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b19584x7 : Block 11 7 19584 := by
  refine loadBand CommonBands.b19584k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b19456x8 : Block 11 8 19456 := join b19456x7 b19584x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b19712x7 : Block 11 7 19712 := by
  refine loadBand CommonBands.b19712k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b19840x7 : Block 11 7 19840 := by
  refine loadBand CommonBands.b19840k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b19712x8 : Block 11 8 19712 := join b19712x7 b19840x7
noncomputable def b19456x9 : Block 11 9 19456 := join b19456x8 b19712x8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b19968x7 : Block 11 7 19968 := by
  refine loadBand CommonBands.b19968k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b20096x7 : Block 11 7 20096 := by
  refine loadBand CommonBands.b20096k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b19968x8 : Block 11 8 19968 := join b19968x7 b20096x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b20224x7 : Block 11 7 20224 := by
  refine loadBand CommonBands.b20224k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b20352x7 : Block 11 7 20352 := by
  refine loadBand CommonBands.b20352k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b20224x8 : Block 11 8 20224 := join b20224x7 b20352x7
noncomputable def b19968x9 : Block 11 9 19968 := join b19968x8 b20224x8
noncomputable def b19456x10 : Block 11 10 19456 := join b19456x9 b19968x9
noncomputable def b18432x11 : Block 11 11 18432 := join b18432x10 b19456x10
noncomputable def b16384x12 : Block 11 12 16384 := join b16384x11 b18432x11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b20480x7 : Block 11 7 20480 := by
  refine loadBand CommonBands.b20480k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b20608x7 : Block 11 7 20608 := by
  refine loadBand CommonBands.b20608k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b20480x8 : Block 11 8 20480 := join b20480x7 b20608x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b20736x7 : Block 11 7 20736 := by
  refine loadBand CommonBands.b20736k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b20864x7 : Block 11 7 20864 := by
  refine loadBand CommonBands.b20864k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b20736x8 : Block 11 8 20736 := join b20736x7 b20864x7
noncomputable def b20480x9 : Block 11 9 20480 := join b20480x8 b20736x8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b20992x7 : Block 11 7 20992 := by
  refine loadBand CommonBands.b20992k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b21120x7 : Block 11 7 21120 := by
  refine loadBand CommonBands.b21120k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b20992x8 : Block 11 8 20992 := join b20992x7 b21120x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b21248x7 : Block 11 7 21248 := by
  refine loadBand CommonBands.b21248k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b21376x7 : Block 11 7 21376 := by
  refine loadBand CommonBands.b21376k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b21248x8 : Block 11 8 21248 := join b21248x7 b21376x7
noncomputable def b20992x9 : Block 11 9 20992 := join b20992x8 b21248x8
noncomputable def b20480x10 : Block 11 10 20480 := join b20480x9 b20992x9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b21504x7 : Block 11 7 21504 := by
  refine loadBand CommonBands.b21504k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b21632x7 : Block 11 7 21632 := by
  refine loadBand CommonBands.b21632k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b21504x8 : Block 11 8 21504 := join b21504x7 b21632x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b21760x7 : Block 11 7 21760 := by
  refine loadBand CommonBands.b21760k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b21888x7 : Block 11 7 21888 := by
  refine loadBand CommonBands.b21888k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b21760x8 : Block 11 8 21760 := join b21760x7 b21888x7
noncomputable def b21504x9 : Block 11 9 21504 := join b21504x8 b21760x8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b22016x7 : Block 11 7 22016 := by
  refine loadBand CommonBands.b22016k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b22144x7 : Block 11 7 22144 := by
  refine loadBand CommonBands.b22144k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b22016x8 : Block 11 8 22016 := join b22016x7 b22144x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b22272x7 : Block 11 7 22272 := by
  refine loadBand CommonBands.b22272k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b22400x7 : Block 11 7 22400 := by
  refine loadBand CommonBands.b22400k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b22272x8 : Block 11 8 22272 := join b22272x7 b22400x7
noncomputable def b22016x9 : Block 11 9 22016 := join b22016x8 b22272x8
noncomputable def b21504x10 : Block 11 10 21504 := join b21504x9 b22016x9
noncomputable def b20480x11 : Block 11 11 20480 := join b20480x10 b21504x10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b22528x7 : Block 11 7 22528 := by
  refine loadBand CommonBands.b22528k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b22656x7 : Block 11 7 22656 := by
  refine loadBand CommonBands.b22656k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b22528x8 : Block 11 8 22528 := join b22528x7 b22656x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b22784x7 : Block 11 7 22784 := by
  refine loadBand CommonBands.b22784k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b22912x7 : Block 11 7 22912 := by
  refine loadBand CommonBands.b22912k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b22784x8 : Block 11 8 22784 := join b22784x7 b22912x7
noncomputable def b22528x9 : Block 11 9 22528 := join b22528x8 b22784x8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b23040x7 : Block 11 7 23040 := by
  refine loadBand CommonBands.b23040k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b23168x7 : Block 11 7 23168 := by
  refine loadBand CommonBands.b23168k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b23040x8 : Block 11 8 23040 := join b23040x7 b23168x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b23296x7 : Block 11 7 23296 := by
  refine loadBand CommonBands.b23296k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b23424x7 : Block 11 7 23424 := by
  refine loadBand CommonBands.b23424k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b23296x8 : Block 11 8 23296 := join b23296x7 b23424x7
noncomputable def b23040x9 : Block 11 9 23040 := join b23040x8 b23296x8
noncomputable def b22528x10 : Block 11 10 22528 := join b22528x9 b23040x9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b23552x7 : Block 11 7 23552 := by
  refine loadBand CommonBands.b23552k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b23680x7 : Block 11 7 23680 := by
  refine loadBand CommonBands.b23680k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b23552x8 : Block 11 8 23552 := join b23552x7 b23680x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b23808x7 : Block 11 7 23808 := by
  refine loadBand CommonBands.b23808k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b23936x7 : Block 11 7 23936 := by
  refine loadBand CommonBands.b23936k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b23808x8 : Block 11 8 23808 := join b23808x7 b23936x7
noncomputable def b23552x9 : Block 11 9 23552 := join b23552x8 b23808x8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b24064x7 : Block 11 7 24064 := by
  refine loadBand CommonBands.b24064k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b24192x7 : Block 11 7 24192 := by
  refine loadBand CommonBands.b24192k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b24064x8 : Block 11 8 24064 := join b24064x7 b24192x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b24320x7 : Block 11 7 24320 := by
  refine loadBand CommonBands.b24320k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b24448x7 : Block 11 7 24448 := by
  refine loadBand CommonBands.b24448k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b24320x8 : Block 11 8 24320 := join b24320x7 b24448x7
noncomputable def b24064x9 : Block 11 9 24064 := join b24064x8 b24320x8
noncomputable def b23552x10 : Block 11 10 23552 := join b23552x9 b24064x9
noncomputable def b22528x11 : Block 11 11 22528 := join b22528x10 b23552x10
noncomputable def b20480x12 : Block 11 12 20480 := join b20480x11 b22528x11
noncomputable def b16384x13 : Block 11 13 16384 := join b16384x12 b20480x12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b24576x7 : Block 11 7 24576 := by
  refine loadBand CommonBands.b24576k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b24704x7 : Block 11 7 24704 := by
  refine loadBand CommonBands.b24704k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b24576x8 : Block 11 8 24576 := join b24576x7 b24704x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b24832x7 : Block 11 7 24832 := by
  refine loadBand CommonBands.b24832k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b24960x7 : Block 11 7 24960 := by
  refine loadBand CommonBands.b24960k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b24832x8 : Block 11 8 24832 := join b24832x7 b24960x7
noncomputable def b24576x9 : Block 11 9 24576 := join b24576x8 b24832x8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b25088x7 : Block 11 7 25088 := by
  refine loadBand CommonBands.b25088k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b25216x7 : Block 11 7 25216 := by
  refine loadBand CommonBands.b25216k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b25088x8 : Block 11 8 25088 := join b25088x7 b25216x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b25344x7 : Block 11 7 25344 := by
  refine loadBand CommonBands.b25344k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b25472x7 : Block 11 7 25472 := by
  refine loadBand CommonBands.b25472k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b25344x8 : Block 11 8 25344 := join b25344x7 b25472x7
noncomputable def b25088x9 : Block 11 9 25088 := join b25088x8 b25344x8
noncomputable def b24576x10 : Block 11 10 24576 := join b24576x9 b25088x9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b25600x7 : Block 11 7 25600 := by
  refine loadBand CommonBands.b25600k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b25728x7 : Block 11 7 25728 := by
  refine loadBand CommonBands.b25728k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b25600x8 : Block 11 8 25600 := join b25600x7 b25728x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b25856x7 : Block 11 7 25856 := by
  refine loadBand CommonBands.b25856k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b25984x7 : Block 11 7 25984 := by
  refine loadBand CommonBands.b25984k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b25856x8 : Block 11 8 25856 := join b25856x7 b25984x7
noncomputable def b25600x9 : Block 11 9 25600 := join b25600x8 b25856x8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b26112x7 : Block 11 7 26112 := by
  refine loadBand CommonBands.b26112k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b26240x7 : Block 11 7 26240 := by
  refine loadBand CommonBands.b26240k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b26112x8 : Block 11 8 26112 := join b26112x7 b26240x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b26368x7 : Block 11 7 26368 := by
  refine loadBand CommonBands.b26368k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b26496x7 : Block 11 7 26496 := by
  refine loadBand CommonBands.b26496k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b26368x8 : Block 11 8 26368 := join b26368x7 b26496x7
noncomputable def b26112x9 : Block 11 9 26112 := join b26112x8 b26368x8
noncomputable def b25600x10 : Block 11 10 25600 := join b25600x9 b26112x9
noncomputable def b24576x11 : Block 11 11 24576 := join b24576x10 b25600x10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b26624x7 : Block 11 7 26624 := by
  refine loadBand CommonBands.b26624k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b26752x7 : Block 11 7 26752 := by
  refine loadBand CommonBands.b26752k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b26624x8 : Block 11 8 26624 := join b26624x7 b26752x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b26880x7 : Block 11 7 26880 := by
  refine loadBand CommonBands.b26880k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b27008x7 : Block 11 7 27008 := by
  refine loadBand CommonBands.b27008k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b26880x8 : Block 11 8 26880 := join b26880x7 b27008x7
noncomputable def b26624x9 : Block 11 9 26624 := join b26624x8 b26880x8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b27136x7 : Block 11 7 27136 := by
  refine loadBand CommonBands.b27136k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b27264x7 : Block 11 7 27264 := by
  refine loadBand CommonBands.b27264k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b27136x8 : Block 11 8 27136 := join b27136x7 b27264x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b27392x7 : Block 11 7 27392 := by
  refine loadBand CommonBands.b27392k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b27520x7 : Block 11 7 27520 := by
  refine loadBand CommonBands.b27520k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b27392x8 : Block 11 8 27392 := join b27392x7 b27520x7
noncomputable def b27136x9 : Block 11 9 27136 := join b27136x8 b27392x8
noncomputable def b26624x10 : Block 11 10 26624 := join b26624x9 b27136x9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b27648x7 : Block 11 7 27648 := by
  refine loadBand CommonBands.b27648k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b27776x7 : Block 11 7 27776 := by
  refine loadBand CommonBands.b27776k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b27648x8 : Block 11 8 27648 := join b27648x7 b27776x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b27904x7 : Block 11 7 27904 := by
  refine loadBand CommonBands.b27904k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b28032x7 : Block 11 7 28032 := by
  refine loadBand CommonBands.b28032k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b27904x8 : Block 11 8 27904 := join b27904x7 b28032x7
noncomputable def b27648x9 : Block 11 9 27648 := join b27648x8 b27904x8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b28160x7 : Block 11 7 28160 := by
  refine loadBand CommonBands.b28160k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b28288x7 : Block 11 7 28288 := by
  refine loadBand CommonBands.b28288k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b28160x8 : Block 11 8 28160 := join b28160x7 b28288x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b28416x7 : Block 11 7 28416 := by
  refine loadBand CommonBands.b28416k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b28544x7 : Block 11 7 28544 := by
  refine loadBand CommonBands.b28544k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b28416x8 : Block 11 8 28416 := join b28416x7 b28544x7
noncomputable def b28160x9 : Block 11 9 28160 := join b28160x8 b28416x8
noncomputable def b27648x10 : Block 11 10 27648 := join b27648x9 b28160x9
noncomputable def b26624x11 : Block 11 11 26624 := join b26624x10 b27648x10
noncomputable def b24576x12 : Block 11 12 24576 := join b24576x11 b26624x11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b28672x7 : Block 11 7 28672 := by
  refine loadBand CommonBands.b28672k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b28800x7 : Block 11 7 28800 := by
  refine loadBand CommonBands.b28800k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b28672x8 : Block 11 8 28672 := join b28672x7 b28800x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b28928x7 : Block 11 7 28928 := by
  refine loadBand CommonBands.b28928k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b29056x7 : Block 11 7 29056 := by
  refine loadBand CommonBands.b29056k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b28928x8 : Block 11 8 28928 := join b28928x7 b29056x7
noncomputable def b28672x9 : Block 11 9 28672 := join b28672x8 b28928x8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b29184x7 : Block 11 7 29184 := by
  refine loadBand CommonBands.b29184k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b29312x7 : Block 11 7 29312 := by
  refine loadBand CommonBands.b29312k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b29184x8 : Block 11 8 29184 := join b29184x7 b29312x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b29440x7 : Block 11 7 29440 := by
  refine loadBand CommonBands.b29440k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b29568x7 : Block 11 7 29568 := by
  refine loadBand CommonBands.b29568k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b29440x8 : Block 11 8 29440 := join b29440x7 b29568x7
noncomputable def b29184x9 : Block 11 9 29184 := join b29184x8 b29440x8
noncomputable def b28672x10 : Block 11 10 28672 := join b28672x9 b29184x9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b29696x7 : Block 11 7 29696 := by
  refine loadBand CommonBands.b29696k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b29824x7 : Block 11 7 29824 := by
  refine loadBand CommonBands.b29824k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b29696x8 : Block 11 8 29696 := join b29696x7 b29824x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b29952x7 : Block 11 7 29952 := by
  refine loadBand CommonBands.b29952k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b30080x7 : Block 11 7 30080 := by
  refine loadBand CommonBands.b30080k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b29952x8 : Block 11 8 29952 := join b29952x7 b30080x7
noncomputable def b29696x9 : Block 11 9 29696 := join b29696x8 b29952x8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b30208x7 : Block 11 7 30208 := by
  refine loadBand CommonBands.b30208k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b30336x7 : Block 11 7 30336 := by
  refine loadBand CommonBands.b30336k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b30208x8 : Block 11 8 30208 := join b30208x7 b30336x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b30464x7 : Block 11 7 30464 := by
  refine loadBand CommonBands.b30464k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b30592x7 : Block 11 7 30592 := by
  refine loadBand CommonBands.b30592k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b30464x8 : Block 11 8 30464 := join b30464x7 b30592x7
noncomputable def b30208x9 : Block 11 9 30208 := join b30208x8 b30464x8
noncomputable def b29696x10 : Block 11 10 29696 := join b29696x9 b30208x9
noncomputable def b28672x11 : Block 11 11 28672 := join b28672x10 b29696x10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b30720x7 : Block 11 7 30720 := by
  refine loadBand CommonBands.b30720k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b30848x7 : Block 11 7 30848 := by
  refine loadBand CommonBands.b30848k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b30720x8 : Block 11 8 30720 := join b30720x7 b30848x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b30976x7 : Block 11 7 30976 := by
  refine loadBand CommonBands.b30976k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b31104x7 : Block 11 7 31104 := by
  refine loadBand CommonBands.b31104k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b30976x8 : Block 11 8 30976 := join b30976x7 b31104x7
noncomputable def b30720x9 : Block 11 9 30720 := join b30720x8 b30976x8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b31232x7 : Block 11 7 31232 := by
  refine loadBand CommonBands.b31232k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b31360x6 : Block 11 6 31360 := by
  refine loadBand CommonBands.b31360k6 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b31424x6 : Block 11 6 31424 := by
  refine loadBand CommonBands.b31424k6 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b31360x7 : Block 11 7 31360 := join b31360x6 b31424x6
noncomputable def b31232x8 : Block 11 8 31232 := join b31232x7 b31360x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b31488x6 : Block 11 6 31488 := by
  refine loadBand CommonBands.b31488k6 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b31552x6 : Block 11 6 31552 := by
  refine loadBand CommonBands.b31552k6 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b31488x7 : Block 11 7 31488 := join b31488x6 b31552x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b31616x6 : Block 11 6 31616 := by
  refine loadBand CommonBands.b31616k6 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b31680x6 : Block 11 6 31680 := by
  refine loadBand CommonBands.b31680k6 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b31616x7 : Block 11 7 31616 := join b31616x6 b31680x6
noncomputable def b31488x8 : Block 11 8 31488 := join b31488x7 b31616x7
noncomputable def b31232x9 : Block 11 9 31232 := join b31232x8 b31488x8
noncomputable def b30720x10 : Block 11 10 30720 := join b30720x9 b31232x9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b31744x6 : Block 11 6 31744 := by
  refine loadBand CommonBands.b31744k6 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b31808x6 : Block 11 6 31808 := by
  refine loadBand CommonBands.b31808k6 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b31744x7 : Block 11 7 31744 := join b31744x6 b31808x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b31872x6 : Block 11 6 31872 := by
  refine loadBand CommonBands.b31872k6 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b31936x6 : Block 11 6 31936 := by
  refine loadBand CommonBands.b31936k6 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b31872x7 : Block 11 7 31872 := join b31872x6 b31936x6
noncomputable def b31744x8 : Block 11 8 31744 := join b31744x7 b31872x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b32000x6 : Block 11 6 32000 := by
  refine loadBand CommonBands.b32000k6 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b32064x6 : Block 11 6 32064 := by
  refine loadBand CommonBands.b32064k6 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b32000x7 : Block 11 7 32000 := join b32000x6 b32064x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b32128x6 : Block 11 6 32128 := by
  refine loadBand CommonBands.b32128k6 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b32192x6 : Block 11 6 32192 := by
  refine loadBand CommonBands.b32192k6 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b32128x7 : Block 11 7 32128 := join b32128x6 b32192x6
noncomputable def b32000x8 : Block 11 8 32000 := join b32000x7 b32128x7
noncomputable def b31744x9 : Block 11 9 31744 := join b31744x8 b32000x8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b32256x6 : Block 11 6 32256 := by
  refine loadBand CommonBands.b32256k6 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b32320x6 : Block 11 6 32320 := by
  refine loadBand CommonBands.b32320k6 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b32256x7 : Block 11 7 32256 := join b32256x6 b32320x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b32384x6 : Block 11 6 32384 := by
  refine loadBand CommonBands.b32384k6 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b32448x6 : Block 11 6 32448 := by
  refine loadBand CommonBands.b32448k6 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b32384x7 : Block 11 7 32384 := join b32384x6 b32448x6
noncomputable def b32256x8 : Block 11 8 32256 := join b32256x7 b32384x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b32512x6 : Block 11 6 32512 := by
  refine loadBand CommonBands.b32512k6 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b32576x6 : Block 11 6 32576 := by
  refine loadBand CommonBands.b32576k6 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b32512x7 : Block 11 7 32512 := join b32512x6 b32576x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b32640x6 : Block 11 6 32640 := by
  refine loadBand CommonBands.b32640k6 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b32704x6 : Block 11 6 32704 := by
  refine loadBand CommonBands.b32704k6 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b32640x7 : Block 11 7 32640 := join b32640x6 b32704x6
noncomputable def b32512x8 : Block 11 8 32512 := join b32512x7 b32640x7
noncomputable def b32256x9 : Block 11 9 32256 := join b32256x8 b32512x8
noncomputable def b31744x10 : Block 11 10 31744 := join b31744x9 b32256x9
noncomputable def b30720x11 : Block 11 11 30720 := join b30720x10 b31744x10
noncomputable def b28672x12 : Block 11 12 28672 := join b28672x11 b30720x11
noncomputable def b24576x13 : Block 11 13 24576 := join b24576x12 b28672x12
noncomputable def b16384x14 : Block 11 14 16384 := join b16384x13 b24576x13
noncomputable def b0x15 : Block 11 15 0 := join b0x14 b16384x14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b32768x5 : Block 11 5 32768 := by
  refine loadBand CommonBands.b32768k5 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b32800x5 : Block 11 5 32800 := by
  refine loadBand CommonBands.b32800k5 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b32768x6 : Block 11 6 32768 := join b32768x5 b32800x5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b32832x5 : Block 11 5 32832 := by
  refine loadBand CommonBands.b32832k5 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b32864x5 : Block 11 5 32864 := by
  refine loadBand CommonBands.b32864k5 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b32832x6 : Block 11 6 32832 := join b32832x5 b32864x5
noncomputable def b32768x7 : Block 11 7 32768 := join b32768x6 b32832x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b32896x5 : Block 11 5 32896 := by
  refine loadBand CommonBands.b32896k5 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b32928x5 : Block 11 5 32928 := by
  refine loadBand CommonBands.b32928k5 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b32896x6 : Block 11 6 32896 := join b32896x5 b32928x5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b32960x5 : Block 11 5 32960 := by
  refine loadBand CommonBands.b32960k5 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b32992x5 : Block 11 5 32992 := by
  refine loadBand CommonBands.b32992k5 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b32960x6 : Block 11 6 32960 := join b32960x5 b32992x5
noncomputable def b32896x7 : Block 11 7 32896 := join b32896x6 b32960x6
noncomputable def b32768x8 : Block 11 8 32768 := join b32768x7 b32896x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b33024x5 : Block 11 5 33024 := by
  refine loadBand CommonBands.b33024k5 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b33056x5 : Block 11 5 33056 := by
  refine loadBand CommonBands.b33056k5 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b33024x6 : Block 11 6 33024 := join b33024x5 b33056x5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b33088x5 : Block 11 5 33088 := by
  refine loadBand CommonBands.b33088k5 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b33120x5 : Block 11 5 33120 := by
  refine loadBand CommonBands.b33120k5 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b33088x6 : Block 11 6 33088 := join b33088x5 b33120x5
noncomputable def b33024x7 : Block 11 7 33024 := join b33024x6 b33088x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b33152x5 : Block 11 5 33152 := by
  refine loadBand CommonBands.b33152k5 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b33184x5 : Block 11 5 33184 := by
  refine loadBand CommonBands.b33184k5 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b33152x6 : Block 11 6 33152 := join b33152x5 b33184x5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b33216x5 : Block 11 5 33216 := by
  refine loadBand CommonBands.b33216k5 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b33248x5 : Block 11 5 33248 := by
  refine loadBand CommonBands.b33248k5 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b33216x6 : Block 11 6 33216 := join b33216x5 b33248x5
noncomputable def b33152x7 : Block 11 7 33152 := join b33152x6 b33216x6
noncomputable def b33024x8 : Block 11 8 33024 := join b33024x7 b33152x7
noncomputable def b32768x9 : Block 11 9 32768 := join b32768x8 b33024x8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b33280x5 : Block 11 5 33280 := by
  refine loadBand CommonBands.b33280k5 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b33312x5 : Block 11 5 33312 := by
  refine loadBand CommonBands.b33312k5 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b33280x6 : Block 11 6 33280 := join b33280x5 b33312x5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b33344x5 : Block 11 5 33344 := by
  refine loadBand CommonBands.b33344k5 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b33376x5 : Block 11 5 33376 := by
  refine loadBand CommonBands.b33376k5 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b33344x6 : Block 11 6 33344 := join b33344x5 b33376x5
noncomputable def b33280x7 : Block 11 7 33280 := join b33280x6 b33344x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b33408x5 : Block 11 5 33408 := by
  refine loadBand CommonBands.b33408k5 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b33440x5 : Block 11 5 33440 := by
  refine loadBand CommonBands.b33440k5 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b33408x6 : Block 11 6 33408 := join b33408x5 b33440x5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b33472x5 : Block 11 5 33472 := by
  refine loadBand CommonBands.b33472k5 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b33504x5 : Block 11 5 33504 := by
  refine loadBand CommonBands.b33504k5 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b33472x6 : Block 11 6 33472 := join b33472x5 b33504x5
noncomputable def b33408x7 : Block 11 7 33408 := join b33408x6 b33472x6
noncomputable def b33280x8 : Block 11 8 33280 := join b33280x7 b33408x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b33536x5 : Block 11 5 33536 := by
  refine loadBand CommonBands.b33536k5 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b33568x5 : Block 11 5 33568 := by
  refine loadBand CommonBands.b33568k5 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b33536x6 : Block 11 6 33536 := join b33536x5 b33568x5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b33600x5 : Block 11 5 33600 := by
  refine loadBand CommonBands.b33600k5 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b33632x5 : Block 11 5 33632 := by
  refine loadBand CommonBands.b33632k5 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b33600x6 : Block 11 6 33600 := join b33600x5 b33632x5
noncomputable def b33536x7 : Block 11 7 33536 := join b33536x6 b33600x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b33664x5 : Block 11 5 33664 := by
  refine loadBand CommonBands.b33664k5 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b33696x5 : Block 11 5 33696 := by
  refine loadBand CommonBands.b33696k5 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b33664x6 : Block 11 6 33664 := join b33664x5 b33696x5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b33728x5 : Block 11 5 33728 := by
  refine loadBand CommonBands.b33728k5 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b33760x5 : Block 11 5 33760 := by
  refine loadBand CommonBands.b33760k5 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b33728x6 : Block 11 6 33728 := join b33728x5 b33760x5
noncomputable def b33664x7 : Block 11 7 33664 := join b33664x6 b33728x6
noncomputable def b33536x8 : Block 11 8 33536 := join b33536x7 b33664x7
noncomputable def b33280x9 : Block 11 9 33280 := join b33280x8 b33536x8
noncomputable def b32768x10 : Block 11 10 32768 := join b32768x9 b33280x9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b33792x5 : Block 11 5 33792 := by
  refine loadBand CommonBands.b33792k5 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b33824x5 : Block 11 5 33824 := by
  refine loadBand CommonBands.b33824k5 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b33792x6 : Block 11 6 33792 := join b33792x5 b33824x5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b33856x5 : Block 11 5 33856 := by
  refine loadBand CommonBands.b33856k5 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b33888x5 : Block 11 5 33888 := by
  refine loadBand CommonBands.b33888k5 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b33856x6 : Block 11 6 33856 := join b33856x5 b33888x5
noncomputable def b33792x7 : Block 11 7 33792 := join b33792x6 b33856x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b33920x5 : Block 11 5 33920 := by
  refine loadBand CommonBands.b33920k5 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b33952x5 : Block 11 5 33952 := by
  refine loadBand CommonBands.b33952k5 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b33920x6 : Block 11 6 33920 := join b33920x5 b33952x5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b33984x5 : Block 11 5 33984 := by
  refine loadBand CommonBands.b33984k5 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b34016x5 : Block 11 5 34016 := by
  refine loadBand CommonBands.b34016k5 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b33984x6 : Block 11 6 33984 := join b33984x5 b34016x5
noncomputable def b33920x7 : Block 11 7 33920 := join b33920x6 b33984x6
noncomputable def b33792x8 : Block 11 8 33792 := join b33792x7 b33920x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b34048x5 : Block 11 5 34048 := by
  refine loadBand CommonBands.b34048k5 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b34080x5 : Block 11 5 34080 := by
  refine loadBand CommonBands.b34080k5 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b34048x6 : Block 11 6 34048 := join b34048x5 b34080x5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b34112x5 : Block 11 5 34112 := by
  refine loadBand CommonBands.b34112k5 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b34144x5 : Block 11 5 34144 := by
  refine loadBand CommonBands.b34144k5 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b34112x6 : Block 11 6 34112 := join b34112x5 b34144x5
noncomputable def b34048x7 : Block 11 7 34048 := join b34048x6 b34112x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b34176x5 : Block 11 5 34176 := by
  refine loadBand CommonBands.b34176k5 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b34208x4 : Block 11 4 34208 := by
  refine loadBand CommonBands.b34208k4 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b34224x4 : Block 11 4 34224 := by
  refine loadBand CommonBands.b34224k4 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b34208x5 : Block 11 5 34208 := join b34208x4 b34224x4
noncomputable def b34176x6 : Block 11 6 34176 := join b34176x5 b34208x5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b34240x4 : Block 11 4 34240 := by
  refine loadBand CommonBands.b34240k4 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b34256x4 : Block 11 4 34256 := by
  refine loadBand CommonBands.b34256k4 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b34240x5 : Block 11 5 34240 := join b34240x4 b34256x4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b34272x4 : Block 11 4 34272 := by
  refine loadBand CommonBands.b34272k4 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b34288x4 : Block 11 4 34288 := by
  refine loadBand CommonBands.b34288k4 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b34272x5 : Block 11 5 34272 := join b34272x4 b34288x4
noncomputable def b34240x6 : Block 11 6 34240 := join b34240x5 b34272x5
noncomputable def b34176x7 : Block 11 7 34176 := join b34176x6 b34240x6
noncomputable def b34048x8 : Block 11 8 34048 := join b34048x7 b34176x7
noncomputable def b33792x9 : Block 11 9 33792 := join b33792x8 b34048x8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b34304x4 : Block 11 4 34304 := by
  refine loadBand CommonBands.b34304k4 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b34320x4 : Block 11 4 34320 := by
  refine loadBand CommonBands.b34320k4 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b34304x5 : Block 11 5 34304 := join b34304x4 b34320x4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b34336x4 : Block 11 4 34336 := by
  refine loadBand CommonBands.b34336k4 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b34352x4 : Block 11 4 34352 := by
  refine loadBand CommonBands.b34352k4 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b34336x5 : Block 11 5 34336 := join b34336x4 b34352x4
noncomputable def b34304x6 : Block 11 6 34304 := join b34304x5 b34336x5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b34368x4 : Block 11 4 34368 := by
  refine loadBand CommonBands.b34368k4 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b34384x4 : Block 11 4 34384 := by
  refine loadBand CommonBands.b34384k4 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b34368x5 : Block 11 5 34368 := join b34368x4 b34384x4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b34400x4 : Block 11 4 34400 := by
  refine loadBand CommonBands.b34400k4 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b34416x4 : Block 11 4 34416 := by
  refine loadBand CommonBands.b34416k4 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b34400x5 : Block 11 5 34400 := join b34400x4 b34416x4
noncomputable def b34368x6 : Block 11 6 34368 := join b34368x5 b34400x5
noncomputable def b34304x7 : Block 11 7 34304 := join b34304x6 b34368x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b34432x4 : Block 11 4 34432 := by
  refine loadBand CommonBands.b34432k4 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b34448x4 : Block 11 4 34448 := by
  refine loadBand CommonBands.b34448k4 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b34432x5 : Block 11 5 34432 := join b34432x4 b34448x4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b34464x4 : Block 11 4 34464 := by
  refine loadBand CommonBands.b34464k4 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b34480x4 : Block 11 4 34480 := by
  refine loadBand CommonBands.b34480k4 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b34464x5 : Block 11 5 34464 := join b34464x4 b34480x4
noncomputable def b34432x6 : Block 11 6 34432 := join b34432x5 b34464x5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b34496x4 : Block 11 4 34496 := by
  refine loadBand CommonBands.b34496k4 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b34512x4 : Block 11 4 34512 := by
  refine loadBand CommonBands.b34512k4 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b34496x5 : Block 11 5 34496 := join b34496x4 b34512x4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b34528x4 : Block 11 4 34528 := by
  refine loadBand CommonBands.b34528k4 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b34544x4 : Block 11 4 34544 := by
  refine loadBand CommonBands.b34544k4 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b34528x5 : Block 11 5 34528 := join b34528x4 b34544x4
noncomputable def b34496x6 : Block 11 6 34496 := join b34496x5 b34528x5
noncomputable def b34432x7 : Block 11 7 34432 := join b34432x6 b34496x6
noncomputable def b34304x8 : Block 11 8 34304 := join b34304x7 b34432x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b34560x4 : Block 11 4 34560 := by
  refine loadBand CommonBands.b34560k4 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b34576x4 : Block 11 4 34576 := by
  refine loadBand CommonBands.b34576k4 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b34560x5 : Block 11 5 34560 := join b34560x4 b34576x4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b34592x4 : Block 11 4 34592 := by
  refine loadBand CommonBands.b34592k4 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b34608x4 : Block 11 4 34608 := by
  refine loadBand CommonBands.b34608k4 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b34592x5 : Block 11 5 34592 := join b34592x4 b34608x4
noncomputable def b34560x6 : Block 11 6 34560 := join b34560x5 b34592x5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b34624x4 : Block 11 4 34624 := by
  refine loadBand CommonBands.b34624k4 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b34640x4 : Block 11 4 34640 := by
  refine loadBand CommonBands.b34640k4 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b34624x5 : Block 11 5 34624 := join b34624x4 b34640x4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b34656x4 : Block 11 4 34656 := by
  refine loadBand CommonBands.b34656k4 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b34672x4 : Block 11 4 34672 := by
  refine loadBand CommonBands.b34672k4 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b34656x5 : Block 11 5 34656 := join b34656x4 b34672x4
noncomputable def b34624x6 : Block 11 6 34624 := join b34624x5 b34656x5
noncomputable def b34560x7 : Block 11 7 34560 := join b34560x6 b34624x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b34688x4 : Block 11 4 34688 := by
  refine loadBand CommonBands.b34688k4 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b34704x4 : Block 11 4 34704 := by
  refine loadBand CommonBands.b34704k4 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b34688x5 : Block 11 5 34688 := join b34688x4 b34704x4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b34720x4 : Block 11 4 34720 := by
  refine loadBand CommonBands.b34720k4 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b34736x2 : Block 11 2 34736 := by
  refine loadBand CommonBands.b34736k2 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b34740x2 : Block 11 2 34740 := PrimeHist.empty (by decide)
noncomputable def b34736x3 : Block 11 3 34736 := join b34736x2 b34740x2
noncomputable def b34744x3 : Block 11 3 34744 := PrimeHist.empty (by decide)
noncomputable def b34736x4 : Block 11 4 34736 := join b34736x3 b34744x3
noncomputable def b34720x5 : Block 11 5 34720 := join b34720x4 b34736x4
noncomputable def b34688x6 : Block 11 6 34688 := join b34688x5 b34720x5
noncomputable def b34752x6 : Block 11 6 34752 := PrimeHist.empty (by decide)
noncomputable def b34688x7 : Block 11 7 34688 := join b34688x6 b34752x6
noncomputable def b34560x8 : Block 11 8 34560 := join b34560x7 b34688x7
noncomputable def b34304x9 : Block 11 9 34304 := join b34304x8 b34560x8
noncomputable def b33792x10 : Block 11 10 33792 := join b33792x9 b34304x9
noncomputable def b32768x11 : Block 11 11 32768 := join b32768x10 b33792x10
noncomputable def b34816x11 : Block 11 11 34816 := PrimeHist.empty (by decide)
noncomputable def b32768x12 : Block 11 12 32768 := join b32768x11 b34816x11
noncomputable def b36864x12 : Block 11 12 36864 := PrimeHist.empty (by decide)
noncomputable def b32768x13 : Block 11 13 32768 := join b32768x12 b36864x12
noncomputable def b40960x13 : Block 11 13 40960 := PrimeHist.empty (by decide)
noncomputable def b32768x14 : Block 11 14 32768 := join b32768x13 b40960x13
noncomputable def b49152x14 : Block 11 14 49152 := PrimeHist.empty (by decide)
noncomputable def b32768x15 : Block 11 15 32768 := join b32768x14 b49152x14
noncomputable def b0x16 : Block 11 16 0 := join b0x15 b32768x15

noncomputable def root : Block 11 16 0 := b0x16

end AP3361.Q11Hist
