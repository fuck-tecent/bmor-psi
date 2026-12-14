import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.PrimeCompact
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Cyclic
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Hadamard
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.HistogramTools
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.NodeBoxes
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Rank
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Seventh
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.SlabData

namespace AP3361.Q19Hist
open AP3361.PrimeHist PrimePowerAP

private theorem aligned (t i : ℕ) :
    HistTile.e 9 (HistBank.startBinAt 9 (2*t)+2*i) =
      PrimeGeometry.e 19 (PrimeGeometry.startBinAt 19 t+i) := by
  exact SharedBand.e_group (p := 9) (q := 25) (r := 2) (by decide) (by decide) (by decide) t i

private theorem gaps (j : ℕ) :
    PrimeGeometry.e 19 (j+1) - PrimeGeometry.e 19 j ≤ 250*19 :=
  PrimeGeometry.gap (q:=19) (by decide) j

private noncomputable def loadBand {d t : ℕ}
    (a : SharedBand.Block (8+d) (fun i => HistTile.e 9 (HistBank.startBinAt 9 (2*t)+2*i)))
    (fit : SharedBand.ncycles 19 a.width ≤ 256)
    (v : {x : ℕ // x = Nat.mul (bandWord 19 a) 1}) : Block 19 d t :=
  fromBand (by decide) gaps a (aligned t) fit v

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b0x6 : Block 19 6 0 := by
  refine loadBand CommonBands.hb0k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b64x6 : Block 19 6 64 := by
  refine loadBand CommonBands.hb128k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b0x7 : Block 19 7 0 := join b0x6 b64x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b128x6 : Block 19 6 128 := by
  refine loadBand CommonBands.hb256k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b192x6 : Block 19 6 192 := by
  refine loadBand CommonBands.hb384k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b128x7 : Block 19 7 128 := join b128x6 b192x6
noncomputable def b0x8 : Block 19 8 0 := join b0x7 b128x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b256x6 : Block 19 6 256 := by
  refine loadBand CommonBands.hb512k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b320x6 : Block 19 6 320 := by
  refine loadBand CommonBands.hb640k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b256x7 : Block 19 7 256 := join b256x6 b320x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b384x6 : Block 19 6 384 := by
  refine loadBand CommonBands.hb768k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b448x6 : Block 19 6 448 := by
  refine loadBand CommonBands.hb896k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b384x7 : Block 19 7 384 := join b384x6 b448x6
noncomputable def b256x8 : Block 19 8 256 := join b256x7 b384x7
noncomputable def b0x9 : Block 19 9 0 := join b0x8 b256x8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b512x6 : Block 19 6 512 := by
  refine loadBand CommonBands.hb1024k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b576x6 : Block 19 6 576 := by
  refine loadBand CommonBands.hb1152k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b512x7 : Block 19 7 512 := join b512x6 b576x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b640x6 : Block 19 6 640 := by
  refine loadBand CommonBands.hb1280k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b704x6 : Block 19 6 704 := by
  refine loadBand CommonBands.hb1408k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b640x7 : Block 19 7 640 := join b640x6 b704x6
noncomputable def b512x8 : Block 19 8 512 := join b512x7 b640x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b768x6 : Block 19 6 768 := by
  refine loadBand CommonBands.hb1536k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b832x6 : Block 19 6 832 := by
  refine loadBand CommonBands.hb1664k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b768x7 : Block 19 7 768 := join b768x6 b832x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b896x6 : Block 19 6 896 := by
  refine loadBand CommonBands.hb1792k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b960x6 : Block 19 6 960 := by
  refine loadBand CommonBands.hb1920k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b896x7 : Block 19 7 896 := join b896x6 b960x6
noncomputable def b768x8 : Block 19 8 768 := join b768x7 b896x7
noncomputable def b512x9 : Block 19 9 512 := join b512x8 b768x8
noncomputable def b0x10 : Block 19 10 0 := join b0x9 b512x9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b1024x6 : Block 19 6 1024 := by
  refine loadBand CommonBands.hb2048k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b1088x6 : Block 19 6 1088 := by
  refine loadBand CommonBands.hb2176k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b1024x7 : Block 19 7 1024 := join b1024x6 b1088x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b1152x6 : Block 19 6 1152 := by
  refine loadBand CommonBands.hb2304k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b1216x6 : Block 19 6 1216 := by
  refine loadBand CommonBands.hb2432k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b1152x7 : Block 19 7 1152 := join b1152x6 b1216x6
noncomputable def b1024x8 : Block 19 8 1024 := join b1024x7 b1152x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b1280x6 : Block 19 6 1280 := by
  refine loadBand CommonBands.hb2560k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b1344x6 : Block 19 6 1344 := by
  refine loadBand CommonBands.hb2688k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b1280x7 : Block 19 7 1280 := join b1280x6 b1344x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b1408x6 : Block 19 6 1408 := by
  refine loadBand CommonBands.hb2816k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b1472x6 : Block 19 6 1472 := by
  refine loadBand CommonBands.hb2944k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b1408x7 : Block 19 7 1408 := join b1408x6 b1472x6
noncomputable def b1280x8 : Block 19 8 1280 := join b1280x7 b1408x7
noncomputable def b1024x9 : Block 19 9 1024 := join b1024x8 b1280x8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b1536x6 : Block 19 6 1536 := by
  refine loadBand CommonBands.hb3072k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b1600x6 : Block 19 6 1600 := by
  refine loadBand CommonBands.hb3200k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b1536x7 : Block 19 7 1536 := join b1536x6 b1600x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b1664x6 : Block 19 6 1664 := by
  refine loadBand CommonBands.hb3328k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b1728x6 : Block 19 6 1728 := by
  refine loadBand CommonBands.hb3456k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b1664x7 : Block 19 7 1664 := join b1664x6 b1728x6
noncomputable def b1536x8 : Block 19 8 1536 := join b1536x7 b1664x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b1792x6 : Block 19 6 1792 := by
  refine loadBand CommonBands.hb3584k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b1856x6 : Block 19 6 1856 := by
  refine loadBand CommonBands.hb3712k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b1792x7 : Block 19 7 1792 := join b1792x6 b1856x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b1920x6 : Block 19 6 1920 := by
  refine loadBand CommonBands.hb3840k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b1984x6 : Block 19 6 1984 := by
  refine loadBand CommonBands.hb3968k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b1920x7 : Block 19 7 1920 := join b1920x6 b1984x6
noncomputable def b1792x8 : Block 19 8 1792 := join b1792x7 b1920x7
noncomputable def b1536x9 : Block 19 9 1536 := join b1536x8 b1792x8
noncomputable def b1024x10 : Block 19 10 1024 := join b1024x9 b1536x9
noncomputable def b0x11 : Block 19 11 0 := join b0x10 b1024x10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b2048x6 : Block 19 6 2048 := by
  refine loadBand CommonBands.hb4096k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b2112x6 : Block 19 6 2112 := by
  refine loadBand CommonBands.hb4224k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b2048x7 : Block 19 7 2048 := join b2048x6 b2112x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b2176x6 : Block 19 6 2176 := by
  refine loadBand CommonBands.hb4352k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b2240x6 : Block 19 6 2240 := by
  refine loadBand CommonBands.hb4480k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b2176x7 : Block 19 7 2176 := join b2176x6 b2240x6
noncomputable def b2048x8 : Block 19 8 2048 := join b2048x7 b2176x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b2304x6 : Block 19 6 2304 := by
  refine loadBand CommonBands.hb4608k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b2368x6 : Block 19 6 2368 := by
  refine loadBand CommonBands.hb4736k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b2304x7 : Block 19 7 2304 := join b2304x6 b2368x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b2432x6 : Block 19 6 2432 := by
  refine loadBand CommonBands.hb4864k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b2496x6 : Block 19 6 2496 := by
  refine loadBand CommonBands.hb4992k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b2432x7 : Block 19 7 2432 := join b2432x6 b2496x6
noncomputable def b2304x8 : Block 19 8 2304 := join b2304x7 b2432x7
noncomputable def b2048x9 : Block 19 9 2048 := join b2048x8 b2304x8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b2560x6 : Block 19 6 2560 := by
  refine loadBand CommonBands.hb5120k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b2624x6 : Block 19 6 2624 := by
  refine loadBand CommonBands.hb5248k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b2560x7 : Block 19 7 2560 := join b2560x6 b2624x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b2688x6 : Block 19 6 2688 := by
  refine loadBand CommonBands.hb5376k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b2752x6 : Block 19 6 2752 := by
  refine loadBand CommonBands.hb5504k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b2688x7 : Block 19 7 2688 := join b2688x6 b2752x6
noncomputable def b2560x8 : Block 19 8 2560 := join b2560x7 b2688x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b2816x6 : Block 19 6 2816 := by
  refine loadBand CommonBands.hb5632k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b2880x6 : Block 19 6 2880 := by
  refine loadBand CommonBands.hb5760k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b2816x7 : Block 19 7 2816 := join b2816x6 b2880x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b2944x6 : Block 19 6 2944 := by
  refine loadBand CommonBands.hb5888k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b3008x6 : Block 19 6 3008 := by
  refine loadBand CommonBands.hb6016k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b2944x7 : Block 19 7 2944 := join b2944x6 b3008x6
noncomputable def b2816x8 : Block 19 8 2816 := join b2816x7 b2944x7
noncomputable def b2560x9 : Block 19 9 2560 := join b2560x8 b2816x8
noncomputable def b2048x10 : Block 19 10 2048 := join b2048x9 b2560x9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b3072x6 : Block 19 6 3072 := by
  refine loadBand CommonBands.hb6144k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b3136x6 : Block 19 6 3136 := by
  refine loadBand CommonBands.hb6272k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b3072x7 : Block 19 7 3072 := join b3072x6 b3136x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b3200x6 : Block 19 6 3200 := by
  refine loadBand CommonBands.hb6400k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b3264x6 : Block 19 6 3264 := by
  refine loadBand CommonBands.hb6528k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b3200x7 : Block 19 7 3200 := join b3200x6 b3264x6
noncomputable def b3072x8 : Block 19 8 3072 := join b3072x7 b3200x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b3328x6 : Block 19 6 3328 := by
  refine loadBand CommonBands.hb6656k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b3392x6 : Block 19 6 3392 := by
  refine loadBand CommonBands.hb6784k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b3328x7 : Block 19 7 3328 := join b3328x6 b3392x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b3456x6 : Block 19 6 3456 := by
  refine loadBand CommonBands.hb6912k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b3520x6 : Block 19 6 3520 := by
  refine loadBand CommonBands.hb7040k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b3456x7 : Block 19 7 3456 := join b3456x6 b3520x6
noncomputable def b3328x8 : Block 19 8 3328 := join b3328x7 b3456x7
noncomputable def b3072x9 : Block 19 9 3072 := join b3072x8 b3328x8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b3584x6 : Block 19 6 3584 := by
  refine loadBand CommonBands.hb7168k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b3648x6 : Block 19 6 3648 := by
  refine loadBand CommonBands.hb7296k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b3584x7 : Block 19 7 3584 := join b3584x6 b3648x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b3712x6 : Block 19 6 3712 := by
  refine loadBand CommonBands.hb7424k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b3776x6 : Block 19 6 3776 := by
  refine loadBand CommonBands.hb7552k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b3712x7 : Block 19 7 3712 := join b3712x6 b3776x6
noncomputable def b3584x8 : Block 19 8 3584 := join b3584x7 b3712x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b3840x6 : Block 19 6 3840 := by
  refine loadBand CommonBands.hb7680k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b3904x6 : Block 19 6 3904 := by
  refine loadBand CommonBands.hb7808k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b3840x7 : Block 19 7 3840 := join b3840x6 b3904x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b3968x6 : Block 19 6 3968 := by
  refine loadBand CommonBands.hb7936k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b4032x6 : Block 19 6 4032 := by
  refine loadBand CommonBands.hb8064k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b3968x7 : Block 19 7 3968 := join b3968x6 b4032x6
noncomputable def b3840x8 : Block 19 8 3840 := join b3840x7 b3968x7
noncomputable def b3584x9 : Block 19 9 3584 := join b3584x8 b3840x8
noncomputable def b3072x10 : Block 19 10 3072 := join b3072x9 b3584x9
noncomputable def b2048x11 : Block 19 11 2048 := join b2048x10 b3072x10
noncomputable def b0x12 : Block 19 12 0 := join b0x11 b2048x11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b4096x6 : Block 19 6 4096 := by
  refine loadBand CommonBands.hb8192k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b4160x6 : Block 19 6 4160 := by
  refine loadBand CommonBands.hb8320k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b4096x7 : Block 19 7 4096 := join b4096x6 b4160x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b4224x6 : Block 19 6 4224 := by
  refine loadBand CommonBands.hb8448k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b4288x6 : Block 19 6 4288 := by
  refine loadBand CommonBands.hb8576k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b4224x7 : Block 19 7 4224 := join b4224x6 b4288x6
noncomputable def b4096x8 : Block 19 8 4096 := join b4096x7 b4224x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b4352x6 : Block 19 6 4352 := by
  refine loadBand CommonBands.hb8704k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b4416x6 : Block 19 6 4416 := by
  refine loadBand CommonBands.hb8832k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b4352x7 : Block 19 7 4352 := join b4352x6 b4416x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b4480x6 : Block 19 6 4480 := by
  refine loadBand CommonBands.hb8960k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b4544x6 : Block 19 6 4544 := by
  refine loadBand CommonBands.hb9088k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b4480x7 : Block 19 7 4480 := join b4480x6 b4544x6
noncomputable def b4352x8 : Block 19 8 4352 := join b4352x7 b4480x7
noncomputable def b4096x9 : Block 19 9 4096 := join b4096x8 b4352x8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b4608x6 : Block 19 6 4608 := by
  refine loadBand CommonBands.hb9216k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b4672x6 : Block 19 6 4672 := by
  refine loadBand CommonBands.hb9344k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b4608x7 : Block 19 7 4608 := join b4608x6 b4672x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b4736x6 : Block 19 6 4736 := by
  refine loadBand CommonBands.hb9472k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b4800x6 : Block 19 6 4800 := by
  refine loadBand CommonBands.hb9600k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b4736x7 : Block 19 7 4736 := join b4736x6 b4800x6
noncomputable def b4608x8 : Block 19 8 4608 := join b4608x7 b4736x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b4864x6 : Block 19 6 4864 := by
  refine loadBand CommonBands.hb9728k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b4928x6 : Block 19 6 4928 := by
  refine loadBand CommonBands.hb9856k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b4864x7 : Block 19 7 4864 := join b4864x6 b4928x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b4992x6 : Block 19 6 4992 := by
  refine loadBand CommonBands.hb9984k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b5056x6 : Block 19 6 5056 := by
  refine loadBand CommonBands.hb10112k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b4992x7 : Block 19 7 4992 := join b4992x6 b5056x6
noncomputable def b4864x8 : Block 19 8 4864 := join b4864x7 b4992x7
noncomputable def b4608x9 : Block 19 9 4608 := join b4608x8 b4864x8
noncomputable def b4096x10 : Block 19 10 4096 := join b4096x9 b4608x9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b5120x6 : Block 19 6 5120 := by
  refine loadBand CommonBands.hb10240k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b5184x6 : Block 19 6 5184 := by
  refine loadBand CommonBands.hb10368k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b5120x7 : Block 19 7 5120 := join b5120x6 b5184x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b5248x6 : Block 19 6 5248 := by
  refine loadBand CommonBands.hb10496k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b5312x6 : Block 19 6 5312 := by
  refine loadBand CommonBands.hb10624k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b5248x7 : Block 19 7 5248 := join b5248x6 b5312x6
noncomputable def b5120x8 : Block 19 8 5120 := join b5120x7 b5248x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b5376x6 : Block 19 6 5376 := by
  refine loadBand CommonBands.hb10752k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b5440x6 : Block 19 6 5440 := by
  refine loadBand CommonBands.hb10880k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b5376x7 : Block 19 7 5376 := join b5376x6 b5440x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b5504x6 : Block 19 6 5504 := by
  refine loadBand CommonBands.hb11008k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b5568x6 : Block 19 6 5568 := by
  refine loadBand CommonBands.hb11136k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b5504x7 : Block 19 7 5504 := join b5504x6 b5568x6
noncomputable def b5376x8 : Block 19 8 5376 := join b5376x7 b5504x7
noncomputable def b5120x9 : Block 19 9 5120 := join b5120x8 b5376x8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b5632x6 : Block 19 6 5632 := by
  refine loadBand CommonBands.hb11264k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b5696x6 : Block 19 6 5696 := by
  refine loadBand CommonBands.hb11392k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b5632x7 : Block 19 7 5632 := join b5632x6 b5696x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b5760x6 : Block 19 6 5760 := by
  refine loadBand CommonBands.hb11520k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b5824x6 : Block 19 6 5824 := by
  refine loadBand CommonBands.hb11648k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b5760x7 : Block 19 7 5760 := join b5760x6 b5824x6
noncomputable def b5632x8 : Block 19 8 5632 := join b5632x7 b5760x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b5888x6 : Block 19 6 5888 := by
  refine loadBand CommonBands.hb11776k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b5952x6 : Block 19 6 5952 := by
  refine loadBand CommonBands.hb11904k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b5888x7 : Block 19 7 5888 := join b5888x6 b5952x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b6016x6 : Block 19 6 6016 := by
  refine loadBand CommonBands.hb12032k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b6080x6 : Block 19 6 6080 := by
  refine loadBand CommonBands.hb12160k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b6016x7 : Block 19 7 6016 := join b6016x6 b6080x6
noncomputable def b5888x8 : Block 19 8 5888 := join b5888x7 b6016x7
noncomputable def b5632x9 : Block 19 9 5632 := join b5632x8 b5888x8
noncomputable def b5120x10 : Block 19 10 5120 := join b5120x9 b5632x9
noncomputable def b4096x11 : Block 19 11 4096 := join b4096x10 b5120x10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b6144x6 : Block 19 6 6144 := by
  refine loadBand CommonBands.hb12288k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b6208x6 : Block 19 6 6208 := by
  refine loadBand CommonBands.hb12416k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b6144x7 : Block 19 7 6144 := join b6144x6 b6208x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b6272x6 : Block 19 6 6272 := by
  refine loadBand CommonBands.hb12544k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b6336x6 : Block 19 6 6336 := by
  refine loadBand CommonBands.hb12672k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b6272x7 : Block 19 7 6272 := join b6272x6 b6336x6
noncomputable def b6144x8 : Block 19 8 6144 := join b6144x7 b6272x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b6400x6 : Block 19 6 6400 := by
  refine loadBand CommonBands.hb12800k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b6464x6 : Block 19 6 6464 := by
  refine loadBand CommonBands.hb12928k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b6400x7 : Block 19 7 6400 := join b6400x6 b6464x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b6528x6 : Block 19 6 6528 := by
  refine loadBand CommonBands.hb13056k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b6592x6 : Block 19 6 6592 := by
  refine loadBand CommonBands.hb13184k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b6528x7 : Block 19 7 6528 := join b6528x6 b6592x6
noncomputable def b6400x8 : Block 19 8 6400 := join b6400x7 b6528x7
noncomputable def b6144x9 : Block 19 9 6144 := join b6144x8 b6400x8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b6656x6 : Block 19 6 6656 := by
  refine loadBand CommonBands.hb13312k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b6720x6 : Block 19 6 6720 := by
  refine loadBand CommonBands.hb13440k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b6656x7 : Block 19 7 6656 := join b6656x6 b6720x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b6784x6 : Block 19 6 6784 := by
  refine loadBand CommonBands.hb13568k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b6848x6 : Block 19 6 6848 := by
  refine loadBand CommonBands.hb13696k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b6784x7 : Block 19 7 6784 := join b6784x6 b6848x6
noncomputable def b6656x8 : Block 19 8 6656 := join b6656x7 b6784x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b6912x6 : Block 19 6 6912 := by
  refine loadBand CommonBands.hb13824k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b6976x6 : Block 19 6 6976 := by
  refine loadBand CommonBands.hb13952k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b6912x7 : Block 19 7 6912 := join b6912x6 b6976x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b7040x6 : Block 19 6 7040 := by
  refine loadBand CommonBands.hb14080k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b7104x6 : Block 19 6 7104 := by
  refine loadBand CommonBands.hb14208k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b7040x7 : Block 19 7 7040 := join b7040x6 b7104x6
noncomputable def b6912x8 : Block 19 8 6912 := join b6912x7 b7040x7
noncomputable def b6656x9 : Block 19 9 6656 := join b6656x8 b6912x8
noncomputable def b6144x10 : Block 19 10 6144 := join b6144x9 b6656x9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b7168x6 : Block 19 6 7168 := by
  refine loadBand CommonBands.hb14336k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b7232x6 : Block 19 6 7232 := by
  refine loadBand CommonBands.hb14464k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b7168x7 : Block 19 7 7168 := join b7168x6 b7232x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b7296x6 : Block 19 6 7296 := by
  refine loadBand CommonBands.hb14592k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b7360x6 : Block 19 6 7360 := by
  refine loadBand CommonBands.hb14720k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b7296x7 : Block 19 7 7296 := join b7296x6 b7360x6
noncomputable def b7168x8 : Block 19 8 7168 := join b7168x7 b7296x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b7424x6 : Block 19 6 7424 := by
  refine loadBand CommonBands.hb14848k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b7488x6 : Block 19 6 7488 := by
  refine loadBand CommonBands.hb14976k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b7424x7 : Block 19 7 7424 := join b7424x6 b7488x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b7552x6 : Block 19 6 7552 := by
  refine loadBand CommonBands.hb15104k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b7616x6 : Block 19 6 7616 := by
  refine loadBand CommonBands.hb15232k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b7552x7 : Block 19 7 7552 := join b7552x6 b7616x6
noncomputable def b7424x8 : Block 19 8 7424 := join b7424x7 b7552x7
noncomputable def b7168x9 : Block 19 9 7168 := join b7168x8 b7424x8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b7680x6 : Block 19 6 7680 := by
  refine loadBand CommonBands.hb15360k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b7744x6 : Block 19 6 7744 := by
  refine loadBand CommonBands.hb15488k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b7680x7 : Block 19 7 7680 := join b7680x6 b7744x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b7808x6 : Block 19 6 7808 := by
  refine loadBand CommonBands.hb15616k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b7872x6 : Block 19 6 7872 := by
  refine loadBand CommonBands.hb15744k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b7808x7 : Block 19 7 7808 := join b7808x6 b7872x6
noncomputable def b7680x8 : Block 19 8 7680 := join b7680x7 b7808x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b7936x6 : Block 19 6 7936 := by
  refine loadBand CommonBands.hb15872k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b8000x6 : Block 19 6 8000 := by
  refine loadBand CommonBands.hb16000k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b7936x7 : Block 19 7 7936 := join b7936x6 b8000x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b8064x6 : Block 19 6 8064 := by
  refine loadBand CommonBands.hb16128k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b8128x6 : Block 19 6 8128 := by
  refine loadBand CommonBands.hb16256k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b8064x7 : Block 19 7 8064 := join b8064x6 b8128x6
noncomputable def b7936x8 : Block 19 8 7936 := join b7936x7 b8064x7
noncomputable def b7680x9 : Block 19 9 7680 := join b7680x8 b7936x8
noncomputable def b7168x10 : Block 19 10 7168 := join b7168x9 b7680x9
noncomputable def b6144x11 : Block 19 11 6144 := join b6144x10 b7168x10
noncomputable def b4096x12 : Block 19 12 4096 := join b4096x11 b6144x11
noncomputable def b0x13 : Block 19 13 0 := join b0x12 b4096x12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b8192x6 : Block 19 6 8192 := by
  refine loadBand CommonBands.hb16384k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b8256x6 : Block 19 6 8256 := by
  refine loadBand CommonBands.hb16512k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b8192x7 : Block 19 7 8192 := join b8192x6 b8256x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b8320x6 : Block 19 6 8320 := by
  refine loadBand CommonBands.hb16640k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b8384x6 : Block 19 6 8384 := by
  refine loadBand CommonBands.hb16768k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b8320x7 : Block 19 7 8320 := join b8320x6 b8384x6
noncomputable def b8192x8 : Block 19 8 8192 := join b8192x7 b8320x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b8448x6 : Block 19 6 8448 := by
  refine loadBand CommonBands.hb16896k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b8512x6 : Block 19 6 8512 := by
  refine loadBand CommonBands.hb17024k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b8448x7 : Block 19 7 8448 := join b8448x6 b8512x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b8576x6 : Block 19 6 8576 := by
  refine loadBand CommonBands.hb17152k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b8640x6 : Block 19 6 8640 := by
  refine loadBand CommonBands.hb17280k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b8576x7 : Block 19 7 8576 := join b8576x6 b8640x6
noncomputable def b8448x8 : Block 19 8 8448 := join b8448x7 b8576x7
noncomputable def b8192x9 : Block 19 9 8192 := join b8192x8 b8448x8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b8704x6 : Block 19 6 8704 := by
  refine loadBand CommonBands.hb17408k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b8768x6 : Block 19 6 8768 := by
  refine loadBand CommonBands.hb17536k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b8704x7 : Block 19 7 8704 := join b8704x6 b8768x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b8832x6 : Block 19 6 8832 := by
  refine loadBand CommonBands.hb17664k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b8896x6 : Block 19 6 8896 := by
  refine loadBand CommonBands.hb17792k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b8832x7 : Block 19 7 8832 := join b8832x6 b8896x6
noncomputable def b8704x8 : Block 19 8 8704 := join b8704x7 b8832x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b8960x6 : Block 19 6 8960 := by
  refine loadBand CommonBands.hb17920k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b9024x6 : Block 19 6 9024 := by
  refine loadBand CommonBands.hb18048k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b8960x7 : Block 19 7 8960 := join b8960x6 b9024x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b9088x6 : Block 19 6 9088 := by
  refine loadBand CommonBands.hb18176k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b9152x6 : Block 19 6 9152 := by
  refine loadBand CommonBands.hb18304k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b9088x7 : Block 19 7 9088 := join b9088x6 b9152x6
noncomputable def b8960x8 : Block 19 8 8960 := join b8960x7 b9088x7
noncomputable def b8704x9 : Block 19 9 8704 := join b8704x8 b8960x8
noncomputable def b8192x10 : Block 19 10 8192 := join b8192x9 b8704x9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b9216x6 : Block 19 6 9216 := by
  refine loadBand CommonBands.hb18432k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b9280x6 : Block 19 6 9280 := by
  refine loadBand CommonBands.hb18560k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b9216x7 : Block 19 7 9216 := join b9216x6 b9280x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b9344x6 : Block 19 6 9344 := by
  refine loadBand CommonBands.hb18688k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b9408x6 : Block 19 6 9408 := by
  refine loadBand CommonBands.hb18816k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b9344x7 : Block 19 7 9344 := join b9344x6 b9408x6
noncomputable def b9216x8 : Block 19 8 9216 := join b9216x7 b9344x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b9472x6 : Block 19 6 9472 := by
  refine loadBand CommonBands.hb18944k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b9536x6 : Block 19 6 9536 := by
  refine loadBand CommonBands.hb19072k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b9472x7 : Block 19 7 9472 := join b9472x6 b9536x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b9600x6 : Block 19 6 9600 := by
  refine loadBand CommonBands.hb19200k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b9664x6 : Block 19 6 9664 := by
  refine loadBand CommonBands.hb19328k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b9600x7 : Block 19 7 9600 := join b9600x6 b9664x6
noncomputable def b9472x8 : Block 19 8 9472 := join b9472x7 b9600x7
noncomputable def b9216x9 : Block 19 9 9216 := join b9216x8 b9472x8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b9728x6 : Block 19 6 9728 := by
  refine loadBand CommonBands.hb19456k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b9792x6 : Block 19 6 9792 := by
  refine loadBand CommonBands.hb19584k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b9728x7 : Block 19 7 9728 := join b9728x6 b9792x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b9856x6 : Block 19 6 9856 := by
  refine loadBand CommonBands.hb19712k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b9920x6 : Block 19 6 9920 := by
  refine loadBand CommonBands.hb19840k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b9856x7 : Block 19 7 9856 := join b9856x6 b9920x6
noncomputable def b9728x8 : Block 19 8 9728 := join b9728x7 b9856x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b9984x6 : Block 19 6 9984 := by
  refine loadBand CommonBands.hb19968k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b10048x6 : Block 19 6 10048 := by
  refine loadBand CommonBands.hb20096k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b9984x7 : Block 19 7 9984 := join b9984x6 b10048x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b10112x6 : Block 19 6 10112 := by
  refine loadBand CommonBands.hb20224k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b10176x6 : Block 19 6 10176 := by
  refine loadBand CommonBands.hb20352k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b10112x7 : Block 19 7 10112 := join b10112x6 b10176x6
noncomputable def b9984x8 : Block 19 8 9984 := join b9984x7 b10112x7
noncomputable def b9728x9 : Block 19 9 9728 := join b9728x8 b9984x8
noncomputable def b9216x10 : Block 19 10 9216 := join b9216x9 b9728x9
noncomputable def b8192x11 : Block 19 11 8192 := join b8192x10 b9216x10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b10240x6 : Block 19 6 10240 := by
  refine loadBand CommonBands.hb20480k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b10304x6 : Block 19 6 10304 := by
  refine loadBand CommonBands.hb20608k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b10240x7 : Block 19 7 10240 := join b10240x6 b10304x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b10368x6 : Block 19 6 10368 := by
  refine loadBand CommonBands.hb20736k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b10432x6 : Block 19 6 10432 := by
  refine loadBand CommonBands.hb20864k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b10368x7 : Block 19 7 10368 := join b10368x6 b10432x6
noncomputable def b10240x8 : Block 19 8 10240 := join b10240x7 b10368x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b10496x6 : Block 19 6 10496 := by
  refine loadBand CommonBands.hb20992k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b10560x6 : Block 19 6 10560 := by
  refine loadBand CommonBands.hb21120k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b10496x7 : Block 19 7 10496 := join b10496x6 b10560x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b10624x6 : Block 19 6 10624 := by
  refine loadBand CommonBands.hb21248k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b10688x6 : Block 19 6 10688 := by
  refine loadBand CommonBands.hb21376k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b10624x7 : Block 19 7 10624 := join b10624x6 b10688x6
noncomputable def b10496x8 : Block 19 8 10496 := join b10496x7 b10624x7
noncomputable def b10240x9 : Block 19 9 10240 := join b10240x8 b10496x8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b10752x6 : Block 19 6 10752 := by
  refine loadBand CommonBands.hb21504k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b10816x6 : Block 19 6 10816 := by
  refine loadBand CommonBands.hb21632k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b10752x7 : Block 19 7 10752 := join b10752x6 b10816x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b10880x6 : Block 19 6 10880 := by
  refine loadBand CommonBands.hb21760k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b10944x6 : Block 19 6 10944 := by
  refine loadBand CommonBands.hb21888k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b10880x7 : Block 19 7 10880 := join b10880x6 b10944x6
noncomputable def b10752x8 : Block 19 8 10752 := join b10752x7 b10880x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b11008x6 : Block 19 6 11008 := by
  refine loadBand CommonBands.hb22016k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b11072x6 : Block 19 6 11072 := by
  refine loadBand CommonBands.hb22144k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b11008x7 : Block 19 7 11008 := join b11008x6 b11072x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b11136x6 : Block 19 6 11136 := by
  refine loadBand CommonBands.hb22272k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b11200x6 : Block 19 6 11200 := by
  refine loadBand CommonBands.hb22400k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b11136x7 : Block 19 7 11136 := join b11136x6 b11200x6
noncomputable def b11008x8 : Block 19 8 11008 := join b11008x7 b11136x7
noncomputable def b10752x9 : Block 19 9 10752 := join b10752x8 b11008x8
noncomputable def b10240x10 : Block 19 10 10240 := join b10240x9 b10752x9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b11264x6 : Block 19 6 11264 := by
  refine loadBand CommonBands.hb22528k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b11328x6 : Block 19 6 11328 := by
  refine loadBand CommonBands.hb22656k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b11264x7 : Block 19 7 11264 := join b11264x6 b11328x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b11392x6 : Block 19 6 11392 := by
  refine loadBand CommonBands.hb22784k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b11456x6 : Block 19 6 11456 := by
  refine loadBand CommonBands.hb22912k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b11392x7 : Block 19 7 11392 := join b11392x6 b11456x6
noncomputable def b11264x8 : Block 19 8 11264 := join b11264x7 b11392x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b11520x6 : Block 19 6 11520 := by
  refine loadBand CommonBands.hb23040k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b11584x6 : Block 19 6 11584 := by
  refine loadBand CommonBands.hb23168k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b11520x7 : Block 19 7 11520 := join b11520x6 b11584x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b11648x6 : Block 19 6 11648 := by
  refine loadBand CommonBands.hb23296k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b11712x6 : Block 19 6 11712 := by
  refine loadBand CommonBands.hb23424k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b11648x7 : Block 19 7 11648 := join b11648x6 b11712x6
noncomputable def b11520x8 : Block 19 8 11520 := join b11520x7 b11648x7
noncomputable def b11264x9 : Block 19 9 11264 := join b11264x8 b11520x8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b11776x6 : Block 19 6 11776 := by
  refine loadBand CommonBands.hb23552k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b11840x6 : Block 19 6 11840 := by
  refine loadBand CommonBands.hb23680k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b11776x7 : Block 19 7 11776 := join b11776x6 b11840x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b11904x6 : Block 19 6 11904 := by
  refine loadBand CommonBands.hb23808k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b11968x6 : Block 19 6 11968 := by
  refine loadBand CommonBands.hb23936k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b11904x7 : Block 19 7 11904 := join b11904x6 b11968x6
noncomputable def b11776x8 : Block 19 8 11776 := join b11776x7 b11904x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b12032x6 : Block 19 6 12032 := by
  refine loadBand CommonBands.hb24064k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b12096x6 : Block 19 6 12096 := by
  refine loadBand CommonBands.hb24192k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b12032x7 : Block 19 7 12032 := join b12032x6 b12096x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b12160x6 : Block 19 6 12160 := by
  refine loadBand CommonBands.hb24320k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b12224x6 : Block 19 6 12224 := by
  refine loadBand CommonBands.hb24448k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b12160x7 : Block 19 7 12160 := join b12160x6 b12224x6
noncomputable def b12032x8 : Block 19 8 12032 := join b12032x7 b12160x7
noncomputable def b11776x9 : Block 19 9 11776 := join b11776x8 b12032x8
noncomputable def b11264x10 : Block 19 10 11264 := join b11264x9 b11776x9
noncomputable def b10240x11 : Block 19 11 10240 := join b10240x10 b11264x10
noncomputable def b8192x12 : Block 19 12 8192 := join b8192x11 b10240x11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b12288x6 : Block 19 6 12288 := by
  refine loadBand CommonBands.hb24576k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b12352x6 : Block 19 6 12352 := by
  refine loadBand CommonBands.hb24704k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b12288x7 : Block 19 7 12288 := join b12288x6 b12352x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b12416x6 : Block 19 6 12416 := by
  refine loadBand CommonBands.hb24832k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b12480x6 : Block 19 6 12480 := by
  refine loadBand CommonBands.hb24960k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b12416x7 : Block 19 7 12416 := join b12416x6 b12480x6
noncomputable def b12288x8 : Block 19 8 12288 := join b12288x7 b12416x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b12544x6 : Block 19 6 12544 := by
  refine loadBand CommonBands.hb25088k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b12608x6 : Block 19 6 12608 := by
  refine loadBand CommonBands.hb25216k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b12544x7 : Block 19 7 12544 := join b12544x6 b12608x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b12672x6 : Block 19 6 12672 := by
  refine loadBand CommonBands.hb25344k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b12736x6 : Block 19 6 12736 := by
  refine loadBand CommonBands.hb25472k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b12672x7 : Block 19 7 12672 := join b12672x6 b12736x6
noncomputable def b12544x8 : Block 19 8 12544 := join b12544x7 b12672x7
noncomputable def b12288x9 : Block 19 9 12288 := join b12288x8 b12544x8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b12800x6 : Block 19 6 12800 := by
  refine loadBand CommonBands.hb25600k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b12864x6 : Block 19 6 12864 := by
  refine loadBand CommonBands.hb25728k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b12800x7 : Block 19 7 12800 := join b12800x6 b12864x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b12928x6 : Block 19 6 12928 := by
  refine loadBand CommonBands.hb25856k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b12992x6 : Block 19 6 12992 := by
  refine loadBand CommonBands.hb25984k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b12928x7 : Block 19 7 12928 := join b12928x6 b12992x6
noncomputable def b12800x8 : Block 19 8 12800 := join b12800x7 b12928x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b13056x6 : Block 19 6 13056 := by
  refine loadBand CommonBands.hb26112k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b13120x6 : Block 19 6 13120 := by
  refine loadBand CommonBands.hb26240k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b13056x7 : Block 19 7 13056 := join b13056x6 b13120x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b13184x6 : Block 19 6 13184 := by
  refine loadBand CommonBands.hb26368k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b13248x6 : Block 19 6 13248 := by
  refine loadBand CommonBands.hb26496k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b13184x7 : Block 19 7 13184 := join b13184x6 b13248x6
noncomputable def b13056x8 : Block 19 8 13056 := join b13056x7 b13184x7
noncomputable def b12800x9 : Block 19 9 12800 := join b12800x8 b13056x8
noncomputable def b12288x10 : Block 19 10 12288 := join b12288x9 b12800x9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b13312x6 : Block 19 6 13312 := by
  refine loadBand CommonBands.hb26624k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b13376x6 : Block 19 6 13376 := by
  refine loadBand CommonBands.hb26752k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b13312x7 : Block 19 7 13312 := join b13312x6 b13376x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b13440x6 : Block 19 6 13440 := by
  refine loadBand CommonBands.hb26880k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b13504x6 : Block 19 6 13504 := by
  refine loadBand CommonBands.hb27008k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b13440x7 : Block 19 7 13440 := join b13440x6 b13504x6
noncomputable def b13312x8 : Block 19 8 13312 := join b13312x7 b13440x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b13568x6 : Block 19 6 13568 := by
  refine loadBand CommonBands.hb27136k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b13632x6 : Block 19 6 13632 := by
  refine loadBand CommonBands.hb27264k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b13568x7 : Block 19 7 13568 := join b13568x6 b13632x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b13696x6 : Block 19 6 13696 := by
  refine loadBand CommonBands.hb27392k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b13760x6 : Block 19 6 13760 := by
  refine loadBand CommonBands.hb27520k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b13696x7 : Block 19 7 13696 := join b13696x6 b13760x6
noncomputable def b13568x8 : Block 19 8 13568 := join b13568x7 b13696x7
noncomputable def b13312x9 : Block 19 9 13312 := join b13312x8 b13568x8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b13824x6 : Block 19 6 13824 := by
  refine loadBand CommonBands.hb27648k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b13888x6 : Block 19 6 13888 := by
  refine loadBand CommonBands.hb27776k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b13824x7 : Block 19 7 13824 := join b13824x6 b13888x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b13952x6 : Block 19 6 13952 := by
  refine loadBand CommonBands.hb27904k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b14016x6 : Block 19 6 14016 := by
  refine loadBand CommonBands.hb28032k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b13952x7 : Block 19 7 13952 := join b13952x6 b14016x6
noncomputable def b13824x8 : Block 19 8 13824 := join b13824x7 b13952x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b14080x6 : Block 19 6 14080 := by
  refine loadBand CommonBands.hb28160k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b14144x6 : Block 19 6 14144 := by
  refine loadBand CommonBands.hb28288k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b14080x7 : Block 19 7 14080 := join b14080x6 b14144x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b14208x6 : Block 19 6 14208 := by
  refine loadBand CommonBands.hb28416k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b14272x6 : Block 19 6 14272 := by
  refine loadBand CommonBands.hb28544k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b14208x7 : Block 19 7 14208 := join b14208x6 b14272x6
noncomputable def b14080x8 : Block 19 8 14080 := join b14080x7 b14208x7
noncomputable def b13824x9 : Block 19 9 13824 := join b13824x8 b14080x8
noncomputable def b13312x10 : Block 19 10 13312 := join b13312x9 b13824x9
noncomputable def b12288x11 : Block 19 11 12288 := join b12288x10 b13312x10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b14336x6 : Block 19 6 14336 := by
  refine loadBand CommonBands.hb28672k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b14400x6 : Block 19 6 14400 := by
  refine loadBand CommonBands.hb28800k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b14336x7 : Block 19 7 14336 := join b14336x6 b14400x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b14464x6 : Block 19 6 14464 := by
  refine loadBand CommonBands.hb28928k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b14528x6 : Block 19 6 14528 := by
  refine loadBand CommonBands.hb29056k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b14464x7 : Block 19 7 14464 := join b14464x6 b14528x6
noncomputable def b14336x8 : Block 19 8 14336 := join b14336x7 b14464x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b14592x6 : Block 19 6 14592 := by
  refine loadBand CommonBands.hb29184k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b14656x6 : Block 19 6 14656 := by
  refine loadBand CommonBands.hb29312k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b14592x7 : Block 19 7 14592 := join b14592x6 b14656x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b14720x6 : Block 19 6 14720 := by
  refine loadBand CommonBands.hb29440k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b14784x6 : Block 19 6 14784 := by
  refine loadBand CommonBands.hb29568k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b14720x7 : Block 19 7 14720 := join b14720x6 b14784x6
noncomputable def b14592x8 : Block 19 8 14592 := join b14592x7 b14720x7
noncomputable def b14336x9 : Block 19 9 14336 := join b14336x8 b14592x8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b14848x6 : Block 19 6 14848 := by
  refine loadBand CommonBands.hb29696k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b14912x6 : Block 19 6 14912 := by
  refine loadBand CommonBands.hb29824k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b14848x7 : Block 19 7 14848 := join b14848x6 b14912x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b14976x6 : Block 19 6 14976 := by
  refine loadBand CommonBands.hb29952k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b15040x6 : Block 19 6 15040 := by
  refine loadBand CommonBands.hb30080k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b14976x7 : Block 19 7 14976 := join b14976x6 b15040x6
noncomputable def b14848x8 : Block 19 8 14848 := join b14848x7 b14976x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b15104x6 : Block 19 6 15104 := by
  refine loadBand CommonBands.hb30208k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b15168x6 : Block 19 6 15168 := by
  refine loadBand CommonBands.hb30336k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b15104x7 : Block 19 7 15104 := join b15104x6 b15168x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b15232x6 : Block 19 6 15232 := by
  refine loadBand CommonBands.hb30464k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b15296x6 : Block 19 6 15296 := by
  refine loadBand CommonBands.hb30592k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b15232x7 : Block 19 7 15232 := join b15232x6 b15296x6
noncomputable def b15104x8 : Block 19 8 15104 := join b15104x7 b15232x7
noncomputable def b14848x9 : Block 19 9 14848 := join b14848x8 b15104x8
noncomputable def b14336x10 : Block 19 10 14336 := join b14336x9 b14848x9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b15360x6 : Block 19 6 15360 := by
  refine loadBand CommonBands.hb30720k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b15424x6 : Block 19 6 15424 := by
  refine loadBand CommonBands.hb30848k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b15360x7 : Block 19 7 15360 := join b15360x6 b15424x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b15488x6 : Block 19 6 15488 := by
  refine loadBand CommonBands.hb30976k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b15552x6 : Block 19 6 15552 := by
  refine loadBand CommonBands.hb31104k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b15488x7 : Block 19 7 15488 := join b15488x6 b15552x6
noncomputable def b15360x8 : Block 19 8 15360 := join b15360x7 b15488x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b15616x6 : Block 19 6 15616 := by
  refine loadBand CommonBands.hb31232k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b15680x5 : Block 19 5 15680 := by
  refine loadBand CommonBands.hb31360k6 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b15712x5 : Block 19 5 15712 := by
  refine loadBand CommonBands.hb31424k6 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b15680x6 : Block 19 6 15680 := join b15680x5 b15712x5
noncomputable def b15616x7 : Block 19 7 15616 := join b15616x6 b15680x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b15744x5 : Block 19 5 15744 := by
  refine loadBand CommonBands.hb31488k6 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b15776x5 : Block 19 5 15776 := by
  refine loadBand CommonBands.hb31552k6 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b15744x6 : Block 19 6 15744 := join b15744x5 b15776x5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b15808x5 : Block 19 5 15808 := by
  refine loadBand CommonBands.hb31616k6 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b15840x5 : Block 19 5 15840 := by
  refine loadBand CommonBands.hb31680k6 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b15808x6 : Block 19 6 15808 := join b15808x5 b15840x5
noncomputable def b15744x7 : Block 19 7 15744 := join b15744x6 b15808x6
noncomputable def b15616x8 : Block 19 8 15616 := join b15616x7 b15744x7
noncomputable def b15360x9 : Block 19 9 15360 := join b15360x8 b15616x8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b15872x5 : Block 19 5 15872 := by
  refine loadBand CommonBands.hb31744k6 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b15904x5 : Block 19 5 15904 := by
  refine loadBand CommonBands.hb31808k6 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b15872x6 : Block 19 6 15872 := join b15872x5 b15904x5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b15936x5 : Block 19 5 15936 := by
  refine loadBand CommonBands.hb31872k6 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b15968x5 : Block 19 5 15968 := by
  refine loadBand CommonBands.hb31936k6 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b15936x6 : Block 19 6 15936 := join b15936x5 b15968x5
noncomputable def b15872x7 : Block 19 7 15872 := join b15872x6 b15936x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b16000x5 : Block 19 5 16000 := by
  refine loadBand CommonBands.hb32000k6 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b16032x5 : Block 19 5 16032 := by
  refine loadBand CommonBands.hb32064k6 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b16000x6 : Block 19 6 16000 := join b16000x5 b16032x5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b16064x5 : Block 19 5 16064 := by
  refine loadBand CommonBands.hb32128k6 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b16096x5 : Block 19 5 16096 := by
  refine loadBand CommonBands.hb32192k6 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b16064x6 : Block 19 6 16064 := join b16064x5 b16096x5
noncomputable def b16000x7 : Block 19 7 16000 := join b16000x6 b16064x6
noncomputable def b15872x8 : Block 19 8 15872 := join b15872x7 b16000x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b16128x5 : Block 19 5 16128 := by
  refine loadBand CommonBands.hb32256k6 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b16160x5 : Block 19 5 16160 := by
  refine loadBand CommonBands.hb32320k6 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b16128x6 : Block 19 6 16128 := join b16128x5 b16160x5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b16192x5 : Block 19 5 16192 := by
  refine loadBand CommonBands.hb32384k6 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b16224x5 : Block 19 5 16224 := by
  refine loadBand CommonBands.hb32448k6 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b16192x6 : Block 19 6 16192 := join b16192x5 b16224x5
noncomputable def b16128x7 : Block 19 7 16128 := join b16128x6 b16192x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b16256x5 : Block 19 5 16256 := by
  refine loadBand CommonBands.hb32512k6 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b16288x5 : Block 19 5 16288 := by
  refine loadBand CommonBands.hb32576k6 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b16256x6 : Block 19 6 16256 := join b16256x5 b16288x5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b16320x5 : Block 19 5 16320 := by
  refine loadBand CommonBands.hb32640k6 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b16352x5 : Block 19 5 16352 := by
  refine loadBand CommonBands.hb32704k6 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b16320x6 : Block 19 6 16320 := join b16320x5 b16352x5
noncomputable def b16256x7 : Block 19 7 16256 := join b16256x6 b16320x6
noncomputable def b16128x8 : Block 19 8 16128 := join b16128x7 b16256x7
noncomputable def b15872x9 : Block 19 9 15872 := join b15872x8 b16128x8
noncomputable def b15360x10 : Block 19 10 15360 := join b15360x9 b15872x9
noncomputable def b14336x11 : Block 19 11 14336 := join b14336x10 b15360x10
noncomputable def b12288x12 : Block 19 12 12288 := join b12288x11 b14336x11
noncomputable def b8192x13 : Block 19 13 8192 := join b8192x12 b12288x12
noncomputable def b0x14 : Block 19 14 0 := join b0x13 b8192x13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b16384x4 : Block 19 4 16384 := by
  refine loadBand CommonBands.hb32768k5 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b16400x4 : Block 19 4 16400 := by
  refine loadBand CommonBands.hb32800k5 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b16384x5 : Block 19 5 16384 := join b16384x4 b16400x4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b16416x4 : Block 19 4 16416 := by
  refine loadBand CommonBands.hb32832k5 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b16432x4 : Block 19 4 16432 := by
  refine loadBand CommonBands.hb32864k5 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b16416x5 : Block 19 5 16416 := join b16416x4 b16432x4
noncomputable def b16384x6 : Block 19 6 16384 := join b16384x5 b16416x5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b16448x4 : Block 19 4 16448 := by
  refine loadBand CommonBands.hb32896k5 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b16464x4 : Block 19 4 16464 := by
  refine loadBand CommonBands.hb32928k5 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b16448x5 : Block 19 5 16448 := join b16448x4 b16464x4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b16480x4 : Block 19 4 16480 := by
  refine loadBand CommonBands.hb32960k5 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b16496x4 : Block 19 4 16496 := by
  refine loadBand CommonBands.hb32992k5 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b16480x5 : Block 19 5 16480 := join b16480x4 b16496x4
noncomputable def b16448x6 : Block 19 6 16448 := join b16448x5 b16480x5
noncomputable def b16384x7 : Block 19 7 16384 := join b16384x6 b16448x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b16512x4 : Block 19 4 16512 := by
  refine loadBand CommonBands.hb33024k5 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b16528x4 : Block 19 4 16528 := by
  refine loadBand CommonBands.hb33056k5 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b16512x5 : Block 19 5 16512 := join b16512x4 b16528x4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b16544x4 : Block 19 4 16544 := by
  refine loadBand CommonBands.hb33088k5 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b16560x4 : Block 19 4 16560 := by
  refine loadBand CommonBands.hb33120k5 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b16544x5 : Block 19 5 16544 := join b16544x4 b16560x4
noncomputable def b16512x6 : Block 19 6 16512 := join b16512x5 b16544x5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b16576x4 : Block 19 4 16576 := by
  refine loadBand CommonBands.hb33152k5 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b16592x4 : Block 19 4 16592 := by
  refine loadBand CommonBands.hb33184k5 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b16576x5 : Block 19 5 16576 := join b16576x4 b16592x4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b16608x4 : Block 19 4 16608 := by
  refine loadBand CommonBands.hb33216k5 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b16624x4 : Block 19 4 16624 := by
  refine loadBand CommonBands.hb33248k5 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b16608x5 : Block 19 5 16608 := join b16608x4 b16624x4
noncomputable def b16576x6 : Block 19 6 16576 := join b16576x5 b16608x5
noncomputable def b16512x7 : Block 19 7 16512 := join b16512x6 b16576x6
noncomputable def b16384x8 : Block 19 8 16384 := join b16384x7 b16512x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b16640x4 : Block 19 4 16640 := by
  refine loadBand CommonBands.hb33280k5 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b16656x4 : Block 19 4 16656 := by
  refine loadBand CommonBands.hb33312k5 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b16640x5 : Block 19 5 16640 := join b16640x4 b16656x4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b16672x4 : Block 19 4 16672 := by
  refine loadBand CommonBands.hb33344k5 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b16688x4 : Block 19 4 16688 := by
  refine loadBand CommonBands.hb33376k5 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b16672x5 : Block 19 5 16672 := join b16672x4 b16688x4
noncomputable def b16640x6 : Block 19 6 16640 := join b16640x5 b16672x5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b16704x4 : Block 19 4 16704 := by
  refine loadBand CommonBands.hb33408k5 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b16720x4 : Block 19 4 16720 := by
  refine loadBand CommonBands.hb33440k5 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b16704x5 : Block 19 5 16704 := join b16704x4 b16720x4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b16736x4 : Block 19 4 16736 := by
  refine loadBand CommonBands.hb33472k5 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b16752x4 : Block 19 4 16752 := by
  refine loadBand CommonBands.hb33504k5 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b16736x5 : Block 19 5 16736 := join b16736x4 b16752x4
noncomputable def b16704x6 : Block 19 6 16704 := join b16704x5 b16736x5
noncomputable def b16640x7 : Block 19 7 16640 := join b16640x6 b16704x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b16768x4 : Block 19 4 16768 := by
  refine loadBand CommonBands.hb33536k5 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b16784x4 : Block 19 4 16784 := by
  refine loadBand CommonBands.hb33568k5 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b16768x5 : Block 19 5 16768 := join b16768x4 b16784x4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b16800x4 : Block 19 4 16800 := by
  refine loadBand CommonBands.hb33600k5 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b16816x4 : Block 19 4 16816 := by
  refine loadBand CommonBands.hb33632k5 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b16800x5 : Block 19 5 16800 := join b16800x4 b16816x4
noncomputable def b16768x6 : Block 19 6 16768 := join b16768x5 b16800x5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b16832x4 : Block 19 4 16832 := by
  refine loadBand CommonBands.hb33664k5 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b16848x4 : Block 19 4 16848 := by
  refine loadBand CommonBands.hb33696k5 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b16832x5 : Block 19 5 16832 := join b16832x4 b16848x4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b16864x4 : Block 19 4 16864 := by
  refine loadBand CommonBands.hb33728k5 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b16880x4 : Block 19 4 16880 := by
  refine loadBand CommonBands.hb33760k5 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b16864x5 : Block 19 5 16864 := join b16864x4 b16880x4
noncomputable def b16832x6 : Block 19 6 16832 := join b16832x5 b16864x5
noncomputable def b16768x7 : Block 19 7 16768 := join b16768x6 b16832x6
noncomputable def b16640x8 : Block 19 8 16640 := join b16640x7 b16768x7
noncomputable def b16384x9 : Block 19 9 16384 := join b16384x8 b16640x8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b16896x4 : Block 19 4 16896 := by
  refine loadBand CommonBands.hb33792k5 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b16912x4 : Block 19 4 16912 := by
  refine loadBand CommonBands.hb33824k5 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b16896x5 : Block 19 5 16896 := join b16896x4 b16912x4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b16928x4 : Block 19 4 16928 := by
  refine loadBand CommonBands.hb33856k5 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b16944x4 : Block 19 4 16944 := by
  refine loadBand CommonBands.hb33888k5 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b16928x5 : Block 19 5 16928 := join b16928x4 b16944x4
noncomputable def b16896x6 : Block 19 6 16896 := join b16896x5 b16928x5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b16960x4 : Block 19 4 16960 := by
  refine loadBand CommonBands.hb33920k5 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b16976x4 : Block 19 4 16976 := by
  refine loadBand CommonBands.hb33952k5 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b16960x5 : Block 19 5 16960 := join b16960x4 b16976x4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b16992x4 : Block 19 4 16992 := by
  refine loadBand CommonBands.hb33984k5 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b17008x4 : Block 19 4 17008 := by
  refine loadBand CommonBands.hb34016k5 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b16992x5 : Block 19 5 16992 := join b16992x4 b17008x4
noncomputable def b16960x6 : Block 19 6 16960 := join b16960x5 b16992x5
noncomputable def b16896x7 : Block 19 7 16896 := join b16896x6 b16960x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b17024x4 : Block 19 4 17024 := by
  refine loadBand CommonBands.hb34048k5 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b17040x4 : Block 19 4 17040 := by
  refine loadBand CommonBands.hb34080k5 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b17024x5 : Block 19 5 17024 := join b17024x4 b17040x4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b17056x4 : Block 19 4 17056 := by
  refine loadBand CommonBands.hb34112k5 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b17072x4 : Block 19 4 17072 := by
  refine loadBand CommonBands.hb34144k5 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b17056x5 : Block 19 5 17056 := join b17056x4 b17072x4
noncomputable def b17024x6 : Block 19 6 17024 := join b17024x5 b17056x5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b17088x4 : Block 19 4 17088 := by
  refine loadBand CommonBands.hb34176k5 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b17104x3 : Block 19 3 17104 := by
  refine loadBand CommonBands.hb34208k4 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b17112x3 : Block 19 3 17112 := by
  refine loadBand CommonBands.hb34224k4 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b17104x4 : Block 19 4 17104 := join b17104x3 b17112x3
noncomputable def b17088x5 : Block 19 5 17088 := join b17088x4 b17104x4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b17120x3 : Block 19 3 17120 := by
  refine loadBand CommonBands.hb34240k4 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b17128x3 : Block 19 3 17128 := by
  refine loadBand CommonBands.hb34256k4 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b17120x4 : Block 19 4 17120 := join b17120x3 b17128x3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b17136x3 : Block 19 3 17136 := by
  refine loadBand CommonBands.hb34272k4 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b17144x3 : Block 19 3 17144 := by
  refine loadBand CommonBands.hb34288k4 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b17136x4 : Block 19 4 17136 := join b17136x3 b17144x3
noncomputable def b17120x5 : Block 19 5 17120 := join b17120x4 b17136x4
noncomputable def b17088x6 : Block 19 6 17088 := join b17088x5 b17120x5
noncomputable def b17024x7 : Block 19 7 17024 := join b17024x6 b17088x6
noncomputable def b16896x8 : Block 19 8 16896 := join b16896x7 b17024x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b17152x3 : Block 19 3 17152 := by
  refine loadBand CommonBands.hb34304k4 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b17160x3 : Block 19 3 17160 := by
  refine loadBand CommonBands.hb34320k4 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b17152x4 : Block 19 4 17152 := join b17152x3 b17160x3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b17168x3 : Block 19 3 17168 := by
  refine loadBand CommonBands.hb34336k4 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b17176x3 : Block 19 3 17176 := by
  refine loadBand CommonBands.hb34352k4 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b17168x4 : Block 19 4 17168 := join b17168x3 b17176x3
noncomputable def b17152x5 : Block 19 5 17152 := join b17152x4 b17168x4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b17184x3 : Block 19 3 17184 := by
  refine loadBand CommonBands.hb34368k4 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b17192x3 : Block 19 3 17192 := by
  refine loadBand CommonBands.hb34384k4 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b17184x4 : Block 19 4 17184 := join b17184x3 b17192x3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b17200x3 : Block 19 3 17200 := by
  refine loadBand CommonBands.hb34400k4 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b17208x3 : Block 19 3 17208 := by
  refine loadBand CommonBands.hb34416k4 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b17200x4 : Block 19 4 17200 := join b17200x3 b17208x3
noncomputable def b17184x5 : Block 19 5 17184 := join b17184x4 b17200x4
noncomputable def b17152x6 : Block 19 6 17152 := join b17152x5 b17184x5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b17216x3 : Block 19 3 17216 := by
  refine loadBand CommonBands.hb34432k4 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b17224x3 : Block 19 3 17224 := by
  refine loadBand CommonBands.hb34448k4 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b17216x4 : Block 19 4 17216 := join b17216x3 b17224x3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b17232x3 : Block 19 3 17232 := by
  refine loadBand CommonBands.hb34464k4 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b17240x3 : Block 19 3 17240 := by
  refine loadBand CommonBands.hb34480k4 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b17232x4 : Block 19 4 17232 := join b17232x3 b17240x3
noncomputable def b17216x5 : Block 19 5 17216 := join b17216x4 b17232x4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b17248x3 : Block 19 3 17248 := by
  refine loadBand CommonBands.hb34496k4 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b17256x3 : Block 19 3 17256 := by
  refine loadBand CommonBands.hb34512k4 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b17248x4 : Block 19 4 17248 := join b17248x3 b17256x3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b17264x3 : Block 19 3 17264 := by
  refine loadBand CommonBands.hb34528k4 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b17272x3 : Block 19 3 17272 := by
  refine loadBand CommonBands.hb34544k4 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b17264x4 : Block 19 4 17264 := join b17264x3 b17272x3
noncomputable def b17248x5 : Block 19 5 17248 := join b17248x4 b17264x4
noncomputable def b17216x6 : Block 19 6 17216 := join b17216x5 b17248x5
noncomputable def b17152x7 : Block 19 7 17152 := join b17152x6 b17216x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b17280x3 : Block 19 3 17280 := by
  refine loadBand CommonBands.hb34560k4 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b17288x3 : Block 19 3 17288 := by
  refine loadBand CommonBands.hb34576k4 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b17280x4 : Block 19 4 17280 := join b17280x3 b17288x3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b17296x3 : Block 19 3 17296 := by
  refine loadBand CommonBands.hb34592k4 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b17304x3 : Block 19 3 17304 := by
  refine loadBand CommonBands.hb34608k4 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b17296x4 : Block 19 4 17296 := join b17296x3 b17304x3
noncomputable def b17280x5 : Block 19 5 17280 := join b17280x4 b17296x4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b17312x3 : Block 19 3 17312 := by
  refine loadBand CommonBands.hb34624k4 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b17320x3 : Block 19 3 17320 := by
  refine loadBand CommonBands.hb34640k4 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b17312x4 : Block 19 4 17312 := join b17312x3 b17320x3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b17328x3 : Block 19 3 17328 := by
  refine loadBand CommonBands.hb34656k4 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b17336x3 : Block 19 3 17336 := by
  refine loadBand CommonBands.hb34672k4 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b17328x4 : Block 19 4 17328 := join b17328x3 b17336x3
noncomputable def b17312x5 : Block 19 5 17312 := join b17312x4 b17328x4
noncomputable def b17280x6 : Block 19 6 17280 := join b17280x5 b17312x5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b17344x3 : Block 19 3 17344 := by
  refine loadBand CommonBands.hb34688k4 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b17352x3 : Block 19 3 17352 := by
  refine loadBand CommonBands.hb34704k4 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b17344x4 : Block 19 4 17344 := join b17344x3 b17352x3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b17360x3 : Block 19 3 17360 := by
  refine loadBand CommonBands.hb34720k4 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b17368x1 : Block 19 1 17368 := by
  refine loadBand CommonBands.hb34736k2 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b17370x1 : Block 19 1 17370 := PrimeHist.empty (by decide)
noncomputable def b17368x2 : Block 19 2 17368 := join b17368x1 b17370x1
noncomputable def b17372x2 : Block 19 2 17372 := PrimeHist.empty (by decide)
noncomputable def b17368x3 : Block 19 3 17368 := join b17368x2 b17372x2
noncomputable def b17360x4 : Block 19 4 17360 := join b17360x3 b17368x3
noncomputable def b17344x5 : Block 19 5 17344 := join b17344x4 b17360x4
noncomputable def b17376x5 : Block 19 5 17376 := PrimeHist.empty (by decide)
noncomputable def b17344x6 : Block 19 6 17344 := join b17344x5 b17376x5
noncomputable def b17280x7 : Block 19 7 17280 := join b17280x6 b17344x6
noncomputable def b17152x8 : Block 19 8 17152 := join b17152x7 b17280x7
noncomputable def b16896x9 : Block 19 9 16896 := join b16896x8 b17152x8
noncomputable def b16384x10 : Block 19 10 16384 := join b16384x9 b16896x9
noncomputable def b17408x10 : Block 19 10 17408 := PrimeHist.empty (by decide)
noncomputable def b16384x11 : Block 19 11 16384 := join b16384x10 b17408x10
noncomputable def b18432x11 : Block 19 11 18432 := PrimeHist.empty (by decide)
noncomputable def b16384x12 : Block 19 12 16384 := join b16384x11 b18432x11
noncomputable def b20480x12 : Block 19 12 20480 := PrimeHist.empty (by decide)
noncomputable def b16384x13 : Block 19 13 16384 := join b16384x12 b20480x12
noncomputable def b24576x13 : Block 19 13 24576 := PrimeHist.empty (by decide)
noncomputable def b16384x14 : Block 19 14 16384 := join b16384x13 b24576x13
noncomputable def b0x15 : Block 19 15 0 := join b0x14 b16384x14

noncomputable def root : Block 19 15 0 := b0x15

end AP3361.Q19Hist
