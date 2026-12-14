import Conjectures.Cuts.Taska9051c7eb801df007d777fa8.PrimeCompact
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Cyclic
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Hadamard
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.HistogramTools
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.NodeBoxes
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Rank
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Seventh
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.SlabData

namespace AP3361.Q29Hist
open AP3361.PrimeHist PrimePowerAP

private theorem aligned (t i : ℕ) :
    HistTile.e 9 (HistBank.startBinAt 9 (4*t)+2*(2*i)) =
      PrimeGeometry.e 29 (PrimeGeometry.startBinAt 29 t+i) := by
  rw [show 2*(2*i) = 4*i by omega]
  exact SharedBand.e_group (p := 9) (q := 49) (r := 4) (by decide) (by decide) (by decide) t i

private theorem gaps (j : ℕ) :
    PrimeGeometry.e 29 (j+1) - PrimeGeometry.e 29 j ≤ 250*(2*29) :=
  PrimeGeometry.gap (q:=29) (by decide) j

private noncomputable def loadBand {d t : ℕ}
    (a : SharedBand.Block (8+d) (fun i => HistTile.e 9 (HistBank.startBinAt 9 (4*t)+2*(2*i))))
    (fit : SharedBand.ncycles (2*29) a.width ≤ 256)
    (v : {x : ℕ // x = Nat.mul (doubleBandWord 29 a) 1}) : Block 29 d t :=
  fromDoubleBand (by decide) gaps a (aligned t) fit v

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b0x5 : Block 29 5 0 := by
  refine loadBand CommonBands.ub0k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b32x5 : Block 29 5 32 := by
  refine loadBand CommonBands.ub128k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b0x6 : Block 29 6 0 := join b0x5 b32x5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b64x5 : Block 29 5 64 := by
  refine loadBand CommonBands.ub256k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b96x5 : Block 29 5 96 := by
  refine loadBand CommonBands.ub384k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b64x6 : Block 29 6 64 := join b64x5 b96x5
noncomputable def b0x7 : Block 29 7 0 := join b0x6 b64x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b128x5 : Block 29 5 128 := by
  refine loadBand CommonBands.ub512k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b160x5 : Block 29 5 160 := by
  refine loadBand CommonBands.ub640k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b128x6 : Block 29 6 128 := join b128x5 b160x5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b192x5 : Block 29 5 192 := by
  refine loadBand CommonBands.ub768k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b224x5 : Block 29 5 224 := by
  refine loadBand CommonBands.ub896k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b192x6 : Block 29 6 192 := join b192x5 b224x5
noncomputable def b128x7 : Block 29 7 128 := join b128x6 b192x6
noncomputable def b0x8 : Block 29 8 0 := join b0x7 b128x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b256x5 : Block 29 5 256 := by
  refine loadBand CommonBands.ub1024k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b288x5 : Block 29 5 288 := by
  refine loadBand CommonBands.ub1152k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b256x6 : Block 29 6 256 := join b256x5 b288x5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b320x5 : Block 29 5 320 := by
  refine loadBand CommonBands.ub1280k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b352x5 : Block 29 5 352 := by
  refine loadBand CommonBands.ub1408k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b320x6 : Block 29 6 320 := join b320x5 b352x5
noncomputable def b256x7 : Block 29 7 256 := join b256x6 b320x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b384x5 : Block 29 5 384 := by
  refine loadBand CommonBands.ub1536k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b416x5 : Block 29 5 416 := by
  refine loadBand CommonBands.ub1664k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b384x6 : Block 29 6 384 := join b384x5 b416x5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b448x5 : Block 29 5 448 := by
  refine loadBand CommonBands.ub1792k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b480x5 : Block 29 5 480 := by
  refine loadBand CommonBands.ub1920k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b448x6 : Block 29 6 448 := join b448x5 b480x5
noncomputable def b384x7 : Block 29 7 384 := join b384x6 b448x6
noncomputable def b256x8 : Block 29 8 256 := join b256x7 b384x7
noncomputable def b0x9 : Block 29 9 0 := join b0x8 b256x8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b512x5 : Block 29 5 512 := by
  refine loadBand CommonBands.ub2048k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b544x5 : Block 29 5 544 := by
  refine loadBand CommonBands.ub2176k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b512x6 : Block 29 6 512 := join b512x5 b544x5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b576x5 : Block 29 5 576 := by
  refine loadBand CommonBands.ub2304k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b608x5 : Block 29 5 608 := by
  refine loadBand CommonBands.ub2432k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b576x6 : Block 29 6 576 := join b576x5 b608x5
noncomputable def b512x7 : Block 29 7 512 := join b512x6 b576x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b640x5 : Block 29 5 640 := by
  refine loadBand CommonBands.ub2560k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b672x5 : Block 29 5 672 := by
  refine loadBand CommonBands.ub2688k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b640x6 : Block 29 6 640 := join b640x5 b672x5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b704x5 : Block 29 5 704 := by
  refine loadBand CommonBands.ub2816k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b736x5 : Block 29 5 736 := by
  refine loadBand CommonBands.ub2944k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b704x6 : Block 29 6 704 := join b704x5 b736x5
noncomputable def b640x7 : Block 29 7 640 := join b640x6 b704x6
noncomputable def b512x8 : Block 29 8 512 := join b512x7 b640x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b768x5 : Block 29 5 768 := by
  refine loadBand CommonBands.ub3072k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b800x5 : Block 29 5 800 := by
  refine loadBand CommonBands.ub3200k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b768x6 : Block 29 6 768 := join b768x5 b800x5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b832x5 : Block 29 5 832 := by
  refine loadBand CommonBands.ub3328k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b864x5 : Block 29 5 864 := by
  refine loadBand CommonBands.ub3456k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b832x6 : Block 29 6 832 := join b832x5 b864x5
noncomputable def b768x7 : Block 29 7 768 := join b768x6 b832x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b896x5 : Block 29 5 896 := by
  refine loadBand CommonBands.ub3584k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b928x5 : Block 29 5 928 := by
  refine loadBand CommonBands.ub3712k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b896x6 : Block 29 6 896 := join b896x5 b928x5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b960x5 : Block 29 5 960 := by
  refine loadBand CommonBands.ub3840k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b992x5 : Block 29 5 992 := by
  refine loadBand CommonBands.ub3968k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b960x6 : Block 29 6 960 := join b960x5 b992x5
noncomputable def b896x7 : Block 29 7 896 := join b896x6 b960x6
noncomputable def b768x8 : Block 29 8 768 := join b768x7 b896x7
noncomputable def b512x9 : Block 29 9 512 := join b512x8 b768x8
noncomputable def b0x10 : Block 29 10 0 := join b0x9 b512x9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b1024x5 : Block 29 5 1024 := by
  refine loadBand CommonBands.ub4096k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b1056x5 : Block 29 5 1056 := by
  refine loadBand CommonBands.ub4224k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b1024x6 : Block 29 6 1024 := join b1024x5 b1056x5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b1088x5 : Block 29 5 1088 := by
  refine loadBand CommonBands.ub4352k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b1120x5 : Block 29 5 1120 := by
  refine loadBand CommonBands.ub4480k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b1088x6 : Block 29 6 1088 := join b1088x5 b1120x5
noncomputable def b1024x7 : Block 29 7 1024 := join b1024x6 b1088x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b1152x5 : Block 29 5 1152 := by
  refine loadBand CommonBands.ub4608k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b1184x5 : Block 29 5 1184 := by
  refine loadBand CommonBands.ub4736k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b1152x6 : Block 29 6 1152 := join b1152x5 b1184x5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b1216x5 : Block 29 5 1216 := by
  refine loadBand CommonBands.ub4864k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b1248x5 : Block 29 5 1248 := by
  refine loadBand CommonBands.ub4992k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b1216x6 : Block 29 6 1216 := join b1216x5 b1248x5
noncomputable def b1152x7 : Block 29 7 1152 := join b1152x6 b1216x6
noncomputable def b1024x8 : Block 29 8 1024 := join b1024x7 b1152x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b1280x5 : Block 29 5 1280 := by
  refine loadBand CommonBands.ub5120k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b1312x5 : Block 29 5 1312 := by
  refine loadBand CommonBands.ub5248k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b1280x6 : Block 29 6 1280 := join b1280x5 b1312x5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b1344x5 : Block 29 5 1344 := by
  refine loadBand CommonBands.ub5376k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b1376x5 : Block 29 5 1376 := by
  refine loadBand CommonBands.ub5504k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b1344x6 : Block 29 6 1344 := join b1344x5 b1376x5
noncomputable def b1280x7 : Block 29 7 1280 := join b1280x6 b1344x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b1408x5 : Block 29 5 1408 := by
  refine loadBand CommonBands.ub5632k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b1440x5 : Block 29 5 1440 := by
  refine loadBand CommonBands.ub5760k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b1408x6 : Block 29 6 1408 := join b1408x5 b1440x5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b1472x5 : Block 29 5 1472 := by
  refine loadBand CommonBands.ub5888k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b1504x5 : Block 29 5 1504 := by
  refine loadBand CommonBands.ub6016k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b1472x6 : Block 29 6 1472 := join b1472x5 b1504x5
noncomputable def b1408x7 : Block 29 7 1408 := join b1408x6 b1472x6
noncomputable def b1280x8 : Block 29 8 1280 := join b1280x7 b1408x7
noncomputable def b1024x9 : Block 29 9 1024 := join b1024x8 b1280x8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b1536x5 : Block 29 5 1536 := by
  refine loadBand CommonBands.ub6144k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b1568x5 : Block 29 5 1568 := by
  refine loadBand CommonBands.ub6272k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b1536x6 : Block 29 6 1536 := join b1536x5 b1568x5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b1600x5 : Block 29 5 1600 := by
  refine loadBand CommonBands.ub6400k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b1632x5 : Block 29 5 1632 := by
  refine loadBand CommonBands.ub6528k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b1600x6 : Block 29 6 1600 := join b1600x5 b1632x5
noncomputable def b1536x7 : Block 29 7 1536 := join b1536x6 b1600x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b1664x5 : Block 29 5 1664 := by
  refine loadBand CommonBands.ub6656k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b1696x5 : Block 29 5 1696 := by
  refine loadBand CommonBands.ub6784k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b1664x6 : Block 29 6 1664 := join b1664x5 b1696x5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b1728x5 : Block 29 5 1728 := by
  refine loadBand CommonBands.ub6912k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b1760x5 : Block 29 5 1760 := by
  refine loadBand CommonBands.ub7040k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b1728x6 : Block 29 6 1728 := join b1728x5 b1760x5
noncomputable def b1664x7 : Block 29 7 1664 := join b1664x6 b1728x6
noncomputable def b1536x8 : Block 29 8 1536 := join b1536x7 b1664x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b1792x5 : Block 29 5 1792 := by
  refine loadBand CommonBands.ub7168k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b1824x5 : Block 29 5 1824 := by
  refine loadBand CommonBands.ub7296k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b1792x6 : Block 29 6 1792 := join b1792x5 b1824x5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b1856x5 : Block 29 5 1856 := by
  refine loadBand CommonBands.ub7424k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b1888x5 : Block 29 5 1888 := by
  refine loadBand CommonBands.ub7552k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b1856x6 : Block 29 6 1856 := join b1856x5 b1888x5
noncomputable def b1792x7 : Block 29 7 1792 := join b1792x6 b1856x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b1920x5 : Block 29 5 1920 := by
  refine loadBand CommonBands.ub7680k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b1952x5 : Block 29 5 1952 := by
  refine loadBand CommonBands.ub7808k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b1920x6 : Block 29 6 1920 := join b1920x5 b1952x5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b1984x5 : Block 29 5 1984 := by
  refine loadBand CommonBands.ub7936k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b2016x5 : Block 29 5 2016 := by
  refine loadBand CommonBands.ub8064k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b1984x6 : Block 29 6 1984 := join b1984x5 b2016x5
noncomputable def b1920x7 : Block 29 7 1920 := join b1920x6 b1984x6
noncomputable def b1792x8 : Block 29 8 1792 := join b1792x7 b1920x7
noncomputable def b1536x9 : Block 29 9 1536 := join b1536x8 b1792x8
noncomputable def b1024x10 : Block 29 10 1024 := join b1024x9 b1536x9
noncomputable def b0x11 : Block 29 11 0 := join b0x10 b1024x10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b2048x5 : Block 29 5 2048 := by
  refine loadBand CommonBands.ub8192k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b2080x5 : Block 29 5 2080 := by
  refine loadBand CommonBands.ub8320k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b2048x6 : Block 29 6 2048 := join b2048x5 b2080x5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b2112x5 : Block 29 5 2112 := by
  refine loadBand CommonBands.ub8448k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b2144x5 : Block 29 5 2144 := by
  refine loadBand CommonBands.ub8576k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b2112x6 : Block 29 6 2112 := join b2112x5 b2144x5
noncomputable def b2048x7 : Block 29 7 2048 := join b2048x6 b2112x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b2176x5 : Block 29 5 2176 := by
  refine loadBand CommonBands.ub8704k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b2208x5 : Block 29 5 2208 := by
  refine loadBand CommonBands.ub8832k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b2176x6 : Block 29 6 2176 := join b2176x5 b2208x5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b2240x5 : Block 29 5 2240 := by
  refine loadBand CommonBands.ub8960k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b2272x5 : Block 29 5 2272 := by
  refine loadBand CommonBands.ub9088k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b2240x6 : Block 29 6 2240 := join b2240x5 b2272x5
noncomputable def b2176x7 : Block 29 7 2176 := join b2176x6 b2240x6
noncomputable def b2048x8 : Block 29 8 2048 := join b2048x7 b2176x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b2304x5 : Block 29 5 2304 := by
  refine loadBand CommonBands.ub9216k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b2336x5 : Block 29 5 2336 := by
  refine loadBand CommonBands.ub9344k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b2304x6 : Block 29 6 2304 := join b2304x5 b2336x5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b2368x5 : Block 29 5 2368 := by
  refine loadBand CommonBands.ub9472k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b2400x5 : Block 29 5 2400 := by
  refine loadBand CommonBands.ub9600k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b2368x6 : Block 29 6 2368 := join b2368x5 b2400x5
noncomputable def b2304x7 : Block 29 7 2304 := join b2304x6 b2368x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b2432x5 : Block 29 5 2432 := by
  refine loadBand CommonBands.ub9728k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b2464x5 : Block 29 5 2464 := by
  refine loadBand CommonBands.ub9856k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b2432x6 : Block 29 6 2432 := join b2432x5 b2464x5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b2496x5 : Block 29 5 2496 := by
  refine loadBand CommonBands.ub9984k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b2528x5 : Block 29 5 2528 := by
  refine loadBand CommonBands.ub10112k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b2496x6 : Block 29 6 2496 := join b2496x5 b2528x5
noncomputable def b2432x7 : Block 29 7 2432 := join b2432x6 b2496x6
noncomputable def b2304x8 : Block 29 8 2304 := join b2304x7 b2432x7
noncomputable def b2048x9 : Block 29 9 2048 := join b2048x8 b2304x8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b2560x5 : Block 29 5 2560 := by
  refine loadBand CommonBands.ub10240k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b2592x5 : Block 29 5 2592 := by
  refine loadBand CommonBands.ub10368k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b2560x6 : Block 29 6 2560 := join b2560x5 b2592x5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b2624x5 : Block 29 5 2624 := by
  refine loadBand CommonBands.ub10496k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b2656x5 : Block 29 5 2656 := by
  refine loadBand CommonBands.ub10624k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b2624x6 : Block 29 6 2624 := join b2624x5 b2656x5
noncomputable def b2560x7 : Block 29 7 2560 := join b2560x6 b2624x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b2688x5 : Block 29 5 2688 := by
  refine loadBand CommonBands.ub10752k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b2720x5 : Block 29 5 2720 := by
  refine loadBand CommonBands.ub10880k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b2688x6 : Block 29 6 2688 := join b2688x5 b2720x5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b2752x5 : Block 29 5 2752 := by
  refine loadBand CommonBands.ub11008k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b2784x5 : Block 29 5 2784 := by
  refine loadBand CommonBands.ub11136k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b2752x6 : Block 29 6 2752 := join b2752x5 b2784x5
noncomputable def b2688x7 : Block 29 7 2688 := join b2688x6 b2752x6
noncomputable def b2560x8 : Block 29 8 2560 := join b2560x7 b2688x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b2816x5 : Block 29 5 2816 := by
  refine loadBand CommonBands.ub11264k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b2848x5 : Block 29 5 2848 := by
  refine loadBand CommonBands.ub11392k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b2816x6 : Block 29 6 2816 := join b2816x5 b2848x5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b2880x5 : Block 29 5 2880 := by
  refine loadBand CommonBands.ub11520k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b2912x5 : Block 29 5 2912 := by
  refine loadBand CommonBands.ub11648k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b2880x6 : Block 29 6 2880 := join b2880x5 b2912x5
noncomputable def b2816x7 : Block 29 7 2816 := join b2816x6 b2880x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b2944x5 : Block 29 5 2944 := by
  refine loadBand CommonBands.ub11776k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b2976x5 : Block 29 5 2976 := by
  refine loadBand CommonBands.ub11904k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b2944x6 : Block 29 6 2944 := join b2944x5 b2976x5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b3008x5 : Block 29 5 3008 := by
  refine loadBand CommonBands.ub12032k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b3040x5 : Block 29 5 3040 := by
  refine loadBand CommonBands.ub12160k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b3008x6 : Block 29 6 3008 := join b3008x5 b3040x5
noncomputable def b2944x7 : Block 29 7 2944 := join b2944x6 b3008x6
noncomputable def b2816x8 : Block 29 8 2816 := join b2816x7 b2944x7
noncomputable def b2560x9 : Block 29 9 2560 := join b2560x8 b2816x8
noncomputable def b2048x10 : Block 29 10 2048 := join b2048x9 b2560x9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b3072x5 : Block 29 5 3072 := by
  refine loadBand CommonBands.ub12288k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b3104x5 : Block 29 5 3104 := by
  refine loadBand CommonBands.ub12416k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b3072x6 : Block 29 6 3072 := join b3072x5 b3104x5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b3136x5 : Block 29 5 3136 := by
  refine loadBand CommonBands.ub12544k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b3168x5 : Block 29 5 3168 := by
  refine loadBand CommonBands.ub12672k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b3136x6 : Block 29 6 3136 := join b3136x5 b3168x5
noncomputable def b3072x7 : Block 29 7 3072 := join b3072x6 b3136x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b3200x5 : Block 29 5 3200 := by
  refine loadBand CommonBands.ub12800k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b3232x5 : Block 29 5 3232 := by
  refine loadBand CommonBands.ub12928k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b3200x6 : Block 29 6 3200 := join b3200x5 b3232x5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b3264x5 : Block 29 5 3264 := by
  refine loadBand CommonBands.ub13056k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b3296x5 : Block 29 5 3296 := by
  refine loadBand CommonBands.ub13184k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b3264x6 : Block 29 6 3264 := join b3264x5 b3296x5
noncomputable def b3200x7 : Block 29 7 3200 := join b3200x6 b3264x6
noncomputable def b3072x8 : Block 29 8 3072 := join b3072x7 b3200x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b3328x5 : Block 29 5 3328 := by
  refine loadBand CommonBands.ub13312k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b3360x5 : Block 29 5 3360 := by
  refine loadBand CommonBands.ub13440k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b3328x6 : Block 29 6 3328 := join b3328x5 b3360x5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b3392x5 : Block 29 5 3392 := by
  refine loadBand CommonBands.ub13568k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b3424x5 : Block 29 5 3424 := by
  refine loadBand CommonBands.ub13696k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b3392x6 : Block 29 6 3392 := join b3392x5 b3424x5
noncomputable def b3328x7 : Block 29 7 3328 := join b3328x6 b3392x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b3456x5 : Block 29 5 3456 := by
  refine loadBand CommonBands.ub13824k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b3488x5 : Block 29 5 3488 := by
  refine loadBand CommonBands.ub13952k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b3456x6 : Block 29 6 3456 := join b3456x5 b3488x5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b3520x5 : Block 29 5 3520 := by
  refine loadBand CommonBands.ub14080k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b3552x5 : Block 29 5 3552 := by
  refine loadBand CommonBands.ub14208k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b3520x6 : Block 29 6 3520 := join b3520x5 b3552x5
noncomputable def b3456x7 : Block 29 7 3456 := join b3456x6 b3520x6
noncomputable def b3328x8 : Block 29 8 3328 := join b3328x7 b3456x7
noncomputable def b3072x9 : Block 29 9 3072 := join b3072x8 b3328x8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b3584x5 : Block 29 5 3584 := by
  refine loadBand CommonBands.ub14336k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b3616x5 : Block 29 5 3616 := by
  refine loadBand CommonBands.ub14464k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b3584x6 : Block 29 6 3584 := join b3584x5 b3616x5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b3648x5 : Block 29 5 3648 := by
  refine loadBand CommonBands.ub14592k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b3680x5 : Block 29 5 3680 := by
  refine loadBand CommonBands.ub14720k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b3648x6 : Block 29 6 3648 := join b3648x5 b3680x5
noncomputable def b3584x7 : Block 29 7 3584 := join b3584x6 b3648x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b3712x5 : Block 29 5 3712 := by
  refine loadBand CommonBands.ub14848k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b3744x5 : Block 29 5 3744 := by
  refine loadBand CommonBands.ub14976k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b3712x6 : Block 29 6 3712 := join b3712x5 b3744x5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b3776x5 : Block 29 5 3776 := by
  refine loadBand CommonBands.ub15104k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b3808x5 : Block 29 5 3808 := by
  refine loadBand CommonBands.ub15232k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b3776x6 : Block 29 6 3776 := join b3776x5 b3808x5
noncomputable def b3712x7 : Block 29 7 3712 := join b3712x6 b3776x6
noncomputable def b3584x8 : Block 29 8 3584 := join b3584x7 b3712x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b3840x5 : Block 29 5 3840 := by
  refine loadBand CommonBands.ub15360k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b3872x5 : Block 29 5 3872 := by
  refine loadBand CommonBands.ub15488k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b3840x6 : Block 29 6 3840 := join b3840x5 b3872x5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b3904x5 : Block 29 5 3904 := by
  refine loadBand CommonBands.ub15616k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b3936x5 : Block 29 5 3936 := by
  refine loadBand CommonBands.ub15744k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b3904x6 : Block 29 6 3904 := join b3904x5 b3936x5
noncomputable def b3840x7 : Block 29 7 3840 := join b3840x6 b3904x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b3968x5 : Block 29 5 3968 := by
  refine loadBand CommonBands.ub15872k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b4000x5 : Block 29 5 4000 := by
  refine loadBand CommonBands.ub16000k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b3968x6 : Block 29 6 3968 := join b3968x5 b4000x5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b4032x5 : Block 29 5 4032 := by
  refine loadBand CommonBands.ub16128k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b4064x5 : Block 29 5 4064 := by
  refine loadBand CommonBands.ub16256k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b4032x6 : Block 29 6 4032 := join b4032x5 b4064x5
noncomputable def b3968x7 : Block 29 7 3968 := join b3968x6 b4032x6
noncomputable def b3840x8 : Block 29 8 3840 := join b3840x7 b3968x7
noncomputable def b3584x9 : Block 29 9 3584 := join b3584x8 b3840x8
noncomputable def b3072x10 : Block 29 10 3072 := join b3072x9 b3584x9
noncomputable def b2048x11 : Block 29 11 2048 := join b2048x10 b3072x10
noncomputable def b0x12 : Block 29 12 0 := join b0x11 b2048x11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b4096x5 : Block 29 5 4096 := by
  refine loadBand CommonBands.ub16384k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b4128x5 : Block 29 5 4128 := by
  refine loadBand CommonBands.ub16512k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b4096x6 : Block 29 6 4096 := join b4096x5 b4128x5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b4160x5 : Block 29 5 4160 := by
  refine loadBand CommonBands.ub16640k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b4192x5 : Block 29 5 4192 := by
  refine loadBand CommonBands.ub16768k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b4160x6 : Block 29 6 4160 := join b4160x5 b4192x5
noncomputable def b4096x7 : Block 29 7 4096 := join b4096x6 b4160x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b4224x5 : Block 29 5 4224 := by
  refine loadBand CommonBands.ub16896k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b4256x5 : Block 29 5 4256 := by
  refine loadBand CommonBands.ub17024k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b4224x6 : Block 29 6 4224 := join b4224x5 b4256x5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b4288x5 : Block 29 5 4288 := by
  refine loadBand CommonBands.ub17152k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b4320x5 : Block 29 5 4320 := by
  refine loadBand CommonBands.ub17280k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b4288x6 : Block 29 6 4288 := join b4288x5 b4320x5
noncomputable def b4224x7 : Block 29 7 4224 := join b4224x6 b4288x6
noncomputable def b4096x8 : Block 29 8 4096 := join b4096x7 b4224x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b4352x5 : Block 29 5 4352 := by
  refine loadBand CommonBands.ub17408k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b4384x5 : Block 29 5 4384 := by
  refine loadBand CommonBands.ub17536k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b4352x6 : Block 29 6 4352 := join b4352x5 b4384x5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b4416x5 : Block 29 5 4416 := by
  refine loadBand CommonBands.ub17664k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b4448x5 : Block 29 5 4448 := by
  refine loadBand CommonBands.ub17792k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b4416x6 : Block 29 6 4416 := join b4416x5 b4448x5
noncomputable def b4352x7 : Block 29 7 4352 := join b4352x6 b4416x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b4480x5 : Block 29 5 4480 := by
  refine loadBand CommonBands.ub17920k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b4512x5 : Block 29 5 4512 := by
  refine loadBand CommonBands.ub18048k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b4480x6 : Block 29 6 4480 := join b4480x5 b4512x5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b4544x5 : Block 29 5 4544 := by
  refine loadBand CommonBands.ub18176k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b4576x5 : Block 29 5 4576 := by
  refine loadBand CommonBands.ub18304k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b4544x6 : Block 29 6 4544 := join b4544x5 b4576x5
noncomputable def b4480x7 : Block 29 7 4480 := join b4480x6 b4544x6
noncomputable def b4352x8 : Block 29 8 4352 := join b4352x7 b4480x7
noncomputable def b4096x9 : Block 29 9 4096 := join b4096x8 b4352x8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b4608x5 : Block 29 5 4608 := by
  refine loadBand CommonBands.ub18432k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b4640x5 : Block 29 5 4640 := by
  refine loadBand CommonBands.ub18560k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b4608x6 : Block 29 6 4608 := join b4608x5 b4640x5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b4672x5 : Block 29 5 4672 := by
  refine loadBand CommonBands.ub18688k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b4704x5 : Block 29 5 4704 := by
  refine loadBand CommonBands.ub18816k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b4672x6 : Block 29 6 4672 := join b4672x5 b4704x5
noncomputable def b4608x7 : Block 29 7 4608 := join b4608x6 b4672x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b4736x5 : Block 29 5 4736 := by
  refine loadBand CommonBands.ub18944k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b4768x5 : Block 29 5 4768 := by
  refine loadBand CommonBands.ub19072k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b4736x6 : Block 29 6 4736 := join b4736x5 b4768x5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b4800x5 : Block 29 5 4800 := by
  refine loadBand CommonBands.ub19200k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b4832x5 : Block 29 5 4832 := by
  refine loadBand CommonBands.ub19328k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b4800x6 : Block 29 6 4800 := join b4800x5 b4832x5
noncomputable def b4736x7 : Block 29 7 4736 := join b4736x6 b4800x6
noncomputable def b4608x8 : Block 29 8 4608 := join b4608x7 b4736x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b4864x5 : Block 29 5 4864 := by
  refine loadBand CommonBands.ub19456k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b4896x5 : Block 29 5 4896 := by
  refine loadBand CommonBands.ub19584k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b4864x6 : Block 29 6 4864 := join b4864x5 b4896x5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b4928x5 : Block 29 5 4928 := by
  refine loadBand CommonBands.ub19712k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b4960x5 : Block 29 5 4960 := by
  refine loadBand CommonBands.ub19840k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b4928x6 : Block 29 6 4928 := join b4928x5 b4960x5
noncomputable def b4864x7 : Block 29 7 4864 := join b4864x6 b4928x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b4992x5 : Block 29 5 4992 := by
  refine loadBand CommonBands.ub19968k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b5024x5 : Block 29 5 5024 := by
  refine loadBand CommonBands.ub20096k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b4992x6 : Block 29 6 4992 := join b4992x5 b5024x5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b5056x5 : Block 29 5 5056 := by
  refine loadBand CommonBands.ub20224k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b5088x5 : Block 29 5 5088 := by
  refine loadBand CommonBands.ub20352k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b5056x6 : Block 29 6 5056 := join b5056x5 b5088x5
noncomputable def b4992x7 : Block 29 7 4992 := join b4992x6 b5056x6
noncomputable def b4864x8 : Block 29 8 4864 := join b4864x7 b4992x7
noncomputable def b4608x9 : Block 29 9 4608 := join b4608x8 b4864x8
noncomputable def b4096x10 : Block 29 10 4096 := join b4096x9 b4608x9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b5120x5 : Block 29 5 5120 := by
  refine loadBand CommonBands.ub20480k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b5152x5 : Block 29 5 5152 := by
  refine loadBand CommonBands.ub20608k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b5120x6 : Block 29 6 5120 := join b5120x5 b5152x5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b5184x5 : Block 29 5 5184 := by
  refine loadBand CommonBands.ub20736k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b5216x5 : Block 29 5 5216 := by
  refine loadBand CommonBands.ub20864k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b5184x6 : Block 29 6 5184 := join b5184x5 b5216x5
noncomputable def b5120x7 : Block 29 7 5120 := join b5120x6 b5184x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b5248x5 : Block 29 5 5248 := by
  refine loadBand CommonBands.ub20992k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b5280x5 : Block 29 5 5280 := by
  refine loadBand CommonBands.ub21120k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b5248x6 : Block 29 6 5248 := join b5248x5 b5280x5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b5312x5 : Block 29 5 5312 := by
  refine loadBand CommonBands.ub21248k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b5344x5 : Block 29 5 5344 := by
  refine loadBand CommonBands.ub21376k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b5312x6 : Block 29 6 5312 := join b5312x5 b5344x5
noncomputable def b5248x7 : Block 29 7 5248 := join b5248x6 b5312x6
noncomputable def b5120x8 : Block 29 8 5120 := join b5120x7 b5248x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b5376x5 : Block 29 5 5376 := by
  refine loadBand CommonBands.ub21504k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b5408x5 : Block 29 5 5408 := by
  refine loadBand CommonBands.ub21632k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b5376x6 : Block 29 6 5376 := join b5376x5 b5408x5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b5440x5 : Block 29 5 5440 := by
  refine loadBand CommonBands.ub21760k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b5472x5 : Block 29 5 5472 := by
  refine loadBand CommonBands.ub21888k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b5440x6 : Block 29 6 5440 := join b5440x5 b5472x5
noncomputable def b5376x7 : Block 29 7 5376 := join b5376x6 b5440x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b5504x5 : Block 29 5 5504 := by
  refine loadBand CommonBands.ub22016k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b5536x5 : Block 29 5 5536 := by
  refine loadBand CommonBands.ub22144k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b5504x6 : Block 29 6 5504 := join b5504x5 b5536x5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b5568x5 : Block 29 5 5568 := by
  refine loadBand CommonBands.ub22272k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b5600x5 : Block 29 5 5600 := by
  refine loadBand CommonBands.ub22400k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b5568x6 : Block 29 6 5568 := join b5568x5 b5600x5
noncomputable def b5504x7 : Block 29 7 5504 := join b5504x6 b5568x6
noncomputable def b5376x8 : Block 29 8 5376 := join b5376x7 b5504x7
noncomputable def b5120x9 : Block 29 9 5120 := join b5120x8 b5376x8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b5632x5 : Block 29 5 5632 := by
  refine loadBand CommonBands.ub22528k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b5664x5 : Block 29 5 5664 := by
  refine loadBand CommonBands.ub22656k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b5632x6 : Block 29 6 5632 := join b5632x5 b5664x5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b5696x5 : Block 29 5 5696 := by
  refine loadBand CommonBands.ub22784k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b5728x5 : Block 29 5 5728 := by
  refine loadBand CommonBands.ub22912k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b5696x6 : Block 29 6 5696 := join b5696x5 b5728x5
noncomputable def b5632x7 : Block 29 7 5632 := join b5632x6 b5696x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b5760x5 : Block 29 5 5760 := by
  refine loadBand CommonBands.ub23040k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b5792x5 : Block 29 5 5792 := by
  refine loadBand CommonBands.ub23168k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b5760x6 : Block 29 6 5760 := join b5760x5 b5792x5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b5824x5 : Block 29 5 5824 := by
  refine loadBand CommonBands.ub23296k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b5856x5 : Block 29 5 5856 := by
  refine loadBand CommonBands.ub23424k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b5824x6 : Block 29 6 5824 := join b5824x5 b5856x5
noncomputable def b5760x7 : Block 29 7 5760 := join b5760x6 b5824x6
noncomputable def b5632x8 : Block 29 8 5632 := join b5632x7 b5760x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b5888x5 : Block 29 5 5888 := by
  refine loadBand CommonBands.ub23552k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b5920x5 : Block 29 5 5920 := by
  refine loadBand CommonBands.ub23680k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b5888x6 : Block 29 6 5888 := join b5888x5 b5920x5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b5952x5 : Block 29 5 5952 := by
  refine loadBand CommonBands.ub23808k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b5984x5 : Block 29 5 5984 := by
  refine loadBand CommonBands.ub23936k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b5952x6 : Block 29 6 5952 := join b5952x5 b5984x5
noncomputable def b5888x7 : Block 29 7 5888 := join b5888x6 b5952x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b6016x5 : Block 29 5 6016 := by
  refine loadBand CommonBands.ub24064k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b6048x5 : Block 29 5 6048 := by
  refine loadBand CommonBands.ub24192k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b6016x6 : Block 29 6 6016 := join b6016x5 b6048x5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b6080x5 : Block 29 5 6080 := by
  refine loadBand CommonBands.ub24320k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b6112x5 : Block 29 5 6112 := by
  refine loadBand CommonBands.ub24448k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b6080x6 : Block 29 6 6080 := join b6080x5 b6112x5
noncomputable def b6016x7 : Block 29 7 6016 := join b6016x6 b6080x6
noncomputable def b5888x8 : Block 29 8 5888 := join b5888x7 b6016x7
noncomputable def b5632x9 : Block 29 9 5632 := join b5632x8 b5888x8
noncomputable def b5120x10 : Block 29 10 5120 := join b5120x9 b5632x9
noncomputable def b4096x11 : Block 29 11 4096 := join b4096x10 b5120x10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b6144x5 : Block 29 5 6144 := by
  refine loadBand CommonBands.ub24576k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b6176x5 : Block 29 5 6176 := by
  refine loadBand CommonBands.ub24704k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b6144x6 : Block 29 6 6144 := join b6144x5 b6176x5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b6208x5 : Block 29 5 6208 := by
  refine loadBand CommonBands.ub24832k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b6240x5 : Block 29 5 6240 := by
  refine loadBand CommonBands.ub24960k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b6208x6 : Block 29 6 6208 := join b6208x5 b6240x5
noncomputable def b6144x7 : Block 29 7 6144 := join b6144x6 b6208x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b6272x5 : Block 29 5 6272 := by
  refine loadBand CommonBands.ub25088k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b6304x5 : Block 29 5 6304 := by
  refine loadBand CommonBands.ub25216k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b6272x6 : Block 29 6 6272 := join b6272x5 b6304x5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b6336x5 : Block 29 5 6336 := by
  refine loadBand CommonBands.ub25344k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b6368x5 : Block 29 5 6368 := by
  refine loadBand CommonBands.ub25472k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b6336x6 : Block 29 6 6336 := join b6336x5 b6368x5
noncomputable def b6272x7 : Block 29 7 6272 := join b6272x6 b6336x6
noncomputable def b6144x8 : Block 29 8 6144 := join b6144x7 b6272x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b6400x5 : Block 29 5 6400 := by
  refine loadBand CommonBands.ub25600k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b6432x5 : Block 29 5 6432 := by
  refine loadBand CommonBands.ub25728k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b6400x6 : Block 29 6 6400 := join b6400x5 b6432x5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b6464x5 : Block 29 5 6464 := by
  refine loadBand CommonBands.ub25856k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b6496x5 : Block 29 5 6496 := by
  refine loadBand CommonBands.ub25984k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b6464x6 : Block 29 6 6464 := join b6464x5 b6496x5
noncomputable def b6400x7 : Block 29 7 6400 := join b6400x6 b6464x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b6528x5 : Block 29 5 6528 := by
  refine loadBand CommonBands.ub26112k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b6560x5 : Block 29 5 6560 := by
  refine loadBand CommonBands.ub26240k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b6528x6 : Block 29 6 6528 := join b6528x5 b6560x5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b6592x5 : Block 29 5 6592 := by
  refine loadBand CommonBands.ub26368k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b6624x5 : Block 29 5 6624 := by
  refine loadBand CommonBands.ub26496k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b6592x6 : Block 29 6 6592 := join b6592x5 b6624x5
noncomputable def b6528x7 : Block 29 7 6528 := join b6528x6 b6592x6
noncomputable def b6400x8 : Block 29 8 6400 := join b6400x7 b6528x7
noncomputable def b6144x9 : Block 29 9 6144 := join b6144x8 b6400x8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b6656x5 : Block 29 5 6656 := by
  refine loadBand CommonBands.ub26624k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b6688x5 : Block 29 5 6688 := by
  refine loadBand CommonBands.ub26752k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b6656x6 : Block 29 6 6656 := join b6656x5 b6688x5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b6720x5 : Block 29 5 6720 := by
  refine loadBand CommonBands.ub26880k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b6752x5 : Block 29 5 6752 := by
  refine loadBand CommonBands.ub27008k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b6720x6 : Block 29 6 6720 := join b6720x5 b6752x5
noncomputable def b6656x7 : Block 29 7 6656 := join b6656x6 b6720x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b6784x5 : Block 29 5 6784 := by
  refine loadBand CommonBands.ub27136k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b6816x5 : Block 29 5 6816 := by
  refine loadBand CommonBands.ub27264k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b6784x6 : Block 29 6 6784 := join b6784x5 b6816x5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b6848x5 : Block 29 5 6848 := by
  refine loadBand CommonBands.ub27392k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b6880x5 : Block 29 5 6880 := by
  refine loadBand CommonBands.ub27520k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b6848x6 : Block 29 6 6848 := join b6848x5 b6880x5
noncomputable def b6784x7 : Block 29 7 6784 := join b6784x6 b6848x6
noncomputable def b6656x8 : Block 29 8 6656 := join b6656x7 b6784x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b6912x5 : Block 29 5 6912 := by
  refine loadBand CommonBands.ub27648k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b6944x5 : Block 29 5 6944 := by
  refine loadBand CommonBands.ub27776k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b6912x6 : Block 29 6 6912 := join b6912x5 b6944x5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b6976x5 : Block 29 5 6976 := by
  refine loadBand CommonBands.ub27904k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b7008x5 : Block 29 5 7008 := by
  refine loadBand CommonBands.ub28032k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b6976x6 : Block 29 6 6976 := join b6976x5 b7008x5
noncomputable def b6912x7 : Block 29 7 6912 := join b6912x6 b6976x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b7040x5 : Block 29 5 7040 := by
  refine loadBand CommonBands.ub28160k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b7072x5 : Block 29 5 7072 := by
  refine loadBand CommonBands.ub28288k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b7040x6 : Block 29 6 7040 := join b7040x5 b7072x5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b7104x5 : Block 29 5 7104 := by
  refine loadBand CommonBands.ub28416k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b7136x5 : Block 29 5 7136 := by
  refine loadBand CommonBands.ub28544k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b7104x6 : Block 29 6 7104 := join b7104x5 b7136x5
noncomputable def b7040x7 : Block 29 7 7040 := join b7040x6 b7104x6
noncomputable def b6912x8 : Block 29 8 6912 := join b6912x7 b7040x7
noncomputable def b6656x9 : Block 29 9 6656 := join b6656x8 b6912x8
noncomputable def b6144x10 : Block 29 10 6144 := join b6144x9 b6656x9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b7168x5 : Block 29 5 7168 := by
  refine loadBand CommonBands.ub28672k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b7200x5 : Block 29 5 7200 := by
  refine loadBand CommonBands.ub28800k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b7168x6 : Block 29 6 7168 := join b7168x5 b7200x5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b7232x5 : Block 29 5 7232 := by
  refine loadBand CommonBands.ub28928k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b7264x5 : Block 29 5 7264 := by
  refine loadBand CommonBands.ub29056k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b7232x6 : Block 29 6 7232 := join b7232x5 b7264x5
noncomputable def b7168x7 : Block 29 7 7168 := join b7168x6 b7232x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b7296x5 : Block 29 5 7296 := by
  refine loadBand CommonBands.ub29184k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b7328x5 : Block 29 5 7328 := by
  refine loadBand CommonBands.ub29312k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b7296x6 : Block 29 6 7296 := join b7296x5 b7328x5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b7360x5 : Block 29 5 7360 := by
  refine loadBand CommonBands.ub29440k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b7392x5 : Block 29 5 7392 := by
  refine loadBand CommonBands.ub29568k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b7360x6 : Block 29 6 7360 := join b7360x5 b7392x5
noncomputable def b7296x7 : Block 29 7 7296 := join b7296x6 b7360x6
noncomputable def b7168x8 : Block 29 8 7168 := join b7168x7 b7296x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b7424x5 : Block 29 5 7424 := by
  refine loadBand CommonBands.ub29696k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b7456x5 : Block 29 5 7456 := by
  refine loadBand CommonBands.ub29824k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b7424x6 : Block 29 6 7424 := join b7424x5 b7456x5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b7488x5 : Block 29 5 7488 := by
  refine loadBand CommonBands.ub29952k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b7520x5 : Block 29 5 7520 := by
  refine loadBand CommonBands.ub30080k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b7488x6 : Block 29 6 7488 := join b7488x5 b7520x5
noncomputable def b7424x7 : Block 29 7 7424 := join b7424x6 b7488x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b7552x5 : Block 29 5 7552 := by
  refine loadBand CommonBands.ub30208k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b7584x5 : Block 29 5 7584 := by
  refine loadBand CommonBands.ub30336k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b7552x6 : Block 29 6 7552 := join b7552x5 b7584x5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b7616x5 : Block 29 5 7616 := by
  refine loadBand CommonBands.ub30464k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b7648x5 : Block 29 5 7648 := by
  refine loadBand CommonBands.ub30592k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b7616x6 : Block 29 6 7616 := join b7616x5 b7648x5
noncomputable def b7552x7 : Block 29 7 7552 := join b7552x6 b7616x6
noncomputable def b7424x8 : Block 29 8 7424 := join b7424x7 b7552x7
noncomputable def b7168x9 : Block 29 9 7168 := join b7168x8 b7424x8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b7680x5 : Block 29 5 7680 := by
  refine loadBand CommonBands.ub30720k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b7712x5 : Block 29 5 7712 := by
  refine loadBand CommonBands.ub30848k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b7680x6 : Block 29 6 7680 := join b7680x5 b7712x5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b7744x5 : Block 29 5 7744 := by
  refine loadBand CommonBands.ub30976k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b7776x5 : Block 29 5 7776 := by
  refine loadBand CommonBands.ub31104k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b7744x6 : Block 29 6 7744 := join b7744x5 b7776x5
noncomputable def b7680x7 : Block 29 7 7680 := join b7680x6 b7744x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b7808x5 : Block 29 5 7808 := by
  refine loadBand CommonBands.ub31232k7 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b7840x4 : Block 29 4 7840 := by
  refine loadBand CommonBands.ub31360k6 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b7856x4 : Block 29 4 7856 := by
  refine loadBand CommonBands.ub31424k6 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b7840x5 : Block 29 5 7840 := join b7840x4 b7856x4
noncomputable def b7808x6 : Block 29 6 7808 := join b7808x5 b7840x5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b7872x4 : Block 29 4 7872 := by
  refine loadBand CommonBands.ub31488k6 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b7888x4 : Block 29 4 7888 := by
  refine loadBand CommonBands.ub31552k6 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b7872x5 : Block 29 5 7872 := join b7872x4 b7888x4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b7904x4 : Block 29 4 7904 := by
  refine loadBand CommonBands.ub31616k6 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b7920x4 : Block 29 4 7920 := by
  refine loadBand CommonBands.ub31680k6 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b7904x5 : Block 29 5 7904 := join b7904x4 b7920x4
noncomputable def b7872x6 : Block 29 6 7872 := join b7872x5 b7904x5
noncomputable def b7808x7 : Block 29 7 7808 := join b7808x6 b7872x6
noncomputable def b7680x8 : Block 29 8 7680 := join b7680x7 b7808x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b7936x4 : Block 29 4 7936 := by
  refine loadBand CommonBands.ub31744k6 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b7952x4 : Block 29 4 7952 := by
  refine loadBand CommonBands.ub31808k6 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b7936x5 : Block 29 5 7936 := join b7936x4 b7952x4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b7968x4 : Block 29 4 7968 := by
  refine loadBand CommonBands.ub31872k6 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b7984x4 : Block 29 4 7984 := by
  refine loadBand CommonBands.ub31936k6 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b7968x5 : Block 29 5 7968 := join b7968x4 b7984x4
noncomputable def b7936x6 : Block 29 6 7936 := join b7936x5 b7968x5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b8000x4 : Block 29 4 8000 := by
  refine loadBand CommonBands.ub32000k6 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b8016x4 : Block 29 4 8016 := by
  refine loadBand CommonBands.ub32064k6 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b8000x5 : Block 29 5 8000 := join b8000x4 b8016x4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b8032x4 : Block 29 4 8032 := by
  refine loadBand CommonBands.ub32128k6 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b8048x4 : Block 29 4 8048 := by
  refine loadBand CommonBands.ub32192k6 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b8032x5 : Block 29 5 8032 := join b8032x4 b8048x4
noncomputable def b8000x6 : Block 29 6 8000 := join b8000x5 b8032x5
noncomputable def b7936x7 : Block 29 7 7936 := join b7936x6 b8000x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b8064x4 : Block 29 4 8064 := by
  refine loadBand CommonBands.ub32256k6 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b8080x4 : Block 29 4 8080 := by
  refine loadBand CommonBands.ub32320k6 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b8064x5 : Block 29 5 8064 := join b8064x4 b8080x4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b8096x4 : Block 29 4 8096 := by
  refine loadBand CommonBands.ub32384k6 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b8112x4 : Block 29 4 8112 := by
  refine loadBand CommonBands.ub32448k6 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b8096x5 : Block 29 5 8096 := join b8096x4 b8112x4
noncomputable def b8064x6 : Block 29 6 8064 := join b8064x5 b8096x5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b8128x4 : Block 29 4 8128 := by
  refine loadBand CommonBands.ub32512k6 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b8144x4 : Block 29 4 8144 := by
  refine loadBand CommonBands.ub32576k6 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b8128x5 : Block 29 5 8128 := join b8128x4 b8144x4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b8160x4 : Block 29 4 8160 := by
  refine loadBand CommonBands.ub32640k6 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b8176x4 : Block 29 4 8176 := by
  refine loadBand CommonBands.ub32704k6 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b8160x5 : Block 29 5 8160 := join b8160x4 b8176x4
noncomputable def b8128x6 : Block 29 6 8128 := join b8128x5 b8160x5
noncomputable def b8064x7 : Block 29 7 8064 := join b8064x6 b8128x6
noncomputable def b7936x8 : Block 29 8 7936 := join b7936x7 b8064x7
noncomputable def b7680x9 : Block 29 9 7680 := join b7680x8 b7936x8
noncomputable def b7168x10 : Block 29 10 7168 := join b7168x9 b7680x9
noncomputable def b6144x11 : Block 29 11 6144 := join b6144x10 b7168x10
noncomputable def b4096x12 : Block 29 12 4096 := join b4096x11 b6144x11
noncomputable def b0x13 : Block 29 13 0 := join b0x12 b4096x12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b8192x3 : Block 29 3 8192 := by
  refine loadBand CommonBands.ub32768k5 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b8200x3 : Block 29 3 8200 := by
  refine loadBand CommonBands.ub32800k5 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b8192x4 : Block 29 4 8192 := join b8192x3 b8200x3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b8208x3 : Block 29 3 8208 := by
  refine loadBand CommonBands.ub32832k5 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b8216x3 : Block 29 3 8216 := by
  refine loadBand CommonBands.ub32864k5 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b8208x4 : Block 29 4 8208 := join b8208x3 b8216x3
noncomputable def b8192x5 : Block 29 5 8192 := join b8192x4 b8208x4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b8224x3 : Block 29 3 8224 := by
  refine loadBand CommonBands.ub32896k5 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b8232x3 : Block 29 3 8232 := by
  refine loadBand CommonBands.ub32928k5 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b8224x4 : Block 29 4 8224 := join b8224x3 b8232x3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b8240x3 : Block 29 3 8240 := by
  refine loadBand CommonBands.ub32960k5 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b8248x3 : Block 29 3 8248 := by
  refine loadBand CommonBands.ub32992k5 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b8240x4 : Block 29 4 8240 := join b8240x3 b8248x3
noncomputable def b8224x5 : Block 29 5 8224 := join b8224x4 b8240x4
noncomputable def b8192x6 : Block 29 6 8192 := join b8192x5 b8224x5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b8256x3 : Block 29 3 8256 := by
  refine loadBand CommonBands.ub33024k5 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b8264x3 : Block 29 3 8264 := by
  refine loadBand CommonBands.ub33056k5 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b8256x4 : Block 29 4 8256 := join b8256x3 b8264x3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b8272x3 : Block 29 3 8272 := by
  refine loadBand CommonBands.ub33088k5 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b8280x3 : Block 29 3 8280 := by
  refine loadBand CommonBands.ub33120k5 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b8272x4 : Block 29 4 8272 := join b8272x3 b8280x3
noncomputable def b8256x5 : Block 29 5 8256 := join b8256x4 b8272x4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b8288x3 : Block 29 3 8288 := by
  refine loadBand CommonBands.ub33152k5 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b8296x3 : Block 29 3 8296 := by
  refine loadBand CommonBands.ub33184k5 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b8288x4 : Block 29 4 8288 := join b8288x3 b8296x3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b8304x3 : Block 29 3 8304 := by
  refine loadBand CommonBands.ub33216k5 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b8312x3 : Block 29 3 8312 := by
  refine loadBand CommonBands.ub33248k5 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b8304x4 : Block 29 4 8304 := join b8304x3 b8312x3
noncomputable def b8288x5 : Block 29 5 8288 := join b8288x4 b8304x4
noncomputable def b8256x6 : Block 29 6 8256 := join b8256x5 b8288x5
noncomputable def b8192x7 : Block 29 7 8192 := join b8192x6 b8256x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b8320x3 : Block 29 3 8320 := by
  refine loadBand CommonBands.ub33280k5 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b8328x3 : Block 29 3 8328 := by
  refine loadBand CommonBands.ub33312k5 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b8320x4 : Block 29 4 8320 := join b8320x3 b8328x3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b8336x3 : Block 29 3 8336 := by
  refine loadBand CommonBands.ub33344k5 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b8344x3 : Block 29 3 8344 := by
  refine loadBand CommonBands.ub33376k5 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b8336x4 : Block 29 4 8336 := join b8336x3 b8344x3
noncomputable def b8320x5 : Block 29 5 8320 := join b8320x4 b8336x4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b8352x3 : Block 29 3 8352 := by
  refine loadBand CommonBands.ub33408k5 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b8360x3 : Block 29 3 8360 := by
  refine loadBand CommonBands.ub33440k5 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b8352x4 : Block 29 4 8352 := join b8352x3 b8360x3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b8368x3 : Block 29 3 8368 := by
  refine loadBand CommonBands.ub33472k5 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b8376x3 : Block 29 3 8376 := by
  refine loadBand CommonBands.ub33504k5 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b8368x4 : Block 29 4 8368 := join b8368x3 b8376x3
noncomputable def b8352x5 : Block 29 5 8352 := join b8352x4 b8368x4
noncomputable def b8320x6 : Block 29 6 8320 := join b8320x5 b8352x5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b8384x3 : Block 29 3 8384 := by
  refine loadBand CommonBands.ub33536k5 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b8392x3 : Block 29 3 8392 := by
  refine loadBand CommonBands.ub33568k5 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b8384x4 : Block 29 4 8384 := join b8384x3 b8392x3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b8400x3 : Block 29 3 8400 := by
  refine loadBand CommonBands.ub33600k5 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b8408x3 : Block 29 3 8408 := by
  refine loadBand CommonBands.ub33632k5 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b8400x4 : Block 29 4 8400 := join b8400x3 b8408x3
noncomputable def b8384x5 : Block 29 5 8384 := join b8384x4 b8400x4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b8416x3 : Block 29 3 8416 := by
  refine loadBand CommonBands.ub33664k5 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b8424x3 : Block 29 3 8424 := by
  refine loadBand CommonBands.ub33696k5 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b8416x4 : Block 29 4 8416 := join b8416x3 b8424x3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b8432x3 : Block 29 3 8432 := by
  refine loadBand CommonBands.ub33728k5 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b8440x3 : Block 29 3 8440 := by
  refine loadBand CommonBands.ub33760k5 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b8432x4 : Block 29 4 8432 := join b8432x3 b8440x3
noncomputable def b8416x5 : Block 29 5 8416 := join b8416x4 b8432x4
noncomputable def b8384x6 : Block 29 6 8384 := join b8384x5 b8416x5
noncomputable def b8320x7 : Block 29 7 8320 := join b8320x6 b8384x6
noncomputable def b8192x8 : Block 29 8 8192 := join b8192x7 b8320x7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b8448x3 : Block 29 3 8448 := by
  refine loadBand CommonBands.ub33792k5 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b8456x3 : Block 29 3 8456 := by
  refine loadBand CommonBands.ub33824k5 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b8448x4 : Block 29 4 8448 := join b8448x3 b8456x3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b8464x3 : Block 29 3 8464 := by
  refine loadBand CommonBands.ub33856k5 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b8472x3 : Block 29 3 8472 := by
  refine loadBand CommonBands.ub33888k5 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b8464x4 : Block 29 4 8464 := join b8464x3 b8472x3
noncomputable def b8448x5 : Block 29 5 8448 := join b8448x4 b8464x4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b8480x3 : Block 29 3 8480 := by
  refine loadBand CommonBands.ub33920k5 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b8488x3 : Block 29 3 8488 := by
  refine loadBand CommonBands.ub33952k5 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b8480x4 : Block 29 4 8480 := join b8480x3 b8488x3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b8496x3 : Block 29 3 8496 := by
  refine loadBand CommonBands.ub33984k5 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b8504x3 : Block 29 3 8504 := by
  refine loadBand CommonBands.ub34016k5 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b8496x4 : Block 29 4 8496 := join b8496x3 b8504x3
noncomputable def b8480x5 : Block 29 5 8480 := join b8480x4 b8496x4
noncomputable def b8448x6 : Block 29 6 8448 := join b8448x5 b8480x5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b8512x3 : Block 29 3 8512 := by
  refine loadBand CommonBands.ub34048k5 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b8520x3 : Block 29 3 8520 := by
  refine loadBand CommonBands.ub34080k5 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b8512x4 : Block 29 4 8512 := join b8512x3 b8520x3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b8528x3 : Block 29 3 8528 := by
  refine loadBand CommonBands.ub34112k5 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b8536x3 : Block 29 3 8536 := by
  refine loadBand CommonBands.ub34144k5 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b8528x4 : Block 29 4 8528 := join b8528x3 b8536x3
noncomputable def b8512x5 : Block 29 5 8512 := join b8512x4 b8528x4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b8544x3 : Block 29 3 8544 := by
  refine loadBand CommonBands.ub34176k5 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b8552x2 : Block 29 2 8552 := by
  refine loadBand CommonBands.ub34208k4 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b8556x2 : Block 29 2 8556 := by
  refine loadBand CommonBands.ub34224k4 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b8552x3 : Block 29 3 8552 := join b8552x2 b8556x2
noncomputable def b8544x4 : Block 29 4 8544 := join b8544x3 b8552x3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b8560x2 : Block 29 2 8560 := by
  refine loadBand CommonBands.ub34240k4 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b8564x2 : Block 29 2 8564 := by
  refine loadBand CommonBands.ub34256k4 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b8560x3 : Block 29 3 8560 := join b8560x2 b8564x2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b8568x2 : Block 29 2 8568 := by
  refine loadBand CommonBands.ub34272k4 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b8572x2 : Block 29 2 8572 := by
  refine loadBand CommonBands.ub34288k4 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b8568x3 : Block 29 3 8568 := join b8568x2 b8572x2
noncomputable def b8560x4 : Block 29 4 8560 := join b8560x3 b8568x3
noncomputable def b8544x5 : Block 29 5 8544 := join b8544x4 b8560x4
noncomputable def b8512x6 : Block 29 6 8512 := join b8512x5 b8544x5
noncomputable def b8448x7 : Block 29 7 8448 := join b8448x6 b8512x6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b8576x2 : Block 29 2 8576 := by
  refine loadBand CommonBands.ub34304k4 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b8580x2 : Block 29 2 8580 := by
  refine loadBand CommonBands.ub34320k4 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b8576x3 : Block 29 3 8576 := join b8576x2 b8580x2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b8584x2 : Block 29 2 8584 := by
  refine loadBand CommonBands.ub34336k4 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b8588x2 : Block 29 2 8588 := by
  refine loadBand CommonBands.ub34352k4 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b8584x3 : Block 29 3 8584 := join b8584x2 b8588x2
noncomputable def b8576x4 : Block 29 4 8576 := join b8576x3 b8584x3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b8592x2 : Block 29 2 8592 := by
  refine loadBand CommonBands.ub34368k4 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b8596x2 : Block 29 2 8596 := by
  refine loadBand CommonBands.ub34384k4 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b8592x3 : Block 29 3 8592 := join b8592x2 b8596x2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b8600x2 : Block 29 2 8600 := by
  refine loadBand CommonBands.ub34400k4 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b8604x2 : Block 29 2 8604 := by
  refine loadBand CommonBands.ub34416k4 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b8600x3 : Block 29 3 8600 := join b8600x2 b8604x2
noncomputable def b8592x4 : Block 29 4 8592 := join b8592x3 b8600x3
noncomputable def b8576x5 : Block 29 5 8576 := join b8576x4 b8592x4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b8608x2 : Block 29 2 8608 := by
  refine loadBand CommonBands.ub34432k4 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b8612x2 : Block 29 2 8612 := by
  refine loadBand CommonBands.ub34448k4 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b8608x3 : Block 29 3 8608 := join b8608x2 b8612x2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b8616x2 : Block 29 2 8616 := by
  refine loadBand CommonBands.ub34464k4 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b8620x2 : Block 29 2 8620 := by
  refine loadBand CommonBands.ub34480k4 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b8616x3 : Block 29 3 8616 := join b8616x2 b8620x2
noncomputable def b8608x4 : Block 29 4 8608 := join b8608x3 b8616x3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b8624x2 : Block 29 2 8624 := by
  refine loadBand CommonBands.ub34496k4 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b8628x2 : Block 29 2 8628 := by
  refine loadBand CommonBands.ub34512k4 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b8624x3 : Block 29 3 8624 := join b8624x2 b8628x2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b8632x2 : Block 29 2 8632 := by
  refine loadBand CommonBands.ub34528k4 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b8636x2 : Block 29 2 8636 := by
  refine loadBand CommonBands.ub34544k4 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b8632x3 : Block 29 3 8632 := join b8632x2 b8636x2
noncomputable def b8624x4 : Block 29 4 8624 := join b8624x3 b8632x3
noncomputable def b8608x5 : Block 29 5 8608 := join b8608x4 b8624x4
noncomputable def b8576x6 : Block 29 6 8576 := join b8576x5 b8608x5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b8640x2 : Block 29 2 8640 := by
  refine loadBand CommonBands.ub34560k4 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b8644x2 : Block 29 2 8644 := by
  refine loadBand CommonBands.ub34576k4 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b8640x3 : Block 29 3 8640 := join b8640x2 b8644x2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b8648x2 : Block 29 2 8648 := by
  refine loadBand CommonBands.ub34592k4 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b8652x2 : Block 29 2 8652 := by
  refine loadBand CommonBands.ub34608k4 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b8648x3 : Block 29 3 8648 := join b8648x2 b8652x2
noncomputable def b8640x4 : Block 29 4 8640 := join b8640x3 b8648x3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b8656x2 : Block 29 2 8656 := by
  refine loadBand CommonBands.ub34624k4 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b8660x2 : Block 29 2 8660 := by
  refine loadBand CommonBands.ub34640k4 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b8656x3 : Block 29 3 8656 := join b8656x2 b8660x2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b8664x2 : Block 29 2 8664 := by
  refine loadBand CommonBands.ub34656k4 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b8668x2 : Block 29 2 8668 := by
  refine loadBand CommonBands.ub34672k4 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b8664x3 : Block 29 3 8664 := join b8664x2 b8668x2
noncomputable def b8656x4 : Block 29 4 8656 := join b8656x3 b8664x3
noncomputable def b8640x5 : Block 29 5 8640 := join b8640x4 b8656x4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b8672x2 : Block 29 2 8672 := by
  refine loadBand CommonBands.ub34688k4 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b8676x2 : Block 29 2 8676 := by
  refine loadBand CommonBands.ub34704k4 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b8672x3 : Block 29 3 8672 := join b8672x2 b8676x2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b8680x2 : Block 29 2 8680 := by
  refine loadBand CommonBands.ub34720k4 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b8684x0 : Block 29 0 8684 := by
  refine loadBand CommonBands.ub34736k2 (by decide +kernel) ?_
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

noncomputable def b8685x0 : Block 29 0 8685 := PrimeHist.empty (by decide)
noncomputable def b8684x1 : Block 29 1 8684 := join b8684x0 b8685x0
noncomputable def b8686x1 : Block 29 1 8686 := PrimeHist.empty (by decide)
noncomputable def b8684x2 : Block 29 2 8684 := join b8684x1 b8686x1
noncomputable def b8680x3 : Block 29 3 8680 := join b8680x2 b8684x2
noncomputable def b8672x4 : Block 29 4 8672 := join b8672x3 b8680x3
noncomputable def b8688x4 : Block 29 4 8688 := PrimeHist.empty (by decide)
noncomputable def b8672x5 : Block 29 5 8672 := join b8672x4 b8688x4
noncomputable def b8640x6 : Block 29 6 8640 := join b8640x5 b8672x5
noncomputable def b8576x7 : Block 29 7 8576 := join b8576x6 b8640x6
noncomputable def b8448x8 : Block 29 8 8448 := join b8448x7 b8576x7
noncomputable def b8192x9 : Block 29 9 8192 := join b8192x8 b8448x8
noncomputable def b8704x9 : Block 29 9 8704 := PrimeHist.empty (by decide)
noncomputable def b8192x10 : Block 29 10 8192 := join b8192x9 b8704x9
noncomputable def b9216x10 : Block 29 10 9216 := PrimeHist.empty (by decide)
noncomputable def b8192x11 : Block 29 11 8192 := join b8192x10 b9216x10
noncomputable def b10240x11 : Block 29 11 10240 := PrimeHist.empty (by decide)
noncomputable def b8192x12 : Block 29 12 8192 := join b8192x11 b10240x11
noncomputable def b12288x12 : Block 29 12 12288 := PrimeHist.empty (by decide)
noncomputable def b8192x13 : Block 29 13 8192 := join b8192x12 b12288x12
noncomputable def b0x14 : Block 29 14 0 := join b0x13 b8192x13

noncomputable def root : Block 29 14 0 := b0x14
noncomputable def b0x15 : Block 29 15 0 := join root (PrimeHist.empty (by decide))

end AP3361.Q29Hist
