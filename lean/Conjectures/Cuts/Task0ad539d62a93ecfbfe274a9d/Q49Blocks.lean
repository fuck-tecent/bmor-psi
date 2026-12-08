import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Cyclic
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.HistogramTools
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Seventh
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.SlabData

namespace PrimePowerAP.Q49Hist
open SharedBand

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb0x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub0k7)) := by
  refine SingleGap.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub0k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b0x5 : HistBank.Block 49 5 0 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub0k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 0+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 0 i) vb0x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb32x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub128k7)) := by
  refine SingleGap.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub128k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b32x5 : HistBank.Block 49 5 32 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub128k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 128+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 32 i) vb32x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb64x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub256k7)) := by
  refine SingleGap.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub256k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b64x5 : HistBank.Block 49 5 64 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub256k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 256+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 64 i) vb64x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb96x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub384k7)) := by
  refine SingleGap.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub384k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b96x5 : HistBank.Block 49 5 96 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub384k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 384+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 96 i) vb96x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb128x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub512k7)) := by
  refine SingleGap.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub512k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b128x5 : HistBank.Block 49 5 128 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub512k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 512+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 128 i) vb128x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb160x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub640k7)) := by
  refine SingleGap.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub640k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b160x5 : HistBank.Block 49 5 160 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub640k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 640+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 160 i) vb160x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb192x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub768k7)) := by
  refine SingleGap.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub768k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b192x5 : HistBank.Block 49 5 192 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub768k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 768+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 192 i) vb192x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb224x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub896k7)) := by
  refine SingleGap.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub896k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b224x5 : HistBank.Block 49 5 224 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub896k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 896+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 224 i) vb224x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb256x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub1024k7)) := by
  refine SingleGap.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub1024k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b256x5 : HistBank.Block 49 5 256 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub1024k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 1024+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 256 i) vb256x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb288x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub1152k7)) := by
  refine SingleGap.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub1152k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b288x5 : HistBank.Block 49 5 288 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub1152k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 1152+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 288 i) vb288x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb320x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub1280k7)) := by
  refine SingleGap.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub1280k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b320x5 : HistBank.Block 49 5 320 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub1280k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 1280+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 320 i) vb320x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb352x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub1408k7)) := by
  refine SingleGap.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub1408k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b352x5 : HistBank.Block 49 5 352 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub1408k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 1408+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 352 i) vb352x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb384x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub1536k7)) := by
  refine SingleGap.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub1536k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b384x5 : HistBank.Block 49 5 384 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub1536k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 1536+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 384 i) vb384x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb416x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub1664k7)) := by
  refine SingleGap.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub1664k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b416x5 : HistBank.Block 49 5 416 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub1664k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 1664+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 416 i) vb416x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb448x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub1792k7)) := by
  refine SingleGap.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub1792k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b448x5 : HistBank.Block 49 5 448 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub1792k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 1792+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 448 i) vb448x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb480x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub1920k7)) := by
  refine SingleGap.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub1920k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b480x5 : HistBank.Block 49 5 480 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub1920k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 1920+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 480 i) vb480x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb512x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub2048k7)) := by
  refine SingleGap.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub2048k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b512x5 : HistBank.Block 49 5 512 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub2048k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 2048+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 512 i) vb512x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb544x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub2176k7)) := by
  refine SingleGap.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub2176k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b544x5 : HistBank.Block 49 5 544 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub2176k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 2176+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 544 i) vb544x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb576x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub2304k7)) := by
  refine SingleGap.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub2304k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b576x5 : HistBank.Block 49 5 576 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub2304k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 2304+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 576 i) vb576x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb608x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub2432k7)) := by
  refine SingleGap.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub2432k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b608x5 : HistBank.Block 49 5 608 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub2432k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 2432+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 608 i) vb608x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb640x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub2560k7)) := by
  refine SingleGap.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub2560k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b640x5 : HistBank.Block 49 5 640 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub2560k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 2560+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 640 i) vb640x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb672x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub2688k7)) := by
  refine SingleGap.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub2688k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b672x5 : HistBank.Block 49 5 672 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub2688k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 2688+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 672 i) vb672x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb704x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub2816k7)) := by
  refine SingleGap.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub2816k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b704x5 : HistBank.Block 49 5 704 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub2816k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 2816+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 704 i) vb704x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb736x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub2944k7)) := by
  refine SingleGap.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub2944k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b736x5 : HistBank.Block 49 5 736 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub2944k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 2944+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 736 i) vb736x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb768x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub3072k7)) := by
  refine SingleGap.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub3072k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b768x5 : HistBank.Block 49 5 768 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub3072k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 3072+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 768 i) vb768x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb800x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub3200k7)) := by
  refine SingleGap.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub3200k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b800x5 : HistBank.Block 49 5 800 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub3200k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 3200+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 800 i) vb800x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb832x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub3328k7)) := by
  refine SingleGap.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub3328k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b832x5 : HistBank.Block 49 5 832 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub3328k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 3328+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 832 i) vb832x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb864x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub3456k7)) := by
  refine SingleGap.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub3456k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b864x5 : HistBank.Block 49 5 864 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub3456k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 3456+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 864 i) vb864x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb896x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub3584k7)) := by
  refine SingleGap.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub3584k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b896x5 : HistBank.Block 49 5 896 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub3584k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 3584+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 896 i) vb896x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb928x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub3712k7)) := by
  refine SingleGap.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub3712k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b928x5 : HistBank.Block 49 5 928 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub3712k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 3712+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 928 i) vb928x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb960x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub3840k7)) := by
  refine SingleGap.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub3840k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b960x5 : HistBank.Block 49 5 960 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub3840k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 3840+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 960 i) vb960x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb992x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub3968k7)) := by
  refine SingleGap.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub3968k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b992x5 : HistBank.Block 49 5 992 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub3968k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 3968+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 992 i) vb992x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb1024x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub4096k7)) := by
  refine SingleGap.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub4096k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b1024x5 : HistBank.Block 49 5 1024 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub4096k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 4096+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 1024 i) vb1024x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb1056x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub4224k7)) := by
  refine SingleGap.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub4224k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b1056x5 : HistBank.Block 49 5 1056 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub4224k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 4224+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 1056 i) vb1056x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb1088x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub4352k7)) := by
  refine SingleGap.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub4352k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b1088x5 : HistBank.Block 49 5 1088 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub4352k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 4352+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 1088 i) vb1088x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb1120x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub4480k7)) := by
  refine SingleGap.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub4480k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b1120x5 : HistBank.Block 49 5 1120 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub4480k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 4480+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 1120 i) vb1120x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb1152x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub4608k7)) := by
  refine SingleGap.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub4608k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b1152x5 : HistBank.Block 49 5 1152 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub4608k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 4608+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 1152 i) vb1152x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb1184x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub4736k7)) := by
  refine SingleGap.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub4736k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b1184x5 : HistBank.Block 49 5 1184 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub4736k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 4736+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 1184 i) vb1184x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb1216x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub4864k7)) := by
  refine SingleGap.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub4864k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b1216x5 : HistBank.Block 49 5 1216 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub4864k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 4864+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 1216 i) vb1216x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb1248x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub4992k7)) := by
  refine SingleGap.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub4992k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b1248x5 : HistBank.Block 49 5 1248 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub4992k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 4992+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 1248 i) vb1248x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb1280x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub5120k7)) := by
  refine SingleGap.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub5120k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b1280x5 : HistBank.Block 49 5 1280 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub5120k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 5120+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 1280 i) vb1280x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb1312x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub5248k7)) := by
  refine SingleGap.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub5248k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b1312x5 : HistBank.Block 49 5 1312 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub5248k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 5248+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 1312 i) vb1312x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb1344x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub5376k7)) := by
  refine SingleGap.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub5376k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b1344x5 : HistBank.Block 49 5 1344 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub5376k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 5376+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 1344 i) vb1344x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb1376x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub5504k7)) := by
  refine SingleGap.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub5504k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b1376x5 : HistBank.Block 49 5 1376 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub5504k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 5504+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 1376 i) vb1376x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb1408x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub5632k7)) := by
  refine SingleGap.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub5632k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b1408x5 : HistBank.Block 49 5 1408 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub5632k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 5632+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 1408 i) vb1408x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb1440x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub5760k7)) := by
  refine SingleGap.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub5760k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b1440x5 : HistBank.Block 49 5 1440 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub5760k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 5760+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 1440 i) vb1440x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb1472x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub5888k7)) := by
  refine SingleGap.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub5888k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b1472x5 : HistBank.Block 49 5 1472 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub5888k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 5888+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 1472 i) vb1472x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb1504x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub6016k7)) := by
  refine SingleGap.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub6016k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b1504x5 : HistBank.Block 49 5 1504 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub6016k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 6016+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 1504 i) vb1504x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb1536x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub6144k7)) := by
  refine SingleGap.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub6144k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b1536x5 : HistBank.Block 49 5 1536 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub6144k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 6144+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 1536 i) vb1536x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb1568x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub6272k7)) := by
  refine SingleGap.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub6272k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b1568x5 : HistBank.Block 49 5 1568 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub6272k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 6272+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 1568 i) vb1568x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb1600x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub6400k7)) := by
  refine SingleGap.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub6400k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b1600x5 : HistBank.Block 49 5 1600 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub6400k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 6400+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 1600 i) vb1600x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb1632x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub6528k7)) := by
  refine SingleGap.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub6528k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b1632x5 : HistBank.Block 49 5 1632 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub6528k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 6528+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 1632 i) vb1632x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb1664x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub6656k7)) := by
  refine SingleGap.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub6656k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b1664x5 : HistBank.Block 49 5 1664 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub6656k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 6656+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 1664 i) vb1664x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb1696x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub6784k7)) := by
  refine SingleGap.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub6784k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b1696x5 : HistBank.Block 49 5 1696 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub6784k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 6784+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 1696 i) vb1696x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb1728x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub6912k7)) := by
  refine SingleGap.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub6912k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b1728x5 : HistBank.Block 49 5 1728 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub6912k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 6912+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 1728 i) vb1728x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb1760x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub7040k7)) := by
  refine SingleGap.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub7040k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b1760x5 : HistBank.Block 49 5 1760 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub7040k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 7040+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 1760 i) vb1760x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb1792x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub7168k7)) := by
  refine SingleGap.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub7168k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b1792x5 : HistBank.Block 49 5 1792 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub7168k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 7168+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 1792 i) vb1792x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb1824x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub7296k7)) := by
  refine SingleGap.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub7296k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b1824x5 : HistBank.Block 49 5 1824 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub7296k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 7296+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 1824 i) vb1824x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb1856x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub7424k7)) := by
  refine SingleGap.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub7424k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b1856x5 : HistBank.Block 49 5 1856 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub7424k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 7424+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 1856 i) vb1856x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb1888x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub7552k7)) := by
  refine SingleGap.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub7552k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b1888x5 : HistBank.Block 49 5 1888 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub7552k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 7552+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 1888 i) vb1888x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb1920x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub7680k7)) := by
  refine SingleGap.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub7680k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b1920x5 : HistBank.Block 49 5 1920 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub7680k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 7680+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 1920 i) vb1920x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb1952x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub7808k7)) := by
  refine SingleGap.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub7808k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b1952x5 : HistBank.Block 49 5 1952 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub7808k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 7808+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 1952 i) vb1952x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb1984x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub7936k7)) := by
  refine SingleGap.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub7936k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b1984x5 : HistBank.Block 49 5 1984 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub7936k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 7936+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 1984 i) vb1984x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb2016x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub8064k7)) := by
  refine SingleGap.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub8064k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b2016x5 : HistBank.Block 49 5 2016 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub8064k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 8064+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 2016 i) vb2016x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb2048x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub8192k7)) := by
  refine SingleGap.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub8192k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b2048x5 : HistBank.Block 49 5 2048 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub8192k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 8192+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 2048 i) vb2048x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb2080x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub8320k7)) := by
  refine SingleGap.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub8320k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b2080x5 : HistBank.Block 49 5 2080 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub8320k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 8320+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 2080 i) vb2080x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb2112x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub8448k7)) := by
  refine SingleGap.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub8448k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b2112x5 : HistBank.Block 49 5 2112 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub8448k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 8448+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 2112 i) vb2112x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb2144x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub8576k7)) := by
  refine SingleGap.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub8576k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b2144x5 : HistBank.Block 49 5 2144 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub8576k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 8576+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 2144 i) vb2144x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb2176x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub8704k7)) := by
  refine SingleGap.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub8704k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b2176x5 : HistBank.Block 49 5 2176 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub8704k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 8704+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 2176 i) vb2176x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb2208x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub8832k7)) := by
  refine SingleGap.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub8832k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b2208x5 : HistBank.Block 49 5 2208 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub8832k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 8832+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 2208 i) vb2208x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb2240x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub8960k7)) := by
  refine SingleGap.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub8960k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b2240x5 : HistBank.Block 49 5 2240 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub8960k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 8960+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 2240 i) vb2240x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb2272x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub9088k7)) := by
  refine SingleGap.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub9088k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b2272x5 : HistBank.Block 49 5 2272 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub9088k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 9088+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 2272 i) vb2272x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb2304x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub9216k7)) := by
  refine SingleGap.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub9216k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b2304x5 : HistBank.Block 49 5 2304 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub9216k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 9216+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 2304 i) vb2304x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb2336x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub9344k7)) := by
  refine SingleGap.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub9344k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b2336x5 : HistBank.Block 49 5 2336 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub9344k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 9344+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 2336 i) vb2336x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb2368x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub9472k7)) := by
  refine SingleGap.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub9472k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b2368x5 : HistBank.Block 49 5 2368 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub9472k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 9472+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 2368 i) vb2368x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb2400x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub9600k7)) := by
  refine SingleGap.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub9600k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b2400x5 : HistBank.Block 49 5 2400 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub9600k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 9600+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 2400 i) vb2400x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb2432x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub9728k7)) := by
  refine SingleGap.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub9728k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b2432x5 : HistBank.Block 49 5 2432 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub9728k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 9728+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 2432 i) vb2432x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb2464x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub9856k7)) := by
  refine SingleGap.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub9856k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b2464x5 : HistBank.Block 49 5 2464 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub9856k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 9856+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 2464 i) vb2464x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb2496x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub9984k7)) := by
  refine SingleGap.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub9984k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b2496x5 : HistBank.Block 49 5 2496 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub9984k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 9984+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 2496 i) vb2496x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb2528x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub10112k7)) := by
  refine SingleGap.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub10112k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b2528x5 : HistBank.Block 49 5 2528 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub10112k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 10112+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 2528 i) vb2528x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb2560x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub10240k7)) := by
  refine SingleGap.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub10240k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b2560x5 : HistBank.Block 49 5 2560 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub10240k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 10240+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 2560 i) vb2560x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb2592x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub10368k7)) := by
  refine SingleGap.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub10368k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b2592x5 : HistBank.Block 49 5 2592 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub10368k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 10368+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 2592 i) vb2592x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb2624x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub10496k7)) := by
  refine SingleGap.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub10496k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b2624x5 : HistBank.Block 49 5 2624 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub10496k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 10496+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 2624 i) vb2624x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb2656x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub10624k7)) := by
  refine SingleGap.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub10624k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b2656x5 : HistBank.Block 49 5 2656 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub10624k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 10624+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 2656 i) vb2656x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb2688x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub10752k7)) := by
  refine SingleGap.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub10752k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b2688x5 : HistBank.Block 49 5 2688 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub10752k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 10752+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 2688 i) vb2688x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb2720x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub10880k7)) := by
  refine SingleGap.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub10880k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b2720x5 : HistBank.Block 49 5 2720 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub10880k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 10880+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 2720 i) vb2720x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb2752x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub11008k7)) := by
  refine SingleGap.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub11008k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b2752x5 : HistBank.Block 49 5 2752 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub11008k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 11008+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 2752 i) vb2752x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb2784x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub11136k7)) := by
  refine SingleGap.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub11136k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b2784x5 : HistBank.Block 49 5 2784 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub11136k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 11136+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 2784 i) vb2784x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb2816x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub11264k7)) := by
  refine SingleGap.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub11264k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b2816x5 : HistBank.Block 49 5 2816 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub11264k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 11264+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 2816 i) vb2816x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb2848x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub11392k7)) := by
  refine SingleGap.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub11392k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b2848x5 : HistBank.Block 49 5 2848 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub11392k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 11392+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 2848 i) vb2848x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb2880x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub11520k7)) := by
  refine SingleGap.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub11520k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b2880x5 : HistBank.Block 49 5 2880 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub11520k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 11520+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 2880 i) vb2880x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb2912x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub11648k7)) := by
  refine SingleGap.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub11648k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b2912x5 : HistBank.Block 49 5 2912 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub11648k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 11648+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 2912 i) vb2912x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb2944x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub11776k7)) := by
  refine SingleGap.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub11776k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b2944x5 : HistBank.Block 49 5 2944 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub11776k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 11776+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 2944 i) vb2944x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb2976x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub11904k7)) := by
  refine SingleGap.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub11904k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b2976x5 : HistBank.Block 49 5 2976 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub11904k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 11904+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 2976 i) vb2976x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb3008x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub12032k7)) := by
  refine SingleGap.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub12032k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b3008x5 : HistBank.Block 49 5 3008 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub12032k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 12032+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 3008 i) vb3008x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb3040x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub12160k7)) := by
  refine SingleGap.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub12160k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b3040x5 : HistBank.Block 49 5 3040 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub12160k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 12160+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 3040 i) vb3040x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb3072x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub12288k7)) := by
  refine SingleGap.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub12288k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b3072x5 : HistBank.Block 49 5 3072 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub12288k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 12288+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 3072 i) vb3072x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb3104x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub12416k7)) := by
  refine SingleGap.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub12416k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b3104x5 : HistBank.Block 49 5 3104 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub12416k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 12416+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 3104 i) vb3104x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb3136x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub12544k7)) := by
  refine SingleGap.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub12544k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b3136x5 : HistBank.Block 49 5 3136 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub12544k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 12544+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 3136 i) vb3136x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb3168x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub12672k7)) := by
  refine SingleGap.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub12672k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b3168x5 : HistBank.Block 49 5 3168 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub12672k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 12672+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 3168 i) vb3168x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb3200x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub12800k7)) := by
  refine SingleGap.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub12800k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b3200x5 : HistBank.Block 49 5 3200 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub12800k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 12800+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 3200 i) vb3200x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb3232x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub12928k7)) := by
  refine SingleGap.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub12928k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b3232x5 : HistBank.Block 49 5 3232 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub12928k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 12928+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 3232 i) vb3232x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb3264x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub13056k7)) := by
  refine SingleGap.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub13056k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b3264x5 : HistBank.Block 49 5 3264 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub13056k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 13056+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 3264 i) vb3264x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb3296x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub13184k7)) := by
  refine SingleGap.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub13184k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b3296x5 : HistBank.Block 49 5 3296 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub13184k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 13184+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 3296 i) vb3296x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb3328x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub13312k7)) := by
  refine SingleGap.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub13312k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b3328x5 : HistBank.Block 49 5 3328 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub13312k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 13312+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 3328 i) vb3328x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb3360x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub13440k7)) := by
  refine SingleGap.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub13440k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b3360x5 : HistBank.Block 49 5 3360 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub13440k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 13440+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 3360 i) vb3360x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb3392x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub13568k7)) := by
  refine SingleGap.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub13568k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b3392x5 : HistBank.Block 49 5 3392 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub13568k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 13568+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 3392 i) vb3392x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb3424x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub13696k7)) := by
  refine SingleGap.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub13696k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b3424x5 : HistBank.Block 49 5 3424 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub13696k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 13696+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 3424 i) vb3424x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb3456x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub13824k7)) := by
  refine SingleGap.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub13824k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b3456x5 : HistBank.Block 49 5 3456 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub13824k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 13824+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 3456 i) vb3456x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb3488x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub13952k7)) := by
  refine SingleGap.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub13952k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b3488x5 : HistBank.Block 49 5 3488 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub13952k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 13952+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 3488 i) vb3488x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb3520x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub14080k7)) := by
  refine SingleGap.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub14080k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b3520x5 : HistBank.Block 49 5 3520 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub14080k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 14080+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 3520 i) vb3520x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb3552x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub14208k7)) := by
  refine SingleGap.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub14208k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b3552x5 : HistBank.Block 49 5 3552 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub14208k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 14208+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 3552 i) vb3552x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb3584x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub14336k7)) := by
  refine SingleGap.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub14336k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b3584x5 : HistBank.Block 49 5 3584 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub14336k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 14336+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 3584 i) vb3584x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb3616x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub14464k7)) := by
  refine SingleGap.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub14464k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b3616x5 : HistBank.Block 49 5 3616 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub14464k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 14464+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 3616 i) vb3616x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb3648x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub14592k7)) := by
  refine SingleGap.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub14592k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b3648x5 : HistBank.Block 49 5 3648 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub14592k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 14592+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 3648 i) vb3648x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb3680x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub14720k7)) := by
  refine SingleGap.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub14720k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b3680x5 : HistBank.Block 49 5 3680 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub14720k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 14720+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 3680 i) vb3680x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb3712x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub14848k7)) := by
  refine SingleGap.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub14848k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b3712x5 : HistBank.Block 49 5 3712 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub14848k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 14848+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 3712 i) vb3712x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb3744x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub14976k7)) := by
  refine SingleGap.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub14976k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b3744x5 : HistBank.Block 49 5 3744 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub14976k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 14976+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 3744 i) vb3744x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb3776x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub15104k7)) := by
  refine SingleGap.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub15104k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b3776x5 : HistBank.Block 49 5 3776 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub15104k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 15104+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 3776 i) vb3776x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb3808x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub15232k7)) := by
  refine SingleGap.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub15232k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b3808x5 : HistBank.Block 49 5 3808 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub15232k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 15232+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 3808 i) vb3808x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb3840x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub15360k7)) := by
  refine SingleGap.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub15360k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b3840x5 : HistBank.Block 49 5 3840 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub15360k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 15360+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 3840 i) vb3840x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb3872x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub15488k7)) := by
  refine SingleGap.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub15488k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b3872x5 : HistBank.Block 49 5 3872 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub15488k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 15488+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 3872 i) vb3872x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb3904x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub15616k7)) := by
  refine SingleGap.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub15616k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b3904x5 : HistBank.Block 49 5 3904 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub15616k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 15616+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 3904 i) vb3904x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb3936x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub15744k7)) := by
  refine SingleGap.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub15744k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b3936x5 : HistBank.Block 49 5 3936 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub15744k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 15744+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 3936 i) vb3936x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb3968x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub15872k7)) := by
  refine SingleGap.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub15872k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b3968x5 : HistBank.Block 49 5 3968 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub15872k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 15872+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 3968 i) vb3968x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb4000x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub16000k7)) := by
  refine SingleGap.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub16000k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b4000x5 : HistBank.Block 49 5 4000 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub16000k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 16000+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 4000 i) vb4000x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb4032x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub16128k7)) := by
  refine SingleGap.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub16128k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b4032x5 : HistBank.Block 49 5 4032 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub16128k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 16128+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 4032 i) vb4032x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb4064x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub16256k7)) := by
  refine SingleGap.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub16256k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b4064x5 : HistBank.Block 49 5 4064 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub16256k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 16256+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 4064 i) vb4064x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb4096x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub16384k7)) := by
  refine SmallWindow.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub16384k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b4096x5 : HistBank.Block 49 5 4096 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub16384k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 16384+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 4096 i) vb4096x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb4128x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub16512k7)) := by
  refine SmallWindow.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub16512k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b4128x5 : HistBank.Block 49 5 4128 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub16512k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 16512+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 4128 i) vb4128x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb4160x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub16640k7)) := by
  refine SmallWindow.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub16640k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b4160x5 : HistBank.Block 49 5 4160 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub16640k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 16640+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 4160 i) vb4160x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb4192x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub16768k7)) := by
  refine SmallWindow.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub16768k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b4192x5 : HistBank.Block 49 5 4192 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub16768k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 16768+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 4192 i) vb4192x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb4224x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub16896k7)) := by
  refine SmallWindow.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub16896k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b4224x5 : HistBank.Block 49 5 4224 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub16896k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 16896+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 4224 i) vb4224x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb4256x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub17024k7)) := by
  refine SmallWindow.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub17024k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b4256x5 : HistBank.Block 49 5 4256 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub17024k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 17024+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 4256 i) vb4256x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb4288x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub17152k7)) := by
  refine SmallWindow.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub17152k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b4288x5 : HistBank.Block 49 5 4288 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub17152k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 17152+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 4288 i) vb4288x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb4320x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub17280k7)) := by
  refine SmallWindow.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub17280k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b4320x5 : HistBank.Block 49 5 4320 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub17280k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 17280+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 4320 i) vb4320x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb4352x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub17408k7)) := by
  refine SmallWindow.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub17408k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b4352x5 : HistBank.Block 49 5 4352 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub17408k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 17408+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 4352 i) vb4352x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb4384x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub17536k7)) := by
  refine SmallWindow.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub17536k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b4384x5 : HistBank.Block 49 5 4384 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub17536k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 17536+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 4384 i) vb4384x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb4416x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub17664k7)) := by
  refine SmallWindow.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub17664k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b4416x5 : HistBank.Block 49 5 4416 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub17664k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 17664+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 4416 i) vb4416x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb4448x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub17792k7)) := by
  refine SmallWindow.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub17792k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b4448x5 : HistBank.Block 49 5 4448 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub17792k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 17792+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 4448 i) vb4448x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb4480x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub17920k7)) := by
  refine SmallWindow.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub17920k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b4480x5 : HistBank.Block 49 5 4480 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub17920k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 17920+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 4480 i) vb4480x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb4512x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub18048k7)) := by
  refine SmallWindow.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub18048k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b4512x5 : HistBank.Block 49 5 4512 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub18048k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 18048+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 4512 i) vb4512x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb4544x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub18176k7)) := by
  refine SmallWindow.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub18176k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b4544x5 : HistBank.Block 49 5 4544 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub18176k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 18176+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 4544 i) vb4544x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb4576x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub18304k7)) := by
  refine SmallWindow.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub18304k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b4576x5 : HistBank.Block 49 5 4576 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub18304k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 18304+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 4576 i) vb4576x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb4608x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub18432k7)) := by
  refine SmallWindow.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub18432k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b4608x5 : HistBank.Block 49 5 4608 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub18432k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 18432+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 4608 i) vb4608x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb4640x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub18560k7)) := by
  refine SmallWindow.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub18560k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b4640x5 : HistBank.Block 49 5 4640 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub18560k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 18560+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 4640 i) vb4640x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb4672x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub18688k7)) := by
  refine SmallWindow.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub18688k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b4672x5 : HistBank.Block 49 5 4672 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub18688k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 18688+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 4672 i) vb4672x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb4704x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub18816k7)) := by
  refine SmallWindow.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub18816k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b4704x5 : HistBank.Block 49 5 4704 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub18816k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 18816+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 4704 i) vb4704x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb4736x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub18944k7)) := by
  refine SmallWindow.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub18944k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b4736x5 : HistBank.Block 49 5 4736 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub18944k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 18944+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 4736 i) vb4736x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb4768x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub19072k7)) := by
  refine SmallWindow.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub19072k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b4768x5 : HistBank.Block 49 5 4768 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub19072k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 19072+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 4768 i) vb4768x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb4800x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub19200k7)) := by
  refine SmallWindow.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub19200k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b4800x5 : HistBank.Block 49 5 4800 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub19200k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 19200+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 4800 i) vb4800x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb4832x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub19328k7)) := by
  refine SmallWindow.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub19328k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b4832x5 : HistBank.Block 49 5 4832 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub19328k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 19328+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 4832 i) vb4832x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb4864x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub19456k7)) := by
  refine SmallWindow.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub19456k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b4864x5 : HistBank.Block 49 5 4864 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub19456k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 19456+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 4864 i) vb4864x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb4896x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub19584k7)) := by
  refine SmallWindow.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub19584k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b4896x5 : HistBank.Block 49 5 4896 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub19584k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 19584+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 4896 i) vb4896x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb4928x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub19712k7)) := by
  refine SmallWindow.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub19712k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b4928x5 : HistBank.Block 49 5 4928 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub19712k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 19712+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 4928 i) vb4928x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb4960x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub19840k7)) := by
  refine SmallWindow.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub19840k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b4960x5 : HistBank.Block 49 5 4960 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub19840k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 19840+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 4960 i) vb4960x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb4992x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub19968k7)) := by
  refine SmallWindow.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub19968k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b4992x5 : HistBank.Block 49 5 4992 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub19968k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 19968+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 4992 i) vb4992x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb5024x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub20096k7)) := by
  refine SmallWindow.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub20096k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b5024x5 : HistBank.Block 49 5 5024 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub20096k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 20096+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 5024 i) vb5024x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb5056x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub20224k7)) := by
  refine SmallWindow.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub20224k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b5056x5 : HistBank.Block 49 5 5056 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub20224k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 20224+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 5056 i) vb5056x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb5088x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub20352k7)) := by
  refine SmallWindow.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub20352k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b5088x5 : HistBank.Block 49 5 5088 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub20352k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 20352+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 5088 i) vb5088x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb5120x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub20480k7)) := by
  refine SmallWindow.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub20480k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b5120x5 : HistBank.Block 49 5 5120 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub20480k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 20480+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 5120 i) vb5120x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb5152x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub20608k7)) := by
  refine SmallWindow.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub20608k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b5152x5 : HistBank.Block 49 5 5152 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub20608k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 20608+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 5152 i) vb5152x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb5184x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub20736k7)) := by
  refine SmallWindow.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub20736k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b5184x5 : HistBank.Block 49 5 5184 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub20736k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 20736+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 5184 i) vb5184x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb5216x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub20864k7)) := by
  refine SmallWindow.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub20864k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b5216x5 : HistBank.Block 49 5 5216 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub20864k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 20864+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 5216 i) vb5216x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb5248x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub20992k7)) := by
  refine SmallWindow.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub20992k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b5248x5 : HistBank.Block 49 5 5248 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub20992k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 20992+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 5248 i) vb5248x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb5280x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub21120k7)) := by
  refine SmallWindow.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub21120k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b5280x5 : HistBank.Block 49 5 5280 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub21120k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 21120+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 5280 i) vb5280x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb5312x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub21248k7)) := by
  refine SmallWindow.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub21248k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b5312x5 : HistBank.Block 49 5 5312 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub21248k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 21248+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 5312 i) vb5312x5 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb5344x5 : Cache (FastRows.permute 49 5 (projected 49 CommonBands.ub21376k7)) := by
  refine SmallWindow.restore (q:=49) (FastRows.permute 49 5) (by decide) CommonBands.ub21376k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b5344x5 : HistBank.Block 49 5 5344 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.ub21376k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 21376+2*(2*i))=_
    rw [show 2*(2*i)=4*i by omega]
    exact e_group (p:=9) (q:=49) (r:=4) (by decide) (by decide) (by decide) 5344 i) vb5344x5 (by decide +kernel)
end PrimePowerAP.Q49Hist
