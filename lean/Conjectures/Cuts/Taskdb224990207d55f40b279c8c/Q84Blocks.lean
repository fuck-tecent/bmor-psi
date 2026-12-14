import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Cyclic
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Hadamard
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.HistogramTools
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.NodeBoxes
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Rank
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Seventh
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.SlabData
import Conjectures.Cuts.Taskdb224990207d55f40b279c8c.EvenBand

namespace Even4AP.Q84Hist
open PrimePowerAP PrimePowerAP.SharedBand PrimePowerAP.RotateRows PrimePowerAP.FastRows
open Even4AP.HistBankEven Even4AP.SwarGEven Even4AP.EvenBand CommonBands
noncomputable section

private theorem hq : Even4AP.Good20 84 := by simp [Even4AP.Good20]
private abbrev B := Block20 84
private theorem h_e (t i : ℕ) :
    HistTile.e 9 (HistBank.startBinAt 9 (2 * t) + 2 * i) =
    e20 84 (startBinAt20 84 t + i) :=
  e_groupEven (q := 84) (r := 2) hq (by decide) (by decide) (by decide) t i
private def ms {k t : ℕ} (a : SharedBand.Block (8 + k) (fun i => HistTile.e 9 (HistBank.startBinAt 9 (2 * t) + 2 * i)))
    (v : Cache (permuteEven 84 k (SingleGap.project 84 a)))
    (hk : k < 8 := by decide)
    (h1 : SingleGap.atMostOne a = true := by decide +kernel)
    (h2 : tightCycles 84 a.width ≤ 256 := by decide +kernel) : B k t :=
  fromBandEven hq hk a (h_e t) (restoreSingleGapEven (permuteEven 84 k) hq a h1 h2 v) h2
private def mw {k t : ℕ} (a : SharedBand.Block (8 + k) (fun i => HistTile.e 9 (HistBank.startBinAt 9 (2 * t) + 2 * i)))
    (v : Cache (permuteEven 84 k (swProjectEven 84 a)))
    (hk : k < 8 := by decide)
    (h1 : SmallWindow.cap 84 a = true := by decide +kernel)
    (h2 : tightCycles 84 a.width ≤ 256 := by decide +kernel) : B k t :=
  fromBandEven hq hk a (h_e t) (restoreSmallWindowEven (permuteEven 84 k) hq a h1 h2 v) h2
private def mf {k t : ℕ} (a : SharedBand.Block (8 + k) (fun i => HistTile.e 9 (HistBank.startBinAt 9 (2 * t) + 2 * i)))
    (v : Cache (permuteEven 84 k (projectedEven 84 a)))
    (hk : k < 8 := by decide)
    (h2 : tightCycles 84 a.width ≤ 256 := by decide +kernel) : B k t :=
  fromBandEven hq hk a (h_e t) v h2

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b0 : B 6 0 := ms hb0k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b1 : B 6 64 := ms hb128k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b2 : B 6 128 := ms hb256k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b3 : B 6 192 := ms hb384k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b4 : B 6 256 := ms hb512k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b5 : B 6 320 := ms hb640k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b6 : B 6 384 := ms hb768k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b7 : B 6 448 := ms hb896k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b8 : B 6 512 := ms hb1024k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b9 : B 6 576 := ms hb1152k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b10 : B 6 640 := ms hb1280k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b11 : B 6 704 := ms hb1408k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b12 : B 6 768 := ms hb1536k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b13 : B 6 832 := ms hb1664k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b14 : B 6 896 := ms hb1792k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b15 : B 6 960 := ms hb1920k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b16 : B 6 1024 := ms hb2048k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b17 : B 6 1088 := ms hb2176k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b18 : B 6 1152 := ms hb2304k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b19 : B 6 1216 := ms hb2432k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b20 : B 6 1280 := ms hb2560k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b21 : B 6 1344 := ms hb2688k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b22 : B 6 1408 := ms hb2816k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b23 : B 6 1472 := ms hb2944k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b24 : B 6 1536 := ms hb3072k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b25 : B 6 1600 := ms hb3200k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b26 : B 6 1664 := ms hb3328k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b27 : B 6 1728 := ms hb3456k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b28 : B 6 1792 := ms hb3584k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b29 : B 6 1856 := ms hb3712k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b30 : B 6 1920 := ms hb3840k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b31 : B 6 1984 := ms hb3968k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b32 : B 6 2048 := ms hb4096k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b33 : B 6 2112 := ms hb4224k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b34 : B 6 2176 := ms hb4352k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b35 : B 6 2240 := ms hb4480k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b36 : B 6 2304 := ms hb4608k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b37 : B 6 2368 := ms hb4736k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b38 : B 6 2432 := ms hb4864k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b39 : B 6 2496 := ms hb4992k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b40 : B 6 2560 := ms hb5120k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b41 : B 6 2624 := ms hb5248k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b42 : B 6 2688 := ms hb5376k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b43 : B 6 2752 := ms hb5504k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b44 : B 6 2816 := ms hb5632k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b45 : B 6 2880 := ms hb5760k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b46 : B 6 2944 := ms hb5888k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b47 : B 6 3008 := ms hb6016k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b48 : B 6 3072 := ms hb6144k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b49 : B 6 3136 := ms hb6272k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b50 : B 6 3200 := ms hb6400k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b51 : B 6 3264 := ms hb6528k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b52 : B 6 3328 := ms hb6656k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b53 : B 6 3392 := ms hb6784k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b54 : B 6 3456 := ms hb6912k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b55 : B 6 3520 := ms hb7040k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b56 : B 6 3584 := ms hb7168k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b57 : B 6 3648 := ms hb7296k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b58 : B 6 3712 := ms hb7424k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b59 : B 6 3776 := ms hb7552k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b60 : B 6 3840 := ms hb7680k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b61 : B 6 3904 := ms hb7808k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b62 : B 6 3968 := ms hb7936k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b63 : B 6 4032 := ms hb8064k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b64 : B 6 4096 := ms hb8192k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b65 : B 6 4160 := ms hb8320k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b66 : B 6 4224 := ms hb8448k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b67 : B 6 4288 := ms hb8576k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b68 : B 6 4352 := ms hb8704k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b69 : B 6 4416 := ms hb8832k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b70 : B 6 4480 := ms hb8960k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b71 : B 6 4544 := ms hb9088k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b72 : B 6 4608 := ms hb9216k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b73 : B 6 4672 := ms hb9344k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b74 : B 6 4736 := ms hb9472k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b75 : B 6 4800 := ms hb9600k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b76 : B 6 4864 := ms hb9728k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b77 : B 6 4928 := ms hb9856k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b78 : B 6 4992 := ms hb9984k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b79 : B 6 5056 := ms hb10112k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b80 : B 6 5120 := ms hb10240k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b81 : B 6 5184 := ms hb10368k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b82 : B 6 5248 := ms hb10496k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b83 : B 6 5312 := ms hb10624k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b84 : B 6 5376 := ms hb10752k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b85 : B 6 5440 := ms hb10880k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b86 : B 6 5504 := ms hb11008k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b87 : B 6 5568 := ms hb11136k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b88 : B 6 5632 := ms hb11264k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b89 : B 6 5696 := ms hb11392k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b90 : B 6 5760 := ms hb11520k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b91 : B 6 5824 := ms hb11648k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b92 : B 6 5888 := ms hb11776k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b93 : B 6 5952 := ms hb11904k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b94 : B 6 6016 := ms hb12032k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b95 : B 6 6080 := ms hb12160k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b96 : B 6 6144 := ms hb12288k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b97 : B 6 6208 := ms hb12416k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b98 : B 6 6272 := ms hb12544k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b99 : B 6 6336 := ms hb12672k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b100 : B 6 6400 := ms hb12800k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b101 : B 6 6464 := ms hb12928k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b102 : B 6 6528 := ms hb13056k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b103 : B 6 6592 := ms hb13184k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b104 : B 6 6656 := ms hb13312k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b105 : B 6 6720 := ms hb13440k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b106 : B 6 6784 := ms hb13568k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b107 : B 6 6848 := ms hb13696k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b108 : B 6 6912 := ms hb13824k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b109 : B 6 6976 := ms hb13952k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b110 : B 6 7040 := ms hb14080k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b111 : B 6 7104 := ms hb14208k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b112 : B 6 7168 := ms hb14336k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b113 : B 6 7232 := ms hb14464k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b114 : B 6 7296 := ms hb14592k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b115 : B 6 7360 := ms hb14720k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b116 : B 6 7424 := ms hb14848k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b117 : B 6 7488 := ms hb14976k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b118 : B 6 7552 := ms hb15104k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b119 : B 6 7616 := ms hb15232k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b120 : B 6 7680 := ms hb15360k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b121 : B 6 7744 := ms hb15488k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b122 : B 6 7808 := ms hb15616k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b123 : B 6 7872 := ms hb15744k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b124 : B 6 7936 := ms hb15872k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b125 : B 6 8000 := ms hb16000k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b126 : B 6 8064 := ms hb16128k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b127 : B 6 8128 := ms hb16256k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b128 : B 6 8192 := ms hb16384k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b129 : B 6 8256 := ms hb16512k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b130 : B 6 8320 := ms hb16640k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b131 : B 6 8384 := ms hb16768k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b132 : B 6 8448 := ms hb16896k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b133 : B 6 8512 := ms hb17024k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b134 : B 6 8576 := ms hb17152k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b135 : B 6 8640 := ms hb17280k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b136 : B 6 8704 := ms hb17408k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b137 : B 6 8768 := ms hb17536k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b138 : B 6 8832 := ms hb17664k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b139 : B 6 8896 := mw hb17792k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b140 : B 6 8960 := mw hb17920k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b141 : B 6 9024 := mw hb18048k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b142 : B 6 9088 := mw hb18176k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b143 : B 6 9152 := mw hb18304k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b144 : B 6 9216 := mw hb18432k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b145 : B 6 9280 := mw hb18560k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b146 : B 6 9344 := mw hb18688k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b147 : B 6 9408 := mw hb18816k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b148 : B 6 9472 := mw hb18944k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b149 : B 6 9536 := mw hb19072k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b150 : B 6 9600 := mw hb19200k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b151 : B 6 9664 := mw hb19328k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b152 : B 6 9728 := mw hb19456k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b153 : B 6 9792 := mw hb19584k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b154 : B 6 9856 := mw hb19712k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b155 : B 6 9920 := mw hb19840k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b156 : B 6 9984 := mw hb19968k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b157 : B 6 10048 := mw hb20096k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b158 : B 6 10112 := mw hb20224k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b159 : B 6 10176 := mw hb20352k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b160 : B 6 10240 := mw hb20480k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b161 : B 6 10304 := mw hb20608k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b162 : B 6 10368 := mw hb20736k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b163 : B 6 10432 := mw hb20864k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b164 : B 6 10496 := mw hb20992k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b165 : B 6 10560 := mw hb21120k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b166 : B 6 10624 := mw hb21248k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b167 : B 6 10688 := mw hb21376k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b168 : B 6 10752 := mw hb21504k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b169 : B 6 10816 := mw hb21632k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b170 : B 6 10880 := mw hb21760k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b171 : B 6 10944 := mw hb21888k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b172 : B 6 11008 := mw hb22016k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b173 : B 6 11072 := mw hb22144k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b174 : B 6 11136 := mw hb22272k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b175 : B 6 11200 := mw hb22400k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b176 : B 6 11264 := mw hb22528k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b177 : B 6 11328 := mw hb22656k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b178 : B 6 11392 := mw hb22784k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b179 : B 6 11456 := mw hb22912k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b180 : B 6 11520 := mw hb23040k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b181 : B 6 11584 := mw hb23168k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b182 : B 6 11648 := mw hb23296k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b183 : B 6 11712 := mw hb23424k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b184 : B 6 11776 := mw hb23552k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b185 : B 6 11840 := mw hb23680k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b186 : B 6 11904 := mw hb23808k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b187 : B 6 11968 := mw hb23936k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b188 : B 6 12032 := mw hb24064k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b189 : B 6 12096 := mw hb24192k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b190 : B 6 12160 := mw hb24320k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b191 : B 6 12224 := mw hb24448k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b192 : B 6 12288 := mw hb24576k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b193 : B 6 12352 := mw hb24704k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b194 : B 6 12416 := mw hb24832k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b195 : B 6 12480 := mw hb24960k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b196 : B 6 12544 := mw hb25088k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b197 : B 6 12608 := mw hb25216k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b198 : B 6 12672 := mw hb25344k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b199 : B 6 12736 := mw hb25472k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b200 : B 6 12800 := mw hb25600k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b201 : B 6 12864 := mw hb25728k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b202 : B 6 12928 := mw hb25856k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b203 : B 6 12992 := mw hb25984k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b204 : B 6 13056 := mw hb26112k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b205 : B 6 13120 := mw hb26240k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b206 : B 6 13184 := mw hb26368k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b207 : B 6 13248 := mw hb26496k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b208 : B 6 13312 := mw hb26624k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b209 : B 6 13376 := mw hb26752k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b210 : B 6 13440 := mf hb26880k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b211 : B 6 13504 := mf hb27008k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b212 : B 6 13568 := mf hb27136k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b213 : B 6 13632 := mf hb27264k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b214 : B 6 13696 := mf hb27392k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b215 : B 6 13760 := mf hb27520k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b216 : B 6 13824 := mf hb27648k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b217 : B 6 13888 := mf hb27776k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b218 : B 6 13952 := mf hb27904k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b219 : B 6 14016 := mf hb28032k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b220 : B 6 14080 := mf hb28160k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b221 : B 6 14144 := mf hb28288k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b222 : B 6 14208 := mf hb28416k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b223 : B 6 14272 := mf hb28544k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b224 : B 6 14336 := mf hb28672k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b225 : B 6 14400 := mf hb28800k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b226 : B 6 14464 := mf hb28928k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b227 : B 6 14528 := mf hb29056k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b228 : B 6 14592 := mf hb29184k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b229 : B 6 14656 := mf hb29312k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b230 : B 6 14720 := mf hb29440k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b231 : B 6 14784 := mf hb29568k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b232 : B 6 14848 := mf hb29696k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b233 : B 6 14912 := mf hb29824k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b234 : B 6 14976 := mf hb29952k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b235 : B 6 15040 := mf hb30080k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b236 : B 6 15104 := mf hb30208k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b237 : B 6 15168 := mf hb30336k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b238 : B 6 15232 := mf hb30464k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b239 : B 6 15296 := mf hb30592k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b240 : B 6 15360 := mf hb30720k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b241 : B 6 15424 := mf hb30848k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b242 : B 6 15488 := mf hb30976k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b243 : B 6 15552 := mf hb31104k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b244 : B 6 15616 := mf hb31232k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b245 : B 5 15680 := mf hb31360k6 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b246 : B 5 15712 := mf hb31424k6 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b247 : B 5 15744 := mf hb31488k6 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b248 : B 5 15776 := mf hb31552k6 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b249 : B 5 15808 := mf hb31616k6 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b250 : B 5 15840 := mf hb31680k6 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b251 : B 5 15872 := mf hb31744k6 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b252 : B 5 15904 := mf hb31808k6 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b253 : B 5 15936 := mf hb31872k6 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b254 : B 5 15968 := mf hb31936k6 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b255 : B 5 16000 := mf hb32000k6 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b256 : B 5 16032 := mf hb32064k6 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b257 : B 5 16064 := mf hb32128k6 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b258 : B 5 16096 := mf hb32192k6 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b259 : B 5 16128 := mf hb32256k6 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b260 : B 5 16160 := mf hb32320k6 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b261 : B 5 16192 := mf hb32384k6 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b262 : B 5 16224 := mf hb32448k6 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b263 : B 5 16256 := mf hb32512k6 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b264 : B 5 16288 := mf hb32576k6 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b265 : B 5 16320 := mf hb32640k6 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b266 : B 5 16352 := mf hb32704k6 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b267 : B 4 16384 := mf hb32768k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b268 : B 4 16400 := mf hb32800k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b269 : B 4 16416 := mf hb32832k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b270 : B 4 16432 := mf hb32864k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b271 : B 4 16448 := mf hb32896k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b272 : B 4 16464 := mf hb32928k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b273 : B 4 16480 := mf hb32960k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b274 : B 4 16496 := mf hb32992k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b275 : B 4 16512 := mf hb33024k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b276 : B 4 16528 := mf hb33056k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b277 : B 4 16544 := mf hb33088k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b278 : B 4 16560 := mf hb33120k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b279 : B 4 16576 := mf hb33152k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b280 : B 4 16592 := mf hb33184k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b281 : B 4 16608 := mf hb33216k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b282 : B 4 16624 := mf hb33248k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b283 : B 4 16640 := mf hb33280k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b284 : B 4 16656 := mf hb33312k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b285 : B 4 16672 := mf hb33344k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b286 : B 4 16688 := mf hb33376k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b287 : B 4 16704 := mf hb33408k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b288 : B 4 16720 := mf hb33440k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b289 : B 4 16736 := mf hb33472k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b290 : B 4 16752 := mf hb33504k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b291 : B 4 16768 := mf hb33536k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b292 : B 4 16784 := mf hb33568k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b293 : B 4 16800 := mf hb33600k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b294 : B 4 16816 := mf hb33632k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b295 : B 4 16832 := mf hb33664k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b296 : B 4 16848 := mf hb33696k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b297 : B 4 16864 := mf hb33728k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b298 : B 4 16880 := mf hb33760k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b299 : B 4 16896 := mf hb33792k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b300 : B 4 16912 := mf hb33824k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b301 : B 4 16928 := mf hb33856k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b302 : B 4 16944 := mf hb33888k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b303 : B 4 16960 := mf hb33920k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b304 : B 4 16976 := mf hb33952k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b305 : B 4 16992 := mf hb33984k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b306 : B 4 17008 := mf hb34016k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b307 : B 4 17024 := mf hb34048k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b308 : B 4 17040 := mf hb34080k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b309 : B 4 17056 := mf hb34112k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b310 : B 4 17072 := mf hb34144k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b311 : B 4 17088 := mf hb34176k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b312 : B 3 17104 := mf hb34208k4 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b313 : B 3 17112 := mf hb34224k4 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b314 : B 3 17120 := mf hb34240k4 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b315 : B 3 17128 := mf hb34256k4 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b316 : B 3 17136 := mf hb34272k4 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b317 : B 3 17144 := mf hb34288k4 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b318 : B 3 17152 := mf hb34304k4 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b319 : B 3 17160 := mf hb34320k4 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b320 : B 3 17168 := mf hb34336k4 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b321 : B 3 17176 := mf hb34352k4 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b322 : B 3 17184 := mf hb34368k4 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b323 : B 3 17192 := mf hb34384k4 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b324 : B 3 17200 := mf hb34400k4 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b325 : B 3 17208 := mf hb34416k4 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b326 : B 3 17216 := mf hb34432k4 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b327 : B 3 17224 := mf hb34448k4 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b328 : B 3 17232 := mf hb34464k4 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b329 : B 3 17240 := mf hb34480k4 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b330 : B 3 17248 := mf hb34496k4 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b331 : B 3 17256 := mf hb34512k4 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b332 : B 3 17264 := mf hb34528k4 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b333 : B 3 17272 := mf hb34544k4 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b334 : B 3 17280 := mf hb34560k4 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b335 : B 3 17288 := mf hb34576k4 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b336 : B 3 17296 := mf hb34592k4 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b337 : B 3 17304 := mf hb34608k4 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b338 : B 3 17312 := mf hb34624k4 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b339 : B 3 17320 := mf hb34640k4 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b340 : B 3 17328 := mf hb34656k4 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b341 : B 3 17336 := mf hb34672k4 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b342 : B 3 17344 := mf hb34688k4 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b343 : B 3 17352 := mf hb34704k4 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b344 : B 3 17360 := mf hb34720k4 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b345 : B 1 17368 := mf hb34736k2 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)

private def j0 : B 7 0 := join20 b0 b1
private def j1 : B 7 128 := join20 b2 b3
private def j2 : B 8 0 := join20 j0 j1
private def j3 : B 7 256 := join20 b4 b5
private def j4 : B 7 384 := join20 b6 b7
private def j5 : B 8 256 := join20 j3 j4
private def j6 : B 9 0 := join20 j2 j5
private def j7 : B 7 512 := join20 b8 b9
private def j8 : B 7 640 := join20 b10 b11
private def j9 : B 8 512 := join20 j7 j8
private def j10 : B 7 768 := join20 b12 b13
private def j11 : B 7 896 := join20 b14 b15
private def j12 : B 8 768 := join20 j10 j11
private def j13 : B 9 512 := join20 j9 j12
private def j14 : B 10 0 := join20 j6 j13
private def j15 : B 7 1024 := join20 b16 b17
private def j16 : B 7 1152 := join20 b18 b19
private def j17 : B 8 1024 := join20 j15 j16
private def j18 : B 7 1280 := join20 b20 b21
private def j19 : B 7 1408 := join20 b22 b23
private def j20 : B 8 1280 := join20 j18 j19
private def j21 : B 9 1024 := join20 j17 j20
private def j22 : B 7 1536 := join20 b24 b25
private def j23 : B 7 1664 := join20 b26 b27
private def j24 : B 8 1536 := join20 j22 j23
private def j25 : B 7 1792 := join20 b28 b29
private def j26 : B 7 1920 := join20 b30 b31
private def j27 : B 8 1792 := join20 j25 j26
private def j28 : B 9 1536 := join20 j24 j27
private def j29 : B 10 1024 := join20 j21 j28
private def j30 : B 11 0 := join20 j14 j29
private def j31 : B 7 2048 := join20 b32 b33
private def j32 : B 7 2176 := join20 b34 b35
private def j33 : B 8 2048 := join20 j31 j32
private def j34 : B 7 2304 := join20 b36 b37
private def j35 : B 7 2432 := join20 b38 b39
private def j36 : B 8 2304 := join20 j34 j35
private def j37 : B 9 2048 := join20 j33 j36
private def j38 : B 7 2560 := join20 b40 b41
private def j39 : B 7 2688 := join20 b42 b43
private def j40 : B 8 2560 := join20 j38 j39
private def j41 : B 7 2816 := join20 b44 b45
private def j42 : B 7 2944 := join20 b46 b47
private def j43 : B 8 2816 := join20 j41 j42
private def j44 : B 9 2560 := join20 j40 j43
private def j45 : B 10 2048 := join20 j37 j44
private def j46 : B 7 3072 := join20 b48 b49
private def j47 : B 7 3200 := join20 b50 b51
private def j48 : B 8 3072 := join20 j46 j47
private def j49 : B 7 3328 := join20 b52 b53
private def j50 : B 7 3456 := join20 b54 b55
private def j51 : B 8 3328 := join20 j49 j50
private def j52 : B 9 3072 := join20 j48 j51
private def j53 : B 7 3584 := join20 b56 b57
private def j54 : B 7 3712 := join20 b58 b59
private def j55 : B 8 3584 := join20 j53 j54
private def j56 : B 7 3840 := join20 b60 b61
private def j57 : B 7 3968 := join20 b62 b63
private def j58 : B 8 3840 := join20 j56 j57
private def j59 : B 9 3584 := join20 j55 j58
private def j60 : B 10 3072 := join20 j52 j59
private def j61 : B 11 2048 := join20 j45 j60
private def j62 : B 12 0 := join20 j30 j61
private def j63 : B 7 4096 := join20 b64 b65
private def j64 : B 7 4224 := join20 b66 b67
private def j65 : B 8 4096 := join20 j63 j64
private def j66 : B 7 4352 := join20 b68 b69
private def j67 : B 7 4480 := join20 b70 b71
private def j68 : B 8 4352 := join20 j66 j67
private def j69 : B 9 4096 := join20 j65 j68
private def j70 : B 7 4608 := join20 b72 b73
private def j71 : B 7 4736 := join20 b74 b75
private def j72 : B 8 4608 := join20 j70 j71
private def j73 : B 7 4864 := join20 b76 b77
private def j74 : B 7 4992 := join20 b78 b79
private def j75 : B 8 4864 := join20 j73 j74
private def j76 : B 9 4608 := join20 j72 j75
private def j77 : B 10 4096 := join20 j69 j76
private def j78 : B 7 5120 := join20 b80 b81
private def j79 : B 7 5248 := join20 b82 b83
private def j80 : B 8 5120 := join20 j78 j79
private def j81 : B 7 5376 := join20 b84 b85
private def j82 : B 7 5504 := join20 b86 b87
private def j83 : B 8 5376 := join20 j81 j82
private def j84 : B 9 5120 := join20 j80 j83
private def j85 : B 7 5632 := join20 b88 b89
private def j86 : B 7 5760 := join20 b90 b91
private def j87 : B 8 5632 := join20 j85 j86
private def j88 : B 7 5888 := join20 b92 b93
private def j89 : B 7 6016 := join20 b94 b95
private def j90 : B 8 5888 := join20 j88 j89
private def j91 : B 9 5632 := join20 j87 j90
private def j92 : B 10 5120 := join20 j84 j91
private def j93 : B 11 4096 := join20 j77 j92
private def j94 : B 7 6144 := join20 b96 b97
private def j95 : B 7 6272 := join20 b98 b99
private def j96 : B 8 6144 := join20 j94 j95
private def j97 : B 7 6400 := join20 b100 b101
private def j98 : B 7 6528 := join20 b102 b103
private def j99 : B 8 6400 := join20 j97 j98
private def j100 : B 9 6144 := join20 j96 j99
private def j101 : B 7 6656 := join20 b104 b105
private def j102 : B 7 6784 := join20 b106 b107
private def j103 : B 8 6656 := join20 j101 j102
private def j104 : B 7 6912 := join20 b108 b109
private def j105 : B 7 7040 := join20 b110 b111
private def j106 : B 8 6912 := join20 j104 j105
private def j107 : B 9 6656 := join20 j103 j106
private def j108 : B 10 6144 := join20 j100 j107
private def j109 : B 7 7168 := join20 b112 b113
private def j110 : B 7 7296 := join20 b114 b115
private def j111 : B 8 7168 := join20 j109 j110
private def j112 : B 7 7424 := join20 b116 b117
private def j113 : B 7 7552 := join20 b118 b119
private def j114 : B 8 7424 := join20 j112 j113
private def j115 : B 9 7168 := join20 j111 j114
private def j116 : B 7 7680 := join20 b120 b121
private def j117 : B 7 7808 := join20 b122 b123
private def j118 : B 8 7680 := join20 j116 j117
private def j119 : B 7 7936 := join20 b124 b125
private def j120 : B 7 8064 := join20 b126 b127
private def j121 : B 8 7936 := join20 j119 j120
private def j122 : B 9 7680 := join20 j118 j121
private def j123 : B 10 7168 := join20 j115 j122
private def j124 : B 11 6144 := join20 j108 j123
private def j125 : B 12 4096 := join20 j93 j124
private def j126 : B 13 0 := join20 j62 j125
private def j127 : B 7 8192 := join20 b128 b129
private def j128 : B 7 8320 := join20 b130 b131
private def j129 : B 8 8192 := join20 j127 j128
private def j130 : B 7 8448 := join20 b132 b133
private def j131 : B 7 8576 := join20 b134 b135
private def j132 : B 8 8448 := join20 j130 j131
private def j133 : B 9 8192 := join20 j129 j132
private def j134 : B 7 8704 := join20 b136 b137
private def j135 : B 7 8832 := join20 b138 b139
private def j136 : B 8 8704 := join20 j134 j135
private def j137 : B 7 8960 := join20 b140 b141
private def j138 : B 7 9088 := join20 b142 b143
private def j139 : B 8 8960 := join20 j137 j138
private def j140 : B 9 8704 := join20 j136 j139
private def j141 : B 10 8192 := join20 j133 j140
private def j142 : B 7 9216 := join20 b144 b145
private def j143 : B 7 9344 := join20 b146 b147
private def j144 : B 8 9216 := join20 j142 j143
private def j145 : B 7 9472 := join20 b148 b149
private def j146 : B 7 9600 := join20 b150 b151
private def j147 : B 8 9472 := join20 j145 j146
private def j148 : B 9 9216 := join20 j144 j147
private def j149 : B 7 9728 := join20 b152 b153
private def j150 : B 7 9856 := join20 b154 b155
private def j151 : B 8 9728 := join20 j149 j150
private def j152 : B 7 9984 := join20 b156 b157
private def j153 : B 7 10112 := join20 b158 b159
private def j154 : B 8 9984 := join20 j152 j153
private def j155 : B 9 9728 := join20 j151 j154
private def j156 : B 10 9216 := join20 j148 j155
private def j157 : B 11 8192 := join20 j141 j156
private def j158 : B 7 10240 := join20 b160 b161
private def j159 : B 7 10368 := join20 b162 b163
private def j160 : B 8 10240 := join20 j158 j159
private def j161 : B 7 10496 := join20 b164 b165
private def j162 : B 7 10624 := join20 b166 b167
private def j163 : B 8 10496 := join20 j161 j162
private def j164 : B 9 10240 := join20 j160 j163
private def j165 : B 7 10752 := join20 b168 b169
private def j166 : B 7 10880 := join20 b170 b171
private def j167 : B 8 10752 := join20 j165 j166
private def j168 : B 7 11008 := join20 b172 b173
private def j169 : B 7 11136 := join20 b174 b175
private def j170 : B 8 11008 := join20 j168 j169
private def j171 : B 9 10752 := join20 j167 j170
private def j172 : B 10 10240 := join20 j164 j171
private def j173 : B 7 11264 := join20 b176 b177
private def j174 : B 7 11392 := join20 b178 b179
private def j175 : B 8 11264 := join20 j173 j174
private def j176 : B 7 11520 := join20 b180 b181
private def j177 : B 7 11648 := join20 b182 b183
private def j178 : B 8 11520 := join20 j176 j177
private def j179 : B 9 11264 := join20 j175 j178
private def j180 : B 7 11776 := join20 b184 b185
private def j181 : B 7 11904 := join20 b186 b187
private def j182 : B 8 11776 := join20 j180 j181
private def j183 : B 7 12032 := join20 b188 b189
private def j184 : B 7 12160 := join20 b190 b191
private def j185 : B 8 12032 := join20 j183 j184
private def j186 : B 9 11776 := join20 j182 j185
private def j187 : B 10 11264 := join20 j179 j186
private def j188 : B 11 10240 := join20 j172 j187
private def j189 : B 12 8192 := join20 j157 j188
private def j190 : B 7 12288 := join20 b192 b193
private def j191 : B 7 12416 := join20 b194 b195
private def j192 : B 8 12288 := join20 j190 j191
private def j193 : B 7 12544 := join20 b196 b197
private def j194 : B 7 12672 := join20 b198 b199
private def j195 : B 8 12544 := join20 j193 j194
private def j196 : B 9 12288 := join20 j192 j195
private def j197 : B 7 12800 := join20 b200 b201
private def j198 : B 7 12928 := join20 b202 b203
private def j199 : B 8 12800 := join20 j197 j198
private def j200 : B 7 13056 := join20 b204 b205
private def j201 : B 7 13184 := join20 b206 b207
private def j202 : B 8 13056 := join20 j200 j201
private def j203 : B 9 12800 := join20 j199 j202
private def j204 : B 10 12288 := join20 j196 j203
private def j205 : B 7 13312 := join20 b208 b209
private def j206 : B 7 13440 := join20 b210 b211
private def j207 : B 8 13312 := join20 j205 j206
private def j208 : B 7 13568 := join20 b212 b213
private def j209 : B 7 13696 := join20 b214 b215
private def j210 : B 8 13568 := join20 j208 j209
private def j211 : B 9 13312 := join20 j207 j210
private def j212 : B 7 13824 := join20 b216 b217
private def j213 : B 7 13952 := join20 b218 b219
private def j214 : B 8 13824 := join20 j212 j213
private def j215 : B 7 14080 := join20 b220 b221
private def j216 : B 7 14208 := join20 b222 b223
private def j217 : B 8 14080 := join20 j215 j216
private def j218 : B 9 13824 := join20 j214 j217
private def j219 : B 10 13312 := join20 j211 j218
private def j220 : B 11 12288 := join20 j204 j219
private def j221 : B 7 14336 := join20 b224 b225
private def j222 : B 7 14464 := join20 b226 b227
private def j223 : B 8 14336 := join20 j221 j222
private def j224 : B 7 14592 := join20 b228 b229
private def j225 : B 7 14720 := join20 b230 b231
private def j226 : B 8 14592 := join20 j224 j225
private def j227 : B 9 14336 := join20 j223 j226
private def j228 : B 7 14848 := join20 b232 b233
private def j229 : B 7 14976 := join20 b234 b235
private def j230 : B 8 14848 := join20 j228 j229
private def j231 : B 7 15104 := join20 b236 b237
private def j232 : B 7 15232 := join20 b238 b239
private def j233 : B 8 15104 := join20 j231 j232
private def j234 : B 9 14848 := join20 j230 j233
private def j235 : B 10 14336 := join20 j227 j234
private def j236 : B 7 15360 := join20 b240 b241
private def j237 : B 7 15488 := join20 b242 b243
private def j238 : B 8 15360 := join20 j236 j237
private def j239 : B 6 15680 := join20 b245 b246
private def j240 : B 7 15616 := join20 b244 j239
private def j241 : B 6 15744 := join20 b247 b248
private def j242 : B 6 15808 := join20 b249 b250
private def j243 : B 7 15744 := join20 j241 j242
private def j244 : B 8 15616 := join20 j240 j243
private def j245 : B 9 15360 := join20 j238 j244
private def j246 : B 6 15872 := join20 b251 b252
private def j247 : B 6 15936 := join20 b253 b254
private def j248 : B 7 15872 := join20 j246 j247
private def j249 : B 6 16000 := join20 b255 b256
private def j250 : B 6 16064 := join20 b257 b258
private def j251 : B 7 16000 := join20 j249 j250
private def j252 : B 8 15872 := join20 j248 j251
private def j253 : B 6 16128 := join20 b259 b260
private def j254 : B 6 16192 := join20 b261 b262
private def j255 : B 7 16128 := join20 j253 j254
private def j256 : B 6 16256 := join20 b263 b264
private def j257 : B 6 16320 := join20 b265 b266
private def j258 : B 7 16256 := join20 j256 j257
private def j259 : B 8 16128 := join20 j255 j258
private def j260 : B 9 15872 := join20 j252 j259
private def j261 : B 10 15360 := join20 j245 j260
private def j262 : B 11 14336 := join20 j235 j261
private def j263 : B 12 12288 := join20 j220 j262
private def j264 : B 13 8192 := join20 j189 j263
private def j265 : B 14 0 := join20 j126 j264
private def j266 : B 5 16384 := join20 b267 b268
private def j267 : B 5 16416 := join20 b269 b270
private def j268 : B 6 16384 := join20 j266 j267
private def j269 : B 5 16448 := join20 b271 b272
private def j270 : B 5 16480 := join20 b273 b274
private def j271 : B 6 16448 := join20 j269 j270
private def j272 : B 7 16384 := join20 j268 j271
private def j273 : B 5 16512 := join20 b275 b276
private def j274 : B 5 16544 := join20 b277 b278
private def j275 : B 6 16512 := join20 j273 j274
private def j276 : B 5 16576 := join20 b279 b280
private def j277 : B 5 16608 := join20 b281 b282
private def j278 : B 6 16576 := join20 j276 j277
private def j279 : B 7 16512 := join20 j275 j278
private def j280 : B 8 16384 := join20 j272 j279
private def j281 : B 5 16640 := join20 b283 b284
private def j282 : B 5 16672 := join20 b285 b286
private def j283 : B 6 16640 := join20 j281 j282
private def j284 : B 5 16704 := join20 b287 b288
private def j285 : B 5 16736 := join20 b289 b290
private def j286 : B 6 16704 := join20 j284 j285
private def j287 : B 7 16640 := join20 j283 j286
private def j288 : B 5 16768 := join20 b291 b292
private def j289 : B 5 16800 := join20 b293 b294
private def j290 : B 6 16768 := join20 j288 j289
private def j291 : B 5 16832 := join20 b295 b296
private def j292 : B 5 16864 := join20 b297 b298
private def j293 : B 6 16832 := join20 j291 j292
private def j294 : B 7 16768 := join20 j290 j293
private def j295 : B 8 16640 := join20 j287 j294
private def j296 : B 9 16384 := join20 j280 j295
private def j297 : B 5 16896 := join20 b299 b300
private def j298 : B 5 16928 := join20 b301 b302
private def j299 : B 6 16896 := join20 j297 j298
private def j300 : B 5 16960 := join20 b303 b304
private def j301 : B 5 16992 := join20 b305 b306
private def j302 : B 6 16960 := join20 j300 j301
private def j303 : B 7 16896 := join20 j299 j302
private def j304 : B 5 17024 := join20 b307 b308
private def j305 : B 5 17056 := join20 b309 b310
private def j306 : B 6 17024 := join20 j304 j305
private def j307 : B 4 17104 := join20 b312 b313
private def j308 : B 5 17088 := join20 b311 j307
private def j309 : B 4 17120 := join20 b314 b315
private def j310 : B 4 17136 := join20 b316 b317
private def j311 : B 5 17120 := join20 j309 j310
private def j312 : B 6 17088 := join20 j308 j311
private def j313 : B 7 17024 := join20 j306 j312
private def j314 : B 8 16896 := join20 j303 j313
private def j315 : B 4 17152 := join20 b318 b319
private def j316 : B 4 17168 := join20 b320 b321
private def j317 : B 5 17152 := join20 j315 j316
private def j318 : B 4 17184 := join20 b322 b323
private def j319 : B 4 17200 := join20 b324 b325
private def j320 : B 5 17184 := join20 j318 j319
private def j321 : B 6 17152 := join20 j317 j320
private def j322 : B 4 17216 := join20 b326 b327
private def j323 : B 4 17232 := join20 b328 b329
private def j324 : B 5 17216 := join20 j322 j323
private def j325 : B 4 17248 := join20 b330 b331
private def j326 : B 4 17264 := join20 b332 b333
private def j327 : B 5 17248 := join20 j325 j326
private def j328 : B 6 17216 := join20 j324 j327
private def j329 : B 7 17152 := join20 j321 j328
private def j330 : B 4 17280 := join20 b334 b335
private def j331 : B 4 17296 := join20 b336 b337
private def j332 : B 5 17280 := join20 j330 j331
private def j333 : B 4 17312 := join20 b338 b339
private def j334 : B 4 17328 := join20 b340 b341
private def j335 : B 5 17312 := join20 j333 j334
private def j336 : B 6 17280 := join20 j332 j335
private def j337 : B 4 17344 := join20 b342 b343
private def e0 : B 1 17370 := empty20 hq (by decide)
private def j338 : B 2 17368 := join20 b345 e0
private def e1 : B 2 17372 := empty20 hq (by decide)
private def j339 : B 3 17368 := join20 j338 e1
private def j340 : B 4 17360 := join20 b344 j339
private def j341 : B 5 17344 := join20 j337 j340
private def e2 : B 5 17376 := empty20 hq (by decide)
private def j342 : B 6 17344 := join20 j341 e2
private def j343 : B 7 17280 := join20 j336 j342
private def j344 : B 8 17152 := join20 j329 j343
private def j345 : B 9 16896 := join20 j314 j344
private def j346 : B 10 16384 := join20 j296 j345
private def e3 : B 10 17408 := empty20 hq (by decide)
private def j347 : B 11 16384 := join20 j346 e3
private def e4 : B 11 18432 := empty20 hq (by decide)
private def j348 : B 12 16384 := join20 j347 e4
private def e5 : B 12 20480 := empty20 hq (by decide)
private def j349 : B 13 16384 := join20 j348 e5
private def e6 : B 13 24576 := empty20 hq (by decide)
private def j350 : B 14 16384 := join20 j349 e6
private def j351 : B 15 0 := join20 j265 j350

def root : B 15 0 := j351
def base : Even4AP.ScalarLayersEven.Input20 84 :=
  Even4AP.ScalarLayersEven.of_block20 hq root (by decide)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def c1Word0 : {v : ℕ // v = Nat.mul (PrimePowerAP.ScalarLayers.trim (Even4AP.width 84) (Even4AP.span 84 1) (base.data (Even4AP.width 84) 0)) 1} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def c1Word1 : {v : ℕ // v = Nat.mul (PrimePowerAP.ScalarLayers.trim (Even4AP.width 84) (Even4AP.span 84 1) (base.data (Even4AP.width 84) 1)) 1} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def c1Word2 : {v : ℕ // v = Nat.mul (PrimePowerAP.ScalarLayers.trim (Even4AP.width 84) (Even4AP.span 84 1) (base.data (Even4AP.width 84) 2)) 1} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def c1Word3 : {v : ℕ // v = Nat.mul (PrimePowerAP.ScalarLayers.trim (Even4AP.width 84) (Even4AP.span 84 1) (base.data (Even4AP.width 84) 3)) 1} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def c1Word4 : {v : ℕ // v = Nat.mul (PrimePowerAP.ScalarLayers.trim (Even4AP.width 84) (Even4AP.span 84 1) (base.data (Even4AP.width 84) 4)) 1} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def c1Word5 : {v : ℕ // v = Nat.mul (PrimePowerAP.ScalarLayers.trim (Even4AP.width 84) (Even4AP.span 84 1) (base.data (Even4AP.width 84) 5)) 1} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def c1Word6 : {v : ℕ // v = Nat.mul (PrimePowerAP.ScalarLayers.trim (Even4AP.width 84) (Even4AP.span 84 1) (base.data (Even4AP.width 84) 6)) 1} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def c1Word7 : {v : ℕ // v = Nat.mul (PrimePowerAP.ScalarLayers.trim (Even4AP.width 84) (Even4AP.span 84 1) (base.data (Even4AP.width 84) 7)) 1} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def c1Word8 : {v : ℕ // v = Nat.mul (PrimePowerAP.ScalarLayers.trim (Even4AP.width 84) (Even4AP.span 84 1) (base.data (Even4AP.width 84) 8)) 1} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def c1Word9 : {v : ℕ // v = Nat.mul (PrimePowerAP.ScalarLayers.trim (Even4AP.width 84) (Even4AP.span 84 1) (base.data (Even4AP.width 84) 9)) 1} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def c1Word10 : {v : ℕ // v = Nat.mul (PrimePowerAP.ScalarLayers.trim (Even4AP.width 84) (Even4AP.span 84 1) (base.data (Even4AP.width 84) 10)) 1} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def c1Word11 : {v : ℕ // v = Nat.mul (PrimePowerAP.ScalarLayers.trim (Even4AP.width 84) (Even4AP.span 84 1) (base.data (Even4AP.width 84) 11)) 1} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def c1Word12 : {v : ℕ // v = Nat.mul (PrimePowerAP.ScalarLayers.trim (Even4AP.width 84) (Even4AP.span 84 1) (base.data (Even4AP.width 84) 12)) 1} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def c1Word13 : {v : ℕ // v = Nat.mul (PrimePowerAP.ScalarLayers.trim (Even4AP.width 84) (Even4AP.span 84 1) (base.data (Even4AP.width 84) 13)) 1} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def c1Word14 : {v : ℕ // v = Nat.mul (PrimePowerAP.ScalarLayers.trim (Even4AP.width 84) (Even4AP.span 84 1) (base.data (Even4AP.width 84) 14)) 1} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def c1Word15 : {v : ℕ // v = Nat.mul (PrimePowerAP.ScalarLayers.trim (Even4AP.width 84) (Even4AP.span 84 1) (base.data (Even4AP.width 84) 15)) 1} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def c1Word16 : {v : ℕ // v = Nat.mul (PrimePowerAP.ScalarLayers.trim (Even4AP.width 84) (Even4AP.span 84 1) (base.data (Even4AP.width 84) 16)) 1} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def c1Word17 : {v : ℕ // v = Nat.mul (PrimePowerAP.ScalarLayers.trim (Even4AP.width 84) (Even4AP.span 84 1) (base.data (Even4AP.width 84) 17)) 1} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def c1Word18 : {v : ℕ // v = Nat.mul (PrimePowerAP.ScalarLayers.trim (Even4AP.width 84) (Even4AP.span 84 1) (base.data (Even4AP.width 84) 18)) 1} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def c1Word19 : {v : ℕ // v = Nat.mul (PrimePowerAP.ScalarLayers.trim (Even4AP.width 84) (Even4AP.span 84 1) (base.data (Even4AP.width 84) 19)) 1} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def c1Word20 : {v : ℕ // v = Nat.mul (PrimePowerAP.ScalarLayers.trim (Even4AP.width 84) (Even4AP.span 84 1) (base.data (Even4AP.width 84) 20)) 1} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def c1Word21 : {v : ℕ // v = Nat.mul (PrimePowerAP.ScalarLayers.trim (Even4AP.width 84) (Even4AP.span 84 1) (base.data (Even4AP.width 84) 21)) 1} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def c1Word22 : {v : ℕ // v = Nat.mul (PrimePowerAP.ScalarLayers.trim (Even4AP.width 84) (Even4AP.span 84 1) (base.data (Even4AP.width 84) 22)) 1} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def c1Word23 : {v : ℕ // v = Nat.mul (PrimePowerAP.ScalarLayers.trim (Even4AP.width 84) (Even4AP.span 84 1) (base.data (Even4AP.width 84) 23)) 1} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

private theorem range_24 : List.range 24 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23] := by decide

noncomputable def c1 : Even4AP.ScalarLayersEven.Rows20 84 1 :=
  Even4AP.ScalarLayersEven.startRows20 hq base [c1Word0.val, c1Word1.val, c1Word2.val, c1Word3.val, c1Word4.val, c1Word5.val, c1Word6.val, c1Word7.val, c1Word8.val, c1Word9.val, c1Word10.val, c1Word11.val, c1Word12.val, c1Word13.val, c1Word14.val, c1Word15.val, c1Word16.val, c1Word17.val, c1Word18.val, c1Word19.val, c1Word20.val, c1Word21.val, c1Word22.val, c1Word23.val] (by
    rw [Even4AP.ScalarLayersEven.startWords20, show Even4AP.GroupEven.size 84 = 24 by decide, range_24]
    simp only [List.map_cons, List.map_nil, c1Word0.property, c1Word1.property, c1Word2.property, c1Word3.property, c1Word4.property, c1Word5.property, c1Word6.property, c1Word7.property, c1Word8.property, c1Word9.property, c1Word10.property, c1Word11.property, c1Word12.property, c1Word13.property, c1Word14.property, c1Word15.property, c1Word16.property, c1Word17.property, c1Word18.property, c1Word19.property, c1Word20.property, c1Word21.property, c1Word22.property, c1Word23.property])

end
end Even4AP.Q84Hist
