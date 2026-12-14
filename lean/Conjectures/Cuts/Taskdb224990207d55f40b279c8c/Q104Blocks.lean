import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Cyclic
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Hadamard
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.HistogramTools
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.NodeBoxes
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Rank
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Seventh
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.SlabData
import Conjectures.Cuts.Taskdb224990207d55f40b279c8c.EvenBand

namespace Even4AP.Q104Hist
open PrimePowerAP PrimePowerAP.SharedBand PrimePowerAP.RotateRows PrimePowerAP.FastRows
open Even4AP.HistBankEven Even4AP.SwarGEven Even4AP.EvenBand CommonBands
noncomputable section

private theorem hq : Even4AP.Good20 104 := by simp [Even4AP.Good20]
private abbrev B := Block20 104
private theorem h_e (t i : ℕ) :
    HistTile.e 9 (HistBank.startBinAt 9 (4 * t) + 2 * (2 * i)) =
    e20 104 (startBinAt20 104 t + i) := by
  rw [show 2 * (2 * i) = 4 * i by omega]
  exact e_groupEven (q := 104) (r := 4) hq (by decide) (by decide) (by decide) t i
private def ms {k t : ℕ} (a : SharedBand.Block (8 + k) (fun i => HistTile.e 9 (HistBank.startBinAt 9 (4 * t) + 2 * (2 * i))))
    (v : Cache (permuteEven 104 k (SingleGap.project 104 a)))
    (hk : k < 8 := by decide)
    (h1 : SingleGap.atMostOne a = true := by decide +kernel)
    (h2 : tightCycles 104 a.width ≤ 256 := by decide +kernel) : B k t :=
  fromBandEven hq hk a (h_e t) (restoreSingleGapEven (permuteEven 104 k) hq a h1 h2 v) h2
private def mw {k t : ℕ} (a : SharedBand.Block (8 + k) (fun i => HistTile.e 9 (HistBank.startBinAt 9 (4 * t) + 2 * (2 * i))))
    (v : Cache (permuteEven 104 k (swProjectEven 104 a)))
    (hk : k < 8 := by decide)
    (h1 : SmallWindow.cap 104 a = true := by decide +kernel)
    (h2 : tightCycles 104 a.width ≤ 256 := by decide +kernel) : B k t :=
  fromBandEven hq hk a (h_e t) (restoreSmallWindowEven (permuteEven 104 k) hq a h1 h2 v) h2
private def mf {k t : ℕ} (a : SharedBand.Block (8 + k) (fun i => HistTile.e 9 (HistBank.startBinAt 9 (4 * t) + 2 * (2 * i))))
    (v : Cache (permuteEven 104 k (projectedEven 104 a)))
    (hk : k < 8 := by decide)
    (h2 : tightCycles 104 a.width ≤ 256 := by decide +kernel) : B k t :=
  fromBandEven hq hk a (h_e t) v h2

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b0 : B 5 0 := ms ub0k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b1 : B 5 32 := ms ub128k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b2 : B 5 64 := ms ub256k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b3 : B 5 96 := ms ub384k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b4 : B 5 128 := ms ub512k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b5 : B 5 160 := ms ub640k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b6 : B 5 192 := ms ub768k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b7 : B 5 224 := ms ub896k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b8 : B 5 256 := ms ub1024k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b9 : B 5 288 := ms ub1152k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b10 : B 5 320 := ms ub1280k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b11 : B 5 352 := ms ub1408k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b12 : B 5 384 := ms ub1536k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b13 : B 5 416 := ms ub1664k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b14 : B 5 448 := ms ub1792k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b15 : B 5 480 := ms ub1920k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b16 : B 5 512 := ms ub2048k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b17 : B 5 544 := ms ub2176k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b18 : B 5 576 := ms ub2304k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b19 : B 5 608 := ms ub2432k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b20 : B 5 640 := ms ub2560k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b21 : B 5 672 := ms ub2688k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b22 : B 5 704 := ms ub2816k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b23 : B 5 736 := ms ub2944k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b24 : B 5 768 := ms ub3072k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b25 : B 5 800 := ms ub3200k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b26 : B 5 832 := ms ub3328k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b27 : B 5 864 := ms ub3456k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b28 : B 5 896 := ms ub3584k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b29 : B 5 928 := ms ub3712k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b30 : B 5 960 := ms ub3840k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b31 : B 5 992 := ms ub3968k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b32 : B 5 1024 := ms ub4096k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b33 : B 5 1056 := ms ub4224k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b34 : B 5 1088 := ms ub4352k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b35 : B 5 1120 := ms ub4480k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b36 : B 5 1152 := ms ub4608k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b37 : B 5 1184 := ms ub4736k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b38 : B 5 1216 := ms ub4864k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b39 : B 5 1248 := ms ub4992k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b40 : B 5 1280 := ms ub5120k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b41 : B 5 1312 := ms ub5248k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b42 : B 5 1344 := ms ub5376k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b43 : B 5 1376 := ms ub5504k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b44 : B 5 1408 := ms ub5632k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b45 : B 5 1440 := ms ub5760k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b46 : B 5 1472 := ms ub5888k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b47 : B 5 1504 := ms ub6016k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b48 : B 5 1536 := ms ub6144k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b49 : B 5 1568 := ms ub6272k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b50 : B 5 1600 := ms ub6400k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b51 : B 5 1632 := ms ub6528k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b52 : B 5 1664 := ms ub6656k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b53 : B 5 1696 := ms ub6784k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b54 : B 5 1728 := ms ub6912k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b55 : B 5 1760 := ms ub7040k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b56 : B 5 1792 := ms ub7168k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b57 : B 5 1824 := ms ub7296k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b58 : B 5 1856 := ms ub7424k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b59 : B 5 1888 := ms ub7552k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b60 : B 5 1920 := ms ub7680k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b61 : B 5 1952 := ms ub7808k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b62 : B 5 1984 := ms ub7936k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b63 : B 5 2016 := ms ub8064k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b64 : B 5 2048 := ms ub8192k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b65 : B 5 2080 := ms ub8320k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b66 : B 5 2112 := ms ub8448k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b67 : B 5 2144 := ms ub8576k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b68 : B 5 2176 := ms ub8704k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b69 : B 5 2208 := ms ub8832k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b70 : B 5 2240 := ms ub8960k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b71 : B 5 2272 := ms ub9088k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b72 : B 5 2304 := ms ub9216k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b73 : B 5 2336 := ms ub9344k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b74 : B 5 2368 := ms ub9472k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b75 : B 5 2400 := ms ub9600k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b76 : B 5 2432 := ms ub9728k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b77 : B 5 2464 := ms ub9856k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b78 : B 5 2496 := ms ub9984k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b79 : B 5 2528 := ms ub10112k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b80 : B 5 2560 := ms ub10240k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b81 : B 5 2592 := ms ub10368k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b82 : B 5 2624 := ms ub10496k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b83 : B 5 2656 := ms ub10624k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b84 : B 5 2688 := ms ub10752k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b85 : B 5 2720 := ms ub10880k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b86 : B 5 2752 := ms ub11008k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b87 : B 5 2784 := ms ub11136k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b88 : B 5 2816 := ms ub11264k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b89 : B 5 2848 := ms ub11392k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b90 : B 5 2880 := ms ub11520k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b91 : B 5 2912 := ms ub11648k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b92 : B 5 2944 := ms ub11776k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b93 : B 5 2976 := ms ub11904k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b94 : B 5 3008 := ms ub12032k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b95 : B 5 3040 := ms ub12160k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b96 : B 5 3072 := ms ub12288k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b97 : B 5 3104 := ms ub12416k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b98 : B 5 3136 := ms ub12544k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b99 : B 5 3168 := ms ub12672k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b100 : B 5 3200 := ms ub12800k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b101 : B 5 3232 := ms ub12928k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b102 : B 5 3264 := ms ub13056k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b103 : B 5 3296 := ms ub13184k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b104 : B 5 3328 := ms ub13312k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b105 : B 5 3360 := ms ub13440k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b106 : B 5 3392 := ms ub13568k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b107 : B 5 3424 := ms ub13696k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b108 : B 5 3456 := ms ub13824k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b109 : B 5 3488 := ms ub13952k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b110 : B 5 3520 := ms ub14080k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b111 : B 5 3552 := ms ub14208k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b112 : B 5 3584 := ms ub14336k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b113 : B 5 3616 := ms ub14464k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b114 : B 5 3648 := ms ub14592k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b115 : B 5 3680 := ms ub14720k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b116 : B 5 3712 := ms ub14848k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b117 : B 5 3744 := ms ub14976k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b118 : B 5 3776 := ms ub15104k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b119 : B 5 3808 := ms ub15232k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b120 : B 5 3840 := ms ub15360k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b121 : B 5 3872 := ms ub15488k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b122 : B 5 3904 := ms ub15616k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b123 : B 5 3936 := ms ub15744k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b124 : B 5 3968 := ms ub15872k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b125 : B 5 4000 := ms ub16000k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b126 : B 5 4032 := ms ub16128k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b127 : B 5 4064 := ms ub16256k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b128 : B 5 4096 := mw ub16384k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b129 : B 5 4128 := mw ub16512k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b130 : B 5 4160 := mw ub16640k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b131 : B 5 4192 := mw ub16768k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b132 : B 5 4224 := mw ub16896k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b133 : B 5 4256 := mw ub17024k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b134 : B 5 4288 := mw ub17152k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b135 : B 5 4320 := mw ub17280k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b136 : B 5 4352 := mw ub17408k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b137 : B 5 4384 := mw ub17536k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b138 : B 5 4416 := mw ub17664k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b139 : B 5 4448 := mw ub17792k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b140 : B 5 4480 := mw ub17920k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b141 : B 5 4512 := mw ub18048k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b142 : B 5 4544 := mw ub18176k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b143 : B 5 4576 := mw ub18304k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b144 : B 5 4608 := mw ub18432k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b145 : B 5 4640 := mw ub18560k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b146 : B 5 4672 := mw ub18688k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b147 : B 5 4704 := mw ub18816k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b148 : B 5 4736 := mw ub18944k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b149 : B 5 4768 := mw ub19072k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b150 : B 5 4800 := mw ub19200k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b151 : B 5 4832 := mw ub19328k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b152 : B 5 4864 := mw ub19456k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b153 : B 5 4896 := mw ub19584k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b154 : B 5 4928 := mw ub19712k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b155 : B 5 4960 := mw ub19840k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b156 : B 5 4992 := mw ub19968k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b157 : B 5 5024 := mw ub20096k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b158 : B 5 5056 := mw ub20224k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b159 : B 5 5088 := mw ub20352k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b160 : B 5 5120 := mw ub20480k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b161 : B 5 5152 := mw ub20608k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b162 : B 5 5184 := mw ub20736k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b163 : B 5 5216 := mw ub20864k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b164 : B 5 5248 := mw ub20992k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b165 : B 5 5280 := mw ub21120k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b166 : B 5 5312 := mw ub21248k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b167 : B 5 5344 := mw ub21376k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b168 : B 5 5376 := mw ub21504k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b169 : B 5 5408 := mw ub21632k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b170 : B 5 5440 := mw ub21760k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b171 : B 5 5472 := mw ub21888k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b172 : B 5 5504 := mw ub22016k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b173 : B 5 5536 := mw ub22144k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b174 : B 5 5568 := mw ub22272k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b175 : B 5 5600 := mw ub22400k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b176 : B 5 5632 := mw ub22528k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b177 : B 5 5664 := mw ub22656k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b178 : B 5 5696 := mw ub22784k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b179 : B 5 5728 := mw ub22912k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b180 : B 5 5760 := mw ub23040k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b181 : B 5 5792 := mw ub23168k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b182 : B 5 5824 := mw ub23296k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b183 : B 5 5856 := mw ub23424k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b184 : B 5 5888 := mw ub23552k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b185 : B 5 5920 := mw ub23680k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b186 : B 5 5952 := mw ub23808k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b187 : B 5 5984 := mw ub23936k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b188 : B 5 6016 := mw ub24064k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b189 : B 5 6048 := mw ub24192k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b190 : B 5 6080 := mw ub24320k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b191 : B 5 6112 := mw ub24448k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b192 : B 5 6144 := mw ub24576k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b193 : B 5 6176 := mw ub24704k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b194 : B 5 6208 := mw ub24832k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b195 : B 5 6240 := mw ub24960k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b196 : B 5 6272 := mw ub25088k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b197 : B 5 6304 := mw ub25216k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b198 : B 5 6336 := mw ub25344k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b199 : B 5 6368 := mw ub25472k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b200 : B 5 6400 := mw ub25600k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b201 : B 5 6432 := mw ub25728k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b202 : B 5 6464 := mf ub25856k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b203 : B 5 6496 := mf ub25984k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b204 : B 5 6528 := mf ub26112k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b205 : B 5 6560 := mf ub26240k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b206 : B 5 6592 := mf ub26368k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b207 : B 5 6624 := mf ub26496k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b208 : B 5 6656 := mf ub26624k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b209 : B 5 6688 := mf ub26752k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b210 : B 5 6720 := mf ub26880k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b211 : B 5 6752 := mf ub27008k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b212 : B 5 6784 := mf ub27136k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b213 : B 5 6816 := mf ub27264k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b214 : B 5 6848 := mf ub27392k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b215 : B 5 6880 := mf ub27520k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b216 : B 5 6912 := mf ub27648k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b217 : B 5 6944 := mf ub27776k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b218 : B 5 6976 := mf ub27904k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b219 : B 5 7008 := mf ub28032k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b220 : B 5 7040 := mf ub28160k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b221 : B 5 7072 := mf ub28288k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b222 : B 5 7104 := mf ub28416k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b223 : B 5 7136 := mf ub28544k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b224 : B 5 7168 := mf ub28672k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b225 : B 5 7200 := mf ub28800k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b226 : B 5 7232 := mf ub28928k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b227 : B 5 7264 := mf ub29056k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b228 : B 5 7296 := mf ub29184k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b229 : B 5 7328 := mf ub29312k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b230 : B 5 7360 := mf ub29440k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b231 : B 5 7392 := mf ub29568k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b232 : B 5 7424 := mf ub29696k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b233 : B 5 7456 := mf ub29824k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b234 : B 5 7488 := mf ub29952k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b235 : B 5 7520 := mf ub30080k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b236 : B 5 7552 := mf ub30208k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b237 : B 5 7584 := mf ub30336k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b238 : B 5 7616 := mf ub30464k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b239 : B 5 7648 := mf ub30592k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b240 : B 5 7680 := mf ub30720k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b241 : B 5 7712 := mf ub30848k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b242 : B 5 7744 := mf ub30976k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b243 : B 5 7776 := mf ub31104k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b244 : B 5 7808 := mf ub31232k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b245 : B 4 7840 := mf ub31360k6 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b246 : B 4 7856 := mf ub31424k6 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b247 : B 4 7872 := mf ub31488k6 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b248 : B 4 7888 := mf ub31552k6 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b249 : B 4 7904 := mf ub31616k6 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b250 : B 4 7920 := mf ub31680k6 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b251 : B 4 7936 := mf ub31744k6 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b252 : B 4 7952 := mf ub31808k6 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b253 : B 4 7968 := mf ub31872k6 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b254 : B 4 7984 := mf ub31936k6 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b255 : B 4 8000 := mf ub32000k6 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b256 : B 4 8016 := mf ub32064k6 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b257 : B 4 8032 := mf ub32128k6 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b258 : B 4 8048 := mf ub32192k6 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b259 : B 4 8064 := mf ub32256k6 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b260 : B 4 8080 := mf ub32320k6 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b261 : B 4 8096 := mf ub32384k6 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b262 : B 4 8112 := mf ub32448k6 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b263 : B 4 8128 := mf ub32512k6 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b264 : B 4 8144 := mf ub32576k6 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b265 : B 4 8160 := mf ub32640k6 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b266 : B 4 8176 := mf ub32704k6 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b267 : B 3 8192 := mf ub32768k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b268 : B 3 8200 := mf ub32800k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b269 : B 3 8208 := mf ub32832k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b270 : B 3 8216 := mf ub32864k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b271 : B 3 8224 := mf ub32896k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b272 : B 3 8232 := mf ub32928k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b273 : B 3 8240 := mf ub32960k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b274 : B 3 8248 := mf ub32992k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b275 : B 3 8256 := mf ub33024k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b276 : B 3 8264 := mf ub33056k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b277 : B 3 8272 := mf ub33088k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b278 : B 3 8280 := mf ub33120k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b279 : B 3 8288 := mf ub33152k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b280 : B 3 8296 := mf ub33184k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b281 : B 3 8304 := mf ub33216k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b282 : B 3 8312 := mf ub33248k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b283 : B 3 8320 := mf ub33280k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b284 : B 3 8328 := mf ub33312k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b285 : B 3 8336 := mf ub33344k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b286 : B 3 8344 := mf ub33376k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b287 : B 3 8352 := mf ub33408k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b288 : B 3 8360 := mf ub33440k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b289 : B 3 8368 := mf ub33472k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b290 : B 3 8376 := mf ub33504k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b291 : B 3 8384 := mf ub33536k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b292 : B 3 8392 := mf ub33568k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b293 : B 3 8400 := mf ub33600k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b294 : B 3 8408 := mf ub33632k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b295 : B 3 8416 := mf ub33664k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b296 : B 3 8424 := mf ub33696k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b297 : B 3 8432 := mf ub33728k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b298 : B 3 8440 := mf ub33760k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b299 : B 3 8448 := mf ub33792k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b300 : B 3 8456 := mf ub33824k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b301 : B 3 8464 := mf ub33856k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b302 : B 3 8472 := mf ub33888k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b303 : B 3 8480 := mf ub33920k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b304 : B 3 8488 := mf ub33952k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b305 : B 3 8496 := mf ub33984k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b306 : B 3 8504 := mf ub34016k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b307 : B 3 8512 := mf ub34048k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b308 : B 3 8520 := mf ub34080k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b309 : B 3 8528 := mf ub34112k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b310 : B 3 8536 := mf ub34144k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b311 : B 3 8544 := mf ub34176k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b312 : B 2 8552 := mf ub34208k4 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b313 : B 2 8556 := mf ub34224k4 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b314 : B 2 8560 := mf ub34240k4 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b315 : B 2 8564 := mf ub34256k4 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b316 : B 2 8568 := mf ub34272k4 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b317 : B 2 8572 := mf ub34288k4 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b318 : B 2 8576 := mf ub34304k4 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b319 : B 2 8580 := mf ub34320k4 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b320 : B 2 8584 := mf ub34336k4 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b321 : B 2 8588 := mf ub34352k4 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b322 : B 2 8592 := mf ub34368k4 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b323 : B 2 8596 := mf ub34384k4 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b324 : B 2 8600 := mf ub34400k4 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b325 : B 2 8604 := mf ub34416k4 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b326 : B 2 8608 := mf ub34432k4 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b327 : B 2 8612 := mf ub34448k4 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b328 : B 2 8616 := mf ub34464k4 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b329 : B 2 8620 := mf ub34480k4 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b330 : B 2 8624 := mf ub34496k4 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b331 : B 2 8628 := mf ub34512k4 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b332 : B 2 8632 := mf ub34528k4 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b333 : B 2 8636 := mf ub34544k4 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b334 : B 2 8640 := mf ub34560k4 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b335 : B 2 8644 := mf ub34576k4 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b336 : B 2 8648 := mf ub34592k4 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b337 : B 2 8652 := mf ub34608k4 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b338 : B 2 8656 := mf ub34624k4 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b339 : B 2 8660 := mf ub34640k4 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b340 : B 2 8664 := mf ub34656k4 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b341 : B 2 8668 := mf ub34672k4 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b342 : B 2 8672 := mf ub34688k4 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b343 : B 2 8676 := mf ub34704k4 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b344 : B 2 8680 := mf ub34720k4 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b345 : B 0 8684 := mf ub34736k2 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)

private def j0 : B 6 0 := join20 b0 b1
private def j1 : B 6 64 := join20 b2 b3
private def j2 : B 7 0 := join20 j0 j1
private def j3 : B 6 128 := join20 b4 b5
private def j4 : B 6 192 := join20 b6 b7
private def j5 : B 7 128 := join20 j3 j4
private def j6 : B 8 0 := join20 j2 j5
private def j7 : B 6 256 := join20 b8 b9
private def j8 : B 6 320 := join20 b10 b11
private def j9 : B 7 256 := join20 j7 j8
private def j10 : B 6 384 := join20 b12 b13
private def j11 : B 6 448 := join20 b14 b15
private def j12 : B 7 384 := join20 j10 j11
private def j13 : B 8 256 := join20 j9 j12
private def j14 : B 9 0 := join20 j6 j13
private def j15 : B 6 512 := join20 b16 b17
private def j16 : B 6 576 := join20 b18 b19
private def j17 : B 7 512 := join20 j15 j16
private def j18 : B 6 640 := join20 b20 b21
private def j19 : B 6 704 := join20 b22 b23
private def j20 : B 7 640 := join20 j18 j19
private def j21 : B 8 512 := join20 j17 j20
private def j22 : B 6 768 := join20 b24 b25
private def j23 : B 6 832 := join20 b26 b27
private def j24 : B 7 768 := join20 j22 j23
private def j25 : B 6 896 := join20 b28 b29
private def j26 : B 6 960 := join20 b30 b31
private def j27 : B 7 896 := join20 j25 j26
private def j28 : B 8 768 := join20 j24 j27
private def j29 : B 9 512 := join20 j21 j28
private def j30 : B 10 0 := join20 j14 j29
private def j31 : B 6 1024 := join20 b32 b33
private def j32 : B 6 1088 := join20 b34 b35
private def j33 : B 7 1024 := join20 j31 j32
private def j34 : B 6 1152 := join20 b36 b37
private def j35 : B 6 1216 := join20 b38 b39
private def j36 : B 7 1152 := join20 j34 j35
private def j37 : B 8 1024 := join20 j33 j36
private def j38 : B 6 1280 := join20 b40 b41
private def j39 : B 6 1344 := join20 b42 b43
private def j40 : B 7 1280 := join20 j38 j39
private def j41 : B 6 1408 := join20 b44 b45
private def j42 : B 6 1472 := join20 b46 b47
private def j43 : B 7 1408 := join20 j41 j42
private def j44 : B 8 1280 := join20 j40 j43
private def j45 : B 9 1024 := join20 j37 j44
private def j46 : B 6 1536 := join20 b48 b49
private def j47 : B 6 1600 := join20 b50 b51
private def j48 : B 7 1536 := join20 j46 j47
private def j49 : B 6 1664 := join20 b52 b53
private def j50 : B 6 1728 := join20 b54 b55
private def j51 : B 7 1664 := join20 j49 j50
private def j52 : B 8 1536 := join20 j48 j51
private def j53 : B 6 1792 := join20 b56 b57
private def j54 : B 6 1856 := join20 b58 b59
private def j55 : B 7 1792 := join20 j53 j54
private def j56 : B 6 1920 := join20 b60 b61
private def j57 : B 6 1984 := join20 b62 b63
private def j58 : B 7 1920 := join20 j56 j57
private def j59 : B 8 1792 := join20 j55 j58
private def j60 : B 9 1536 := join20 j52 j59
private def j61 : B 10 1024 := join20 j45 j60
private def j62 : B 11 0 := join20 j30 j61
private def j63 : B 6 2048 := join20 b64 b65
private def j64 : B 6 2112 := join20 b66 b67
private def j65 : B 7 2048 := join20 j63 j64
private def j66 : B 6 2176 := join20 b68 b69
private def j67 : B 6 2240 := join20 b70 b71
private def j68 : B 7 2176 := join20 j66 j67
private def j69 : B 8 2048 := join20 j65 j68
private def j70 : B 6 2304 := join20 b72 b73
private def j71 : B 6 2368 := join20 b74 b75
private def j72 : B 7 2304 := join20 j70 j71
private def j73 : B 6 2432 := join20 b76 b77
private def j74 : B 6 2496 := join20 b78 b79
private def j75 : B 7 2432 := join20 j73 j74
private def j76 : B 8 2304 := join20 j72 j75
private def j77 : B 9 2048 := join20 j69 j76
private def j78 : B 6 2560 := join20 b80 b81
private def j79 : B 6 2624 := join20 b82 b83
private def j80 : B 7 2560 := join20 j78 j79
private def j81 : B 6 2688 := join20 b84 b85
private def j82 : B 6 2752 := join20 b86 b87
private def j83 : B 7 2688 := join20 j81 j82
private def j84 : B 8 2560 := join20 j80 j83
private def j85 : B 6 2816 := join20 b88 b89
private def j86 : B 6 2880 := join20 b90 b91
private def j87 : B 7 2816 := join20 j85 j86
private def j88 : B 6 2944 := join20 b92 b93
private def j89 : B 6 3008 := join20 b94 b95
private def j90 : B 7 2944 := join20 j88 j89
private def j91 : B 8 2816 := join20 j87 j90
private def j92 : B 9 2560 := join20 j84 j91
private def j93 : B 10 2048 := join20 j77 j92
private def j94 : B 6 3072 := join20 b96 b97
private def j95 : B 6 3136 := join20 b98 b99
private def j96 : B 7 3072 := join20 j94 j95
private def j97 : B 6 3200 := join20 b100 b101
private def j98 : B 6 3264 := join20 b102 b103
private def j99 : B 7 3200 := join20 j97 j98
private def j100 : B 8 3072 := join20 j96 j99
private def j101 : B 6 3328 := join20 b104 b105
private def j102 : B 6 3392 := join20 b106 b107
private def j103 : B 7 3328 := join20 j101 j102
private def j104 : B 6 3456 := join20 b108 b109
private def j105 : B 6 3520 := join20 b110 b111
private def j106 : B 7 3456 := join20 j104 j105
private def j107 : B 8 3328 := join20 j103 j106
private def j108 : B 9 3072 := join20 j100 j107
private def j109 : B 6 3584 := join20 b112 b113
private def j110 : B 6 3648 := join20 b114 b115
private def j111 : B 7 3584 := join20 j109 j110
private def j112 : B 6 3712 := join20 b116 b117
private def j113 : B 6 3776 := join20 b118 b119
private def j114 : B 7 3712 := join20 j112 j113
private def j115 : B 8 3584 := join20 j111 j114
private def j116 : B 6 3840 := join20 b120 b121
private def j117 : B 6 3904 := join20 b122 b123
private def j118 : B 7 3840 := join20 j116 j117
private def j119 : B 6 3968 := join20 b124 b125
private def j120 : B 6 4032 := join20 b126 b127
private def j121 : B 7 3968 := join20 j119 j120
private def j122 : B 8 3840 := join20 j118 j121
private def j123 : B 9 3584 := join20 j115 j122
private def j124 : B 10 3072 := join20 j108 j123
private def j125 : B 11 2048 := join20 j93 j124
private def j126 : B 12 0 := join20 j62 j125
private def j127 : B 6 4096 := join20 b128 b129
private def j128 : B 6 4160 := join20 b130 b131
private def j129 : B 7 4096 := join20 j127 j128
private def j130 : B 6 4224 := join20 b132 b133
private def j131 : B 6 4288 := join20 b134 b135
private def j132 : B 7 4224 := join20 j130 j131
private def j133 : B 8 4096 := join20 j129 j132
private def j134 : B 6 4352 := join20 b136 b137
private def j135 : B 6 4416 := join20 b138 b139
private def j136 : B 7 4352 := join20 j134 j135
private def j137 : B 6 4480 := join20 b140 b141
private def j138 : B 6 4544 := join20 b142 b143
private def j139 : B 7 4480 := join20 j137 j138
private def j140 : B 8 4352 := join20 j136 j139
private def j141 : B 9 4096 := join20 j133 j140
private def j142 : B 6 4608 := join20 b144 b145
private def j143 : B 6 4672 := join20 b146 b147
private def j144 : B 7 4608 := join20 j142 j143
private def j145 : B 6 4736 := join20 b148 b149
private def j146 : B 6 4800 := join20 b150 b151
private def j147 : B 7 4736 := join20 j145 j146
private def j148 : B 8 4608 := join20 j144 j147
private def j149 : B 6 4864 := join20 b152 b153
private def j150 : B 6 4928 := join20 b154 b155
private def j151 : B 7 4864 := join20 j149 j150
private def j152 : B 6 4992 := join20 b156 b157
private def j153 : B 6 5056 := join20 b158 b159
private def j154 : B 7 4992 := join20 j152 j153
private def j155 : B 8 4864 := join20 j151 j154
private def j156 : B 9 4608 := join20 j148 j155
private def j157 : B 10 4096 := join20 j141 j156
private def j158 : B 6 5120 := join20 b160 b161
private def j159 : B 6 5184 := join20 b162 b163
private def j160 : B 7 5120 := join20 j158 j159
private def j161 : B 6 5248 := join20 b164 b165
private def j162 : B 6 5312 := join20 b166 b167
private def j163 : B 7 5248 := join20 j161 j162
private def j164 : B 8 5120 := join20 j160 j163
private def j165 : B 6 5376 := join20 b168 b169
private def j166 : B 6 5440 := join20 b170 b171
private def j167 : B 7 5376 := join20 j165 j166
private def j168 : B 6 5504 := join20 b172 b173
private def j169 : B 6 5568 := join20 b174 b175
private def j170 : B 7 5504 := join20 j168 j169
private def j171 : B 8 5376 := join20 j167 j170
private def j172 : B 9 5120 := join20 j164 j171
private def j173 : B 6 5632 := join20 b176 b177
private def j174 : B 6 5696 := join20 b178 b179
private def j175 : B 7 5632 := join20 j173 j174
private def j176 : B 6 5760 := join20 b180 b181
private def j177 : B 6 5824 := join20 b182 b183
private def j178 : B 7 5760 := join20 j176 j177
private def j179 : B 8 5632 := join20 j175 j178
private def j180 : B 6 5888 := join20 b184 b185
private def j181 : B 6 5952 := join20 b186 b187
private def j182 : B 7 5888 := join20 j180 j181
private def j183 : B 6 6016 := join20 b188 b189
private def j184 : B 6 6080 := join20 b190 b191
private def j185 : B 7 6016 := join20 j183 j184
private def j186 : B 8 5888 := join20 j182 j185
private def j187 : B 9 5632 := join20 j179 j186
private def j188 : B 10 5120 := join20 j172 j187
private def j189 : B 11 4096 := join20 j157 j188
private def j190 : B 6 6144 := join20 b192 b193
private def j191 : B 6 6208 := join20 b194 b195
private def j192 : B 7 6144 := join20 j190 j191
private def j193 : B 6 6272 := join20 b196 b197
private def j194 : B 6 6336 := join20 b198 b199
private def j195 : B 7 6272 := join20 j193 j194
private def j196 : B 8 6144 := join20 j192 j195
private def j197 : B 6 6400 := join20 b200 b201
private def j198 : B 6 6464 := join20 b202 b203
private def j199 : B 7 6400 := join20 j197 j198
private def j200 : B 6 6528 := join20 b204 b205
private def j201 : B 6 6592 := join20 b206 b207
private def j202 : B 7 6528 := join20 j200 j201
private def j203 : B 8 6400 := join20 j199 j202
private def j204 : B 9 6144 := join20 j196 j203
private def j205 : B 6 6656 := join20 b208 b209
private def j206 : B 6 6720 := join20 b210 b211
private def j207 : B 7 6656 := join20 j205 j206
private def j208 : B 6 6784 := join20 b212 b213
private def j209 : B 6 6848 := join20 b214 b215
private def j210 : B 7 6784 := join20 j208 j209
private def j211 : B 8 6656 := join20 j207 j210
private def j212 : B 6 6912 := join20 b216 b217
private def j213 : B 6 6976 := join20 b218 b219
private def j214 : B 7 6912 := join20 j212 j213
private def j215 : B 6 7040 := join20 b220 b221
private def j216 : B 6 7104 := join20 b222 b223
private def j217 : B 7 7040 := join20 j215 j216
private def j218 : B 8 6912 := join20 j214 j217
private def j219 : B 9 6656 := join20 j211 j218
private def j220 : B 10 6144 := join20 j204 j219
private def j221 : B 6 7168 := join20 b224 b225
private def j222 : B 6 7232 := join20 b226 b227
private def j223 : B 7 7168 := join20 j221 j222
private def j224 : B 6 7296 := join20 b228 b229
private def j225 : B 6 7360 := join20 b230 b231
private def j226 : B 7 7296 := join20 j224 j225
private def j227 : B 8 7168 := join20 j223 j226
private def j228 : B 6 7424 := join20 b232 b233
private def j229 : B 6 7488 := join20 b234 b235
private def j230 : B 7 7424 := join20 j228 j229
private def j231 : B 6 7552 := join20 b236 b237
private def j232 : B 6 7616 := join20 b238 b239
private def j233 : B 7 7552 := join20 j231 j232
private def j234 : B 8 7424 := join20 j230 j233
private def j235 : B 9 7168 := join20 j227 j234
private def j236 : B 6 7680 := join20 b240 b241
private def j237 : B 6 7744 := join20 b242 b243
private def j238 : B 7 7680 := join20 j236 j237
private def j239 : B 5 7840 := join20 b245 b246
private def j240 : B 6 7808 := join20 b244 j239
private def j241 : B 5 7872 := join20 b247 b248
private def j242 : B 5 7904 := join20 b249 b250
private def j243 : B 6 7872 := join20 j241 j242
private def j244 : B 7 7808 := join20 j240 j243
private def j245 : B 8 7680 := join20 j238 j244
private def j246 : B 5 7936 := join20 b251 b252
private def j247 : B 5 7968 := join20 b253 b254
private def j248 : B 6 7936 := join20 j246 j247
private def j249 : B 5 8000 := join20 b255 b256
private def j250 : B 5 8032 := join20 b257 b258
private def j251 : B 6 8000 := join20 j249 j250
private def j252 : B 7 7936 := join20 j248 j251
private def j253 : B 5 8064 := join20 b259 b260
private def j254 : B 5 8096 := join20 b261 b262
private def j255 : B 6 8064 := join20 j253 j254
private def j256 : B 5 8128 := join20 b263 b264
private def j257 : B 5 8160 := join20 b265 b266
private def j258 : B 6 8128 := join20 j256 j257
private def j259 : B 7 8064 := join20 j255 j258
private def j260 : B 8 7936 := join20 j252 j259
private def j261 : B 9 7680 := join20 j245 j260
private def j262 : B 10 7168 := join20 j235 j261
private def j263 : B 11 6144 := join20 j220 j262
private def j264 : B 12 4096 := join20 j189 j263
private def j265 : B 13 0 := join20 j126 j264
private def j266 : B 4 8192 := join20 b267 b268
private def j267 : B 4 8208 := join20 b269 b270
private def j268 : B 5 8192 := join20 j266 j267
private def j269 : B 4 8224 := join20 b271 b272
private def j270 : B 4 8240 := join20 b273 b274
private def j271 : B 5 8224 := join20 j269 j270
private def j272 : B 6 8192 := join20 j268 j271
private def j273 : B 4 8256 := join20 b275 b276
private def j274 : B 4 8272 := join20 b277 b278
private def j275 : B 5 8256 := join20 j273 j274
private def j276 : B 4 8288 := join20 b279 b280
private def j277 : B 4 8304 := join20 b281 b282
private def j278 : B 5 8288 := join20 j276 j277
private def j279 : B 6 8256 := join20 j275 j278
private def j280 : B 7 8192 := join20 j272 j279
private def j281 : B 4 8320 := join20 b283 b284
private def j282 : B 4 8336 := join20 b285 b286
private def j283 : B 5 8320 := join20 j281 j282
private def j284 : B 4 8352 := join20 b287 b288
private def j285 : B 4 8368 := join20 b289 b290
private def j286 : B 5 8352 := join20 j284 j285
private def j287 : B 6 8320 := join20 j283 j286
private def j288 : B 4 8384 := join20 b291 b292
private def j289 : B 4 8400 := join20 b293 b294
private def j290 : B 5 8384 := join20 j288 j289
private def j291 : B 4 8416 := join20 b295 b296
private def j292 : B 4 8432 := join20 b297 b298
private def j293 : B 5 8416 := join20 j291 j292
private def j294 : B 6 8384 := join20 j290 j293
private def j295 : B 7 8320 := join20 j287 j294
private def j296 : B 8 8192 := join20 j280 j295
private def j297 : B 4 8448 := join20 b299 b300
private def j298 : B 4 8464 := join20 b301 b302
private def j299 : B 5 8448 := join20 j297 j298
private def j300 : B 4 8480 := join20 b303 b304
private def j301 : B 4 8496 := join20 b305 b306
private def j302 : B 5 8480 := join20 j300 j301
private def j303 : B 6 8448 := join20 j299 j302
private def j304 : B 4 8512 := join20 b307 b308
private def j305 : B 4 8528 := join20 b309 b310
private def j306 : B 5 8512 := join20 j304 j305
private def j307 : B 3 8552 := join20 b312 b313
private def j308 : B 4 8544 := join20 b311 j307
private def j309 : B 3 8560 := join20 b314 b315
private def j310 : B 3 8568 := join20 b316 b317
private def j311 : B 4 8560 := join20 j309 j310
private def j312 : B 5 8544 := join20 j308 j311
private def j313 : B 6 8512 := join20 j306 j312
private def j314 : B 7 8448 := join20 j303 j313
private def j315 : B 3 8576 := join20 b318 b319
private def j316 : B 3 8584 := join20 b320 b321
private def j317 : B 4 8576 := join20 j315 j316
private def j318 : B 3 8592 := join20 b322 b323
private def j319 : B 3 8600 := join20 b324 b325
private def j320 : B 4 8592 := join20 j318 j319
private def j321 : B 5 8576 := join20 j317 j320
private def j322 : B 3 8608 := join20 b326 b327
private def j323 : B 3 8616 := join20 b328 b329
private def j324 : B 4 8608 := join20 j322 j323
private def j325 : B 3 8624 := join20 b330 b331
private def j326 : B 3 8632 := join20 b332 b333
private def j327 : B 4 8624 := join20 j325 j326
private def j328 : B 5 8608 := join20 j324 j327
private def j329 : B 6 8576 := join20 j321 j328
private def j330 : B 3 8640 := join20 b334 b335
private def j331 : B 3 8648 := join20 b336 b337
private def j332 : B 4 8640 := join20 j330 j331
private def j333 : B 3 8656 := join20 b338 b339
private def j334 : B 3 8664 := join20 b340 b341
private def j335 : B 4 8656 := join20 j333 j334
private def j336 : B 5 8640 := join20 j332 j335
private def j337 : B 3 8672 := join20 b342 b343
private def e0 : B 0 8685 := empty20 hq (by decide)
private def j338 : B 1 8684 := join20 b345 e0
private def e1 : B 1 8686 := empty20 hq (by decide)
private def j339 : B 2 8684 := join20 j338 e1
private def j340 : B 3 8680 := join20 b344 j339
private def j341 : B 4 8672 := join20 j337 j340
private def e2 : B 4 8688 := empty20 hq (by decide)
private def j342 : B 5 8672 := join20 j341 e2
private def j343 : B 6 8640 := join20 j336 j342
private def j344 : B 7 8576 := join20 j329 j343
private def j345 : B 8 8448 := join20 j314 j344
private def j346 : B 9 8192 := join20 j296 j345
private def e3 : B 9 8704 := empty20 hq (by decide)
private def j347 : B 10 8192 := join20 j346 e3
private def e4 : B 10 9216 := empty20 hq (by decide)
private def j348 : B 11 8192 := join20 j347 e4
private def e5 : B 11 10240 := empty20 hq (by decide)
private def j349 : B 12 8192 := join20 j348 e5
private def e6 : B 12 12288 := empty20 hq (by decide)
private def j350 : B 13 8192 := join20 j349 e6
private def j351 : B 14 0 := join20 j265 j350

def root : B 14 0 := j351
def base : Even4AP.ScalarLayersEven.Input20 104 :=
  Even4AP.ScalarLayersEven.of_block20 hq root (by decide)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def c1Word0 : {v : ℕ // v = Nat.mul (PrimePowerAP.ScalarLayers.trim (Even4AP.width 104) (Even4AP.span 104 1) (base.data (Even4AP.width 104) 0)) 1} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def c1Word1 : {v : ℕ // v = Nat.mul (PrimePowerAP.ScalarLayers.trim (Even4AP.width 104) (Even4AP.span 104 1) (base.data (Even4AP.width 104) 1)) 1} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def c1Word2 : {v : ℕ // v = Nat.mul (PrimePowerAP.ScalarLayers.trim (Even4AP.width 104) (Even4AP.span 104 1) (base.data (Even4AP.width 104) 2)) 1} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def c1Word3 : {v : ℕ // v = Nat.mul (PrimePowerAP.ScalarLayers.trim (Even4AP.width 104) (Even4AP.span 104 1) (base.data (Even4AP.width 104) 3)) 1} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def c1Word4 : {v : ℕ // v = Nat.mul (PrimePowerAP.ScalarLayers.trim (Even4AP.width 104) (Even4AP.span 104 1) (base.data (Even4AP.width 104) 4)) 1} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def c1Word5 : {v : ℕ // v = Nat.mul (PrimePowerAP.ScalarLayers.trim (Even4AP.width 104) (Even4AP.span 104 1) (base.data (Even4AP.width 104) 5)) 1} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def c1Word6 : {v : ℕ // v = Nat.mul (PrimePowerAP.ScalarLayers.trim (Even4AP.width 104) (Even4AP.span 104 1) (base.data (Even4AP.width 104) 6)) 1} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def c1Word7 : {v : ℕ // v = Nat.mul (PrimePowerAP.ScalarLayers.trim (Even4AP.width 104) (Even4AP.span 104 1) (base.data (Even4AP.width 104) 7)) 1} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def c1Word8 : {v : ℕ // v = Nat.mul (PrimePowerAP.ScalarLayers.trim (Even4AP.width 104) (Even4AP.span 104 1) (base.data (Even4AP.width 104) 8)) 1} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def c1Word9 : {v : ℕ // v = Nat.mul (PrimePowerAP.ScalarLayers.trim (Even4AP.width 104) (Even4AP.span 104 1) (base.data (Even4AP.width 104) 9)) 1} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def c1Word10 : {v : ℕ // v = Nat.mul (PrimePowerAP.ScalarLayers.trim (Even4AP.width 104) (Even4AP.span 104 1) (base.data (Even4AP.width 104) 10)) 1} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def c1Word11 : {v : ℕ // v = Nat.mul (PrimePowerAP.ScalarLayers.trim (Even4AP.width 104) (Even4AP.span 104 1) (base.data (Even4AP.width 104) 11)) 1} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def c1Word12 : {v : ℕ // v = Nat.mul (PrimePowerAP.ScalarLayers.trim (Even4AP.width 104) (Even4AP.span 104 1) (base.data (Even4AP.width 104) 12)) 1} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def c1Word13 : {v : ℕ // v = Nat.mul (PrimePowerAP.ScalarLayers.trim (Even4AP.width 104) (Even4AP.span 104 1) (base.data (Even4AP.width 104) 13)) 1} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def c1Word14 : {v : ℕ // v = Nat.mul (PrimePowerAP.ScalarLayers.trim (Even4AP.width 104) (Even4AP.span 104 1) (base.data (Even4AP.width 104) 14)) 1} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def c1Word15 : {v : ℕ // v = Nat.mul (PrimePowerAP.ScalarLayers.trim (Even4AP.width 104) (Even4AP.span 104 1) (base.data (Even4AP.width 104) 15)) 1} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def c1Word16 : {v : ℕ // v = Nat.mul (PrimePowerAP.ScalarLayers.trim (Even4AP.width 104) (Even4AP.span 104 1) (base.data (Even4AP.width 104) 16)) 1} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def c1Word17 : {v : ℕ // v = Nat.mul (PrimePowerAP.ScalarLayers.trim (Even4AP.width 104) (Even4AP.span 104 1) (base.data (Even4AP.width 104) 17)) 1} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def c1Word18 : {v : ℕ // v = Nat.mul (PrimePowerAP.ScalarLayers.trim (Even4AP.width 104) (Even4AP.span 104 1) (base.data (Even4AP.width 104) 18)) 1} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def c1Word19 : {v : ℕ // v = Nat.mul (PrimePowerAP.ScalarLayers.trim (Even4AP.width 104) (Even4AP.span 104 1) (base.data (Even4AP.width 104) 19)) 1} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def c1Word20 : {v : ℕ // v = Nat.mul (PrimePowerAP.ScalarLayers.trim (Even4AP.width 104) (Even4AP.span 104 1) (base.data (Even4AP.width 104) 20)) 1} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def c1Word21 : {v : ℕ // v = Nat.mul (PrimePowerAP.ScalarLayers.trim (Even4AP.width 104) (Even4AP.span 104 1) (base.data (Even4AP.width 104) 21)) 1} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def c1Word22 : {v : ℕ // v = Nat.mul (PrimePowerAP.ScalarLayers.trim (Even4AP.width 104) (Even4AP.span 104 1) (base.data (Even4AP.width 104) 22)) 1} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def c1Word23 : {v : ℕ // v = Nat.mul (PrimePowerAP.ScalarLayers.trim (Even4AP.width 104) (Even4AP.span 104 1) (base.data (Even4AP.width 104) 23)) 1} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def c1Word24 : {v : ℕ // v = Nat.mul (PrimePowerAP.ScalarLayers.trim (Even4AP.width 104) (Even4AP.span 104 1) (base.data (Even4AP.width 104) 24)) 1} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def c1Word25 : {v : ℕ // v = Nat.mul (PrimePowerAP.ScalarLayers.trim (Even4AP.width 104) (Even4AP.span 104 1) (base.data (Even4AP.width 104) 25)) 1} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def c1Word26 : {v : ℕ // v = Nat.mul (PrimePowerAP.ScalarLayers.trim (Even4AP.width 104) (Even4AP.span 104 1) (base.data (Even4AP.width 104) 26)) 1} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def c1Word27 : {v : ℕ // v = Nat.mul (PrimePowerAP.ScalarLayers.trim (Even4AP.width 104) (Even4AP.span 104 1) (base.data (Even4AP.width 104) 27)) 1} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def c1Word28 : {v : ℕ // v = Nat.mul (PrimePowerAP.ScalarLayers.trim (Even4AP.width 104) (Even4AP.span 104 1) (base.data (Even4AP.width 104) 28)) 1} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def c1Word29 : {v : ℕ // v = Nat.mul (PrimePowerAP.ScalarLayers.trim (Even4AP.width 104) (Even4AP.span 104 1) (base.data (Even4AP.width 104) 29)) 1} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def c1Word30 : {v : ℕ // v = Nat.mul (PrimePowerAP.ScalarLayers.trim (Even4AP.width 104) (Even4AP.span 104 1) (base.data (Even4AP.width 104) 30)) 1} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def c1Word31 : {v : ℕ // v = Nat.mul (PrimePowerAP.ScalarLayers.trim (Even4AP.width 104) (Even4AP.span 104 1) (base.data (Even4AP.width 104) 31)) 1} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def c1Word32 : {v : ℕ // v = Nat.mul (PrimePowerAP.ScalarLayers.trim (Even4AP.width 104) (Even4AP.span 104 1) (base.data (Even4AP.width 104) 32)) 1} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def c1Word33 : {v : ℕ // v = Nat.mul (PrimePowerAP.ScalarLayers.trim (Even4AP.width 104) (Even4AP.span 104 1) (base.data (Even4AP.width 104) 33)) 1} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def c1Word34 : {v : ℕ // v = Nat.mul (PrimePowerAP.ScalarLayers.trim (Even4AP.width 104) (Even4AP.span 104 1) (base.data (Even4AP.width 104) 34)) 1} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def c1Word35 : {v : ℕ // v = Nat.mul (PrimePowerAP.ScalarLayers.trim (Even4AP.width 104) (Even4AP.span 104 1) (base.data (Even4AP.width 104) 35)) 1} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def c1Word36 : {v : ℕ // v = Nat.mul (PrimePowerAP.ScalarLayers.trim (Even4AP.width 104) (Even4AP.span 104 1) (base.data (Even4AP.width 104) 36)) 1} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def c1Word37 : {v : ℕ // v = Nat.mul (PrimePowerAP.ScalarLayers.trim (Even4AP.width 104) (Even4AP.span 104 1) (base.data (Even4AP.width 104) 37)) 1} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def c1Word38 : {v : ℕ // v = Nat.mul (PrimePowerAP.ScalarLayers.trim (Even4AP.width 104) (Even4AP.span 104 1) (base.data (Even4AP.width 104) 38)) 1} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def c1Word39 : {v : ℕ // v = Nat.mul (PrimePowerAP.ScalarLayers.trim (Even4AP.width 104) (Even4AP.span 104 1) (base.data (Even4AP.width 104) 39)) 1} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def c1Word40 : {v : ℕ // v = Nat.mul (PrimePowerAP.ScalarLayers.trim (Even4AP.width 104) (Even4AP.span 104 1) (base.data (Even4AP.width 104) 40)) 1} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def c1Word41 : {v : ℕ // v = Nat.mul (PrimePowerAP.ScalarLayers.trim (Even4AP.width 104) (Even4AP.span 104 1) (base.data (Even4AP.width 104) 41)) 1} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def c1Word42 : {v : ℕ // v = Nat.mul (PrimePowerAP.ScalarLayers.trim (Even4AP.width 104) (Even4AP.span 104 1) (base.data (Even4AP.width 104) 42)) 1} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def c1Word43 : {v : ℕ // v = Nat.mul (PrimePowerAP.ScalarLayers.trim (Even4AP.width 104) (Even4AP.span 104 1) (base.data (Even4AP.width 104) 43)) 1} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def c1Word44 : {v : ℕ // v = Nat.mul (PrimePowerAP.ScalarLayers.trim (Even4AP.width 104) (Even4AP.span 104 1) (base.data (Even4AP.width 104) 44)) 1} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def c1Word45 : {v : ℕ // v = Nat.mul (PrimePowerAP.ScalarLayers.trim (Even4AP.width 104) (Even4AP.span 104 1) (base.data (Even4AP.width 104) 45)) 1} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def c1Word46 : {v : ℕ // v = Nat.mul (PrimePowerAP.ScalarLayers.trim (Even4AP.width 104) (Even4AP.span 104 1) (base.data (Even4AP.width 104) 46)) 1} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def c1Word47 : {v : ℕ // v = Nat.mul (PrimePowerAP.ScalarLayers.trim (Even4AP.width 104) (Even4AP.span 104 1) (base.data (Even4AP.width 104) 47)) 1} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

private theorem range_48 : List.range 48 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47] := by decide

noncomputable def c1 : Even4AP.ScalarLayersEven.Rows20 104 1 :=
  Even4AP.ScalarLayersEven.startRows20 hq base [c1Word0.val, c1Word1.val, c1Word2.val, c1Word3.val, c1Word4.val, c1Word5.val, c1Word6.val, c1Word7.val, c1Word8.val, c1Word9.val, c1Word10.val, c1Word11.val, c1Word12.val, c1Word13.val, c1Word14.val, c1Word15.val, c1Word16.val, c1Word17.val, c1Word18.val, c1Word19.val, c1Word20.val, c1Word21.val, c1Word22.val, c1Word23.val, c1Word24.val, c1Word25.val, c1Word26.val, c1Word27.val, c1Word28.val, c1Word29.val, c1Word30.val, c1Word31.val, c1Word32.val, c1Word33.val, c1Word34.val, c1Word35.val, c1Word36.val, c1Word37.val, c1Word38.val, c1Word39.val, c1Word40.val, c1Word41.val, c1Word42.val, c1Word43.val, c1Word44.val, c1Word45.val, c1Word46.val, c1Word47.val] (by
    rw [Even4AP.ScalarLayersEven.startWords20, show Even4AP.GroupEven.size 104 = 48 by decide, range_48]
    simp only [List.map_cons, List.map_nil, c1Word0.property, c1Word1.property, c1Word2.property, c1Word3.property, c1Word4.property, c1Word5.property, c1Word6.property, c1Word7.property, c1Word8.property, c1Word9.property, c1Word10.property, c1Word11.property, c1Word12.property, c1Word13.property, c1Word14.property, c1Word15.property, c1Word16.property, c1Word17.property, c1Word18.property, c1Word19.property, c1Word20.property, c1Word21.property, c1Word22.property, c1Word23.property, c1Word24.property, c1Word25.property, c1Word26.property, c1Word27.property, c1Word28.property, c1Word29.property, c1Word30.property, c1Word31.property, c1Word32.property, c1Word33.property, c1Word34.property, c1Word35.property, c1Word36.property, c1Word37.property, c1Word38.property, c1Word39.property, c1Word40.property, c1Word41.property, c1Word42.property, c1Word43.property, c1Word44.property, c1Word45.property, c1Word46.property, c1Word47.property])

end
end Even4AP.Q104Hist
