import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Cyclic
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Hadamard
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.HistogramTools
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.NodeBoxes
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Rank
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Seventh
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.SlabData
import Conjectures.Cuts.Task1e6f865cb896baafce502f88.BridgeAndCheck

namespace CompositeAP.Q15Hist
open PrimePowerAP PrimePowerAP.SharedBand CompositeAP.HistBank2 CompositeAP.CompositeBand CommonBands
noncomputable section

private theorem hq : CompositeAP.Good 15 := by decide
private abbrev B := Block2 15
private def ms {k t : ℕ} (a : SharedBand.Block (8 + k) (fun i => e2 15 (startBinAt2 15 t + i)))
    (v : Cache (permute2 15 k (SingleGap.project 15 a)))
    (hk : k < 8 := by decide)
    (h1 : SingleGap.atMostOne a = true := by decide +kernel)
    (h2 : ncycles 15 a.width ≤ 256 := by decide +kernel) : B k t :=
  fromBand2 hq hk a (fun _ => rfl) (restoreSingleGap2 (permute2 15 k) hq a h1 h2 v) h2
private def mw {k t : ℕ} (a : SharedBand.Block (8 + k) (fun i => e2 15 (startBinAt2 15 t + i)))
    (v : Cache (permute2 15 k (swProject2 15 a)))
    (hk : k < 8 := by decide)
    (h1 : SmallWindow.cap 15 a = true := by decide +kernel)
    (h2 : ncycles 15 a.width ≤ 256 := by decide +kernel) : B k t :=
  fromBand2 hq hk a (fun _ => rfl) (restoreSmallWindow2 (permute2 15 k) hq a h1 h2 v) h2
private def mf {k t : ℕ} (a : SharedBand.Block (8 + k) (fun i => e2 15 (startBinAt2 15 t + i)))
    (v : Cache (permute2 15 k (projected2 15 a)))
    (hk : k < 8 := by decide)
    (h2 : ncycles 15 a.width ≤ 256 := by decide +kernel) : B k t :=
  fromBand2 hq hk a (fun _ => rfl) v h2

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b0 : B 7 0 := ms b0k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b1 : B 7 128 := ms b128k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b2 : B 7 256 := ms b256k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b3 : B 7 384 := ms b384k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b4 : B 7 512 := ms b512k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b5 : B 7 640 := ms b640k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b6 : B 7 768 := ms b768k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b7 : B 7 896 := ms b896k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b8 : B 7 1024 := ms b1024k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b9 : B 7 1152 := ms b1152k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b10 : B 7 1280 := ms b1280k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b11 : B 7 1408 := ms b1408k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b12 : B 7 1536 := ms b1536k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b13 : B 7 1664 := ms b1664k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b14 : B 7 1792 := ms b1792k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b15 : B 7 1920 := ms b1920k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b16 : B 7 2048 := ms b2048k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b17 : B 7 2176 := ms b2176k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b18 : B 7 2304 := ms b2304k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b19 : B 7 2432 := ms b2432k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b20 : B 7 2560 := ms b2560k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b21 : B 7 2688 := ms b2688k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b22 : B 7 2816 := ms b2816k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b23 : B 7 2944 := ms b2944k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b24 : B 7 3072 := ms b3072k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b25 : B 7 3200 := ms b3200k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b26 : B 7 3328 := ms b3328k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b27 : B 7 3456 := ms b3456k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b28 : B 7 3584 := ms b3584k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b29 : B 7 3712 := ms b3712k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b30 : B 7 3840 := ms b3840k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b31 : B 7 3968 := ms b3968k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b32 : B 7 4096 := ms b4096k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b33 : B 7 4224 := ms b4224k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b34 : B 7 4352 := ms b4352k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b35 : B 7 4480 := ms b4480k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b36 : B 7 4608 := ms b4608k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b37 : B 7 4736 := ms b4736k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b38 : B 7 4864 := ms b4864k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b39 : B 7 4992 := ms b4992k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b40 : B 7 5120 := ms b5120k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b41 : B 7 5248 := ms b5248k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b42 : B 7 5376 := ms b5376k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b43 : B 7 5504 := ms b5504k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b44 : B 7 5632 := ms b5632k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b45 : B 7 5760 := ms b5760k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b46 : B 7 5888 := ms b5888k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b47 : B 7 6016 := ms b6016k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b48 : B 7 6144 := ms b6144k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b49 : B 7 6272 := ms b6272k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b50 : B 7 6400 := ms b6400k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b51 : B 7 6528 := ms b6528k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b52 : B 7 6656 := ms b6656k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b53 : B 7 6784 := ms b6784k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b54 : B 7 6912 := ms b6912k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b55 : B 7 7040 := ms b7040k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b56 : B 7 7168 := ms b7168k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b57 : B 7 7296 := ms b7296k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b58 : B 7 7424 := ms b7424k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b59 : B 7 7552 := ms b7552k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b60 : B 7 7680 := ms b7680k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b61 : B 7 7808 := ms b7808k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b62 : B 7 7936 := ms b7936k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b63 : B 7 8064 := ms b8064k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b64 : B 7 8192 := ms b8192k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b65 : B 7 8320 := ms b8320k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b66 : B 7 8448 := ms b8448k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b67 : B 7 8576 := ms b8576k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b68 : B 7 8704 := ms b8704k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b69 : B 7 8832 := ms b8832k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b70 : B 7 8960 := ms b8960k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b71 : B 7 9088 := ms b9088k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b72 : B 7 9216 := ms b9216k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b73 : B 7 9344 := ms b9344k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b74 : B 7 9472 := ms b9472k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b75 : B 7 9600 := ms b9600k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b76 : B 7 9728 := ms b9728k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b77 : B 7 9856 := ms b9856k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b78 : B 7 9984 := ms b9984k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b79 : B 7 10112 := ms b10112k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b80 : B 7 10240 := ms b10240k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b81 : B 7 10368 := ms b10368k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b82 : B 7 10496 := ms b10496k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b83 : B 7 10624 := ms b10624k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b84 : B 7 10752 := ms b10752k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b85 : B 7 10880 := ms b10880k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b86 : B 7 11008 := ms b11008k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b87 : B 7 11136 := ms b11136k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b88 : B 7 11264 := ms b11264k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b89 : B 7 11392 := ms b11392k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b90 : B 7 11520 := ms b11520k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b91 : B 7 11648 := ms b11648k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b92 : B 7 11776 := ms b11776k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b93 : B 7 11904 := ms b11904k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b94 : B 7 12032 := ms b12032k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b95 : B 7 12160 := ms b12160k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b96 : B 7 12288 := ms b12288k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b97 : B 7 12416 := ms b12416k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b98 : B 7 12544 := ms b12544k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b99 : B 7 12672 := ms b12672k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b100 : B 7 12800 := ms b12800k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b101 : B 7 12928 := ms b12928k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b102 : B 7 13056 := ms b13056k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b103 : B 7 13184 := ms b13184k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b104 : B 7 13312 := ms b13312k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b105 : B 7 13440 := ms b13440k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b106 : B 7 13568 := ms b13568k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b107 : B 7 13696 := ms b13696k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b108 : B 7 13824 := ms b13824k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b109 : B 7 13952 := ms b13952k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b110 : B 7 14080 := ms b14080k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b111 : B 7 14208 := ms b14208k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b112 : B 7 14336 := ms b14336k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b113 : B 7 14464 := ms b14464k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b114 : B 7 14592 := ms b14592k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b115 : B 7 14720 := ms b14720k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b116 : B 7 14848 := ms b14848k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b117 : B 7 14976 := ms b14976k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b118 : B 7 15104 := ms b15104k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b119 : B 7 15232 := ms b15232k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b120 : B 7 15360 := ms b15360k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b121 : B 7 15488 := ms b15488k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b122 : B 7 15616 := ms b15616k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b123 : B 7 15744 := ms b15744k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b124 : B 7 15872 := ms b15872k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b125 : B 7 16000 := ms b16000k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b126 : B 7 16128 := ms b16128k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b127 : B 7 16256 := ms b16256k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b128 : B 7 16384 := ms b16384k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b129 : B 7 16512 := ms b16512k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b130 : B 7 16640 := ms b16640k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b131 : B 7 16768 := ms b16768k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b132 : B 7 16896 := ms b16896k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b133 : B 7 17024 := ms b17024k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b134 : B 7 17152 := ms b17152k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b135 : B 7 17280 := ms b17280k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b136 : B 7 17408 := ms b17408k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b137 : B 7 17536 := ms b17536k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b138 : B 7 17664 := ms b17664k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b139 : B 7 17792 := ms b17792k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b140 : B 7 17920 := ms b17920k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b141 : B 7 18048 := ms b18048k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b142 : B 7 18176 := ms b18176k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b143 : B 7 18304 := ms b18304k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b144 : B 7 18432 := ms b18432k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b145 : B 7 18560 := ms b18560k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b146 : B 7 18688 := ms b18688k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b147 : B 7 18816 := ms b18816k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b148 : B 7 18944 := ms b18944k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b149 : B 7 19072 := ms b19072k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b150 : B 7 19200 := mw b19200k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b151 : B 7 19328 := mw b19328k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b152 : B 7 19456 := mw b19456k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b153 : B 7 19584 := mw b19584k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b154 : B 7 19712 := mw b19712k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b155 : B 7 19840 := mw b19840k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b156 : B 7 19968 := mw b19968k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b157 : B 7 20096 := mw b20096k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b158 : B 7 20224 := mw b20224k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b159 : B 7 20352 := mw b20352k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b160 : B 7 20480 := mw b20480k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b161 : B 7 20608 := mw b20608k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b162 : B 7 20736 := mw b20736k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b163 : B 7 20864 := mw b20864k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b164 : B 7 20992 := mw b20992k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b165 : B 7 21120 := mw b21120k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b166 : B 7 21248 := mw b21248k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b167 : B 7 21376 := mw b21376k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b168 : B 7 21504 := mw b21504k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b169 : B 7 21632 := mw b21632k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b170 : B 7 21760 := mw b21760k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b171 : B 7 21888 := mw b21888k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b172 : B 7 22016 := mw b22016k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b173 : B 7 22144 := mw b22144k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b174 : B 7 22272 := mw b22272k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b175 : B 7 22400 := mw b22400k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b176 : B 7 22528 := mw b22528k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b177 : B 7 22656 := mw b22656k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b178 : B 7 22784 := mw b22784k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b179 : B 7 22912 := mw b22912k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b180 : B 7 23040 := mw b23040k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b181 : B 7 23168 := mw b23168k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b182 : B 7 23296 := mw b23296k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b183 : B 7 23424 := mw b23424k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b184 : B 7 23552 := mw b23552k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b185 : B 7 23680 := mw b23680k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b186 : B 7 23808 := mw b23808k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b187 : B 7 23936 := mw b23936k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b188 : B 7 24064 := mw b24064k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b189 : B 7 24192 := mw b24192k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b190 : B 7 24320 := mw b24320k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b191 : B 7 24448 := mw b24448k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b192 : B 7 24576 := mw b24576k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b193 : B 7 24704 := mf b24704k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b194 : B 7 24832 := mf b24832k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b195 : B 7 24960 := mf b24960k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b196 : B 7 25088 := mf b25088k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b197 : B 7 25216 := mf b25216k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b198 : B 7 25344 := mf b25344k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b199 : B 7 25472 := mf b25472k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b200 : B 7 25600 := mf b25600k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b201 : B 7 25728 := mf b25728k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b202 : B 7 25856 := mf b25856k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b203 : B 7 25984 := mf b25984k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b204 : B 7 26112 := mf b26112k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b205 : B 7 26240 := mf b26240k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b206 : B 7 26368 := mf b26368k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b207 : B 7 26496 := mf b26496k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b208 : B 7 26624 := mf b26624k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b209 : B 7 26752 := mf b26752k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b210 : B 7 26880 := mf b26880k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b211 : B 7 27008 := mf b27008k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b212 : B 7 27136 := mf b27136k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b213 : B 7 27264 := mf b27264k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b214 : B 7 27392 := mf b27392k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b215 : B 7 27520 := mf b27520k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b216 : B 7 27648 := mf b27648k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b217 : B 7 27776 := mf b27776k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b218 : B 7 27904 := mf b27904k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b219 : B 7 28032 := mf b28032k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b220 : B 7 28160 := mf b28160k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b221 : B 7 28288 := mf b28288k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b222 : B 7 28416 := mf b28416k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b223 : B 7 28544 := mf b28544k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b224 : B 7 28672 := mf b28672k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b225 : B 7 28800 := mf b28800k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b226 : B 7 28928 := mf b28928k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b227 : B 7 29056 := mf b29056k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b228 : B 7 29184 := mf b29184k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b229 : B 7 29312 := mf b29312k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b230 : B 7 29440 := mf b29440k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b231 : B 7 29568 := mf b29568k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b232 : B 7 29696 := mf b29696k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b233 : B 7 29824 := mf b29824k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b234 : B 7 29952 := mf b29952k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b235 : B 7 30080 := mf b30080k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b236 : B 7 30208 := mf b30208k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b237 : B 7 30336 := mf b30336k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b238 : B 7 30464 := mf b30464k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b239 : B 7 30592 := mf b30592k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b240 : B 7 30720 := mf b30720k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b241 : B 7 30848 := mf b30848k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b242 : B 7 30976 := mf b30976k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b243 : B 7 31104 := mf b31104k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b244 : B 7 31232 := mf b31232k7 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b245 : B 6 31360 := mf b31360k6 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b246 : B 6 31424 := mf b31424k6 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b247 : B 6 31488 := mf b31488k6 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b248 : B 6 31552 := mf b31552k6 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b249 : B 6 31616 := mf b31616k6 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b250 : B 6 31680 := mf b31680k6 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b251 : B 6 31744 := mf b31744k6 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b252 : B 6 31808 := mf b31808k6 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b253 : B 6 31872 := mf b31872k6 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b254 : B 6 31936 := mf b31936k6 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b255 : B 6 32000 := mf b32000k6 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b256 : B 6 32064 := mf b32064k6 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b257 : B 6 32128 := mf b32128k6 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b258 : B 6 32192 := mf b32192k6 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b259 : B 6 32256 := mf b32256k6 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b260 : B 6 32320 := mf b32320k6 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b261 : B 6 32384 := mf b32384k6 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b262 : B 6 32448 := mf b32448k6 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b263 : B 6 32512 := mf b32512k6 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b264 : B 6 32576 := mf b32576k6 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b265 : B 6 32640 := mf b32640k6 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b266 : B 6 32704 := mf b32704k6 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b267 : B 5 32768 := mf b32768k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b268 : B 5 32800 := mf b32800k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b269 : B 5 32832 := mf b32832k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b270 : B 5 32864 := mf b32864k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b271 : B 5 32896 := mf b32896k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b272 : B 5 32928 := mf b32928k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b273 : B 5 32960 := mf b32960k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b274 : B 5 32992 := mf b32992k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b275 : B 5 33024 := mf b33024k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b276 : B 5 33056 := mf b33056k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b277 : B 5 33088 := mf b33088k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b278 : B 5 33120 := mf b33120k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b279 : B 5 33152 := mf b33152k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b280 : B 5 33184 := mf b33184k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b281 : B 5 33216 := mf b33216k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b282 : B 5 33248 := mf b33248k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b283 : B 5 33280 := mf b33280k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b284 : B 5 33312 := mf b33312k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b285 : B 5 33344 := mf b33344k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b286 : B 5 33376 := mf b33376k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b287 : B 5 33408 := mf b33408k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b288 : B 5 33440 := mf b33440k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b289 : B 5 33472 := mf b33472k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b290 : B 5 33504 := mf b33504k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b291 : B 5 33536 := mf b33536k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b292 : B 5 33568 := mf b33568k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b293 : B 5 33600 := mf b33600k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b294 : B 5 33632 := mf b33632k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b295 : B 5 33664 := mf b33664k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b296 : B 5 33696 := mf b33696k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b297 : B 5 33728 := mf b33728k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b298 : B 5 33760 := mf b33760k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b299 : B 5 33792 := mf b33792k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b300 : B 5 33824 := mf b33824k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b301 : B 5 33856 := mf b33856k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b302 : B 5 33888 := mf b33888k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b303 : B 5 33920 := mf b33920k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b304 : B 5 33952 := mf b33952k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b305 : B 5 33984 := mf b33984k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b306 : B 5 34016 := mf b34016k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b307 : B 5 34048 := mf b34048k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b308 : B 5 34080 := mf b34080k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b309 : B 5 34112 := mf b34112k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b310 : B 5 34144 := mf b34144k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b311 : B 5 34176 := mf b34176k5 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b312 : B 4 34208 := mf b34208k4 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b313 : B 4 34224 := mf b34224k4 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b314 : B 4 34240 := mf b34240k4 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b315 : B 4 34256 := mf b34256k4 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b316 : B 4 34272 := mf b34272k4 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b317 : B 4 34288 := mf b34288k4 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b318 : B 4 34304 := mf b34304k4 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b319 : B 4 34320 := mf b34320k4 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b320 : B 4 34336 := mf b34336k4 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b321 : B 4 34352 := mf b34352k4 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b322 : B 4 34368 := mf b34368k4 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b323 : B 4 34384 := mf b34384k4 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b324 : B 4 34400 := mf b34400k4 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b325 : B 4 34416 := mf b34416k4 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b326 : B 4 34432 := mf b34432k4 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b327 : B 4 34448 := mf b34448k4 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b328 : B 4 34464 := mf b34464k4 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b329 : B 4 34480 := mf b34480k4 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b330 : B 4 34496 := mf b34496k4 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b331 : B 4 34512 := mf b34512k4 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b332 : B 4 34528 := mf b34528k4 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b333 : B 4 34544 := mf b34544k4 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b334 : B 4 34560 := mf b34560k4 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b335 : B 4 34576 := mf b34576k4 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b336 : B 4 34592 := mf b34592k4 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b337 : B 4 34608 := mf b34608k4 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b338 : B 4 34624 := mf b34624k4 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b339 : B 4 34640 := mf b34640k4 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b340 : B 4 34656 := mf b34656k4 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b341 : B 4 34672 := mf b34672k4 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b342 : B 4 34688 := mf b34688k4 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b343 : B 4 34704 := mf b34704k4 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b344 : B 4 34720 := mf b34720k4 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def b345 : B 2 34736 := mf b34736k2 (by refine ⟨?_, ?c⟩; case c => conv => rhs; whnf)

private def j0 : B 8 0 := join2 b0 b1
private def j1 : B 8 256 := join2 b2 b3
private def j2 : B 9 0 := join2 j0 j1
private def j3 : B 8 512 := join2 b4 b5
private def j4 : B 8 768 := join2 b6 b7
private def j5 : B 9 512 := join2 j3 j4
private def j6 : B 10 0 := join2 j2 j5
private def j7 : B 8 1024 := join2 b8 b9
private def j8 : B 8 1280 := join2 b10 b11
private def j9 : B 9 1024 := join2 j7 j8
private def j10 : B 8 1536 := join2 b12 b13
private def j11 : B 8 1792 := join2 b14 b15
private def j12 : B 9 1536 := join2 j10 j11
private def j13 : B 10 1024 := join2 j9 j12
private def j14 : B 11 0 := join2 j6 j13
private def j15 : B 8 2048 := join2 b16 b17
private def j16 : B 8 2304 := join2 b18 b19
private def j17 : B 9 2048 := join2 j15 j16
private def j18 : B 8 2560 := join2 b20 b21
private def j19 : B 8 2816 := join2 b22 b23
private def j20 : B 9 2560 := join2 j18 j19
private def j21 : B 10 2048 := join2 j17 j20
private def j22 : B 8 3072 := join2 b24 b25
private def j23 : B 8 3328 := join2 b26 b27
private def j24 : B 9 3072 := join2 j22 j23
private def j25 : B 8 3584 := join2 b28 b29
private def j26 : B 8 3840 := join2 b30 b31
private def j27 : B 9 3584 := join2 j25 j26
private def j28 : B 10 3072 := join2 j24 j27
private def j29 : B 11 2048 := join2 j21 j28
private def j30 : B 12 0 := join2 j14 j29
private def j31 : B 8 4096 := join2 b32 b33
private def j32 : B 8 4352 := join2 b34 b35
private def j33 : B 9 4096 := join2 j31 j32
private def j34 : B 8 4608 := join2 b36 b37
private def j35 : B 8 4864 := join2 b38 b39
private def j36 : B 9 4608 := join2 j34 j35
private def j37 : B 10 4096 := join2 j33 j36
private def j38 : B 8 5120 := join2 b40 b41
private def j39 : B 8 5376 := join2 b42 b43
private def j40 : B 9 5120 := join2 j38 j39
private def j41 : B 8 5632 := join2 b44 b45
private def j42 : B 8 5888 := join2 b46 b47
private def j43 : B 9 5632 := join2 j41 j42
private def j44 : B 10 5120 := join2 j40 j43
private def j45 : B 11 4096 := join2 j37 j44
private def j46 : B 8 6144 := join2 b48 b49
private def j47 : B 8 6400 := join2 b50 b51
private def j48 : B 9 6144 := join2 j46 j47
private def j49 : B 8 6656 := join2 b52 b53
private def j50 : B 8 6912 := join2 b54 b55
private def j51 : B 9 6656 := join2 j49 j50
private def j52 : B 10 6144 := join2 j48 j51
private def j53 : B 8 7168 := join2 b56 b57
private def j54 : B 8 7424 := join2 b58 b59
private def j55 : B 9 7168 := join2 j53 j54
private def j56 : B 8 7680 := join2 b60 b61
private def j57 : B 8 7936 := join2 b62 b63
private def j58 : B 9 7680 := join2 j56 j57
private def j59 : B 10 7168 := join2 j55 j58
private def j60 : B 11 6144 := join2 j52 j59
private def j61 : B 12 4096 := join2 j45 j60
private def j62 : B 13 0 := join2 j30 j61
private def j63 : B 8 8192 := join2 b64 b65
private def j64 : B 8 8448 := join2 b66 b67
private def j65 : B 9 8192 := join2 j63 j64
private def j66 : B 8 8704 := join2 b68 b69
private def j67 : B 8 8960 := join2 b70 b71
private def j68 : B 9 8704 := join2 j66 j67
private def j69 : B 10 8192 := join2 j65 j68
private def j70 : B 8 9216 := join2 b72 b73
private def j71 : B 8 9472 := join2 b74 b75
private def j72 : B 9 9216 := join2 j70 j71
private def j73 : B 8 9728 := join2 b76 b77
private def j74 : B 8 9984 := join2 b78 b79
private def j75 : B 9 9728 := join2 j73 j74
private def j76 : B 10 9216 := join2 j72 j75
private def j77 : B 11 8192 := join2 j69 j76
private def j78 : B 8 10240 := join2 b80 b81
private def j79 : B 8 10496 := join2 b82 b83
private def j80 : B 9 10240 := join2 j78 j79
private def j81 : B 8 10752 := join2 b84 b85
private def j82 : B 8 11008 := join2 b86 b87
private def j83 : B 9 10752 := join2 j81 j82
private def j84 : B 10 10240 := join2 j80 j83
private def j85 : B 8 11264 := join2 b88 b89
private def j86 : B 8 11520 := join2 b90 b91
private def j87 : B 9 11264 := join2 j85 j86
private def j88 : B 8 11776 := join2 b92 b93
private def j89 : B 8 12032 := join2 b94 b95
private def j90 : B 9 11776 := join2 j88 j89
private def j91 : B 10 11264 := join2 j87 j90
private def j92 : B 11 10240 := join2 j84 j91
private def j93 : B 12 8192 := join2 j77 j92
private def j94 : B 8 12288 := join2 b96 b97
private def j95 : B 8 12544 := join2 b98 b99
private def j96 : B 9 12288 := join2 j94 j95
private def j97 : B 8 12800 := join2 b100 b101
private def j98 : B 8 13056 := join2 b102 b103
private def j99 : B 9 12800 := join2 j97 j98
private def j100 : B 10 12288 := join2 j96 j99
private def j101 : B 8 13312 := join2 b104 b105
private def j102 : B 8 13568 := join2 b106 b107
private def j103 : B 9 13312 := join2 j101 j102
private def j104 : B 8 13824 := join2 b108 b109
private def j105 : B 8 14080 := join2 b110 b111
private def j106 : B 9 13824 := join2 j104 j105
private def j107 : B 10 13312 := join2 j103 j106
private def j108 : B 11 12288 := join2 j100 j107
private def j109 : B 8 14336 := join2 b112 b113
private def j110 : B 8 14592 := join2 b114 b115
private def j111 : B 9 14336 := join2 j109 j110
private def j112 : B 8 14848 := join2 b116 b117
private def j113 : B 8 15104 := join2 b118 b119
private def j114 : B 9 14848 := join2 j112 j113
private def j115 : B 10 14336 := join2 j111 j114
private def j116 : B 8 15360 := join2 b120 b121
private def j117 : B 8 15616 := join2 b122 b123
private def j118 : B 9 15360 := join2 j116 j117
private def j119 : B 8 15872 := join2 b124 b125
private def j120 : B 8 16128 := join2 b126 b127
private def j121 : B 9 15872 := join2 j119 j120
private def j122 : B 10 15360 := join2 j118 j121
private def j123 : B 11 14336 := join2 j115 j122
private def j124 : B 12 12288 := join2 j108 j123
private def j125 : B 13 8192 := join2 j93 j124
private def j126 : B 14 0 := join2 j62 j125
private def j127 : B 8 16384 := join2 b128 b129
private def j128 : B 8 16640 := join2 b130 b131
private def j129 : B 9 16384 := join2 j127 j128
private def j130 : B 8 16896 := join2 b132 b133
private def j131 : B 8 17152 := join2 b134 b135
private def j132 : B 9 16896 := join2 j130 j131
private def j133 : B 10 16384 := join2 j129 j132
private def j134 : B 8 17408 := join2 b136 b137
private def j135 : B 8 17664 := join2 b138 b139
private def j136 : B 9 17408 := join2 j134 j135
private def j137 : B 8 17920 := join2 b140 b141
private def j138 : B 8 18176 := join2 b142 b143
private def j139 : B 9 17920 := join2 j137 j138
private def j140 : B 10 17408 := join2 j136 j139
private def j141 : B 11 16384 := join2 j133 j140
private def j142 : B 8 18432 := join2 b144 b145
private def j143 : B 8 18688 := join2 b146 b147
private def j144 : B 9 18432 := join2 j142 j143
private def j145 : B 8 18944 := join2 b148 b149
private def j146 : B 8 19200 := join2 b150 b151
private def j147 : B 9 18944 := join2 j145 j146
private def j148 : B 10 18432 := join2 j144 j147
private def j149 : B 8 19456 := join2 b152 b153
private def j150 : B 8 19712 := join2 b154 b155
private def j151 : B 9 19456 := join2 j149 j150
private def j152 : B 8 19968 := join2 b156 b157
private def j153 : B 8 20224 := join2 b158 b159
private def j154 : B 9 19968 := join2 j152 j153
private def j155 : B 10 19456 := join2 j151 j154
private def j156 : B 11 18432 := join2 j148 j155
private def j157 : B 12 16384 := join2 j141 j156
private def j158 : B 8 20480 := join2 b160 b161
private def j159 : B 8 20736 := join2 b162 b163
private def j160 : B 9 20480 := join2 j158 j159
private def j161 : B 8 20992 := join2 b164 b165
private def j162 : B 8 21248 := join2 b166 b167
private def j163 : B 9 20992 := join2 j161 j162
private def j164 : B 10 20480 := join2 j160 j163
private def j165 : B 8 21504 := join2 b168 b169
private def j166 : B 8 21760 := join2 b170 b171
private def j167 : B 9 21504 := join2 j165 j166
private def j168 : B 8 22016 := join2 b172 b173
private def j169 : B 8 22272 := join2 b174 b175
private def j170 : B 9 22016 := join2 j168 j169
private def j171 : B 10 21504 := join2 j167 j170
private def j172 : B 11 20480 := join2 j164 j171
private def j173 : B 8 22528 := join2 b176 b177
private def j174 : B 8 22784 := join2 b178 b179
private def j175 : B 9 22528 := join2 j173 j174
private def j176 : B 8 23040 := join2 b180 b181
private def j177 : B 8 23296 := join2 b182 b183
private def j178 : B 9 23040 := join2 j176 j177
private def j179 : B 10 22528 := join2 j175 j178
private def j180 : B 8 23552 := join2 b184 b185
private def j181 : B 8 23808 := join2 b186 b187
private def j182 : B 9 23552 := join2 j180 j181
private def j183 : B 8 24064 := join2 b188 b189
private def j184 : B 8 24320 := join2 b190 b191
private def j185 : B 9 24064 := join2 j183 j184
private def j186 : B 10 23552 := join2 j182 j185
private def j187 : B 11 22528 := join2 j179 j186
private def j188 : B 12 20480 := join2 j172 j187
private def j189 : B 13 16384 := join2 j157 j188
private def j190 : B 8 24576 := join2 b192 b193
private def j191 : B 8 24832 := join2 b194 b195
private def j192 : B 9 24576 := join2 j190 j191
private def j193 : B 8 25088 := join2 b196 b197
private def j194 : B 8 25344 := join2 b198 b199
private def j195 : B 9 25088 := join2 j193 j194
private def j196 : B 10 24576 := join2 j192 j195
private def j197 : B 8 25600 := join2 b200 b201
private def j198 : B 8 25856 := join2 b202 b203
private def j199 : B 9 25600 := join2 j197 j198
private def j200 : B 8 26112 := join2 b204 b205
private def j201 : B 8 26368 := join2 b206 b207
private def j202 : B 9 26112 := join2 j200 j201
private def j203 : B 10 25600 := join2 j199 j202
private def j204 : B 11 24576 := join2 j196 j203
private def j205 : B 8 26624 := join2 b208 b209
private def j206 : B 8 26880 := join2 b210 b211
private def j207 : B 9 26624 := join2 j205 j206
private def j208 : B 8 27136 := join2 b212 b213
private def j209 : B 8 27392 := join2 b214 b215
private def j210 : B 9 27136 := join2 j208 j209
private def j211 : B 10 26624 := join2 j207 j210
private def j212 : B 8 27648 := join2 b216 b217
private def j213 : B 8 27904 := join2 b218 b219
private def j214 : B 9 27648 := join2 j212 j213
private def j215 : B 8 28160 := join2 b220 b221
private def j216 : B 8 28416 := join2 b222 b223
private def j217 : B 9 28160 := join2 j215 j216
private def j218 : B 10 27648 := join2 j214 j217
private def j219 : B 11 26624 := join2 j211 j218
private def j220 : B 12 24576 := join2 j204 j219
private def j221 : B 8 28672 := join2 b224 b225
private def j222 : B 8 28928 := join2 b226 b227
private def j223 : B 9 28672 := join2 j221 j222
private def j224 : B 8 29184 := join2 b228 b229
private def j225 : B 8 29440 := join2 b230 b231
private def j226 : B 9 29184 := join2 j224 j225
private def j227 : B 10 28672 := join2 j223 j226
private def j228 : B 8 29696 := join2 b232 b233
private def j229 : B 8 29952 := join2 b234 b235
private def j230 : B 9 29696 := join2 j228 j229
private def j231 : B 8 30208 := join2 b236 b237
private def j232 : B 8 30464 := join2 b238 b239
private def j233 : B 9 30208 := join2 j231 j232
private def j234 : B 10 29696 := join2 j230 j233
private def j235 : B 11 28672 := join2 j227 j234
private def j236 : B 8 30720 := join2 b240 b241
private def j237 : B 8 30976 := join2 b242 b243
private def j238 : B 9 30720 := join2 j236 j237
private def j239 : B 7 31360 := join2 b245 b246
private def j240 : B 8 31232 := join2 b244 j239
private def j241 : B 7 31488 := join2 b247 b248
private def j242 : B 7 31616 := join2 b249 b250
private def j243 : B 8 31488 := join2 j241 j242
private def j244 : B 9 31232 := join2 j240 j243
private def j245 : B 10 30720 := join2 j238 j244
private def j246 : B 7 31744 := join2 b251 b252
private def j247 : B 7 31872 := join2 b253 b254
private def j248 : B 8 31744 := join2 j246 j247
private def j249 : B 7 32000 := join2 b255 b256
private def j250 : B 7 32128 := join2 b257 b258
private def j251 : B 8 32000 := join2 j249 j250
private def j252 : B 9 31744 := join2 j248 j251
private def j253 : B 7 32256 := join2 b259 b260
private def j254 : B 7 32384 := join2 b261 b262
private def j255 : B 8 32256 := join2 j253 j254
private def j256 : B 7 32512 := join2 b263 b264
private def j257 : B 7 32640 := join2 b265 b266
private def j258 : B 8 32512 := join2 j256 j257
private def j259 : B 9 32256 := join2 j255 j258
private def j260 : B 10 31744 := join2 j252 j259
private def j261 : B 11 30720 := join2 j245 j260
private def j262 : B 12 28672 := join2 j235 j261
private def j263 : B 13 24576 := join2 j220 j262
private def j264 : B 14 16384 := join2 j189 j263
private def j265 : B 15 0 := join2 j126 j264
private def j266 : B 6 32768 := join2 b267 b268
private def j267 : B 6 32832 := join2 b269 b270
private def j268 : B 7 32768 := join2 j266 j267
private def j269 : B 6 32896 := join2 b271 b272
private def j270 : B 6 32960 := join2 b273 b274
private def j271 : B 7 32896 := join2 j269 j270
private def j272 : B 8 32768 := join2 j268 j271
private def j273 : B 6 33024 := join2 b275 b276
private def j274 : B 6 33088 := join2 b277 b278
private def j275 : B 7 33024 := join2 j273 j274
private def j276 : B 6 33152 := join2 b279 b280
private def j277 : B 6 33216 := join2 b281 b282
private def j278 : B 7 33152 := join2 j276 j277
private def j279 : B 8 33024 := join2 j275 j278
private def j280 : B 9 32768 := join2 j272 j279
private def j281 : B 6 33280 := join2 b283 b284
private def j282 : B 6 33344 := join2 b285 b286
private def j283 : B 7 33280 := join2 j281 j282
private def j284 : B 6 33408 := join2 b287 b288
private def j285 : B 6 33472 := join2 b289 b290
private def j286 : B 7 33408 := join2 j284 j285
private def j287 : B 8 33280 := join2 j283 j286
private def j288 : B 6 33536 := join2 b291 b292
private def j289 : B 6 33600 := join2 b293 b294
private def j290 : B 7 33536 := join2 j288 j289
private def j291 : B 6 33664 := join2 b295 b296
private def j292 : B 6 33728 := join2 b297 b298
private def j293 : B 7 33664 := join2 j291 j292
private def j294 : B 8 33536 := join2 j290 j293
private def j295 : B 9 33280 := join2 j287 j294
private def j296 : B 10 32768 := join2 j280 j295
private def j297 : B 6 33792 := join2 b299 b300
private def j298 : B 6 33856 := join2 b301 b302
private def j299 : B 7 33792 := join2 j297 j298
private def j300 : B 6 33920 := join2 b303 b304
private def j301 : B 6 33984 := join2 b305 b306
private def j302 : B 7 33920 := join2 j300 j301
private def j303 : B 8 33792 := join2 j299 j302
private def j304 : B 6 34048 := join2 b307 b308
private def j305 : B 6 34112 := join2 b309 b310
private def j306 : B 7 34048 := join2 j304 j305
private def j307 : B 5 34208 := join2 b312 b313
private def j308 : B 6 34176 := join2 b311 j307
private def j309 : B 5 34240 := join2 b314 b315
private def j310 : B 5 34272 := join2 b316 b317
private def j311 : B 6 34240 := join2 j309 j310
private def j312 : B 7 34176 := join2 j308 j311
private def j313 : B 8 34048 := join2 j306 j312
private def j314 : B 9 33792 := join2 j303 j313
private def j315 : B 5 34304 := join2 b318 b319
private def j316 : B 5 34336 := join2 b320 b321
private def j317 : B 6 34304 := join2 j315 j316
private def j318 : B 5 34368 := join2 b322 b323
private def j319 : B 5 34400 := join2 b324 b325
private def j320 : B 6 34368 := join2 j318 j319
private def j321 : B 7 34304 := join2 j317 j320
private def j322 : B 5 34432 := join2 b326 b327
private def j323 : B 5 34464 := join2 b328 b329
private def j324 : B 6 34432 := join2 j322 j323
private def j325 : B 5 34496 := join2 b330 b331
private def j326 : B 5 34528 := join2 b332 b333
private def j327 : B 6 34496 := join2 j325 j326
private def j328 : B 7 34432 := join2 j324 j327
private def j329 : B 8 34304 := join2 j321 j328
private def j330 : B 5 34560 := join2 b334 b335
private def j331 : B 5 34592 := join2 b336 b337
private def j332 : B 6 34560 := join2 j330 j331
private def j333 : B 5 34624 := join2 b338 b339
private def j334 : B 5 34656 := join2 b340 b341
private def j335 : B 6 34624 := join2 j333 j334
private def j336 : B 7 34560 := join2 j332 j335
private def j337 : B 5 34688 := join2 b342 b343
private def e0 : B 2 34740 := empty2 hq (by decide)
private def j338 : B 3 34736 := join2 b345 e0
private def e1 : B 3 34744 := empty2 hq (by decide)
private def j339 : B 4 34736 := join2 j338 e1
private def j340 : B 5 34720 := join2 b344 j339
private def j341 : B 6 34688 := join2 j337 j340
private def e2 : B 6 34752 := empty2 hq (by decide)
private def j342 : B 7 34688 := join2 j341 e2
private def j343 : B 8 34560 := join2 j336 j342
private def j344 : B 9 34304 := join2 j329 j343
private def j345 : B 10 33792 := join2 j314 j344
private def j346 : B 11 32768 := join2 j296 j345
private def e3 : B 11 34816 := empty2 hq (by decide)
private def j347 : B 12 32768 := join2 j346 e3
private def e4 : B 12 36864 := empty2 hq (by decide)
private def j348 : B 13 32768 := join2 j347 e4
private def e5 : B 13 40960 := empty2 hq (by decide)
private def j349 : B 14 32768 := join2 j348 e5
private def e6 : B 14 49152 := empty2 hq (by decide)
private def j350 : B 15 32768 := join2 j349 e6
private def j351 : B 16 0 := join2 j265 j350

def root : B 16 0 := j351
def base : ScalarLayers2.Input2 15 :=
  ScalarLayers2.of_block2 hq root (by decide)

end
end CompositeAP.Q15Hist
