import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Cyclic
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.HistogramTools
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Seventh
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.SlabData

namespace PrimePowerAP.Seventh
open Finset

private structure Checkpoint where
  size : ℕ
  bins : ℕ
  products : ℕ
  hits : ℕ
  moments : ℕ
  children : ℕ
  deriving Inhabited

private def digit (w i x : ℕ) := (x >>> (w*i)) &&& ((1 <<< w)-1)
private def pos : ℕ → ℕ
  | 43 => 0
  | 47 => 1
  | 53 => 2
  | 59 => 3
  | 61 => 4
  | 67 => 5
  | 71 => 6
  | 73 => 7
  | 79 => 8
  | 83 => 9
  | 89 => 10
  | 97 => 11
  | 101 => 12
  | 103 => 13
  | 107 => 14
  | 109 => 15
  | 113 => 16
  | 127 => 17
  | 131 => 18
  | 137 => 19
  | 139 => 20
  | 149 => 21
  | 151 => 22
  | 157 => 23
  | _ => 0


private def used (p : Checkpoint) (i : ℕ) := digit 24 i p.bins
private def mult (p : Checkpoint) (i : ℕ) := digit 48 i p.products
private def result (p : Checkpoint) (i : ℕ) : ℕ × ℕ :=
  (digit 24 i p.hits, digit 48 i p.moments)
private def child (p : Checkpoint) (i n : ℕ) := digit 10 (24*i + pos n) p.children

private def transition (k : ℕ) (p next : Checkpoint) (i : ℕ) : Prop :=
  let s := used p i
  let r := mult p i
  (∀ n ∈ small, s + bin n + k*o ≤ j₀+4 →
    let h := child p i n
    s + bin n + k*o ≤ j₀-7 ∧ h < next.size ∧ used next h = s+bin n ∧ mult next h = r*n) ∧
  (∑ n ∈ small, if s+bin n+k*o ≤ j₀ then result next (child p i n) else 0) = result p i

private instance (k : ℕ) (p next : Checkpoint) (i : ℕ) : Decidable (transition k p next i) := by
  unfold transition
  infer_instance

private def pages : ℕ → Checkpoint
  | 0 => ⟨524,
      CertificateNumbers.xfd2c622c2d3b,
      CertificateNumbers.x5aa6062f5c68,
      CertificateNumbers.xc0632962b16e,
      CertificateNumbers.x57d09721de97,
      0x0⟩
  | 1 => ⟨487,
      CertificateNumbers.xed1ada0a573e,
      CertificateNumbers.xfe2a512f54ab,
      CertificateNumbers.x3608173b23ea,
      CertificateNumbers.x8c3fc47d7cfd,
      CertificateNumbers.x261a29ffcdc7⟩
  | 2 => ⟨427,
      CertificateNumbers.x76376df65806,
      CertificateNumbers.x1bccb907dd5f,
      CertificateNumbers.x0b659bc5bb6f,
      CertificateNumbers.x05a8e25e6a1f,
      CertificateNumbers.x82ab1901f171⟩
  | 3 => ⟨341,
      CertificateNumbers.xede3c4123926,
      CertificateNumbers.x3e1eb0b0cbdf,
      CertificateNumbers.x6f031a3cd165,
      CertificateNumbers.x3987477e5180,
      CertificateNumbers.x9a6c9785cff0⟩
  | 4 => ⟨226,
      CertificateNumbers.xe419b7464528,
      CertificateNumbers.xd0b0f8c62622,
      CertificateNumbers.x188ae9bdee38,
      CertificateNumbers.xd2768894b2d0,
      CertificateNumbers.x1dcc08cc7c62⟩
  | 5 => ⟨105,
      0x468ef9468a2146840d46707b466af2464e6a4646e7464505463c37463b96463a534629384626ac461f054602b14600bf45f6fd45e94245ced545cd8145b2b745aca54594d84590bd458dff458bef458a8f457c134573c045730e454b0945477d4537cd45251c451757450e9844fcfe44d7d544d71444cbcb44aeec44a5b8449eca4497d6448785446cd3445c2a4454fb443cda4433ee442f0e43f89443f61143e8a043e10643d7b243bd2c43b8de43abe2439ed143936c4378e443661c43466a4335ed432adc431cf14302b442fd0842f1a742b8c242b7c942b5d442aff24286464242004226e342160441ffaa41dd1f41c62241c1bb4181dc4170b941665d413d96411ff6410b9140e71140a63940704f4069cc4061f34030e73fba253fb02b3f86503f6be53efa013eb5bb3e90423dda183d9a343ce40a3c2de0,
      CertificateNumbers.x4954279d6706,
      0x100000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000500000500000000000000000500000000000000000000000100000000000000000100000000000000000000000500000000000b00000500000500000b00000000000000000000000000000000000f00000f00000500000000000b00000000001400000500000500001400000500001400000000001500000500000f00002300001500001500001e00001500002300002400002300002800002400001500002800002300002400002d00005500002400003700004100004100005500005500005500004c0000970000870000970000ab0000a00000fb0000b90000dd00013600014500013b00017700024e00022b0002a900042f0004e7000712000a55,
      CertificateNumbers.x1f7d0dbacc5f,
      CertificateNumbers.x34c66a947e2b⟩
  | 6 => ⟨24,
      0x2873312823632808152779cd275c1e27006726c0e525d1b02587e12561f42513ec24ebc424990223e8ba2359c922f4a12252dc2219f721a33520e311209ecb1fc3281ecd1a1e16f0,
      0x9d00000000009700000000009500000000008b00000000008900000000008300000000007f00000000007100000000006d00000000006b00000000006700000000006500000000006100000000005900000000005300000000004f00000000004900000000004700000000004300000000003d00000000003b00000000003500000000002f00000000002b,
      0x1000000600002500001a00002d00004200005a00003e0000a200010b0002390002020002a000054f000576000ab000140a001eba,
      0xdca013c0000052d530200001fd55b2f00001650e3dc000026d424c2000038d40de800004d82271800003519465600008b1bcffe0000e56cde830001e94289a00001b978bb14000240d7737200048e8b84ed0004af6d814200092b15a86e00112f652976001a57dd2b70,
      CertificateNumbers.xb7aafbc57edd⟩
  | 7 => ⟨1,
      0x0,
      0x1,
      0x521d,
      0x466fcd9d8b,
      0x5c160541404c120441003c0e0340c02c0a0240801c060140400c0200400⟩
  | _ => default

private theorem base_ok : ∀ i : Fin (pages 0).size,
    used (pages 0) i ≤ j₀-7 ∧
    walk j₀ 0 (used (pages 0) i) (mult (pages 0) i) = result (pages 0) i := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem ok0 : ∀ i : Fin (pages 1).size,
    transition 0 (pages 1) (pages 0) i := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem ok1 : ∀ i : Fin (pages 2).size,
    transition 1 (pages 2) (pages 1) i := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem ok2 : ∀ i : Fin (pages 3).size,
    transition 2 (pages 3) (pages 2) i := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem ok3 : ∀ i : Fin (pages 4).size,
    transition 3 (pages 4) (pages 3) i := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem ok4 : ∀ i : Fin (pages 5).size,
    transition 4 (pages 5) (pages 4) i := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem ok5 : ∀ i : Fin (pages 6).size,
    transition 5 (pages 6) (pages 5) i := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem ok6 : ∀ i : Fin (pages 7).size,
    transition 6 (pages 7) (pages 6) i := by decide +kernel

private theorem all_ok {k : ℕ} (hk : k < 7) : ∀ i : Fin (pages (k+1)).size,
    transition k (pages (k+1)) (pages k) i := by
  interval_cases k
  · exact ok0
  · exact ok1
  · exact ok2
  · exact ok3
  · exact ok4
  · exact ok5
  · exact ok6

private theorem replay (j : ℕ) (jl : j₀-7 ≤ j) (jh : j ≤ j₀+4) (k : ℕ) (hk : k ≤ 7) :
    ∀ i : Fin (pages k).size,
    walk j k (used (pages k) i) (mult (pages k) i) = result (pages k) i := by
  induction k with
  | zero =>
    intro i
    obtain ⟨low,eqn⟩ := base_ok i
    have t : used (pages 0) i ≤ j := low.trans jl
    have t₀ : used (pages 0) i ≤ j₀ := by omega
    simpa only [walk,t,t₀,true_and] using eqn
  | succ k ih =>
    intro i
    have h := all_ok (k:=k) (by omega) i
    obtain ⟨links, totals⟩ := h
    rw [walk, ← totals]
    apply sum_congr rfl
    intro n hn
    by_cases hguard : used (pages (k+1)) i + bin n + k*o ≤ j₀+4
    · obtain ⟨low,inRange,hs,hr⟩ := links n hn hguard
      rw [ite_eq_left (low.trans jl),ite_eq_left (show used (pages (k+1)) i + bin n + k*o ≤ j₀ by omega)]
      have prev := ih (by omega) ⟨_,inRange⟩
      simpa only [hs,hr] using prev
    · rw [ite_eq_right (show ¬ used (pages (k+1)) i + bin n + k*o ≤ j by omega),
        ite_eq_right (show ¬ used (pages (k+1)) i + bin n + k*o ≤ j₀ by omega)]

-- The top row is a checked result for every ordered seven-tuple at this node.
noncomputable def firstCheckpoint : {v : ℕ × ℕ // v = result (pages 7) 0} := by
  refine ⟨?v, ?c⟩
  case c => reduce; rfl

theorem first_cell_moment {j : ℕ} (jl : j₀-7 ≤ j) (jh : j ≤ j₀+4) :
    spec j 7 0 1 = (21021,302523456907) := by
  have h := replay j jl jh 7 (by decide) ⟨0,by decide⟩
  have hs : used (pages 7) 0 = 0 := by decide
  have hr : mult (pages 7) 0 = 1 := by decide
  change walk j 7 (used (pages 7) 0) (mult (pages 7) 0) = result (pages 7) 0 at h
  rw [hs,hr] at h
  have bound : j₀+4+o < 0+7*o+2657565 := by decide
  calc
    _ = walk j 7 0 1 := (walk_sound _ _ _ _ (by omega)).symm
    _ = result (pages 7) 0 := h
    _ = firstCheckpoint.val := firstCheckpoint.property.symm
    _ = _ := by decide +kernel

end PrimePowerAP.Seventh

namespace PrimePowerAP.Q27Hist
open SharedBand

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb0x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb0k7)) := by
  refine SingleGap.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb0k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b0x6 : HistBank.Block 27 6 0 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb0k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 0+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 0 i) vb0x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb64x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb128k7)) := by
  refine SingleGap.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb128k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b64x6 : HistBank.Block 27 6 64 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb128k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 128+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 64 i) vb64x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb128x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb256k7)) := by
  refine SingleGap.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb256k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b128x6 : HistBank.Block 27 6 128 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb256k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 256+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 128 i) vb128x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb192x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb384k7)) := by
  refine SingleGap.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb384k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b192x6 : HistBank.Block 27 6 192 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb384k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 384+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 192 i) vb192x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb256x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb512k7)) := by
  refine SingleGap.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb512k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b256x6 : HistBank.Block 27 6 256 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb512k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 512+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 256 i) vb256x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb320x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb640k7)) := by
  refine SingleGap.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb640k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b320x6 : HistBank.Block 27 6 320 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb640k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 640+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 320 i) vb320x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb384x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb768k7)) := by
  refine SingleGap.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb768k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b384x6 : HistBank.Block 27 6 384 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb768k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 768+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 384 i) vb384x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb448x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb896k7)) := by
  refine SingleGap.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb896k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b448x6 : HistBank.Block 27 6 448 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb896k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 896+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 448 i) vb448x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb512x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb1024k7)) := by
  refine SingleGap.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb1024k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b512x6 : HistBank.Block 27 6 512 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb1024k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 1024+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 512 i) vb512x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb576x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb1152k7)) := by
  refine SingleGap.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb1152k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b576x6 : HistBank.Block 27 6 576 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb1152k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 1152+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 576 i) vb576x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb640x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb1280k7)) := by
  refine SingleGap.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb1280k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b640x6 : HistBank.Block 27 6 640 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb1280k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 1280+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 640 i) vb640x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb704x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb1408k7)) := by
  refine SingleGap.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb1408k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b704x6 : HistBank.Block 27 6 704 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb1408k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 1408+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 704 i) vb704x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb768x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb1536k7)) := by
  refine SingleGap.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb1536k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b768x6 : HistBank.Block 27 6 768 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb1536k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 1536+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 768 i) vb768x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb832x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb1664k7)) := by
  refine SingleGap.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb1664k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b832x6 : HistBank.Block 27 6 832 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb1664k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 1664+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 832 i) vb832x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb896x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb1792k7)) := by
  refine SingleGap.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb1792k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b896x6 : HistBank.Block 27 6 896 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb1792k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 1792+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 896 i) vb896x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb960x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb1920k7)) := by
  refine SingleGap.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb1920k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b960x6 : HistBank.Block 27 6 960 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb1920k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 1920+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 960 i) vb960x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb1024x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb2048k7)) := by
  refine SingleGap.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb2048k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b1024x6 : HistBank.Block 27 6 1024 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb2048k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 2048+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 1024 i) vb1024x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb1088x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb2176k7)) := by
  refine SingleGap.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb2176k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b1088x6 : HistBank.Block 27 6 1088 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb2176k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 2176+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 1088 i) vb1088x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb1152x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb2304k7)) := by
  refine SingleGap.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb2304k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b1152x6 : HistBank.Block 27 6 1152 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb2304k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 2304+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 1152 i) vb1152x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb1216x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb2432k7)) := by
  refine SingleGap.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb2432k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b1216x6 : HistBank.Block 27 6 1216 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb2432k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 2432+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 1216 i) vb1216x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb1280x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb2560k7)) := by
  refine SingleGap.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb2560k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b1280x6 : HistBank.Block 27 6 1280 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb2560k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 2560+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 1280 i) vb1280x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb1344x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb2688k7)) := by
  refine SingleGap.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb2688k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b1344x6 : HistBank.Block 27 6 1344 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb2688k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 2688+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 1344 i) vb1344x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb1408x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb2816k7)) := by
  refine SingleGap.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb2816k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b1408x6 : HistBank.Block 27 6 1408 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb2816k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 2816+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 1408 i) vb1408x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb1472x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb2944k7)) := by
  refine SingleGap.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb2944k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b1472x6 : HistBank.Block 27 6 1472 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb2944k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 2944+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 1472 i) vb1472x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb1536x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb3072k7)) := by
  refine SingleGap.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb3072k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b1536x6 : HistBank.Block 27 6 1536 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb3072k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 3072+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 1536 i) vb1536x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb1600x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb3200k7)) := by
  refine SingleGap.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb3200k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b1600x6 : HistBank.Block 27 6 1600 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb3200k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 3200+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 1600 i) vb1600x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb1664x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb3328k7)) := by
  refine SingleGap.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb3328k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b1664x6 : HistBank.Block 27 6 1664 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb3328k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 3328+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 1664 i) vb1664x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb1728x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb3456k7)) := by
  refine SingleGap.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb3456k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b1728x6 : HistBank.Block 27 6 1728 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb3456k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 3456+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 1728 i) vb1728x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb1792x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb3584k7)) := by
  refine SingleGap.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb3584k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b1792x6 : HistBank.Block 27 6 1792 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb3584k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 3584+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 1792 i) vb1792x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb1856x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb3712k7)) := by
  refine SingleGap.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb3712k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b1856x6 : HistBank.Block 27 6 1856 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb3712k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 3712+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 1856 i) vb1856x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb1920x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb3840k7)) := by
  refine SingleGap.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb3840k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b1920x6 : HistBank.Block 27 6 1920 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb3840k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 3840+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 1920 i) vb1920x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb1984x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb3968k7)) := by
  refine SingleGap.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb3968k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b1984x6 : HistBank.Block 27 6 1984 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb3968k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 3968+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 1984 i) vb1984x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb2048x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb4096k7)) := by
  refine SingleGap.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb4096k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b2048x6 : HistBank.Block 27 6 2048 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb4096k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 4096+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 2048 i) vb2048x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb2112x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb4224k7)) := by
  refine SingleGap.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb4224k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b2112x6 : HistBank.Block 27 6 2112 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb4224k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 4224+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 2112 i) vb2112x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb2176x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb4352k7)) := by
  refine SingleGap.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb4352k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b2176x6 : HistBank.Block 27 6 2176 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb4352k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 4352+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 2176 i) vb2176x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb2240x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb4480k7)) := by
  refine SingleGap.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb4480k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b2240x6 : HistBank.Block 27 6 2240 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb4480k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 4480+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 2240 i) vb2240x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb2304x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb4608k7)) := by
  refine SingleGap.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb4608k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b2304x6 : HistBank.Block 27 6 2304 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb4608k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 4608+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 2304 i) vb2304x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb2368x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb4736k7)) := by
  refine SingleGap.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb4736k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b2368x6 : HistBank.Block 27 6 2368 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb4736k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 4736+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 2368 i) vb2368x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb2432x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb4864k7)) := by
  refine SingleGap.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb4864k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b2432x6 : HistBank.Block 27 6 2432 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb4864k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 4864+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 2432 i) vb2432x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb2496x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb4992k7)) := by
  refine SingleGap.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb4992k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b2496x6 : HistBank.Block 27 6 2496 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb4992k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 4992+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 2496 i) vb2496x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb2560x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb5120k7)) := by
  refine SingleGap.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb5120k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b2560x6 : HistBank.Block 27 6 2560 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb5120k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 5120+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 2560 i) vb2560x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb2624x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb5248k7)) := by
  refine SingleGap.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb5248k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b2624x6 : HistBank.Block 27 6 2624 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb5248k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 5248+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 2624 i) vb2624x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb2688x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb5376k7)) := by
  refine SingleGap.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb5376k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b2688x6 : HistBank.Block 27 6 2688 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb5376k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 5376+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 2688 i) vb2688x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb2752x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb5504k7)) := by
  refine SingleGap.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb5504k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b2752x6 : HistBank.Block 27 6 2752 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb5504k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 5504+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 2752 i) vb2752x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb2816x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb5632k7)) := by
  refine SingleGap.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb5632k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b2816x6 : HistBank.Block 27 6 2816 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb5632k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 5632+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 2816 i) vb2816x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb2880x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb5760k7)) := by
  refine SingleGap.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb5760k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b2880x6 : HistBank.Block 27 6 2880 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb5760k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 5760+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 2880 i) vb2880x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb2944x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb5888k7)) := by
  refine SingleGap.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb5888k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b2944x6 : HistBank.Block 27 6 2944 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb5888k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 5888+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 2944 i) vb2944x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb3008x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb6016k7)) := by
  refine SingleGap.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb6016k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b3008x6 : HistBank.Block 27 6 3008 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb6016k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 6016+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 3008 i) vb3008x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb3072x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb6144k7)) := by
  refine SingleGap.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb6144k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b3072x6 : HistBank.Block 27 6 3072 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb6144k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 6144+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 3072 i) vb3072x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb3136x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb6272k7)) := by
  refine SingleGap.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb6272k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b3136x6 : HistBank.Block 27 6 3136 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb6272k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 6272+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 3136 i) vb3136x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb3200x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb6400k7)) := by
  refine SingleGap.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb6400k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b3200x6 : HistBank.Block 27 6 3200 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb6400k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 6400+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 3200 i) vb3200x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb3264x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb6528k7)) := by
  refine SingleGap.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb6528k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b3264x6 : HistBank.Block 27 6 3264 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb6528k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 6528+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 3264 i) vb3264x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb3328x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb6656k7)) := by
  refine SingleGap.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb6656k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b3328x6 : HistBank.Block 27 6 3328 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb6656k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 6656+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 3328 i) vb3328x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb3392x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb6784k7)) := by
  refine SingleGap.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb6784k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b3392x6 : HistBank.Block 27 6 3392 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb6784k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 6784+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 3392 i) vb3392x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb3456x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb6912k7)) := by
  refine SingleGap.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb6912k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b3456x6 : HistBank.Block 27 6 3456 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb6912k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 6912+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 3456 i) vb3456x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb3520x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb7040k7)) := by
  refine SingleGap.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb7040k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b3520x6 : HistBank.Block 27 6 3520 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb7040k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 7040+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 3520 i) vb3520x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb3584x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb7168k7)) := by
  refine SingleGap.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb7168k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b3584x6 : HistBank.Block 27 6 3584 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb7168k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 7168+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 3584 i) vb3584x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb3648x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb7296k7)) := by
  refine SingleGap.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb7296k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b3648x6 : HistBank.Block 27 6 3648 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb7296k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 7296+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 3648 i) vb3648x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb3712x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb7424k7)) := by
  refine SingleGap.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb7424k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b3712x6 : HistBank.Block 27 6 3712 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb7424k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 7424+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 3712 i) vb3712x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb3776x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb7552k7)) := by
  refine SingleGap.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb7552k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b3776x6 : HistBank.Block 27 6 3776 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb7552k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 7552+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 3776 i) vb3776x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb3840x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb7680k7)) := by
  refine SingleGap.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb7680k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b3840x6 : HistBank.Block 27 6 3840 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb7680k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 7680+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 3840 i) vb3840x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb3904x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb7808k7)) := by
  refine SingleGap.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb7808k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b3904x6 : HistBank.Block 27 6 3904 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb7808k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 7808+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 3904 i) vb3904x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb3968x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb7936k7)) := by
  refine SingleGap.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb7936k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b3968x6 : HistBank.Block 27 6 3968 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb7936k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 7936+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 3968 i) vb3968x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb4032x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb8064k7)) := by
  refine SingleGap.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb8064k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b4032x6 : HistBank.Block 27 6 4032 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb8064k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 8064+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 4032 i) vb4032x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb4096x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb8192k7)) := by
  refine SingleGap.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb8192k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b4096x6 : HistBank.Block 27 6 4096 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb8192k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 8192+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 4096 i) vb4096x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb4160x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb8320k7)) := by
  refine SingleGap.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb8320k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b4160x6 : HistBank.Block 27 6 4160 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb8320k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 8320+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 4160 i) vb4160x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb4224x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb8448k7)) := by
  refine SingleGap.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb8448k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b4224x6 : HistBank.Block 27 6 4224 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb8448k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 8448+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 4224 i) vb4224x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb4288x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb8576k7)) := by
  refine SingleGap.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb8576k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b4288x6 : HistBank.Block 27 6 4288 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb8576k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 8576+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 4288 i) vb4288x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb4352x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb8704k7)) := by
  refine SingleGap.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb8704k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b4352x6 : HistBank.Block 27 6 4352 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb8704k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 8704+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 4352 i) vb4352x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb4416x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb8832k7)) := by
  refine SingleGap.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb8832k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b4416x6 : HistBank.Block 27 6 4416 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb8832k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 8832+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 4416 i) vb4416x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb4480x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb8960k7)) := by
  refine SingleGap.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb8960k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b4480x6 : HistBank.Block 27 6 4480 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb8960k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 8960+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 4480 i) vb4480x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb4544x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb9088k7)) := by
  refine SingleGap.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb9088k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b4544x6 : HistBank.Block 27 6 4544 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb9088k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 9088+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 4544 i) vb4544x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb4608x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb9216k7)) := by
  refine SingleGap.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb9216k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b4608x6 : HistBank.Block 27 6 4608 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb9216k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 9216+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 4608 i) vb4608x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb4672x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb9344k7)) := by
  refine SingleGap.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb9344k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b4672x6 : HistBank.Block 27 6 4672 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb9344k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 9344+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 4672 i) vb4672x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb4736x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb9472k7)) := by
  refine SingleGap.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb9472k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b4736x6 : HistBank.Block 27 6 4736 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb9472k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 9472+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 4736 i) vb4736x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb4800x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb9600k7)) := by
  refine SingleGap.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb9600k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b4800x6 : HistBank.Block 27 6 4800 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb9600k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 9600+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 4800 i) vb4800x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb4864x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb9728k7)) := by
  refine SingleGap.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb9728k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b4864x6 : HistBank.Block 27 6 4864 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb9728k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 9728+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 4864 i) vb4864x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb4928x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb9856k7)) := by
  refine SingleGap.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb9856k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b4928x6 : HistBank.Block 27 6 4928 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb9856k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 9856+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 4928 i) vb4928x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb4992x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb9984k7)) := by
  refine SingleGap.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb9984k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b4992x6 : HistBank.Block 27 6 4992 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb9984k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 9984+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 4992 i) vb4992x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb5056x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb10112k7)) := by
  refine SingleGap.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb10112k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b5056x6 : HistBank.Block 27 6 5056 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb10112k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 10112+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 5056 i) vb5056x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb5120x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb10240k7)) := by
  refine SingleGap.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb10240k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b5120x6 : HistBank.Block 27 6 5120 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb10240k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 10240+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 5120 i) vb5120x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb5184x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb10368k7)) := by
  refine SingleGap.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb10368k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b5184x6 : HistBank.Block 27 6 5184 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb10368k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 10368+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 5184 i) vb5184x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb5248x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb10496k7)) := by
  refine SingleGap.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb10496k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b5248x6 : HistBank.Block 27 6 5248 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb10496k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 10496+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 5248 i) vb5248x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb5312x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb10624k7)) := by
  refine SingleGap.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb10624k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b5312x6 : HistBank.Block 27 6 5312 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb10624k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 10624+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 5312 i) vb5312x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb5376x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb10752k7)) := by
  refine SingleGap.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb10752k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b5376x6 : HistBank.Block 27 6 5376 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb10752k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 10752+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 5376 i) vb5376x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb5440x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb10880k7)) := by
  refine SingleGap.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb10880k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b5440x6 : HistBank.Block 27 6 5440 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb10880k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 10880+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 5440 i) vb5440x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb5504x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb11008k7)) := by
  refine SingleGap.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb11008k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b5504x6 : HistBank.Block 27 6 5504 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb11008k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 11008+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 5504 i) vb5504x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb5568x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb11136k7)) := by
  refine SingleGap.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb11136k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b5568x6 : HistBank.Block 27 6 5568 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb11136k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 11136+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 5568 i) vb5568x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb5632x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb11264k7)) := by
  refine SingleGap.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb11264k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b5632x6 : HistBank.Block 27 6 5632 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb11264k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 11264+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 5632 i) vb5632x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb5696x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb11392k7)) := by
  refine SingleGap.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb11392k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b5696x6 : HistBank.Block 27 6 5696 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb11392k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 11392+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 5696 i) vb5696x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb5760x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb11520k7)) := by
  refine SingleGap.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb11520k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b5760x6 : HistBank.Block 27 6 5760 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb11520k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 11520+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 5760 i) vb5760x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb5824x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb11648k7)) := by
  refine SingleGap.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb11648k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b5824x6 : HistBank.Block 27 6 5824 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb11648k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 11648+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 5824 i) vb5824x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb5888x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb11776k7)) := by
  refine SingleGap.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb11776k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b5888x6 : HistBank.Block 27 6 5888 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb11776k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 11776+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 5888 i) vb5888x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb5952x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb11904k7)) := by
  refine SingleGap.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb11904k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b5952x6 : HistBank.Block 27 6 5952 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb11904k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 11904+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 5952 i) vb5952x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb6016x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb12032k7)) := by
  refine SingleGap.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb12032k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b6016x6 : HistBank.Block 27 6 6016 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb12032k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 12032+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 6016 i) vb6016x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb6080x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb12160k7)) := by
  refine SingleGap.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb12160k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b6080x6 : HistBank.Block 27 6 6080 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb12160k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 12160+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 6080 i) vb6080x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb6144x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb12288k7)) := by
  refine SingleGap.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb12288k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b6144x6 : HistBank.Block 27 6 6144 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb12288k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 12288+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 6144 i) vb6144x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb6208x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb12416k7)) := by
  refine SingleGap.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb12416k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b6208x6 : HistBank.Block 27 6 6208 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb12416k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 12416+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 6208 i) vb6208x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb6272x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb12544k7)) := by
  refine SingleGap.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb12544k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b6272x6 : HistBank.Block 27 6 6272 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb12544k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 12544+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 6272 i) vb6272x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb6336x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb12672k7)) := by
  refine SingleGap.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb12672k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b6336x6 : HistBank.Block 27 6 6336 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb12672k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 12672+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 6336 i) vb6336x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb6400x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb12800k7)) := by
  refine SingleGap.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb12800k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b6400x6 : HistBank.Block 27 6 6400 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb12800k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 12800+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 6400 i) vb6400x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb6464x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb12928k7)) := by
  refine SingleGap.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb12928k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b6464x6 : HistBank.Block 27 6 6464 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb12928k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 12928+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 6464 i) vb6464x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb6528x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb13056k7)) := by
  refine SingleGap.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb13056k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b6528x6 : HistBank.Block 27 6 6528 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb13056k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 13056+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 6528 i) vb6528x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb6592x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb13184k7)) := by
  refine SingleGap.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb13184k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b6592x6 : HistBank.Block 27 6 6592 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb13184k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 13184+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 6592 i) vb6592x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb6656x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb13312k7)) := by
  refine SingleGap.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb13312k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b6656x6 : HistBank.Block 27 6 6656 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb13312k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 13312+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 6656 i) vb6656x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb6720x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb13440k7)) := by
  refine SingleGap.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb13440k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b6720x6 : HistBank.Block 27 6 6720 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb13440k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 13440+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 6720 i) vb6720x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb6784x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb13568k7)) := by
  refine SingleGap.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb13568k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b6784x6 : HistBank.Block 27 6 6784 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb13568k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 13568+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 6784 i) vb6784x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb6848x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb13696k7)) := by
  refine SingleGap.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb13696k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b6848x6 : HistBank.Block 27 6 6848 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb13696k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 13696+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 6848 i) vb6848x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb6912x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb13824k7)) := by
  refine SingleGap.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb13824k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b6912x6 : HistBank.Block 27 6 6912 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb13824k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 13824+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 6912 i) vb6912x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb6976x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb13952k7)) := by
  refine SingleGap.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb13952k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b6976x6 : HistBank.Block 27 6 6976 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb13952k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 13952+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 6976 i) vb6976x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb7040x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb14080k7)) := by
  refine SingleGap.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb14080k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b7040x6 : HistBank.Block 27 6 7040 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb14080k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 14080+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 7040 i) vb7040x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb7104x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb14208k7)) := by
  refine SingleGap.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb14208k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b7104x6 : HistBank.Block 27 6 7104 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb14208k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 14208+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 7104 i) vb7104x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb7168x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb14336k7)) := by
  refine SingleGap.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb14336k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b7168x6 : HistBank.Block 27 6 7168 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb14336k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 14336+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 7168 i) vb7168x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb7232x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb14464k7)) := by
  refine SingleGap.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb14464k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b7232x6 : HistBank.Block 27 6 7232 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb14464k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 14464+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 7232 i) vb7232x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb7296x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb14592k7)) := by
  refine SingleGap.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb14592k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b7296x6 : HistBank.Block 27 6 7296 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb14592k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 14592+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 7296 i) vb7296x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb7360x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb14720k7)) := by
  refine SingleGap.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb14720k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b7360x6 : HistBank.Block 27 6 7360 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb14720k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 14720+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 7360 i) vb7360x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb7424x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb14848k7)) := by
  refine SingleGap.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb14848k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b7424x6 : HistBank.Block 27 6 7424 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb14848k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 14848+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 7424 i) vb7424x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb7488x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb14976k7)) := by
  refine SingleGap.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb14976k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b7488x6 : HistBank.Block 27 6 7488 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb14976k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 14976+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 7488 i) vb7488x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb7552x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb15104k7)) := by
  refine SingleGap.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb15104k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b7552x6 : HistBank.Block 27 6 7552 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb15104k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 15104+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 7552 i) vb7552x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb7616x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb15232k7)) := by
  refine SingleGap.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb15232k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b7616x6 : HistBank.Block 27 6 7616 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb15232k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 15232+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 7616 i) vb7616x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb7680x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb15360k7)) := by
  refine SingleGap.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb15360k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b7680x6 : HistBank.Block 27 6 7680 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb15360k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 15360+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 7680 i) vb7680x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb7744x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb15488k7)) := by
  refine SingleGap.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb15488k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b7744x6 : HistBank.Block 27 6 7744 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb15488k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 15488+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 7744 i) vb7744x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb7808x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb15616k7)) := by
  refine SingleGap.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb15616k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b7808x6 : HistBank.Block 27 6 7808 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb15616k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 15616+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 7808 i) vb7808x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb7872x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb15744k7)) := by
  refine SingleGap.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb15744k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b7872x6 : HistBank.Block 27 6 7872 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb15744k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 15744+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 7872 i) vb7872x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb7936x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb15872k7)) := by
  refine SingleGap.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb15872k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b7936x6 : HistBank.Block 27 6 7936 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb15872k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 15872+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 7936 i) vb7936x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb8000x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb16000k7)) := by
  refine SingleGap.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb16000k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b8000x6 : HistBank.Block 27 6 8000 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb16000k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 16000+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 8000 i) vb8000x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb8064x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb16128k7)) := by
  refine SingleGap.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb16128k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b8064x6 : HistBank.Block 27 6 8064 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb16128k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 16128+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 8064 i) vb8064x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb8128x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb16256k7)) := by
  refine SingleGap.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb16256k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b8128x6 : HistBank.Block 27 6 8128 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb16256k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 16256+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 8128 i) vb8128x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb8192x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb16384k7)) := by
  refine SingleGap.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb16384k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b8192x6 : HistBank.Block 27 6 8192 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb16384k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 16384+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 8192 i) vb8192x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb8256x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb16512k7)) := by
  refine SingleGap.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb16512k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b8256x6 : HistBank.Block 27 6 8256 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb16512k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 16512+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 8256 i) vb8256x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb8320x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb16640k7)) := by
  refine SingleGap.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb16640k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b8320x6 : HistBank.Block 27 6 8320 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb16640k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 16640+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 8320 i) vb8320x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb8384x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb16768k7)) := by
  refine SingleGap.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb16768k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b8384x6 : HistBank.Block 27 6 8384 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb16768k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 16768+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 8384 i) vb8384x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb8448x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb16896k7)) := by
  refine SingleGap.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb16896k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b8448x6 : HistBank.Block 27 6 8448 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb16896k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 16896+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 8448 i) vb8448x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb8512x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb17024k7)) := by
  refine SingleGap.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb17024k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b8512x6 : HistBank.Block 27 6 8512 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb17024k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 17024+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 8512 i) vb8512x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb8576x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb17152k7)) := by
  refine SingleGap.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb17152k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b8576x6 : HistBank.Block 27 6 8576 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb17152k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 17152+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 8576 i) vb8576x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb8640x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb17280k7)) := by
  refine SingleGap.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb17280k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b8640x6 : HistBank.Block 27 6 8640 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb17280k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 17280+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 8640 i) vb8640x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb8704x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb17408k7)) := by
  refine SingleGap.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb17408k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b8704x6 : HistBank.Block 27 6 8704 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb17408k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 17408+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 8704 i) vb8704x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb8768x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb17536k7)) := by
  refine SingleGap.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb17536k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b8768x6 : HistBank.Block 27 6 8768 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb17536k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 17536+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 8768 i) vb8768x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb8832x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb17664k7)) := by
  refine SingleGap.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb17664k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b8832x6 : HistBank.Block 27 6 8832 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb17664k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 17664+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 8832 i) vb8832x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb8896x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb17792k7)) := by
  refine SmallWindow.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb17792k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b8896x6 : HistBank.Block 27 6 8896 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb17792k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 17792+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 8896 i) vb8896x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb8960x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb17920k7)) := by
  refine SmallWindow.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb17920k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b8960x6 : HistBank.Block 27 6 8960 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb17920k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 17920+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 8960 i) vb8960x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb9024x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb18048k7)) := by
  refine SmallWindow.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb18048k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b9024x6 : HistBank.Block 27 6 9024 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb18048k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 18048+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 9024 i) vb9024x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb9088x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb18176k7)) := by
  refine SmallWindow.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb18176k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b9088x6 : HistBank.Block 27 6 9088 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb18176k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 18176+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 9088 i) vb9088x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb9152x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb18304k7)) := by
  refine SmallWindow.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb18304k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b9152x6 : HistBank.Block 27 6 9152 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb18304k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 18304+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 9152 i) vb9152x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb9216x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb18432k7)) := by
  refine SmallWindow.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb18432k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b9216x6 : HistBank.Block 27 6 9216 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb18432k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 18432+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 9216 i) vb9216x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb9280x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb18560k7)) := by
  refine SmallWindow.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb18560k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b9280x6 : HistBank.Block 27 6 9280 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb18560k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 18560+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 9280 i) vb9280x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb9344x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb18688k7)) := by
  refine SmallWindow.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb18688k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b9344x6 : HistBank.Block 27 6 9344 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb18688k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 18688+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 9344 i) vb9344x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb9408x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb18816k7)) := by
  refine SmallWindow.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb18816k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b9408x6 : HistBank.Block 27 6 9408 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb18816k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 18816+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 9408 i) vb9408x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb9472x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb18944k7)) := by
  refine SmallWindow.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb18944k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b9472x6 : HistBank.Block 27 6 9472 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb18944k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 18944+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 9472 i) vb9472x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb9536x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb19072k7)) := by
  refine SmallWindow.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb19072k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b9536x6 : HistBank.Block 27 6 9536 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb19072k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 19072+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 9536 i) vb9536x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb9600x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb19200k7)) := by
  refine SmallWindow.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb19200k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b9600x6 : HistBank.Block 27 6 9600 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb19200k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 19200+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 9600 i) vb9600x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb9664x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb19328k7)) := by
  refine SmallWindow.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb19328k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b9664x6 : HistBank.Block 27 6 9664 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb19328k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 19328+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 9664 i) vb9664x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb9728x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb19456k7)) := by
  refine SmallWindow.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb19456k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b9728x6 : HistBank.Block 27 6 9728 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb19456k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 19456+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 9728 i) vb9728x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb9792x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb19584k7)) := by
  refine SmallWindow.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb19584k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b9792x6 : HistBank.Block 27 6 9792 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb19584k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 19584+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 9792 i) vb9792x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb9856x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb19712k7)) := by
  refine SmallWindow.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb19712k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b9856x6 : HistBank.Block 27 6 9856 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb19712k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 19712+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 9856 i) vb9856x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb9920x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb19840k7)) := by
  refine SmallWindow.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb19840k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b9920x6 : HistBank.Block 27 6 9920 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb19840k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 19840+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 9920 i) vb9920x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb9984x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb19968k7)) := by
  refine SmallWindow.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb19968k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b9984x6 : HistBank.Block 27 6 9984 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb19968k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 19968+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 9984 i) vb9984x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb10048x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb20096k7)) := by
  refine SmallWindow.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb20096k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b10048x6 : HistBank.Block 27 6 10048 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb20096k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 20096+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 10048 i) vb10048x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb10112x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb20224k7)) := by
  refine SmallWindow.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb20224k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b10112x6 : HistBank.Block 27 6 10112 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb20224k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 20224+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 10112 i) vb10112x6 (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb10176x6 : Cache (FastRows.permute 27 6 (projected 27 CommonBands.hb20352k7)) := by
  refine SmallWindow.restore (q:=27) (FastRows.permute 27 6) (by decide) CommonBands.hb20352k7 (by decide +kernel) (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b10176x6 : HistBank.Block 27 6 10176 :=
  FastRows.fromBand (by decide) (by decide) CommonBands.hb20352k7 (by
    intro i
    change HistTile.e 9 (HistBank.startBinAt 9 20352+2*i)=_
    exact e_group (p:=9) (q:=27) (r:=2) (by decide) (by decide) (by decide) 10176 i) vb10176x6 (by decide +kernel)
end PrimePowerAP.Q27Hist
