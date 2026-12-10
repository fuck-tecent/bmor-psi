import Conjectures.Cuts.Taskaf9de710fbe2647053d3ac17.Carried02

-- Carried library definitions and engine lemmas from Conjectures.Cuts.Task6f45adaf7a957b962a2f766b
-- Original author: zhangyanzt, commit b0ae3c5adcaa83d70acb314ef4897116f647f620.

noncomputable section

namespace B6f45
open Real Finset

section
namespace ScanData
open Density EndpointRank FastScan LogShort SharpLong
noncomputable def Y7 (q:ℕ):ℕ:=if q.Coprime zh then q else q.totient
noncomputable def Yh (q:ℕ):ℕ :=
  match q with
  | 17 =>85
  | 19 =>96
  | 21 =>68
  | 23 =>86
  | 25 =>148
  | 27 =>151
  | 29 =>86
  | 31 =>86
  | 32 =>178
  | 33 =>73
  | 35 =>59
  | 36 =>88
  | 37 =>183
  | 39 =>69
  | 40 =>122
  | 41 =>193
  | 43 =>179
  | 44 =>103
  | 45 =>69
  | 47 =>182
  | 48 =>130
  | 49 =>143
  | 51 =>78
  | 52 =>81
  | 53 =>169
  | 55 =>72
  | 56 =>123
  | 57 =>85
  | 59 =>176
  | 60 =>55
  | 61 =>212
  | 63 =>87
  | 64 =>178
  | 65 =>78
  | 67 =>187
  | _ =>500
noncomputable def Yg (q:ℕ):ℕ :=
  match q with
  | 17 =>7
  | 19 =>15
  | 21 =>4
  | 23 =>10
  | 25 =>14
  | 27 =>12
  | 29 =>11
  | 31 =>10
  | 32 =>16
  | 33 =>10
  | 35 =>8
  | 36 =>6
  | 37 =>12
  | 39 =>8
  | 40 =>10
  | 41 =>22
  | 43 =>16
  | 44 =>10
  | 45 =>14
  | 47 =>14
  | 48 =>13
  | 49 =>10
  | 51 =>9
  | 52 =>7
  | 53 =>25
  | 55 =>16
  | 56 =>9
  | 57 =>17
  | 59 =>16
  | 60 =>8
  | 61 =>12
  | 63 =>10
  | 64 =>12
  | 65 =>12
  | 67 =>12
  | _ =>50
noncomputable def Y6 (q:ℕ):ℕ :=
  match q with
  | 17 =>122
  | 19 =>145
  | 21 =>96
  | 23 =>126
  | 25 =>214
  | 27 =>216
  | 29 =>127
  | 31 =>126
  | 32 =>256
  | 33 =>109
  | 35 =>88
  | 36 =>125
  | 37 =>259
  | 39 =>101
  | 40 =>175
  | 41 =>282
  | 43 =>257
  | 44 =>149
  | 45 =>107
  | 47 =>259
  | 48 =>188
  | 49 =>203
  | 51 =>114
  | 52 =>116
  | 53 =>253
  | 55 =>113
  | 56 =>175
  | 57 =>132
  | 59 =>253
  | 60 =>82
  | 61 =>298
  | 63 =>127
  | 64 =>252
  | 65 =>117
  | 67 =>264
  | _ =>700
noncomputable def zkk:=(EndpointRank.step 17 31 11 (EndpointRank.step 17 29 10 (EndpointRank.step 17 23 3 (EndpointRank.step 17 19 9 (EndpointRank.step 17 13 4 (EndpointRank.step 17 11 14 (EndpointRank.step 17 7 5 (EndpointRank.step 17 5 7 (EndpointRank.step 17 3 6 (EndpointRank.step 17 2 9 (QZ 17)))))))))))
noncomputable def zrI:Qx 17 zh zkk:=by
  have r0:=EndpointRank.initial (q:=17) (by decide)
  have r1:=EndpointRank.extend (p:=2) (z:=9) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r0
  have r2:=EndpointRank.extend (p:=3) (z:=6) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r1
  have r3:=EndpointRank.extend (p:=5) (z:=7) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r2
  have r4:=EndpointRank.extend (p:=7) (z:=5) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r3
  have r5:=EndpointRank.extend (p:=11) (z:=14) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r4
  have r6:=EndpointRank.extend (p:=13) (z:=4) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r5
  have r7:=EndpointRank.extend (p:=19) (z:=9) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r6
  have r8:=EndpointRank.extend (p:=23) (z:=3) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r7
  have r9:=EndpointRank.extend (p:=29) (z:=10) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r8
  have r10:=EndpointRank.extend (p:=31) (z:=11) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r9
  rw [show 17*2*3*5*7*11*13*19*23*29*31 = zh by decide] at r10
  exact r10
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def zmV:Q7 17 16 Q6 7 zkk = true:=by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def ztj:Q0 17 5760 2711910 [(2,1),(3,2),(5,3),(7,5),(11,2),(13,10)] = true:=by decide +kernel
noncomputable def zwx:Qr 17 zh ((zO:ℝ)/((zh:ℝ)*16)) 85:=by
  have h0:=FastScan.sound (q:=17) (T:=5760) (E:=2711910) (psInv:=[(2,1),(3,2),(5,3),(7,5),(11,2),(13,10)]) (by decide) (by decide) (by decide) (by decide) (by decide) ztj
  have h1:=Density.lift (p:=19) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2:=Density.lift (p:=23) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3:=Density.lift (p:=29) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4:=Density.lift (p:=31) (by decide) (by decide) (by decide) (by decide +kernel) h3
  rw [show (17*([(2,1),(3,2),(5,3),(7,5),(11,2),(13,10)].map Prod.fst).prod)*19*23*29*31 = zh by decide] at h4
  have hf:=h4
  intro a ha hc t ht
  have h:=hf a ha hc t ht
  norm_num [zO,zh] at h ⊢
  linarith only [h]
noncomputable def zkl:=(EndpointRank.step 19 31 8 (EndpointRank.step 19 29 2 (EndpointRank.step 19 23 5 (EndpointRank.step 19 17 9 (EndpointRank.step 19 13 3 (EndpointRank.step 19 11 7 (EndpointRank.step 19 7 11 (EndpointRank.step 19 5 4 (EndpointRank.step 19 3 13 (EndpointRank.step 19 2 10 (QZ 19)))))))))))
noncomputable def zrJ:Qx 19 zh zkl:=by
  have r0:=EndpointRank.initial (q:=19) (by decide)
  have r1:=EndpointRank.extend (p:=2) (z:=10) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r0
  have r2:=EndpointRank.extend (p:=3) (z:=13) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r1
  have r3:=EndpointRank.extend (p:=5) (z:=4) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r2
  have r4:=EndpointRank.extend (p:=7) (z:=11) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r3
  have r5:=EndpointRank.extend (p:=11) (z:=7) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r4
  have r6:=EndpointRank.extend (p:=13) (z:=3) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r5
  have r7:=EndpointRank.extend (p:=17) (z:=9) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r6
  have r8:=EndpointRank.extend (p:=23) (z:=5) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r7
  have r9:=EndpointRank.extend (p:=29) (z:=2) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r8
  have r10:=EndpointRank.extend (p:=31) (z:=8) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r9
  rw [show 19*2*3*5*7*11*13*17*23*29*31 = zh by decide] at r10
  exact r10
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def zmW:Q7 19 18 Q6 15 zkl = true:=by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def ztk:Q0 19 5760 3405450 [(2,1),(3,1),(5,4),(7,3),(11,7),(13,11)] = true:=by decide +kernel
noncomputable def zwy:Qr 19 zh ((zO:ℝ)/((zh:ℝ)*18)) 96:=by
  have h0:=FastScan.sound (q:=19) (T:=5760) (E:=3405450) (psInv:=[(2,1),(3,1),(5,4),(7,3),(11,7),(13,11)]) (by decide) (by decide) (by decide) (by decide) (by decide) ztk
  have h1:=Density.lift (p:=17) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2:=Density.lift (p:=23) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3:=Density.lift (p:=29) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4:=Density.lift (p:=31) (by decide) (by decide) (by decide) (by decide +kernel) h3
  rw [show (19*([(2,1),(3,1),(5,4),(7,3),(11,7),(13,11)].map Prod.fst).prod)*17*23*29*31 = zh by decide] at h4
  have hf:=h4
  intro a ha hc t ht
  have h:=hf a ha hc t ht
  norm_num [zO,zh] at h ⊢
  linarith only [h]
noncomputable def zkm:=(EndpointRank.step 21 31 19 (EndpointRank.step 21 29 8 (EndpointRank.step 21 23 11 (EndpointRank.step 21 19 10 (EndpointRank.step 21 17 5 (EndpointRank.step 21 13 13 (EndpointRank.step 21 11 2 (EndpointRank.step 21 5 17 (EndpointRank.step 21 2 11 (QZ 21))))))))))
noncomputable def zrK:Qx 21 zh zkm:=by
  have r0:=EndpointRank.initial (q:=21) (by decide)
  have r1:=EndpointRank.extend (p:=2) (z:=11) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r0
  have r2:=EndpointRank.extend (p:=5) (z:=17) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r1
  have r3:=EndpointRank.extend (p:=11) (z:=2) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r2
  have r4:=EndpointRank.extend (p:=13) (z:=13) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r3
  have r5:=EndpointRank.extend (p:=17) (z:=5) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r4
  have r6:=EndpointRank.extend (p:=19) (z:=10) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r5
  have r7:=EndpointRank.extend (p:=23) (z:=11) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r6
  have r8:=EndpointRank.extend (p:=29) (z:=8) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r7
  have r9:=EndpointRank.extend (p:=31) (z:=19) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r8
  rw [show 21*2*5*11*13*17*19*23*29*31 = zh by decide] at r9
  exact r9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def zmX:Q7 21 12 Q6 4 zkm = true:=by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def ztl:Q0 21 7680 2146290 [(2,1),(5,1),(11,10),(13,5),(17,13)] = true:=by decide +kernel
noncomputable def zwz:Qr 21 zh ((zO:ℝ)/((zh:ℝ)*12)) 68:=by
  have h0:=FastScan.sound (q:=21) (T:=7680) (E:=2146290) (psInv:=[(2,1),(5,1),(11,10),(13,5),(17,13)]) (by decide) (by decide) (by decide) (by decide) (by decide) ztl
  have h1:=Density.lift (p:=19) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2:=Density.lift (p:=23) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3:=Density.lift (p:=29) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4:=Density.lift (p:=31) (by decide) (by decide) (by decide) (by decide +kernel) h3
  rw [show (21*([(2,1),(5,1),(11,10),(13,5),(17,13)].map Prod.fst).prod)*19*23*29*31 = zh by decide] at h4
  have hf:=h4
  intro a ha hc t ht
  have h:=hf a ha hc t ht
  norm_num [zO,zh] at h ⊢
  linarith only [h]
noncomputable def zkn:=(EndpointRank.step 23 31 3 (EndpointRank.step 23 29 4 (EndpointRank.step 23 19 17 (EndpointRank.step 23 17 19 (EndpointRank.step 23 13 16 (EndpointRank.step 23 11 21 (EndpointRank.step 23 7 10 (EndpointRank.step 23 5 14 (EndpointRank.step 23 3 8 (EndpointRank.step 23 2 12 (QZ 23)))))))))))
noncomputable def zrL:Qx 23 zh zkn:=by
  have r0:=EndpointRank.initial (q:=23) (by decide)
  have r1:=EndpointRank.extend (p:=2) (z:=12) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r0
  have r2:=EndpointRank.extend (p:=3) (z:=8) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r1
  have r3:=EndpointRank.extend (p:=5) (z:=14) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r2
  have r4:=EndpointRank.extend (p:=7) (z:=10) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r3
  have r5:=EndpointRank.extend (p:=11) (z:=21) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r4
  have r6:=EndpointRank.extend (p:=13) (z:=16) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r5
  have r7:=EndpointRank.extend (p:=17) (z:=19) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r6
  have r8:=EndpointRank.extend (p:=19) (z:=17) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r7
  have r9:=EndpointRank.extend (p:=29) (z:=4) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r8
  have r10:=EndpointRank.extend (p:=31) (z:=3) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r9
  rw [show 23*2*3*5*7*11*13*17*19*29*31 = zh by decide] at r10
  exact r10
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def zmY:Q7 23 22 Q6 10 zkn = true:=by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def ztm:Q0 23 5760 3681420 [(2,1),(3,2),(5,2),(7,4),(11,1),(13,4)] = true:=by decide +kernel
noncomputable def zwA:Qr 23 zh ((zO:ℝ)/((zh:ℝ)*22)) 86:=by
  have h0:=FastScan.sound (q:=23) (T:=5760) (E:=3681420) (psInv:=[(2,1),(3,2),(5,2),(7,4),(11,1),(13,4)]) (by decide) (by decide) (by decide) (by decide) (by decide) ztm
  have h1:=Density.lift (p:=17) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2:=Density.lift (p:=19) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3:=Density.lift (p:=29) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4:=Density.lift (p:=31) (by decide) (by decide) (by decide) (by decide +kernel) h3
  rw [show (23*([(2,1),(3,2),(5,2),(7,4),(11,1),(13,4)].map Prod.fst).prod)*17*19*29*31 = zh by decide] at h4
  have hf:=h4
  intro a ha hc t ht
  have h:=hf a ha hc t ht
  norm_num [zO,zh] at h ⊢
  linarith only [h]
noncomputable def zko:=(EndpointRank.step 25 31 21 (EndpointRank.step 25 29 19 (EndpointRank.step 25 23 12 (EndpointRank.step 25 19 4 (EndpointRank.step 25 17 3 (EndpointRank.step 25 13 2 (EndpointRank.step 25 11 16 (EndpointRank.step 25 7 18 (EndpointRank.step 25 3 17 (EndpointRank.step 25 2 13 (QZ 25)))))))))))
noncomputable def zrM:Qx 25 zh zko:=by
  have r0:=EndpointRank.initial (q:=25) (by decide)
  have r1:=EndpointRank.extend (p:=2) (z:=13) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r0
  have r2:=EndpointRank.extend (p:=3) (z:=17) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r1
  have r3:=EndpointRank.extend (p:=7) (z:=18) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r2
  have r4:=EndpointRank.extend (p:=11) (z:=16) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r3
  have r5:=EndpointRank.extend (p:=13) (z:=2) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r4
  have r6:=EndpointRank.extend (p:=17) (z:=3) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r5
  have r7:=EndpointRank.extend (p:=19) (z:=4) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r6
  have r8:=EndpointRank.extend (p:=23) (z:=12) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r7
  have r9:=EndpointRank.extend (p:=29) (z:=19) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r8
  have r10:=EndpointRank.extend (p:=31) (z:=21) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r9
  rw [show 25*2*3*7*11*13*17*19*23*29*31 = 5*zh by decide] at r10
  exact Ur (k:=5) (by decide) r10
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def zmZ:Q7 25 20 Q6 14 zko = true:=by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def ztn:Q0 25 1440 692520 [(2,1),(3,1),(7,2),(11,4),(13,12)] = true:=by decide +kernel
noncomputable def zwB:Qr 25 zh ((zO:ℝ)/((zh:ℝ)*20)) 148:=by
  have h0:=FastScan.sound (q:=25) (T:=1440) (E:=692520) (psInv:=[(2,1),(3,1),(7,2),(11,4),(13,12)]) (by decide) (by decide) (by decide) (by decide) (by decide) ztn
  have h1:=Density.lift (p:=17) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2:=Density.lift (p:=19) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3:=Density.lift (p:=23) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4:=Density.lift (p:=29) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5:=Density.lift (p:=31) (by decide) (by decide) (by decide) (by decide +kernel) h4
  rw [show (25*([(2,1),(3,1),(7,2),(11,4),(13,12)].map Prod.fst).prod)*17*19*23*29*31 = 5*zh by decide] at h5
  have hf:=Uc (k:=5) (by decide) h5
  intro a ha hc t ht
  have h:=hf a ha hc t ht
  norm_num [zO,zh] at h ⊢
  linarith only [h]
noncomputable def zkp:=(EndpointRank.step 27 31 7 (EndpointRank.step 27 29 14 (EndpointRank.step 27 23 20 (EndpointRank.step 27 19 10 (EndpointRank.step 27 17 8 (EndpointRank.step 27 13 25 (EndpointRank.step 27 11 5 (EndpointRank.step 27 7 4 (EndpointRank.step 27 5 11 (EndpointRank.step 27 2 14 (QZ 27)))))))))))
noncomputable def zrN:Qx 27 zh zkp:=by
  have r0:=EndpointRank.initial (q:=27) (by decide)
  have r1:=EndpointRank.extend (p:=2) (z:=14) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r0
  have r2:=EndpointRank.extend (p:=5) (z:=11) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r1
  have r3:=EndpointRank.extend (p:=7) (z:=4) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r2
  have r4:=EndpointRank.extend (p:=11) (z:=5) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r3
  have r5:=EndpointRank.extend (p:=13) (z:=25) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r4
  have r6:=EndpointRank.extend (p:=17) (z:=8) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r5
  have r7:=EndpointRank.extend (p:=19) (z:=10) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r6
  have r8:=EndpointRank.extend (p:=23) (z:=20) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r7
  have r9:=EndpointRank.extend (p:=29) (z:=14) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r8
  have r10:=EndpointRank.extend (p:=31) (z:=7) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r9
  rw [show 27*2*5*7*11*13*17*19*23*29*31 = 9*zh by decide] at r10
  exact Ur (k:=9) (by decide) r10
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def zm0:Q7 27 18 Q6 12 zkp = true:=by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def zto:Q0 27 2880 1272330 [(2,1),(5,3),(7,6),(11,9),(13,1)] = true:=by decide +kernel
noncomputable def zwC:Qr 27 zh ((zO:ℝ)/((zh:ℝ)*18)) 151:=by
  have h0:=FastScan.sound (q:=27) (T:=2880) (E:=1272330) (psInv:=[(2,1),(5,3),(7,6),(11,9),(13,1)]) (by decide) (by decide) (by decide) (by decide) (by decide) zto
  have h1:=Density.lift (p:=17) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2:=Density.lift (p:=19) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3:=Density.lift (p:=23) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4:=Density.lift (p:=29) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5:=Density.lift (p:=31) (by decide) (by decide) (by decide) (by decide +kernel) h4
  rw [show (27*([(2,1),(5,3),(7,6),(11,9),(13,1)].map Prod.fst).prod)*17*19*23*29*31 = 9*zh by decide] at h5
  have hf:=Uc (k:=9) (by decide) h5
  intro a ha hc t ht
  have h:=hf a ha hc t ht
  norm_num [zO,zh] at h ⊢
  linarith only [h]
noncomputable def zkq:=(EndpointRank.step 29 31 15 (EndpointRank.step 29 23 24 (EndpointRank.step 29 19 26 (EndpointRank.step 29 17 12 (EndpointRank.step 29 13 9 (EndpointRank.step 29 11 8 (EndpointRank.step 29 7 25 (EndpointRank.step 29 5 6 (EndpointRank.step 29 3 10 (EndpointRank.step 29 2 15 (QZ 29)))))))))))
noncomputable def zrO:Qx 29 zh zkq:=by
  have r0:=EndpointRank.initial (q:=29) (by decide)
  have r1:=EndpointRank.extend (p:=2) (z:=15) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r0
  have r2:=EndpointRank.extend (p:=3) (z:=10) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r1
  have r3:=EndpointRank.extend (p:=5) (z:=6) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r2
  have r4:=EndpointRank.extend (p:=7) (z:=25) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r3
  have r5:=EndpointRank.extend (p:=11) (z:=8) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r4
  have r6:=EndpointRank.extend (p:=13) (z:=9) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r5
  have r7:=EndpointRank.extend (p:=17) (z:=12) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r6
  have r8:=EndpointRank.extend (p:=19) (z:=26) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r7
  have r9:=EndpointRank.extend (p:=23) (z:=24) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r8
  have r10:=EndpointRank.extend (p:=31) (z:=15) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r9
  rw [show 29*2*3*5*7*11*13*17*19*23*31 = zh by decide] at r10
  exact r10
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def zm1:Q7 29 28 Q6 11 zkq = true:=by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def ztp:Q0 29 5760 4650930 [(2,1),(3,2),(5,4),(7,1),(11,8),(13,9)] = true:=by decide +kernel
noncomputable def zwD:Qr 29 zh ((zO:ℝ)/((zh:ℝ)*28)) 86:=by
  have h0:=FastScan.sound (q:=29) (T:=5760) (E:=4650930) (psInv:=[(2,1),(3,2),(5,4),(7,1),(11,8),(13,9)]) (by decide) (by decide) (by decide) (by decide) (by decide) ztp
  have h1:=Density.lift (p:=17) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2:=Density.lift (p:=19) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3:=Density.lift (p:=23) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4:=Density.lift (p:=31) (by decide) (by decide) (by decide) (by decide +kernel) h3
  rw [show (29*([(2,1),(3,2),(5,4),(7,1),(11,8),(13,9)].map Prod.fst).prod)*17*19*23*31 = zh by decide] at h4
  have hf:=h4
  intro a ha hc t ht
  have h:=hf a ha hc t ht
  norm_num [zO,zh] at h ⊢
  linarith only [h]
noncomputable def zkr:=(EndpointRank.step 31 29 15 (EndpointRank.step 31 23 27 (EndpointRank.step 31 19 18 (EndpointRank.step 31 17 11 (EndpointRank.step 31 13 12 (EndpointRank.step 31 11 17 (EndpointRank.step 31 7 9 (EndpointRank.step 31 5 25 (EndpointRank.step 31 3 21 (EndpointRank.step 31 2 16 (QZ 31)))))))))))
noncomputable def zrP:Qx 31 zh zkr:=by
  have r0:=EndpointRank.initial (q:=31) (by decide)
  have r1:=EndpointRank.extend (p:=2) (z:=16) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r0
  have r2:=EndpointRank.extend (p:=3) (z:=21) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r1
  have r3:=EndpointRank.extend (p:=5) (z:=25) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r2
  have r4:=EndpointRank.extend (p:=7) (z:=9) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r3
  have r5:=EndpointRank.extend (p:=11) (z:=17) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r4
  have r6:=EndpointRank.extend (p:=13) (z:=12) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r5
  have r7:=EndpointRank.extend (p:=17) (z:=11) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r6
  have r8:=EndpointRank.extend (p:=19) (z:=18) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r7
  have r9:=EndpointRank.extend (p:=23) (z:=27) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r8
  have r10:=EndpointRank.extend (p:=29) (z:=15) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r9
  rw [show 31*2*3*5*7*11*13*17*19*23*29 = zh by decide] at r10
  exact r10
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def zm2:Q7 31 30 Q6 10 zkr = true:=by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def ztq:Q0 31 5760 4984110 [(2,1),(3,1),(5,1),(7,5),(11,5),(13,8)] = true:=by decide +kernel
noncomputable def zwE:Qr 31 zh ((zO:ℝ)/((zh:ℝ)*30)) 86:=by
  have h0:=FastScan.sound (q:=31) (T:=5760) (E:=4984110) (psInv:=[(2,1),(3,1),(5,1),(7,5),(11,5),(13,8)]) (by decide) (by decide) (by decide) (by decide) (by decide) ztq
  have h1:=Density.lift (p:=17) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2:=Density.lift (p:=19) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3:=Density.lift (p:=23) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4:=Density.lift (p:=29) (by decide) (by decide) (by decide) (by decide +kernel) h3
  rw [show (31*([(2,1),(3,1),(5,1),(7,5),(11,5),(13,8)].map Prod.fst).prod)*17*19*23*29 = zh by decide] at h4
  have hf:=h4
  intro a ha hc t ht
  have h:=hf a ha hc t ht
  norm_num [zO,zh] at h ⊢
  linarith only [h]
noncomputable def zks:=(EndpointRank.step 32 31 31 (EndpointRank.step 32 29 21 (EndpointRank.step 32 23 7 (EndpointRank.step 32 19 27 (EndpointRank.step 32 17 17 (EndpointRank.step 32 13 5 (EndpointRank.step 32 11 3 (EndpointRank.step 32 7 23 (EndpointRank.step 32 5 13 (EndpointRank.step 32 3 11 (QZ 32)))))))))))
noncomputable def zrQ:Qx 32 zh zks:=by
  have r0:=EndpointRank.initial (q:=32) (by decide)
  have r1:=EndpointRank.extend (p:=3) (z:=11) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r0
  have r2:=EndpointRank.extend (p:=5) (z:=13) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r1
  have r3:=EndpointRank.extend (p:=7) (z:=23) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r2
  have r4:=EndpointRank.extend (p:=11) (z:=3) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r3
  have r5:=EndpointRank.extend (p:=13) (z:=5) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r4
  have r6:=EndpointRank.extend (p:=17) (z:=17) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r5
  have r7:=EndpointRank.extend (p:=19) (z:=27) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r6
  have r8:=EndpointRank.extend (p:=23) (z:=7) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r7
  have r9:=EndpointRank.extend (p:=29) (z:=21) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r8
  have r10:=EndpointRank.extend (p:=31) (z:=31) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r9
  rw [show 32*3*5*7*11*13*17*19*23*29*31 = 16*zh by decide] at r10
  exact Ur (k:=16) (by decide) r10
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def zm3:Q7 32 16 Q6 16 zks = true:=by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def ztr:Q0 32 5760 2665440 [(3,2),(5,3),(7,2),(11,10),(13,11)] = true:=by decide +kernel
noncomputable def zwF:Qr 32 zh ((zO:ℝ)/((zh:ℝ)*16)) 178:=by
  have h0:=FastScan.sound (q:=32) (T:=5760) (E:=2665440) (psInv:=[(3,2),(5,3),(7,2),(11,10),(13,11)]) (by decide) (by decide) (by decide) (by decide) (by decide) ztr
  have h1:=Density.lift (p:=17) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2:=Density.lift (p:=19) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3:=Density.lift (p:=23) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4:=Density.lift (p:=29) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5:=Density.lift (p:=31) (by decide) (by decide) (by decide) (by decide +kernel) h4
  rw [show (32*([(3,2),(5,3),(7,2),(11,10),(13,11)].map Prod.fst).prod)*17*19*23*29*31 = 16*zh by decide] at h5
  have hf:=Uc (k:=16) (by decide) h5
  intro a ha hc t ht
  have h:=hf a ha hc t ht
  norm_num [zO,zh] at h ⊢
  linarith only [h]
noncomputable def zkt:=(EndpointRank.step 33 31 16 (EndpointRank.step 33 29 8 (EndpointRank.step 33 23 23 (EndpointRank.step 33 19 7 (EndpointRank.step 33 17 2 (EndpointRank.step 33 13 28 (EndpointRank.step 33 7 19 (EndpointRank.step 33 5 20 (EndpointRank.step 33 2 17 (QZ 33))))))))))
noncomputable def zrR:Qx 33 zh zkt:=by
  have r0:=EndpointRank.initial (q:=33) (by decide)
  have r1:=EndpointRank.extend (p:=2) (z:=17) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r0
  have r2:=EndpointRank.extend (p:=5) (z:=20) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r1
  have r3:=EndpointRank.extend (p:=7) (z:=19) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r2
  have r4:=EndpointRank.extend (p:=13) (z:=28) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r3
  have r5:=EndpointRank.extend (p:=17) (z:=2) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r4
  have r6:=EndpointRank.extend (p:=19) (z:=7) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r5
  have r7:=EndpointRank.extend (p:=23) (z:=23) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r6
  have r8:=EndpointRank.extend (p:=29) (z:=8) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r7
  have r9:=EndpointRank.extend (p:=31) (z:=16) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r8
  rw [show 33*2*5*7*13*17*19*23*29*31 = zh by decide] at r9
  exact r9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def zm4:Q7 33 20 Q6 10 zkt = true:=by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def zts:Q0 33 4608 2302878 [(2,1),(5,2),(7,3),(13,2),(17,16)] = true:=by decide +kernel
noncomputable def zwG:Qr 33 zh ((zO:ℝ)/((zh:ℝ)*20)) 73:=by
  have h0:=FastScan.sound (q:=33) (T:=4608) (E:=2302878) (psInv:=[(2,1),(5,2),(7,3),(13,2),(17,16)]) (by decide) (by decide) (by decide) (by decide) (by decide) zts
  have h1:=Density.lift (p:=19) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2:=Density.lift (p:=23) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3:=Density.lift (p:=29) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4:=Density.lift (p:=31) (by decide) (by decide) (by decide) (by decide +kernel) h3
  rw [show (33*([(2,1),(5,2),(7,3),(13,2),(17,16)].map Prod.fst).prod)*19*23*29*31 = zh by decide] at h4
  have hf:=h4
  intro a ha hc t ht
  have h:=hf a ha hc t ht
  norm_num [zO,zh] at h ⊢
  linarith only [h]
noncomputable def zku:=(EndpointRank.step 35 31 26 (EndpointRank.step 35 29 29 (EndpointRank.step 35 23 32 (EndpointRank.step 35 19 24 (EndpointRank.step 35 17 33 (EndpointRank.step 35 13 27 (EndpointRank.step 35 11 16 (EndpointRank.step 35 3 12 (EndpointRank.step 35 2 18 (QZ 35))))))))))
noncomputable def zrS:Qx 35 zh zku:=by
  have r0:=EndpointRank.initial (q:=35) (by decide)
  have r1:=EndpointRank.extend (p:=2) (z:=18) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r0
  have r2:=EndpointRank.extend (p:=3) (z:=12) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r1
  have r3:=EndpointRank.extend (p:=11) (z:=16) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r2
  have r4:=EndpointRank.extend (p:=13) (z:=27) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r3
  have r5:=EndpointRank.extend (p:=17) (z:=33) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r4
  have r6:=EndpointRank.extend (p:=19) (z:=24) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r5
  have r7:=EndpointRank.extend (p:=23) (z:=32) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r6
  have r8:=EndpointRank.extend (p:=29) (z:=29) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r7
  have r9:=EndpointRank.extend (p:=31) (z:=26) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r8
  rw [show 35*2*3*11*13*17*19*23*29*31 = zh by decide] at r9
  exact r9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def zm5:Q7 35 24 Q6 8 zku = true:=by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def ztt:Q0 35 3840 1867890 [(2,1),(3,2),(11,6),(13,3),(17,1)] = true:=by decide +kernel
noncomputable def zwH:Qr 35 zh ((zO:ℝ)/((zh:ℝ)*24)) 59:=by
  have h0:=FastScan.sound (q:=35) (T:=3840) (E:=1867890) (psInv:=[(2,1),(3,2),(11,6),(13,3),(17,1)]) (by decide) (by decide) (by decide) (by decide) (by decide) ztt
  have h1:=Density.lift (p:=19) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2:=Density.lift (p:=23) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3:=Density.lift (p:=29) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4:=Density.lift (p:=31) (by decide) (by decide) (by decide) (by decide +kernel) h3
  rw [show (35*([(2,1),(3,2),(11,6),(13,3),(17,1)].map Prod.fst).prod)*19*23*29*31 = zh by decide] at h4
  have hf:=h4
  intro a ha hc t ht
  have h:=hf a ha hc t ht
  norm_num [zO,zh] at h ⊢
  linarith only [h]
noncomputable def zkv:=(EndpointRank.step 36 31 7 (EndpointRank.step 36 29 5 (EndpointRank.step 36 23 11 (EndpointRank.step 36 19 19 (EndpointRank.step 36 17 17 (EndpointRank.step 36 13 25 (EndpointRank.step 36 11 23 (EndpointRank.step 36 7 31 (EndpointRank.step 36 5 29 (QZ 36))))))))))
noncomputable def zrT:Qx 36 zh zkv:=by
  have r0:=EndpointRank.initial (q:=36) (by decide)
  have r1:=EndpointRank.extend (p:=5) (z:=29) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r0
  have r2:=EndpointRank.extend (p:=7) (z:=31) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r1
  have r3:=EndpointRank.extend (p:=11) (z:=23) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r2
  have r4:=EndpointRank.extend (p:=13) (z:=25) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r3
  have r5:=EndpointRank.extend (p:=17) (z:=17) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r4
  have r6:=EndpointRank.extend (p:=19) (z:=19) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r5
  have r7:=EndpointRank.extend (p:=23) (z:=11) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r6
  have r8:=EndpointRank.extend (p:=29) (z:=5) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r7
  have r9:=EndpointRank.extend (p:=31) (z:=7) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r8
  rw [show 36*5*7*11*13*17*19*23*29*31 = 6*zh by decide] at r9
  exact Ur (k:=6) (by decide) r9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def zm6:Q7 36 12 Q6 6 zkv = true:=by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def ztu:Q0 36 46080 16668900 [(5,1),(7,1),(11,4),(13,4),(17,9)] = true:=by decide +kernel
noncomputable def zwI:Qr 36 zh ((zO:ℝ)/((zh:ℝ)*12)) 88:=by
  have h0:=FastScan.sound (q:=36) (T:=46080) (E:=16668900) (psInv:=[(5,1),(7,1),(11,4),(13,4),(17,9)]) (by decide) (by decide) (by decide) (by decide) (by decide) ztu
  have h1:=Density.lift (p:=19) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2:=Density.lift (p:=23) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3:=Density.lift (p:=29) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4:=Density.lift (p:=31) (by decide) (by decide) (by decide) (by decide +kernel) h3
  rw [show (36*([(5,1),(7,1),(11,4),(13,4),(17,9)].map Prod.fst).prod)*19*23*29*31 = 6*zh by decide] at h4
  have hf:=Uc (k:=6) (by decide) h4
  intro a ha hc t ht
  have h:=hf a ha hc t ht
  norm_num [zO,zh] at h ⊢
  linarith only [h]
noncomputable def zkw:=(EndpointRank.step 37 31 6 (EndpointRank.step 37 29 23 (EndpointRank.step 37 23 29 (EndpointRank.step 37 19 2 (EndpointRank.step 37 17 24 (EndpointRank.step 37 13 20 (EndpointRank.step 37 11 27 (EndpointRank.step 37 7 16 (EndpointRank.step 37 5 15 (EndpointRank.step 37 3 25 (EndpointRank.step 37 2 19 (QZ 37))))))))))))
noncomputable def zrU:Qx 37 zh zkw:=by
  have r0:=EndpointRank.initial (q:=37) (by decide)
  have r1:=EndpointRank.extend (p:=2) (z:=19) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r0
  have r2:=EndpointRank.extend (p:=3) (z:=25) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r1
  have r3:=EndpointRank.extend (p:=5) (z:=15) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r2
  have r4:=EndpointRank.extend (p:=7) (z:=16) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r3
  have r5:=EndpointRank.extend (p:=11) (z:=27) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r4
  have r6:=EndpointRank.extend (p:=13) (z:=20) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r5
  have r7:=EndpointRank.extend (p:=17) (z:=24) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r6
  have r8:=EndpointRank.extend (p:=19) (z:=2) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r7
  have r9:=EndpointRank.extend (p:=23) (z:=29) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r8
  have r10:=EndpointRank.extend (p:=29) (z:=23) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r9
  have r11:=EndpointRank.extend (p:=31) (z:=6) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r10
  rw [show 37*2*3*5*7*11*13*17*19*23*29*31 = 37*zh by decide] at r11
  exact FW r11
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def zm7:Q7 37 37 Q6 12 zkw = true:=by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def ztv:Q0 37 5760 6344010 [(2,1),(3,1),(5,3),(7,4),(11,3),(13,6)] = true:=by decide +kernel
noncomputable def zwJ:Qr 37 zh ((zO:ℝ)/((zh:ℝ)*37)) 183:=by
  have h0:=FastScan.sound (q:=37) (T:=5760) (E:=6344010) (psInv:=[(2,1),(3,1),(5,3),(7,4),(11,3),(13,6)]) (by decide) (by decide) (by decide) (by decide) (by decide) ztv
  have h1:=Density.lift (p:=17) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2:=Density.lift (p:=19) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3:=Density.lift (p:=23) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4:=Density.lift (p:=29) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5:=Density.lift (p:=31) (by decide) (by decide) (by decide) (by decide +kernel) h4
  rw [show (37*([(2,1),(3,1),(5,3),(7,4),(11,3),(13,6)].map Prod.fst).prod)*17*19*23*29*31 = 37*zh by decide] at h5
  have hf:=FE h5
  intro a ha hc t ht
  have h:=hf a ha hc t ht
  norm_num [zO,zh] at h ⊢
  linarith only [h]
noncomputable def zkx:=(EndpointRank.step 39 31 34 (EndpointRank.step 39 29 35 (EndpointRank.step 39 23 17 (EndpointRank.step 39 19 37 (EndpointRank.step 39 17 23 (EndpointRank.step 39 11 32 (EndpointRank.step 39 7 28 (EndpointRank.step 39 5 8 (EndpointRank.step 39 2 20 (QZ 39))))))))))
noncomputable def zrV:Qx 39 zh zkx:=by
  have r0:=EndpointRank.initial (q:=39) (by decide)
  have r1:=EndpointRank.extend (p:=2) (z:=20) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r0
  have r2:=EndpointRank.extend (p:=5) (z:=8) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r1
  have r3:=EndpointRank.extend (p:=7) (z:=28) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r2
  have r4:=EndpointRank.extend (p:=11) (z:=32) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r3
  have r5:=EndpointRank.extend (p:=17) (z:=23) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r4
  have r6:=EndpointRank.extend (p:=19) (z:=37) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r5
  have r7:=EndpointRank.extend (p:=23) (z:=17) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r6
  have r8:=EndpointRank.extend (p:=29) (z:=35) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r7
  have r9:=EndpointRank.extend (p:=31) (z:=34) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r8
  rw [show 39*2*5*7*11*17*19*23*29*31 = zh by decide] at r9
  exact r9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def zm8:Q7 39 24 Q6 8 zkx = true:=by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def ztw:Q0 39 3840 2198550 [(2,1),(5,4),(7,2),(11,2),(17,7)] = true:=by decide +kernel
noncomputable def zwK:Qr 39 zh ((zO:ℝ)/((zh:ℝ)*24)) 69:=by
  have h0:=FastScan.sound (q:=39) (T:=3840) (E:=2198550) (psInv:=[(2,1),(5,4),(7,2),(11,2),(17,7)]) (by decide) (by decide) (by decide) (by decide) (by decide) ztw
  have h1:=Density.lift (p:=19) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2:=Density.lift (p:=23) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3:=Density.lift (p:=29) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4:=Density.lift (p:=31) (by decide) (by decide) (by decide) (by decide +kernel) h3
  rw [show (39*([(2,1),(5,4),(7,2),(11,2),(17,7)].map Prod.fst).prod)*19*23*29*31 = zh by decide] at h4
  have hf:=h4
  intro a ha hc t ht
  have h:=hf a ha hc t ht
  norm_num [zO,zh] at h ⊢
  linarith only [h]
noncomputable def zky:=(EndpointRank.step 40 31 31 (EndpointRank.step 40 29 29 (EndpointRank.step 40 23 7 (EndpointRank.step 40 19 19 (EndpointRank.step 40 17 33 (EndpointRank.step 40 13 37 (EndpointRank.step 40 11 11 (EndpointRank.step 40 7 23 (EndpointRank.step 40 3 27 (QZ 40))))))))))
noncomputable def zrW:Qx 40 zh zky:=by
  have r0:=EndpointRank.initial (q:=40) (by decide)
  have r1:=EndpointRank.extend (p:=3) (z:=27) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r0
  have r2:=EndpointRank.extend (p:=7) (z:=23) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r1
  have r3:=EndpointRank.extend (p:=11) (z:=11) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r2
  have r4:=EndpointRank.extend (p:=13) (z:=37) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r3
  have r5:=EndpointRank.extend (p:=17) (z:=33) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r4
  have r6:=EndpointRank.extend (p:=19) (z:=19) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r5
  have r7:=EndpointRank.extend (p:=23) (z:=7) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r6
  have r8:=EndpointRank.extend (p:=29) (z:=29) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r7
  have r9:=EndpointRank.extend (p:=31) (z:=31) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r8
  rw [show 40*3*7*11*13*17*19*23*29*31 = 4*zh by decide] at r9
  exact Ur (k:=4) (by decide) r9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def zm9:Q7 40 16 Q6 10 zky = true:=by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def ztx:Q0 40 1440 457920 [(3,1),(7,3),(11,8),(13,1)] = true:=by decide +kernel
noncomputable def zwL:Qr 40 zh ((zO:ℝ)/((zh:ℝ)*16)) 122:=by
  have h0:=FastScan.sound (q:=40) (T:=1440) (E:=457920) (psInv:=[(3,1),(7,3),(11,8),(13,1)]) (by decide) (by decide) (by decide) (by decide) (by decide) ztx
  have h1:=Density.lift (p:=17) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2:=Density.lift (p:=19) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3:=Density.lift (p:=23) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4:=Density.lift (p:=29) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5:=Density.lift (p:=31) (by decide) (by decide) (by decide) (by decide +kernel) h4
  rw [show (40*([(3,1),(7,3),(11,8),(13,1)].map Prod.fst).prod)*17*19*23*29*31 = 4*zh by decide] at h5
  have hf:=Uc (k:=4) (by decide) h5
  intro a ha hc t ht
  have h:=hf a ha hc t ht
  norm_num [zO,zh] at h ⊢
  linarith only [h]
noncomputable def zkz:=(EndpointRank.step 41 31 4 (EndpointRank.step 41 29 17 (EndpointRank.step 41 23 25 (EndpointRank.step 41 19 13 (EndpointRank.step 41 17 29 (EndpointRank.step 41 13 19 (EndpointRank.step 41 11 15 (EndpointRank.step 41 7 6 (EndpointRank.step 41 5 33 (EndpointRank.step 41 3 14 (EndpointRank.step 41 2 21 (QZ 41))))))))))))
noncomputable def zrX:Qx 41 zh zkz:=by
  have r0:=EndpointRank.initial (q:=41) (by decide)
  have r1:=EndpointRank.extend (p:=2) (z:=21) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r0
  have r2:=EndpointRank.extend (p:=3) (z:=14) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r1
  have r3:=EndpointRank.extend (p:=5) (z:=33) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r2
  have r4:=EndpointRank.extend (p:=7) (z:=6) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r3
  have r5:=EndpointRank.extend (p:=11) (z:=15) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r4
  have r6:=EndpointRank.extend (p:=13) (z:=19) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r5
  have r7:=EndpointRank.extend (p:=17) (z:=29) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r6
  have r8:=EndpointRank.extend (p:=19) (z:=13) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r7
  have r9:=EndpointRank.extend (p:=23) (z:=25) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r8
  have r10:=EndpointRank.extend (p:=29) (z:=17) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r9
  have r11:=EndpointRank.extend (p:=31) (z:=4) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r10
  rw [show 41*2*3*5*7*11*13*17*19*23*29*31 = 41*zh by decide] at r11
  exact FW r11
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def zna:Q7 41 41 Q6 22 zkz = true:=by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def zty:Q0 41 5760 7400760 [(2,1),(3,2),(5,1),(7,6),(11,7),(13,7)] = true:=by decide +kernel
noncomputable def zwM:Qr 41 zh ((zO:ℝ)/((zh:ℝ)*41)) 193:=by
  have h0:=FastScan.sound (q:=41) (T:=5760) (E:=7400760) (psInv:=[(2,1),(3,2),(5,1),(7,6),(11,7),(13,7)]) (by decide) (by decide) (by decide) (by decide) (by decide) zty
  have h1:=Density.lift (p:=17) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2:=Density.lift (p:=19) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3:=Density.lift (p:=23) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4:=Density.lift (p:=29) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5:=Density.lift (p:=31) (by decide) (by decide) (by decide) (by decide +kernel) h4
  rw [show (41*([(2,1),(3,2),(5,1),(7,6),(11,7),(13,7)].map Prod.fst).prod)*17*19*23*29*31 = 41*zh by decide] at h5
  have hf:=FE h5
  intro a ha hc t ht
  have h:=hf a ha hc t ht
  norm_num [zO,zh] at h ⊢
  linarith only [h]
noncomputable def zkA:=(EndpointRank.step 43 31 25 (EndpointRank.step 43 29 3 (EndpointRank.step 43 23 15 (EndpointRank.step 43 19 34 (EndpointRank.step 43 17 38 (EndpointRank.step 43 13 10 (EndpointRank.step 43 11 4 (EndpointRank.step 43 7 37 (EndpointRank.step 43 5 26 (EndpointRank.step 43 3 29 (EndpointRank.step 43 2 22 (QZ 43))))))))))))
noncomputable def zrY:Qx 43 zh zkA:=by
  have r0:=EndpointRank.initial (q:=43) (by decide)
  have r1:=EndpointRank.extend (p:=2) (z:=22) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r0
  have r2:=EndpointRank.extend (p:=3) (z:=29) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r1
  have r3:=EndpointRank.extend (p:=5) (z:=26) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r2
  have r4:=EndpointRank.extend (p:=7) (z:=37) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r3
  have r5:=EndpointRank.extend (p:=11) (z:=4) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r4
  have r6:=EndpointRank.extend (p:=13) (z:=10) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r5
  have r7:=EndpointRank.extend (p:=17) (z:=38) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r6
  have r8:=EndpointRank.extend (p:=19) (z:=34) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r7
  have r9:=EndpointRank.extend (p:=23) (z:=15) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r8
  have r10:=EndpointRank.extend (p:=29) (z:=3) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r9
  have r11:=EndpointRank.extend (p:=31) (z:=25) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r10
  rw [show 43*2*3*5*7*11*13*17*19*23*29*31 = 43*zh by decide] at r11
  exact FW r11
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def znb:Q7 43 43 Q6 16 zkA = true:=by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def ztz:Q0 43 5760 7193400 [(2,1),(3,1),(5,2),(7,1),(11,10),(13,10)] = true:=by decide +kernel
noncomputable def zwN:Qr 43 zh ((zO:ℝ)/((zh:ℝ)*43)) 179:=by
  have h0:=FastScan.sound (q:=43) (T:=5760) (E:=7193400) (psInv:=[(2,1),(3,1),(5,2),(7,1),(11,10),(13,10)]) (by decide) (by decide) (by decide) (by decide) (by decide) ztz
  have h1:=Density.lift (p:=17) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2:=Density.lift (p:=19) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3:=Density.lift (p:=23) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4:=Density.lift (p:=29) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5:=Density.lift (p:=31) (by decide) (by decide) (by decide) (by decide +kernel) h4
  rw [show (43*([(2,1),(3,1),(5,2),(7,1),(11,10),(13,10)].map Prod.fst).prod)*17*19*23*29*31 = 43*zh by decide] at h5
  have hf:=FE h5
  intro a ha hc t ht
  have h:=hf a ha hc t ht
  norm_num [zO,zh] at h ⊢
  linarith only [h]
noncomputable def zkB:=(EndpointRank.step 44 31 27 (EndpointRank.step 44 29 41 (EndpointRank.step 44 23 23 (EndpointRank.step 44 19 7 (EndpointRank.step 44 17 13 (EndpointRank.step 44 13 17 (EndpointRank.step 44 7 19 (EndpointRank.step 44 5 9 (EndpointRank.step 44 3 15 (QZ 44))))))))))
noncomputable def zrZ:Qx 44 zh zkB:=by
  have r0:=EndpointRank.initial (q:=44) (by decide)
  have r1:=EndpointRank.extend (p:=3) (z:=15) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r0
  have r2:=EndpointRank.extend (p:=5) (z:=9) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r1
  have r3:=EndpointRank.extend (p:=7) (z:=19) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r2
  have r4:=EndpointRank.extend (p:=13) (z:=17) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r3
  have r5:=EndpointRank.extend (p:=17) (z:=13) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r4
  have r6:=EndpointRank.extend (p:=19) (z:=7) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r5
  have r7:=EndpointRank.extend (p:=23) (z:=23) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r6
  have r8:=EndpointRank.extend (p:=29) (z:=41) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r7
  have r9:=EndpointRank.extend (p:=31) (z:=27) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r8
  rw [show 44*3*5*7*13*17*19*23*29*31 = 2*zh by decide] at r9
  exact Ur (k:=2) (by decide) r9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def znc:Q7 44 20 Q6 10 zkB = true:=by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def ztA:Q0 44 9216 6534804 [(3,2),(5,4),(7,4),(13,8),(17,12)] = true:=by decide +kernel
noncomputable def zwO:Qr 44 zh ((zO:ℝ)/((zh:ℝ)*20)) 103:=by
  have h0:=FastScan.sound (q:=44) (T:=9216) (E:=6534804) (psInv:=[(3,2),(5,4),(7,4),(13,8),(17,12)]) (by decide) (by decide) (by decide) (by decide) (by decide) ztA
  have h1:=Density.lift (p:=19) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2:=Density.lift (p:=23) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3:=Density.lift (p:=29) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4:=Density.lift (p:=31) (by decide) (by decide) (by decide) (by decide +kernel) h3
  rw [show (44*([(3,2),(5,4),(7,4),(13,8),(17,12)].map Prod.fst).prod)*19*23*29*31 = 2*zh by decide] at h4
  have hf:=Uc (k:=2) (by decide) h4
  intro a ha hc t ht
  have h:=hf a ha hc t ht
  norm_num [zO,zh] at h ⊢
  linarith only [h]
noncomputable def zkC:=(EndpointRank.step 45 31 16 (EndpointRank.step 45 29 14 (EndpointRank.step 45 23 2 (EndpointRank.step 45 19 19 (EndpointRank.step 45 17 8 (EndpointRank.step 45 13 7 (EndpointRank.step 45 11 41 (EndpointRank.step 45 7 13 (EndpointRank.step 45 2 23 (QZ 45))))))))))
noncomputable def zr0:Qx 45 zh zkC:=by
  have r0:=EndpointRank.initial (q:=45) (by decide)
  have r1:=EndpointRank.extend (p:=2) (z:=23) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r0
  have r2:=EndpointRank.extend (p:=7) (z:=13) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r1
  have r3:=EndpointRank.extend (p:=11) (z:=41) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r2
  have r4:=EndpointRank.extend (p:=13) (z:=7) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r3
  have r5:=EndpointRank.extend (p:=17) (z:=8) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r4
  have r6:=EndpointRank.extend (p:=19) (z:=19) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r5
  have r7:=EndpointRank.extend (p:=23) (z:=2) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r6
  have r8:=EndpointRank.extend (p:=29) (z:=14) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r7
  have r9:=EndpointRank.extend (p:=31) (z:=16) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r8
  rw [show 45*2*7*11*13*17*19*23*29*31 = 3*zh by decide] at r9
  exact Ur (k:=3) (by decide) r9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def znd:Q7 45 24 Q6 14 zkC = true:=by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def ztB:Q0 45 207360 248062950 [(2,1),(7,5),(11,1),(13,11),(17,14),(19,11)] = true:=by decide +kernel
noncomputable def zwP:Qr 45 zh ((zO:ℝ)/((zh:ℝ)*24)) 69:=by
  have h0:=FastScan.sound (q:=45) (T:=207360) (E:=248062950) (psInv:=[(2,1),(7,5),(11,1),(13,11),(17,14),(19,11)]) (by decide) (by decide) (by decide) (by decide) (by decide) ztB
  have h1:=Density.lift (p:=23) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2:=Density.lift (p:=29) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3:=Density.lift (p:=31) (by decide) (by decide) (by decide) (by decide +kernel) h2
  rw [show (45*([(2,1),(7,5),(11,1),(13,11),(17,14),(19,11)].map Prod.fst).prod)*23*29*31 = 3*zh by decide] at h3
  have hf:=Uc (k:=3) (by decide) h3
  intro a ha hc t ht
  have h:=hf a ha hc t ht
  norm_num [zO,zh] at h ⊢
  linarith only [h]
noncomputable def zkD:=(EndpointRank.step 47 31 44 (EndpointRank.step 47 29 13 (EndpointRank.step 47 23 45 (EndpointRank.step 47 19 5 (EndpointRank.step 47 17 36 (EndpointRank.step 47 13 29 (EndpointRank.step 47 11 30 (EndpointRank.step 47 7 27 (EndpointRank.step 47 5 19 (EndpointRank.step 47 3 16 (EndpointRank.step 47 2 24 (QZ 47))))))))))))
noncomputable def zr1:Qx 47 zh zkD:=by
  have r0:=EndpointRank.initial (q:=47) (by decide)
  have r1:=EndpointRank.extend (p:=2) (z:=24) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r0
  have r2:=EndpointRank.extend (p:=3) (z:=16) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r1
  have r3:=EndpointRank.extend (p:=5) (z:=19) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r2
  have r4:=EndpointRank.extend (p:=7) (z:=27) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r3
  have r5:=EndpointRank.extend (p:=11) (z:=30) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r4
  have r6:=EndpointRank.extend (p:=13) (z:=29) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r5
  have r7:=EndpointRank.extend (p:=17) (z:=36) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r6
  have r8:=EndpointRank.extend (p:=19) (z:=5) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r7
  have r9:=EndpointRank.extend (p:=23) (z:=45) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r8
  have r10:=EndpointRank.extend (p:=29) (z:=13) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r9
  have r11:=EndpointRank.extend (p:=31) (z:=44) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r10
  rw [show 47*2*3*5*7*11*13*17*19*23*29*31 = 47*zh by decide] at r11
  exact FW r11
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def zne:Q7 47 47 Q6 14 zkD = true:=by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def ztC:Q0 47 5760 8009910 [(2,1),(3,2),(5,3),(7,3),(11,4),(13,5)] = true:=by decide +kernel
noncomputable def zwQ:Qr 47 zh ((zO:ℝ)/((zh:ℝ)*47)) 182:=by
  have h0:=FastScan.sound (q:=47) (T:=5760) (E:=8009910) (psInv:=[(2,1),(3,2),(5,3),(7,3),(11,4),(13,5)]) (by decide) (by decide) (by decide) (by decide) (by decide) ztC
  have h1:=Density.lift (p:=17) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2:=Density.lift (p:=19) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3:=Density.lift (p:=23) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4:=Density.lift (p:=29) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5:=Density.lift (p:=31) (by decide) (by decide) (by decide) (by decide +kernel) h4
  rw [show (47*([(2,1),(3,2),(5,3),(7,3),(11,4),(13,5)].map Prod.fst).prod)*17*19*23*29*31 = 47*zh by decide] at h5
  have hf:=FE h5
  intro a ha hc t ht
  have h:=hf a ha hc t ht
  norm_num [zO,zh] at h ⊢
  linarith only [h]
noncomputable def zkE:=(EndpointRank.step 48 31 31 (EndpointRank.step 48 29 5 (EndpointRank.step 48 23 23 (EndpointRank.step 48 19 43 (EndpointRank.step 48 17 17 (EndpointRank.step 48 13 37 (EndpointRank.step 48 11 35 (EndpointRank.step 48 7 7 (EndpointRank.step 48 5 29 (QZ 48))))))))))
noncomputable def zr2:Qx 48 zh zkE:=by
  have r0:=EndpointRank.initial (q:=48) (by decide)
  have r1:=EndpointRank.extend (p:=5) (z:=29) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r0
  have r2:=EndpointRank.extend (p:=7) (z:=7) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r1
  have r3:=EndpointRank.extend (p:=11) (z:=35) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r2
  have r4:=EndpointRank.extend (p:=13) (z:=37) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r3
  have r5:=EndpointRank.extend (p:=17) (z:=17) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r4
  have r6:=EndpointRank.extend (p:=19) (z:=43) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r5
  have r7:=EndpointRank.extend (p:=23) (z:=23) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r6
  have r8:=EndpointRank.extend (p:=29) (z:=5) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r7
  have r9:=EndpointRank.extend (p:=31) (z:=31) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r8
  rw [show 48*5*7*11*13*17*19*23*29*31 = 8*zh by decide] at r9
  exact Ur (k:=8) (by decide) r9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def znf:Q7 48 16 Q6 13 zkE = true:=by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def ztD:Q0 48 2880 970800 [(5,2),(7,6),(11,3),(13,3)] = true:=by decide +kernel
noncomputable def zwR:Qr 48 zh ((zO:ℝ)/((zh:ℝ)*16)) 130:=by
  have h0:=FastScan.sound (q:=48) (T:=2880) (E:=970800) (psInv:=[(5,2),(7,6),(11,3),(13,3)]) (by decide) (by decide) (by decide) (by decide) (by decide) ztD
  have h1:=Density.lift (p:=17) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2:=Density.lift (p:=19) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3:=Density.lift (p:=23) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4:=Density.lift (p:=29) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5:=Density.lift (p:=31) (by decide) (by decide) (by decide) (by decide +kernel) h4
  rw [show (48*([(5,2),(7,6),(11,3),(13,3)].map Prod.fst).prod)*17*19*23*29*31 = 8*zh by decide] at h5
  have hf:=Uc (k:=8) (by decide) h5
  intro a ha hc t ht
  have h:=hf a ha hc t ht
  norm_num [zO,zh] at h ⊢
  linarith only [h]
noncomputable def zkF:=(EndpointRank.step 49 31 19 (EndpointRank.step 49 29 22 (EndpointRank.step 49 23 32 (EndpointRank.step 49 19 31 (EndpointRank.step 49 17 26 (EndpointRank.step 49 13 34 (EndpointRank.step 49 11 9 (EndpointRank.step 49 5 10 (EndpointRank.step 49 3 33 (EndpointRank.step 49 2 25 (QZ 49)))))))))))
noncomputable def zr3:Qx 49 zh zkF:=by
  have r0:=EndpointRank.initial (q:=49) (by decide)
  have r1:=EndpointRank.extend (p:=2) (z:=25) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r0
  have r2:=EndpointRank.extend (p:=3) (z:=33) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r1
  have r3:=EndpointRank.extend (p:=5) (z:=10) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r2
  have r4:=EndpointRank.extend (p:=11) (z:=9) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r3
  have r5:=EndpointRank.extend (p:=13) (z:=34) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r4
  have r6:=EndpointRank.extend (p:=17) (z:=26) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r5
  have r7:=EndpointRank.extend (p:=19) (z:=31) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r6
  have r8:=EndpointRank.extend (p:=23) (z:=32) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r7
  have r9:=EndpointRank.extend (p:=29) (z:=22) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r8
  have r10:=EndpointRank.extend (p:=31) (z:=19) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r9
  rw [show 49*2*3*5*11*13*17*19*23*29*31 = 7*zh by decide] at r10
  exact Ur (k:=7) (by decide) r10
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def zng:Q7 49 42 Q6 10 zkF = true:=by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def ztE:Q0 49 960 935400 [(2,1),(3,1),(5,4),(11,9),(13,4)] = true:=by decide +kernel
noncomputable def zwS:Qr 49 zh ((zO:ℝ)/((zh:ℝ)*42)) 143:=by
  have h0:=FastScan.sound (q:=49) (T:=960) (E:=935400) (psInv:=[(2,1),(3,1),(5,4),(11,9),(13,4)]) (by decide) (by decide) (by decide) (by decide) (by decide) ztE
  have h1:=Density.lift (p:=17) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2:=Density.lift (p:=19) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3:=Density.lift (p:=23) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4:=Density.lift (p:=29) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5:=Density.lift (p:=31) (by decide) (by decide) (by decide) (by decide +kernel) h4
  rw [show (49*([(2,1),(3,1),(5,4),(11,9),(13,4)].map Prod.fst).prod)*17*19*23*29*31 = 7*zh by decide] at h5
  have hf:=Uc (k:=7) (by decide) h5
  intro a ha hc t ht
  have h:=hf a ha hc t ht
  norm_num [zO,zh] at h ⊢
  linarith only [h]
noncomputable def zkG:=(EndpointRank.step 51 31 28 (EndpointRank.step 51 29 44 (EndpointRank.step 51 23 20 (EndpointRank.step 51 19 43 (EndpointRank.step 51 13 4 (EndpointRank.step 51 11 14 (EndpointRank.step 51 7 22 (EndpointRank.step 51 5 41 (EndpointRank.step 51 2 26 (QZ 51))))))))))
noncomputable def zr4:Qx 51 zh zkG:=by
  have r0:=EndpointRank.initial (q:=51) (by decide)
  have r1:=EndpointRank.extend (p:=2) (z:=26) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r0
  have r2:=EndpointRank.extend (p:=5) (z:=41) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r1
  have r3:=EndpointRank.extend (p:=7) (z:=22) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r2
  have r4:=EndpointRank.extend (p:=11) (z:=14) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r3
  have r5:=EndpointRank.extend (p:=13) (z:=4) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r4
  have r6:=EndpointRank.extend (p:=19) (z:=43) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r5
  have r7:=EndpointRank.extend (p:=23) (z:=20) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r6
  have r8:=EndpointRank.extend (p:=29) (z:=44) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r7
  have r9:=EndpointRank.extend (p:=31) (z:=28) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r8
  rw [show 51*2*5*7*11*13*19*23*29*31 = zh by decide] at r9
  exact r9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def znh:Q7 51 32 Q6 9 zkG = true:=by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def ztF:Q0 51 2880 2483370 [(2,1),(5,1),(7,4),(11,8),(13,12)] = true:=by decide +kernel
noncomputable def zwT:Qr 51 zh ((zO:ℝ)/((zh:ℝ)*32)) 78:=by
  have h0:=FastScan.sound (q:=51) (T:=2880) (E:=2483370) (psInv:=[(2,1),(5,1),(7,4),(11,8),(13,12)]) (by decide) (by decide) (by decide) (by decide) (by decide) ztF
  have h1:=Density.lift (p:=19) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2:=Density.lift (p:=23) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3:=Density.lift (p:=29) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4:=Density.lift (p:=31) (by decide) (by decide) (by decide) (by decide +kernel) h3
  rw [show (51*([(2,1),(5,1),(7,4),(11,8),(13,12)].map Prod.fst).prod)*19*23*29*31 = zh by decide] at h4
  have hf:=h4
  intro a ha hc t ht
  have h:=hf a ha hc t ht
  norm_num [zO,zh] at h ⊢
  linarith only [h]
noncomputable def zkH:=(EndpointRank.step 52 31 47 (EndpointRank.step 52 29 9 (EndpointRank.step 52 23 43 (EndpointRank.step 52 19 11 (EndpointRank.step 52 17 49 (EndpointRank.step 52 11 19 (EndpointRank.step 52 7 15 (EndpointRank.step 52 5 21 (EndpointRank.step 52 3 35 (QZ 52))))))))))
noncomputable def zr5:Qx 52 zh zkH:=by
  have r0:=EndpointRank.initial (q:=52) (by decide)
  have r1:=EndpointRank.extend (p:=3) (z:=35) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r0
  have r2:=EndpointRank.extend (p:=5) (z:=21) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r1
  have r3:=EndpointRank.extend (p:=7) (z:=15) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r2
  have r4:=EndpointRank.extend (p:=11) (z:=19) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r3
  have r5:=EndpointRank.extend (p:=17) (z:=49) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r4
  have r6:=EndpointRank.extend (p:=19) (z:=11) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r5
  have r7:=EndpointRank.extend (p:=23) (z:=43) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r6
  have r8:=EndpointRank.extend (p:=29) (z:=9) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r7
  have r9:=EndpointRank.extend (p:=31) (z:=47) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r8
  rw [show 52*3*5*7*11*17*19*23*29*31 = 2*zh by decide] at r9
  exact Ur (k:=2) (by decide) r9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def zni:Q7 52 24 Q6 7 zkH = true:=by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def ztG:Q0 52 138240 194464740 [(3,1),(5,3),(7,5),(11,7),(17,1),(19,15)] = true:=by decide +kernel
noncomputable def zwU:Qr 52 zh ((zO:ℝ)/((zh:ℝ)*24)) 81:=by
  have h0:=FastScan.sound (q:=52) (T:=138240) (E:=194464740) (psInv:=[(3,1),(5,3),(7,5),(11,7),(17,1),(19,15)]) (by decide) (by decide) (by decide) (by decide) (by decide) ztG
  have h1:=Density.lift (p:=23) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2:=Density.lift (p:=29) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3:=Density.lift (p:=31) (by decide) (by decide) (by decide) (by decide +kernel) h2
  rw [show (52*([(3,1),(5,3),(7,5),(11,7),(17,1),(19,15)].map Prod.fst).prod)*23*29*31 = 2*zh by decide] at h3
  have hf:=Uc (k:=2) (by decide) h3
  intro a ha hc t ht
  have h:=hf a ha hc t ht
  norm_num [zO,zh] at h ⊢
  linarith only [h]
noncomputable def zkI:=(EndpointRank.step 53 31 12 (EndpointRank.step 53 29 11 (EndpointRank.step 53 23 30 (EndpointRank.step 53 19 14 (EndpointRank.step 53 17 25 (EndpointRank.step 53 13 49 (EndpointRank.step 53 11 29 (EndpointRank.step 53 7 38 (EndpointRank.step 53 5 32 (EndpointRank.step 53 3 18 (EndpointRank.step 53 2 27 (QZ 53))))))))))))
noncomputable def zr6:Qx 53 zh zkI:=by
  have r0:=EndpointRank.initial (q:=53) (by decide)
  have r1:=EndpointRank.extend (p:=2) (z:=27) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r0
  have r2:=EndpointRank.extend (p:=3) (z:=18) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r1
  have r3:=EndpointRank.extend (p:=5) (z:=32) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r2
  have r4:=EndpointRank.extend (p:=7) (z:=38) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r3
  have r5:=EndpointRank.extend (p:=11) (z:=29) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r4
  have r6:=EndpointRank.extend (p:=13) (z:=49) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r5
  have r7:=EndpointRank.extend (p:=17) (z:=25) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r6
  have r8:=EndpointRank.extend (p:=19) (z:=14) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r7
  have r9:=EndpointRank.extend (p:=23) (z:=30) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r8
  have r10:=EndpointRank.extend (p:=29) (z:=11) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r9
  have r11:=EndpointRank.extend (p:=31) (z:=12) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r10
  rw [show 53*2*3*5*7*11*13*17*19*23*29*31 = 53*zh by decide] at r11
  exact FW r11
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def znj:Q7 53 53 Q6 25 zkI = true:=by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def ztH:Q0 53 5760 8378820 [(2,1),(3,2),(5,2),(7,2),(11,5),(13,1)] = true:=by decide +kernel
noncomputable def zwV:Qr 53 zh ((zO:ℝ)/((zh:ℝ)*53)) 169:=by
  have h0:=FastScan.sound (q:=53) (T:=5760) (E:=8378820) (psInv:=[(2,1),(3,2),(5,2),(7,2),(11,5),(13,1)]) (by decide) (by decide) (by decide) (by decide) (by decide) ztH
  have h1:=Density.lift (p:=17) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2:=Density.lift (p:=19) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3:=Density.lift (p:=23) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4:=Density.lift (p:=29) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5:=Density.lift (p:=31) (by decide) (by decide) (by decide) (by decide +kernel) h4
  rw [show (53*([(2,1),(3,2),(5,2),(7,2),(11,5),(13,1)].map Prod.fst).prod)*17*19*23*29*31 = 53*zh by decide] at h5
  have hf:=FE h5
  intro a ha hc t ht
  have h:=hf a ha hc t ht
  norm_num [zO,zh] at h ⊢
  linarith only [h]
noncomputable def zkJ:=(EndpointRank.step 55 31 16 (EndpointRank.step 55 29 19 (EndpointRank.step 55 23 12 (EndpointRank.step 55 19 29 (EndpointRank.step 55 17 13 (EndpointRank.step 55 13 17 (EndpointRank.step 55 7 8 (EndpointRank.step 55 3 37 (EndpointRank.step 55 2 28 (QZ 55))))))))))
noncomputable def zr7:Qx 55 zh zkJ:=by
  have r0:=EndpointRank.initial (q:=55) (by decide)
  have r1:=EndpointRank.extend (p:=2) (z:=28) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r0
  have r2:=EndpointRank.extend (p:=3) (z:=37) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r1
  have r3:=EndpointRank.extend (p:=7) (z:=8) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r2
  have r4:=EndpointRank.extend (p:=13) (z:=17) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r3
  have r5:=EndpointRank.extend (p:=17) (z:=13) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r4
  have r6:=EndpointRank.extend (p:=19) (z:=29) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r5
  have r7:=EndpointRank.extend (p:=23) (z:=12) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r6
  have r8:=EndpointRank.extend (p:=29) (z:=19) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r7
  have r9:=EndpointRank.extend (p:=31) (z:=16) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r8
  rw [show 55*2*3*7*13*17*19*23*29*31 = zh by decide] at r9
  exact r9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def znk:Q7 55 40 Q6 16 zkJ = true:=by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def ztI:Q0 55 2304 2268696 [(2,1),(3,1),(7,6),(13,9),(17,13)] = true:=by decide +kernel
noncomputable def zwW:Qr 55 zh ((zO:ℝ)/((zh:ℝ)*40)) 72:=by
  have h0:=FastScan.sound (q:=55) (T:=2304) (E:=2268696) (psInv:=[(2,1),(3,1),(7,6),(13,9),(17,13)]) (by decide) (by decide) (by decide) (by decide) (by decide) ztI
  have h1:=Density.lift (p:=19) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2:=Density.lift (p:=23) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3:=Density.lift (p:=29) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4:=Density.lift (p:=31) (by decide) (by decide) (by decide) (by decide +kernel) h3
  rw [show (55*([(2,1),(3,1),(7,6),(13,9),(17,13)].map Prod.fst).prod)*19*23*29*31 = zh by decide] at h4
  have hf:=h4
  intro a ha hc t ht
  have h:=hf a ha hc t ht
  norm_num [zO,zh] at h ⊢
  linarith only [h]
noncomputable def zkK:=(EndpointRank.step 56 31 47 (EndpointRank.step 56 29 29 (EndpointRank.step 56 23 39 (EndpointRank.step 56 19 3 (EndpointRank.step 56 17 33 (EndpointRank.step 56 13 13 (EndpointRank.step 56 11 51 (EndpointRank.step 56 5 45 (EndpointRank.step 56 3 19 (QZ 56))))))))))
noncomputable def zr8:Qx 56 zh zkK:=by
  have r0:=EndpointRank.initial (q:=56) (by decide)
  have r1:=EndpointRank.extend (p:=3) (z:=19) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r0
  have r2:=EndpointRank.extend (p:=5) (z:=45) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r1
  have r3:=EndpointRank.extend (p:=11) (z:=51) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r2
  have r4:=EndpointRank.extend (p:=13) (z:=13) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r3
  have r5:=EndpointRank.extend (p:=17) (z:=33) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r4
  have r6:=EndpointRank.extend (p:=19) (z:=3) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r5
  have r7:=EndpointRank.extend (p:=23) (z:=39) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r6
  have r8:=EndpointRank.extend (p:=29) (z:=29) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r7
  have r9:=EndpointRank.extend (p:=31) (z:=47) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r8
  rw [show 56*3*5*11*13*17*19*23*29*31 = 4*zh by decide] at r9
  exact Ur (k:=4) (by decide) r9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def znl:Q7 56 24 Q6 9 zkK = true:=by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def ztJ:Q0 56 960 458520 [(3,2),(5,1),(11,1),(13,10)] = true:=by decide +kernel
noncomputable def zwX:Qr 56 zh ((zO:ℝ)/((zh:ℝ)*24)) 123:=by
  have h0:=FastScan.sound (q:=56) (T:=960) (E:=458520) (psInv:=[(3,2),(5,1),(11,1),(13,10)]) (by decide) (by decide) (by decide) (by decide) (by decide) ztJ
  have h1:=Density.lift (p:=17) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2:=Density.lift (p:=19) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3:=Density.lift (p:=23) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4:=Density.lift (p:=29) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5:=Density.lift (p:=31) (by decide) (by decide) (by decide) (by decide +kernel) h4
  rw [show (56*([(3,2),(5,1),(11,1),(13,10)].map Prod.fst).prod)*17*19*23*29*31 = 4*zh by decide] at h5
  have hf:=Uc (k:=4) (by decide) h5
  intro a ha hc t ht
  have h:=hf a ha hc t ht
  norm_num [zO,zh] at h ⊢
  linarith only [h]
noncomputable def zkL:=(EndpointRank.step 57 31 46 (EndpointRank.step 57 29 2 (EndpointRank.step 57 23 5 (EndpointRank.step 57 17 47 (EndpointRank.step 57 13 22 (EndpointRank.step 57 11 26 (EndpointRank.step 57 7 49 (EndpointRank.step 57 5 23 (EndpointRank.step 57 2 29 (QZ 57))))))))))
noncomputable def zr9:Qx 57 zh zkL:=by
  have r0:=EndpointRank.initial (q:=57) (by decide)
  have r1:=EndpointRank.extend (p:=2) (z:=29) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r0
  have r2:=EndpointRank.extend (p:=5) (z:=23) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r1
  have r3:=EndpointRank.extend (p:=7) (z:=49) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r2
  have r4:=EndpointRank.extend (p:=11) (z:=26) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r3
  have r5:=EndpointRank.extend (p:=13) (z:=22) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r4
  have r6:=EndpointRank.extend (p:=17) (z:=47) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r5
  have r7:=EndpointRank.extend (p:=23) (z:=5) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r6
  have r8:=EndpointRank.extend (p:=29) (z:=2) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r7
  have r9:=EndpointRank.extend (p:=31) (z:=46) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r8
  rw [show 57*2*5*7*11*13*17*23*29*31 = zh by decide] at r9
  exact r9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def znm:Q7 57 36 Q6 17 zkL = true:=by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def ztK:Q0 57 2880 2996340 [(2,1),(5,3),(7,1),(11,6),(13,8)] = true:=by decide +kernel
noncomputable def zwY:Qr 57 zh ((zO:ℝ)/((zh:ℝ)*36)) 85:=by
  have h0:=FastScan.sound (q:=57) (T:=2880) (E:=2996340) (psInv:=[(2,1),(5,3),(7,1),(11,6),(13,8)]) (by decide) (by decide) (by decide) (by decide) (by decide) ztK
  have h1:=Density.lift (p:=17) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2:=Density.lift (p:=23) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3:=Density.lift (p:=29) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4:=Density.lift (p:=31) (by decide) (by decide) (by decide) (by decide +kernel) h3
  rw [show (57*([(2,1),(5,3),(7,1),(11,6),(13,8)].map Prod.fst).prod)*17*23*29*31 = zh by decide] at h4
  have hf:=h4
  intro a ha hc t ht
  have h:=hf a ha hc t ht
  norm_num [zO,zh] at h ⊢
  linarith only [h]
noncomputable def zkM:=(EndpointRank.step 59 31 40 (EndpointRank.step 59 29 57 (EndpointRank.step 59 23 18 (EndpointRank.step 59 19 28 (EndpointRank.step 59 17 7 (EndpointRank.step 59 13 50 (EndpointRank.step 59 11 43 (EndpointRank.step 59 7 17 (EndpointRank.step 59 5 12 (EndpointRank.step 59 3 20 (EndpointRank.step 59 2 30 (QZ 59))))))))))))
noncomputable def zsa:Qx 59 zh zkM:=by
  have r0:=EndpointRank.initial (q:=59) (by decide)
  have r1:=EndpointRank.extend (p:=2) (z:=30) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r0
  have r2:=EndpointRank.extend (p:=3) (z:=20) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r1
  have r3:=EndpointRank.extend (p:=5) (z:=12) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r2
  have r4:=EndpointRank.extend (p:=7) (z:=17) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r3
  have r5:=EndpointRank.extend (p:=11) (z:=43) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r4
  have r6:=EndpointRank.extend (p:=13) (z:=50) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r5
  have r7:=EndpointRank.extend (p:=17) (z:=7) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r6
  have r8:=EndpointRank.extend (p:=19) (z:=28) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r7
  have r9:=EndpointRank.extend (p:=23) (z:=18) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r8
  have r10:=EndpointRank.extend (p:=29) (z:=57) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r9
  have r11:=EndpointRank.extend (p:=31) (z:=40) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r10
  rw [show 59*2*3*5*7*11*13*17*19*23*29*31 = 59*zh by decide] at r11
  exact FW r11
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def znn:Q7 59 59 Q6 16 zkM = true:=by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def ztL:Q0 59 5760 9708690 [(2,1),(3,2),(5,4),(7,5),(11,3),(13,2)] = true:=by decide +kernel
noncomputable def zwZ:Qr 59 zh ((zO:ℝ)/((zh:ℝ)*59)) 176:=by
  have h0:=FastScan.sound (q:=59) (T:=5760) (E:=9708690) (psInv:=[(2,1),(3,2),(5,4),(7,5),(11,3),(13,2)]) (by decide) (by decide) (by decide) (by decide) (by decide) ztL
  have h1:=Density.lift (p:=17) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2:=Density.lift (p:=19) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3:=Density.lift (p:=23) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4:=Density.lift (p:=29) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5:=Density.lift (p:=31) (by decide) (by decide) (by decide) (by decide +kernel) h4
  rw [show (59*([(2,1),(3,2),(5,4),(7,5),(11,3),(13,2)].map Prod.fst).prod)*17*19*23*29*31 = 59*zh by decide] at h5
  have hf:=FE h5
  intro a ha hc t ht
  have h:=hf a ha hc t ht
  norm_num [zO,zh] at h ⊢
  linarith only [h]
noncomputable def zkN:=(EndpointRank.step 60 31 31 (EndpointRank.step 60 29 29 (EndpointRank.step 60 23 47 (EndpointRank.step 60 19 19 (EndpointRank.step 60 17 53 (EndpointRank.step 60 13 37 (EndpointRank.step 60 11 11 (EndpointRank.step 60 7 43 (QZ 60)))))))))
noncomputable def zsb:Qx 60 zh zkN:=by
  have r0:=EndpointRank.initial (q:=60) (by decide)
  have r1:=EndpointRank.extend (p:=7) (z:=43) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r0
  have r2:=EndpointRank.extend (p:=11) (z:=11) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r1
  have r3:=EndpointRank.extend (p:=13) (z:=37) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r2
  have r4:=EndpointRank.extend (p:=17) (z:=53) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r3
  have r5:=EndpointRank.extend (p:=19) (z:=19) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r4
  have r6:=EndpointRank.extend (p:=23) (z:=47) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r5
  have r7:=EndpointRank.extend (p:=29) (z:=29) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r6
  have r8:=EndpointRank.extend (p:=31) (z:=31) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r7
  rw [show 60*7*11*13*17*19*23*29*31 = 2*zh by decide] at r8
  exact Ur (k:=2) (by decide) r8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def zno:Q7 60 16 Q6 8 zkN = true:=by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def ztM:Q0 60 11520 3487980 [(7,2),(11,9),(13,5),(17,2)] = true:=by decide +kernel
noncomputable def zw0:Qr 60 zh ((zO:ℝ)/((zh:ℝ)*16)) 55:=by
  have h0:=FastScan.sound (q:=60) (T:=11520) (E:=3487980) (psInv:=[(7,2),(11,9),(13,5),(17,2)]) (by decide) (by decide) (by decide) (by decide) (by decide) ztM
  have h1:=Density.lift (p:=19) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2:=Density.lift (p:=23) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3:=Density.lift (p:=29) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4:=Density.lift (p:=31) (by decide) (by decide) (by decide) (by decide +kernel) h3
  rw [show (60*([(7,2),(11,9),(13,5),(17,2)].map Prod.fst).prod)*19*23*29*31 = 2*zh by decide] at h4
  have hf:=Uc (k:=2) (by decide) h4
  intro a ha hc t ht
  have h:=hf a ha hc t ht
  norm_num [zO,zh] at h ⊢
  linarith only [h]
noncomputable def zkO:=(EndpointRank.step 61 31 2 (EndpointRank.step 61 29 40 (EndpointRank.step 61 23 8 (EndpointRank.step 61 19 45 (EndpointRank.step 61 17 18 (EndpointRank.step 61 13 47 (EndpointRank.step 61 11 50 (EndpointRank.step 61 7 35 (EndpointRank.step 61 5 49 (EndpointRank.step 61 3 41 (EndpointRank.step 61 2 31 (QZ 61))))))))))))
noncomputable def zsc:Qx 61 zh zkO:=by
  have r0:=EndpointRank.initial (q:=61) (by decide)
  have r1:=EndpointRank.extend (p:=2) (z:=31) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r0
  have r2:=EndpointRank.extend (p:=3) (z:=41) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r1
  have r3:=EndpointRank.extend (p:=5) (z:=49) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r2
  have r4:=EndpointRank.extend (p:=7) (z:=35) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r3
  have r5:=EndpointRank.extend (p:=11) (z:=50) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r4
  have r6:=EndpointRank.extend (p:=13) (z:=47) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r5
  have r7:=EndpointRank.extend (p:=17) (z:=18) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r6
  have r8:=EndpointRank.extend (p:=19) (z:=45) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r7
  have r9:=EndpointRank.extend (p:=23) (z:=8) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r8
  have r10:=EndpointRank.extend (p:=29) (z:=40) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r9
  have r11:=EndpointRank.extend (p:=31) (z:=2) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r10
  rw [show 61*2*3*5*7*11*13*17*19*23*29*31 = 61*zh by decide] at r11
  exact FW r11
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def znp:Q7 61 61 Q6 12 zkO = true:=by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def ztN:Q0 61 5760 12083910 [(2,1),(3,1),(5,1),(7,3),(11,2),(13,3)] = true:=by decide +kernel
noncomputable def zw1:Qr 61 zh ((zO:ℝ)/((zh:ℝ)*61)) 212:=by
  have h0:=FastScan.sound (q:=61) (T:=5760) (E:=12083910) (psInv:=[(2,1),(3,1),(5,1),(7,3),(11,2),(13,3)]) (by decide) (by decide) (by decide) (by decide) (by decide) ztN
  have h1:=Density.lift (p:=17) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2:=Density.lift (p:=19) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3:=Density.lift (p:=23) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4:=Density.lift (p:=29) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5:=Density.lift (p:=31) (by decide) (by decide) (by decide) (by decide +kernel) h4
  rw [show (61*([(2,1),(3,1),(5,1),(7,3),(11,2),(13,3)].map Prod.fst).prod)*17*19*23*29*31 = 61*zh by decide] at h5
  have hf:=FE h5
  intro a ha hc t ht
  have h:=hf a ha hc t ht
  norm_num [zO,zh] at h ⊢
  linarith only [h]
noncomputable def zkP:=(EndpointRank.step 63 31 61 (EndpointRank.step 63 29 50 (EndpointRank.step 63 23 11 (EndpointRank.step 63 19 10 (EndpointRank.step 63 17 26 (EndpointRank.step 63 13 34 (EndpointRank.step 63 11 23 (EndpointRank.step 63 5 38 (EndpointRank.step 63 2 32 (QZ 63))))))))))
noncomputable def zsd:Qx 63 zh zkP:=by
  have r0:=EndpointRank.initial (q:=63) (by decide)
  have r1:=EndpointRank.extend (p:=2) (z:=32) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r0
  have r2:=EndpointRank.extend (p:=5) (z:=38) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r1
  have r3:=EndpointRank.extend (p:=11) (z:=23) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r2
  have r4:=EndpointRank.extend (p:=13) (z:=34) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r3
  have r5:=EndpointRank.extend (p:=17) (z:=26) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r4
  have r6:=EndpointRank.extend (p:=19) (z:=10) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r5
  have r7:=EndpointRank.extend (p:=23) (z:=11) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r6
  have r8:=EndpointRank.extend (p:=29) (z:=50) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r7
  have r9:=EndpointRank.extend (p:=31) (z:=61) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r8
  rw [show 63*2*5*11*13*17*19*23*29*31 = 3*zh by decide] at r9
  exact Ur (k:=3) (by decide) r9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def znq:Q7 63 36 Q6 10 zkP = true:=by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def ztO:Q0 63 7680 8262120 [(2,1),(5,2),(11,7),(13,6),(17,10)] = true:=by decide +kernel
noncomputable def zw2:Qr 63 zh ((zO:ℝ)/((zh:ℝ)*36)) 87:=by
  have h0:=FastScan.sound (q:=63) (T:=7680) (E:=8262120) (psInv:=[(2,1),(5,2),(11,7),(13,6),(17,10)]) (by decide) (by decide) (by decide) (by decide) (by decide) ztO
  have h1:=Density.lift (p:=19) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2:=Density.lift (p:=23) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3:=Density.lift (p:=29) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4:=Density.lift (p:=31) (by decide) (by decide) (by decide) (by decide +kernel) h3
  rw [show (63*([(2,1),(5,2),(11,7),(13,6),(17,10)].map Prod.fst).prod)*19*23*29*31 = 3*zh by decide] at h4
  have hf:=Uc (k:=3) (by decide) h4
  intro a ha hc t ht
  have h:=hf a ha hc t ht
  norm_num [zO,zh] at h ⊢
  linarith only [h]
noncomputable def zkQ:=(EndpointRank.step 64 31 31 (EndpointRank.step 64 29 53 (EndpointRank.step 64 23 39 (EndpointRank.step 64 19 27 (EndpointRank.step 64 17 49 (EndpointRank.step 64 13 5 (EndpointRank.step 64 11 35 (EndpointRank.step 64 7 55 (EndpointRank.step 64 5 13 (EndpointRank.step 64 3 43 (QZ 64)))))))))))
noncomputable def zse:Qx 64 zh zkQ:=by
  have r0:=EndpointRank.initial (q:=64) (by decide)
  have r1:=EndpointRank.extend (p:=3) (z:=43) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r0
  have r2:=EndpointRank.extend (p:=5) (z:=13) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r1
  have r3:=EndpointRank.extend (p:=7) (z:=55) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r2
  have r4:=EndpointRank.extend (p:=11) (z:=35) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r3
  have r5:=EndpointRank.extend (p:=13) (z:=5) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r4
  have r6:=EndpointRank.extend (p:=17) (z:=49) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r5
  have r7:=EndpointRank.extend (p:=19) (z:=27) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r6
  have r8:=EndpointRank.extend (p:=23) (z:=39) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r7
  have r9:=EndpointRank.extend (p:=29) (z:=53) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r8
  have r10:=EndpointRank.extend (p:=31) (z:=31) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r9
  rw [show 64*3*5*7*11*13*17*19*23*29*31 = 32*zh by decide] at r10
  exact Ur (k:=32) (by decide) r10
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def znr:Q7 64 32 Q6 12 zkQ = true:=by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def ztP:Q0 64 5760 5330880 [(3,1),(5,4),(7,1),(11,5),(13,12)] = true:=by decide +kernel
noncomputable def zw3:Qr 64 zh ((zO:ℝ)/((zh:ℝ)*32)) 178:=by
  have h0:=FastScan.sound (q:=64) (T:=5760) (E:=5330880) (psInv:=[(3,1),(5,4),(7,1),(11,5),(13,12)]) (by decide) (by decide) (by decide) (by decide) (by decide) ztP
  have h1:=Density.lift (p:=17) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2:=Density.lift (p:=19) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3:=Density.lift (p:=23) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4:=Density.lift (p:=29) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5:=Density.lift (p:=31) (by decide) (by decide) (by decide) (by decide +kernel) h4
  rw [show (64*([(3,1),(5,4),(7,1),(11,5),(13,12)].map Prod.fst).prod)*17*19*23*29*31 = 32*zh by decide] at h5
  have hf:=Uc (k:=32) (by decide) h5
  intro a ha hc t ht
  have h:=hf a ha hc t ht
  norm_num [zO,zh] at h ⊢
  linarith only [h]
noncomputable def zkR:=(EndpointRank.step 65 31 21 (EndpointRank.step 65 29 9 (EndpointRank.step 65 23 17 (EndpointRank.step 65 19 24 (EndpointRank.step 65 17 23 (EndpointRank.step 65 11 6 (EndpointRank.step 65 7 28 (EndpointRank.step 65 3 22 (EndpointRank.step 65 2 33 (QZ 65))))))))))
noncomputable def zsf:Qx 65 zh zkR:=by
  have r0:=EndpointRank.initial (q:=65) (by decide)
  have r1:=EndpointRank.extend (p:=2) (z:=33) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r0
  have r2:=EndpointRank.extend (p:=3) (z:=22) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r1
  have r3:=EndpointRank.extend (p:=7) (z:=28) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r2
  have r4:=EndpointRank.extend (p:=11) (z:=6) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r3
  have r5:=EndpointRank.extend (p:=17) (z:=23) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r4
  have r6:=EndpointRank.extend (p:=19) (z:=24) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r5
  have r7:=EndpointRank.extend (p:=23) (z:=17) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r6
  have r8:=EndpointRank.extend (p:=29) (z:=9) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r7
  have r9:=EndpointRank.extend (p:=31) (z:=21) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r8
  rw [show 65*2*3*7*11*17*19*23*29*31 = zh by decide] at r9
  exact r9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def zns:Q7 65 48 Q6 12 zkR = true:=by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def ztQ:Q0 65 1920 2484030 [(2,1),(3,2),(7,4),(11,10),(17,11)] = true:=by decide +kernel
noncomputable def zw4:Qr 65 zh ((zO:ℝ)/((zh:ℝ)*48)) 78:=by
  have h0:=FastScan.sound (q:=65) (T:=1920) (E:=2484030) (psInv:=[(2,1),(3,2),(7,4),(11,10),(17,11)]) (by decide) (by decide) (by decide) (by decide) (by decide) ztQ
  have h1:=Density.lift (p:=19) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2:=Density.lift (p:=23) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3:=Density.lift (p:=29) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4:=Density.lift (p:=31) (by decide) (by decide) (by decide) (by decide +kernel) h3
  rw [show (65*([(2,1),(3,2),(7,4),(11,10),(17,11)].map Prod.fst).prod)*19*23*29*31 = zh by decide] at h4
  have hf:=h4
  intro a ha hc t ht
  have h:=hf a ha hc t ht
  norm_num [zO,zh] at h ⊢
  linarith only [h]
noncomputable def zkS:=(EndpointRank.step 67 31 13 (EndpointRank.step 67 29 37 (EndpointRank.step 67 23 35 (EndpointRank.step 67 19 60 (EndpointRank.step 67 17 4 (EndpointRank.step 67 13 31 (EndpointRank.step 67 11 61 (EndpointRank.step 67 7 48 (EndpointRank.step 67 5 27 (EndpointRank.step 67 3 45 (EndpointRank.step 67 2 34 (QZ 67))))))))))))
noncomputable def zsg:Qx 67 zh zkS:=by
  have r0:=EndpointRank.initial (q:=67) (by decide)
  have r1:=EndpointRank.extend (p:=2) (z:=34) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r0
  have r2:=EndpointRank.extend (p:=3) (z:=45) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r1
  have r3:=EndpointRank.extend (p:=5) (z:=27) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r2
  have r4:=EndpointRank.extend (p:=7) (z:=48) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r3
  have r5:=EndpointRank.extend (p:=11) (z:=61) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r4
  have r6:=EndpointRank.extend (p:=13) (z:=31) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r5
  have r7:=EndpointRank.extend (p:=17) (z:=4) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r6
  have r8:=EndpointRank.extend (p:=19) (z:=60) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r7
  have r9:=EndpointRank.extend (p:=23) (z:=35) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r8
  have r10:=EndpointRank.extend (p:=29) (z:=37) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r9
  have r11:=EndpointRank.extend (p:=31) (z:=13) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r10
  rw [show 67*2*3*5*7*11*13*17*19*23*29*31 = 67*zh by decide] at r11
  exact FW r11
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def znt:Q7 67 67 Q6 12 zkS = true:=by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def ztR:Q0 67 5760 11702070 [(2,1),(3,1),(5,3),(7,2),(11,1),(13,7)] = true:=by decide +kernel
noncomputable def zw5:Qr 67 zh ((zO:ℝ)/((zh:ℝ)*67)) 187:=by
  have h0:=FastScan.sound (q:=67) (T:=5760) (E:=11702070) (psInv:=[(2,1),(3,1),(5,3),(7,2),(11,1),(13,7)]) (by decide) (by decide) (by decide) (by decide) (by decide) ztR
  have h1:=Density.lift (p:=17) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2:=Density.lift (p:=19) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3:=Density.lift (p:=23) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4:=Density.lift (p:=29) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5:=Density.lift (p:=31) (by decide) (by decide) (by decide) (by decide +kernel) h4
  rw [show (67*([(2,1),(3,1),(5,3),(7,2),(11,1),(13,7)].map Prod.fst).prod)*17*19*23*29*31 = 67*zh by decide] at h5
  have hf:=FE h5
  intro a ha hc t ht
  have h:=hf a ha hc t ht
  norm_num [zO,zh] at h ⊢
  linarith only [h]
noncomputable def EffMod (q:ℕ):Prop :=
  q = 17 ∨ q = 19 ∨ q = 21 ∨ q = 23 ∨ q = 25 ∨ q = 27 ∨ q = 29 ∨ q = 31 ∨ q = 32 ∨ q = 33 ∨ q = 35 ∨ q = 36 ∨ q = 37 ∨ q = 39 ∨ q = 40 ∨ q = 41 ∨ q = 43 ∨ q = 44 ∨ q = 45 ∨ q = 47 ∨ q = 48 ∨ q = 49 ∨ q = 51 ∨ q = 52 ∨ q = 53 ∨ q = 55 ∨ q = 56 ∨ q = 57 ∨ q = 59 ∨ q = 60 ∨ q = 61 ∨ q = 63 ∨ q = 64 ∨ q = 65 ∨ q = 67
noncomputable def wheel_data {q:ℕ} (hq:EffMod q) :
    let ρ:=(zO:ℝ)/((zh:ℝ)*Y7 q)
    Qr q zh ρ (Yh q) ∧ zcL q zh ρ Q6 (Yg q) ∧
      39*(Yh q:ℝ)+29*(Yg q:ℝ) ≤ 29*(Y6 q:ℝ):=by
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have heff:Y7 17 = 16:=by decide
    refine ⟨?_,?_,by norm_num [Yh,Yg,Y6]⟩
    · simpa [heff,Yh] using zwx
    · intro a ha hc; simpa [heff,Yg,zO,zh] using EndpointRank.cutoff (by decide) zrI zmV ha hc
  · have heff:Y7 19 = 18:=by decide
    refine ⟨?_,?_,by norm_num [Yh,Yg,Y6]⟩
    · simpa [heff,Yh] using zwy
    · intro a ha hc; simpa [heff,Yg,zO,zh] using EndpointRank.cutoff (by decide) zrJ zmW ha hc
  · have heff:Y7 21 = 12:=by decide
    refine ⟨?_,?_,by norm_num [Yh,Yg,Y6]⟩
    · simpa [heff,Yh] using zwz
    · intro a ha hc; simpa [heff,Yg,zO,zh] using EndpointRank.cutoff (by decide) zrK zmX ha hc
  · have heff:Y7 23 = 22:=by decide
    refine ⟨?_,?_,by norm_num [Yh,Yg,Y6]⟩
    · simpa [heff,Yh] using zwA
    · intro a ha hc; simpa [heff,Yg,zO,zh] using EndpointRank.cutoff (by decide) zrL zmY ha hc
  · have heff:Y7 25 = 20:=by decide
    refine ⟨?_,?_,by norm_num [Yh,Yg,Y6]⟩
    · simpa [heff,Yh] using zwB
    · intro a ha hc; simpa [heff,Yg,zO,zh] using EndpointRank.cutoff (by decide) zrM zmZ ha hc
  · have heff:Y7 27 = 18:=by decide
    refine ⟨?_,?_,by norm_num [Yh,Yg,Y6]⟩
    · simpa [heff,Yh] using zwC
    · intro a ha hc; simpa [heff,Yg,zO,zh] using EndpointRank.cutoff (by decide) zrN zm0 ha hc
  · have heff:Y7 29 = 28:=by decide
    refine ⟨?_,?_,by norm_num [Yh,Yg,Y6]⟩
    · simpa [heff,Yh] using zwD
    · intro a ha hc; simpa [heff,Yg,zO,zh] using EndpointRank.cutoff (by decide) zrO zm1 ha hc
  · have heff:Y7 31 = 30:=by decide
    refine ⟨?_,?_,by norm_num [Yh,Yg,Y6]⟩
    · simpa [heff,Yh] using zwE
    · intro a ha hc; simpa [heff,Yg,zO,zh] using EndpointRank.cutoff (by decide) zrP zm2 ha hc
  · have heff:Y7 32 = 16:=by decide
    refine ⟨?_,?_,by norm_num [Yh,Yg,Y6]⟩
    · simpa [heff,Yh] using zwF
    · intro a ha hc; simpa [heff,Yg,zO,zh] using EndpointRank.cutoff (by decide) zrQ zm3 ha hc
  · have heff:Y7 33 = 20:=by decide
    refine ⟨?_,?_,by norm_num [Yh,Yg,Y6]⟩
    · simpa [heff,Yh] using zwG
    · intro a ha hc; simpa [heff,Yg,zO,zh] using EndpointRank.cutoff (by decide) zrR zm4 ha hc
  · have heff:Y7 35 = 24:=by decide
    refine ⟨?_,?_,by norm_num [Yh,Yg,Y6]⟩
    · simpa [heff,Yh] using zwH
    · intro a ha hc; simpa [heff,Yg,zO,zh] using EndpointRank.cutoff (by decide) zrS zm5 ha hc
  · have heff:Y7 36 = 12:=by decide
    refine ⟨?_,?_,by norm_num [Yh,Yg,Y6]⟩
    · simpa [heff,Yh] using zwI
    · intro a ha hc; simpa [heff,Yg,zO,zh] using EndpointRank.cutoff (by decide) zrT zm6 ha hc
  · have heff:Y7 37 = 37:=by decide
    refine ⟨?_,?_,by norm_num [Yh,Yg,Y6]⟩
    · simpa [heff,Yh] using zwJ
    · intro a ha hc; simpa [heff,Yg,zO,zh] using EndpointRank.cutoff (by decide) zrU zm7 ha hc
  · have heff:Y7 39 = 24:=by decide
    refine ⟨?_,?_,by norm_num [Yh,Yg,Y6]⟩
    · simpa [heff,Yh] using zwK
    · intro a ha hc; simpa [heff,Yg,zO,zh] using EndpointRank.cutoff (by decide) zrV zm8 ha hc
  · have heff:Y7 40 = 16:=by decide
    refine ⟨?_,?_,by norm_num [Yh,Yg,Y6]⟩
    · simpa [heff,Yh] using zwL
    · intro a ha hc; simpa [heff,Yg,zO,zh] using EndpointRank.cutoff (by decide) zrW zm9 ha hc
  · have heff:Y7 41 = 41:=by decide
    refine ⟨?_,?_,by norm_num [Yh,Yg,Y6]⟩
    · simpa [heff,Yh] using zwM
    · intro a ha hc; simpa [heff,Yg,zO,zh] using EndpointRank.cutoff (by decide) zrX zna ha hc
  · have heff:Y7 43 = 43:=by decide
    refine ⟨?_,?_,by norm_num [Yh,Yg,Y6]⟩
    · simpa [heff,Yh] using zwN
    · intro a ha hc; simpa [heff,Yg,zO,zh] using EndpointRank.cutoff (by decide) zrY znb ha hc
  · have heff:Y7 44 = 20:=by decide
    refine ⟨?_,?_,by norm_num [Yh,Yg,Y6]⟩
    · simpa [heff,Yh] using zwO
    · intro a ha hc; simpa [heff,Yg,zO,zh] using EndpointRank.cutoff (by decide) zrZ znc ha hc
  · have heff:Y7 45 = 24:=by decide
    refine ⟨?_,?_,by norm_num [Yh,Yg,Y6]⟩
    · simpa [heff,Yh] using zwP
    · intro a ha hc; simpa [heff,Yg,zO,zh] using EndpointRank.cutoff (by decide) zr0 znd ha hc
  · have heff:Y7 47 = 47:=by decide
    refine ⟨?_,?_,by norm_num [Yh,Yg,Y6]⟩
    · simpa [heff,Yh] using zwQ
    · intro a ha hc; simpa [heff,Yg,zO,zh] using EndpointRank.cutoff (by decide) zr1 zne ha hc
  · have heff:Y7 48 = 16:=by decide
    refine ⟨?_,?_,by norm_num [Yh,Yg,Y6]⟩
    · simpa [heff,Yh] using zwR
    · intro a ha hc; simpa [heff,Yg,zO,zh] using EndpointRank.cutoff (by decide) zr2 znf ha hc
  · have heff:Y7 49 = 42:=by decide
    refine ⟨?_,?_,by norm_num [Yh,Yg,Y6]⟩
    · simpa [heff,Yh] using zwS
    · intro a ha hc; simpa [heff,Yg,zO,zh] using EndpointRank.cutoff (by decide) zr3 zng ha hc
  · have heff:Y7 51 = 32:=by decide
    refine ⟨?_,?_,by norm_num [Yh,Yg,Y6]⟩
    · simpa [heff,Yh] using zwT
    · intro a ha hc; simpa [heff,Yg,zO,zh] using EndpointRank.cutoff (by decide) zr4 znh ha hc
  · have heff:Y7 52 = 24:=by decide
    refine ⟨?_,?_,by norm_num [Yh,Yg,Y6]⟩
    · simpa [heff,Yh] using zwU
    · intro a ha hc; simpa [heff,Yg,zO,zh] using EndpointRank.cutoff (by decide) zr5 zni ha hc
  · have heff:Y7 53 = 53:=by decide
    refine ⟨?_,?_,by norm_num [Yh,Yg,Y6]⟩
    · simpa [heff,Yh] using zwV
    · intro a ha hc; simpa [heff,Yg,zO,zh] using EndpointRank.cutoff (by decide) zr6 znj ha hc
  · have heff:Y7 55 = 40:=by decide
    refine ⟨?_,?_,by norm_num [Yh,Yg,Y6]⟩
    · simpa [heff,Yh] using zwW
    · intro a ha hc; simpa [heff,Yg,zO,zh] using EndpointRank.cutoff (by decide) zr7 znk ha hc
  · have heff:Y7 56 = 24:=by decide
    refine ⟨?_,?_,by norm_num [Yh,Yg,Y6]⟩
    · simpa [heff,Yh] using zwX
    · intro a ha hc; simpa [heff,Yg,zO,zh] using EndpointRank.cutoff (by decide) zr8 znl ha hc
  · have heff:Y7 57 = 36:=by decide
    refine ⟨?_,?_,by norm_num [Yh,Yg,Y6]⟩
    · simpa [heff,Yh] using zwY
    · intro a ha hc; simpa [heff,Yg,zO,zh] using EndpointRank.cutoff (by decide) zr9 znm ha hc
  · have heff:Y7 59 = 59:=by decide
    refine ⟨?_,?_,by norm_num [Yh,Yg,Y6]⟩
    · simpa [heff,Yh] using zwZ
    · intro a ha hc; simpa [heff,Yg,zO,zh] using EndpointRank.cutoff (by decide) zsa znn ha hc
  · have heff:Y7 60 = 16:=by decide
    refine ⟨?_,?_,by norm_num [Yh,Yg,Y6]⟩
    · simpa [heff,Yh] using zw0
    · intro a ha hc; simpa [heff,Yg,zO,zh] using EndpointRank.cutoff (by decide) zsb zno ha hc
  · have heff:Y7 61 = 61:=by decide
    refine ⟨?_,?_,by norm_num [Yh,Yg,Y6]⟩
    · simpa [heff,Yh] using zw1
    · intro a ha hc; simpa [heff,Yg,zO,zh] using EndpointRank.cutoff (by decide) zsc znp ha hc
  · have heff:Y7 63 = 36:=by decide
    refine ⟨?_,?_,by norm_num [Yh,Yg,Y6]⟩
    · simpa [heff,Yh] using zw2
    · intro a ha hc; simpa [heff,Yg,zO,zh] using EndpointRank.cutoff (by decide) zsd znq ha hc
  · have heff:Y7 64 = 32:=by decide
    refine ⟨?_,?_,by norm_num [Yh,Yg,Y6]⟩
    · simpa [heff,Yh] using zw3
    · intro a ha hc; simpa [heff,Yg,zO,zh] using EndpointRank.cutoff (by decide) zse znr ha hc
  · have heff:Y7 65 = 48:=by decide
    refine ⟨?_,?_,by norm_num [Yh,Yg,Y6]⟩
    · simpa [heff,Yh] using zw4
    · intro a ha hc; simpa [heff,Yg,zO,zh] using EndpointRank.cutoff (by decide) zsf zns ha hc
  · have heff:Y7 67 = 67:=by decide
    refine ⟨?_,?_,by norm_num [Yh,Yg,Y6]⟩
    · simpa [heff,Yh] using zw5
    · intro a ha hc; simpa [heff,Yg,zO,zh] using EndpointRank.cutoff (by decide) zsg znt ha hc
end ScanData
end

end B6f45

end
