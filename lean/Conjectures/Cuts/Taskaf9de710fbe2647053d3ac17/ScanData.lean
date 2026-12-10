import Conjectures.Cuts.Taskaf9de710fbe2647053d3ac17.Carried03

noncomputable section

namespace ScanData64
open B6f45.Density B6f45.EndpointRank B6f45.FastScan B6f45.LogShort B6f45.SharpLong B6f45.ScanData
def EffMod64 (q:ℕ):Prop :=
  q = 17 ∨ q = 19 ∨ q = 21 ∨ q = 23 ∨ q = 25 ∨ q = 27 ∨ q = 29 ∨ q = 31 ∨ q = 32 ∨ q = 33 ∨ q = 35 ∨ q = 36 ∨ q = 37 ∨ q = 39 ∨ q = 40 ∨ q = 41 ∨ q = 43 ∨ q = 44 ∨ q = 45 ∨ q = 47 ∨ q = 48 ∨ q = 49 ∨ q = 51 ∨ q = 52 ∨ q = 53 ∨ q = 55 ∨ q = 56 ∨ q = 57 ∨ q = 59 ∨ q = 60 ∨ q = 61 ∨ q = 63 ∨ q = 64 ∨ q = 65 ∨ q = 67 ∨ q = 68 ∨ q = 69 ∨ q = 71 ∨ q = 72 ∨ q = 73 ∨ q = 75 ∨ q = 76 ∨ q = 77 ∨ q = 79 ∨ q = 80 ∨ q = 81 ∨ q = 83 ∨ q = 84 ∨ q = 85 ∨ q = 87 ∨ q = 88 ∨ q = 89 ∨ q = 91 ∨ q = 92 ∨ q = 93 ∨ q = 95 ∨ q = 96 ∨ q = 97 ∨ q = 99 ∨ q = 100 ∨ q = 101 ∨ q = 103 ∨ q = 104 ∨ q = 105
noncomputable def Yh64 (q:ℕ):ℕ :=
  match q with
  | 68 => 87
  | 69 => 87
  | 71 => 220
  | 72 => 130
  | 73 => 191
  | 75 => 97
  | 76 => 95
  | 77 => 71
  | 79 => 198
  | 80 => 154
  | 81 => 155
  | 83 => 181
  | 84 => 86
  | 85 => 77
  | 87 => 84
  | 88 => 99
  | 89 => 176
  | 91 => 71
  | 92 => 86
  | 93 => 77
  | 95 => 72
  | 96 => 162
  | 97 => 183
  | 99 => 71
  | 100 => 135
  | 101 => 190
  | 103 => 186
  | 104 => 108
  | 105 => 67
  | _ => B6f45.ScanData.Yh q
noncomputable def Yg64 (q:ℕ):ℕ :=
  match q with
  | 68 => 13
  | 69 => 11
  | 71 => 19
  | 72 => 12
  | 73 => 11
  | 75 => 10
  | 76 => 17
  | 77 => 10
  | 79 => 12
  | 80 => 18
  | 81 => 10
  | 83 => 15
  | 84 => 21
  | 85 => 10
  | 87 => 9
  | 88 => 10
  | 89 => 13
  | 91 => 12
  | 92 => 11
  | 93 => 9
  | 95 => 10
  | 96 => 15
  | 97 => 16
  | 99 => 10
  | 100 => 11
  | 101 => 14
  | 103 => 16
  | 104 => 19
  | 105 => 11
  | _ => B6f45.ScanData.Yg q
noncomputable def Y6_64 (q:ℕ):ℕ :=
  match q with
  | 68 => 130
  | 69 => 128
  | 71 => 315
  | 72 => 187
  | 73 => 268
  | 75 => 141
  | 76 => 145
  | 77 => 106
  | 79 => 279
  | 80 => 226
  | 81 => 219
  | 83 => 259
  | 84 => 137
  | 85 => 114
  | 87 => 122
  | 88 => 144
  | 89 => 250
  | 91 => 108
  | 92 => 127
  | 93 => 113
  | 95 => 107
  | 96 => 233
  | 97 => 263
  | 99 => 106
  | 100 => 193
  | 101 => 270
  | 103 => 267
  | 104 => 165
  | 105 => 102
  | _ => B6f45.ScanData.Y6 q
noncomputable def er_f_68 := (B6f45.EndpointRank.step 68 31 11 (B6f45.EndpointRank.step 68 29 61 (B6f45.EndpointRank.step 68 23 3 (B6f45.EndpointRank.step 68 19 43 (B6f45.EndpointRank.step 68 13 21 (B6f45.EndpointRank.step 68 11 31 (B6f45.EndpointRank.step 68 7 39 (B6f45.EndpointRank.step 68 5 41 (B6f45.EndpointRank.step 68 3 23 (QZ 68))))))))))
theorem er_qx_68 : Qx 68 zh er_f_68 := by
  have r0 := B6f45.EndpointRank.initial (q:=68) (by decide)
  have r1 := B6f45.EndpointRank.extend (p:=3) (z:=23) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r0
  have r2 := B6f45.EndpointRank.extend (p:=5) (z:=41) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r1
  have r3 := B6f45.EndpointRank.extend (p:=7) (z:=39) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r2
  have r4 := B6f45.EndpointRank.extend (p:=11) (z:=31) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r3
  have r5 := B6f45.EndpointRank.extend (p:=13) (z:=21) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r4
  have r6 := B6f45.EndpointRank.extend (p:=19) (z:=43) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r5
  have r7 := B6f45.EndpointRank.extend (p:=23) (z:=3) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r6
  have r8 := B6f45.EndpointRank.extend (p:=29) (z:=61) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r7
  have r9 := B6f45.EndpointRank.extend (p:=31) (z:=11) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r8
  rw [show 68*3*5*7*11*13*19*23*29*31 = 2*zh by decide] at r9
  exact Ur (k:=2) (by decide) r9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem er_ok_68 : Q7 68 32 Q6 13 er_f_68 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem fs_ok_68 : Q0 68 5760 5543940 [(3,2),(5,2),(7,3),(11,6),(13,9)] = true := by decide +kernel
theorem fs_qr_68 : Qr 68 zh ((zO:ℝ)/((zh:ℝ)*32)) 87 := by
  have h0 := B6f45.FastScan.sound (q:=68) (T:=5760) (E:=5543940) (psInv:=[(3,2),(5,2),(7,3),(11,6),(13,9)]) (by decide) (by decide) (by decide) (by decide) (by decide) fs_ok_68
  have h1 := B6f45.Density.lift (p:=19) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := B6f45.Density.lift (p:=23) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := B6f45.Density.lift (p:=29) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := B6f45.Density.lift (p:=31) (by decide) (by decide) (by decide) (by decide +kernel) h3
  rw [show (68*([(3,2),(5,2),(7,3),(11,6),(13,9)].map Prod.fst).prod)*19*23*29*31 = 2*zh by decide] at h4
  have hf := Uc (k:=2) (by decide) h4
  intro a ha hc t ht
  have h := hf a ha hc t ht
  norm_num [zO,zh] at h ⊢
  linarith only [h]
noncomputable def er_f_69 := (B6f45.EndpointRank.step 69 31 49 (B6f45.EndpointRank.step 69 29 50 (B6f45.EndpointRank.step 69 19 40 (B6f45.EndpointRank.step 69 17 65 (B6f45.EndpointRank.step 69 13 16 (B6f45.EndpointRank.step 69 11 44 (B6f45.EndpointRank.step 69 7 10 (B6f45.EndpointRank.step 69 5 14 (B6f45.EndpointRank.step 69 2 35 (QZ 69))))))))))
theorem er_qx_69 : Qx 69 zh er_f_69 := by
  have r0 := B6f45.EndpointRank.initial (q:=69) (by decide)
  have r1 := B6f45.EndpointRank.extend (p:=2) (z:=35) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r0
  have r2 := B6f45.EndpointRank.extend (p:=5) (z:=14) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r1
  have r3 := B6f45.EndpointRank.extend (p:=7) (z:=10) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r2
  have r4 := B6f45.EndpointRank.extend (p:=11) (z:=44) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r3
  have r5 := B6f45.EndpointRank.extend (p:=13) (z:=16) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r4
  have r6 := B6f45.EndpointRank.extend (p:=17) (z:=65) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r5
  have r7 := B6f45.EndpointRank.extend (p:=19) (z:=40) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r6
  have r8 := B6f45.EndpointRank.extend (p:=29) (z:=50) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r7
  have r9 := B6f45.EndpointRank.extend (p:=31) (z:=49) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r8
  rw [show 69*2*5*7*11*13*17*19*29*31 = zh by decide] at r9
  exact r9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem er_ok_69 : Q7 69 44 Q6 11 er_f_69 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem fs_ok_69 : Q0 69 2880 3752010 [(2,1),(5,4),(7,6),(11,4),(13,10)] = true := by decide +kernel
theorem fs_qr_69 : Qr 69 zh ((zO:ℝ)/((zh:ℝ)*44)) 87 := by
  have h0 := B6f45.FastScan.sound (q:=69) (T:=2880) (E:=3752010) (psInv:=[(2,1),(5,4),(7,6),(11,4),(13,10)]) (by decide) (by decide) (by decide) (by decide) (by decide) fs_ok_69
  have h1 := B6f45.Density.lift (p:=17) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := B6f45.Density.lift (p:=19) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := B6f45.Density.lift (p:=29) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := B6f45.Density.lift (p:=31) (by decide) (by decide) (by decide) (by decide +kernel) h3
  rw [show (69*([(2,1),(5,4),(7,6),(11,4),(13,10)].map Prod.fst).prod)*17*19*29*31 = zh by decide] at h4
  have hf := h4
  intro a ha hc t ht
  have h := hf a ha hc t ht
  norm_num [zO,zh] at h ⊢
  linarith only [h]
noncomputable def er_f_71 := (B6f45.EndpointRank.step 71 31 55 (B6f45.EndpointRank.step 71 29 49 (B6f45.EndpointRank.step 71 23 34 (B6f45.EndpointRank.step 71 19 15 (B6f45.EndpointRank.step 71 17 46 (B6f45.EndpointRank.step 71 13 11 (B6f45.EndpointRank.step 71 11 13 (B6f45.EndpointRank.step 71 7 61 (B6f45.EndpointRank.step 71 5 57 (B6f45.EndpointRank.step 71 3 24 (B6f45.EndpointRank.step 71 2 36 (QZ 71))))))))))))
theorem er_qx_71 : Qx 71 zh er_f_71 := by
  have r0 := B6f45.EndpointRank.initial (q:=71) (by decide)
  have r1 := B6f45.EndpointRank.extend (p:=2) (z:=36) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r0
  have r2 := B6f45.EndpointRank.extend (p:=3) (z:=24) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r1
  have r3 := B6f45.EndpointRank.extend (p:=5) (z:=57) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r2
  have r4 := B6f45.EndpointRank.extend (p:=7) (z:=61) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r3
  have r5 := B6f45.EndpointRank.extend (p:=11) (z:=13) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r4
  have r6 := B6f45.EndpointRank.extend (p:=13) (z:=11) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r5
  have r7 := B6f45.EndpointRank.extend (p:=17) (z:=46) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r6
  have r8 := B6f45.EndpointRank.extend (p:=19) (z:=15) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r7
  have r9 := B6f45.EndpointRank.extend (p:=23) (z:=34) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r8
  have r10 := B6f45.EndpointRank.extend (p:=29) (z:=49) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r9
  have r11 := B6f45.EndpointRank.extend (p:=31) (z:=55) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r10
  rw [show 71*2*3*5*7*11*13*17*19*23*29*31 = 71*zh by decide] at r11
  exact FW r11
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem er_ok_71 : Q7 71 71 Q6 19 er_f_71 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem fs_ok_71 : Q0 71 5760 14620680 [(2,1),(3,2),(5,1),(7,1),(11,9),(13,11)] = true := by decide +kernel
theorem fs_qr_71 : Qr 71 zh ((zO:ℝ)/((zh:ℝ)*71)) 220 := by
  have h0 := B6f45.FastScan.sound (q:=71) (T:=5760) (E:=14620680) (psInv:=[(2,1),(3,2),(5,1),(7,1),(11,9),(13,11)]) (by decide) (by decide) (by decide) (by decide) (by decide) fs_ok_71
  have h1 := B6f45.Density.lift (p:=17) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := B6f45.Density.lift (p:=19) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := B6f45.Density.lift (p:=23) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := B6f45.Density.lift (p:=29) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5 := B6f45.Density.lift (p:=31) (by decide) (by decide) (by decide) (by decide +kernel) h4
  rw [show (71*([(2,1),(3,2),(5,1),(7,1),(11,9),(13,11)].map Prod.fst).prod)*17*19*23*29*31 = 71*zh by decide] at h5
  have hf := FE h5
  intro a ha hc t ht
  have h := hf a ha hc t ht
  norm_num [zO,zh] at h ⊢
  linarith only [h]
noncomputable def er_f_72 := (B6f45.EndpointRank.step 72 31 7 (B6f45.EndpointRank.step 72 29 5 (B6f45.EndpointRank.step 72 23 47 (B6f45.EndpointRank.step 72 19 19 (B6f45.EndpointRank.step 72 17 17 (B6f45.EndpointRank.step 72 13 61 (B6f45.EndpointRank.step 72 11 59 (B6f45.EndpointRank.step 72 7 31 (B6f45.EndpointRank.step 72 5 29 (QZ 72))))))))))
theorem er_qx_72 : Qx 72 zh er_f_72 := by
  have r0 := B6f45.EndpointRank.initial (q:=72) (by decide)
  have r1 := B6f45.EndpointRank.extend (p:=5) (z:=29) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r0
  have r2 := B6f45.EndpointRank.extend (p:=7) (z:=31) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r1
  have r3 := B6f45.EndpointRank.extend (p:=11) (z:=59) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r2
  have r4 := B6f45.EndpointRank.extend (p:=13) (z:=61) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r3
  have r5 := B6f45.EndpointRank.extend (p:=17) (z:=17) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r4
  have r6 := B6f45.EndpointRank.extend (p:=19) (z:=19) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r5
  have r7 := B6f45.EndpointRank.extend (p:=23) (z:=47) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r6
  have r8 := B6f45.EndpointRank.extend (p:=29) (z:=5) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r7
  have r9 := B6f45.EndpointRank.extend (p:=31) (z:=7) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r8
  rw [show 72*5*7*11*13*17*19*23*29*31 = 12*zh by decide] at r9
  exact Ur (k:=12) (by decide) r9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem er_ok_72 : Q7 72 24 Q6 12 er_f_72 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem fs_ok_72 : Q0 72 2880 1456200 [(5,3),(7,4),(11,2),(13,2)] = true := by decide +kernel
theorem fs_qr_72 : Qr 72 zh ((zO:ℝ)/((zh:ℝ)*24)) 130 := by
  have h0 := B6f45.FastScan.sound (q:=72) (T:=2880) (E:=1456200) (psInv:=[(5,3),(7,4),(11,2),(13,2)]) (by decide) (by decide) (by decide) (by decide) (by decide) fs_ok_72
  have h1 := B6f45.Density.lift (p:=17) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := B6f45.Density.lift (p:=19) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := B6f45.Density.lift (p:=23) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := B6f45.Density.lift (p:=29) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5 := B6f45.Density.lift (p:=31) (by decide) (by decide) (by decide) (by decide +kernel) h4
  rw [show (72*([(5,3),(7,4),(11,2),(13,2)].map Prod.fst).prod)*17*19*23*29*31 = 12*zh by decide] at h5
  have hf := Uc (k:=12) (by decide) h5
  intro a ha hc t ht
  have h := hf a ha hc t ht
  norm_num [zO,zh] at h ⊢
  linarith only [h]
noncomputable def er_f_73 := (B6f45.EndpointRank.step 73 31 33 (B6f45.EndpointRank.step 73 29 68 (B6f45.EndpointRank.step 73 23 54 (B6f45.EndpointRank.step 73 19 50 (B6f45.EndpointRank.step 73 17 43 (B6f45.EndpointRank.step 73 13 45 (B6f45.EndpointRank.step 73 11 20 (B6f45.EndpointRank.step 73 7 21 (B6f45.EndpointRank.step 73 5 44 (B6f45.EndpointRank.step 73 3 49 (B6f45.EndpointRank.step 73 2 37 (QZ 73))))))))))))
theorem er_qx_73 : Qx 73 zh er_f_73 := by
  have r0 := B6f45.EndpointRank.initial (q:=73) (by decide)
  have r1 := B6f45.EndpointRank.extend (p:=2) (z:=37) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r0
  have r2 := B6f45.EndpointRank.extend (p:=3) (z:=49) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r1
  have r3 := B6f45.EndpointRank.extend (p:=5) (z:=44) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r2
  have r4 := B6f45.EndpointRank.extend (p:=7) (z:=21) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r3
  have r5 := B6f45.EndpointRank.extend (p:=11) (z:=20) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r4
  have r6 := B6f45.EndpointRank.extend (p:=13) (z:=45) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r5
  have r7 := B6f45.EndpointRank.extend (p:=17) (z:=43) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r6
  have r8 := B6f45.EndpointRank.extend (p:=19) (z:=50) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r7
  have r9 := B6f45.EndpointRank.extend (p:=23) (z:=54) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r8
  have r10 := B6f45.EndpointRank.extend (p:=29) (z:=68) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r9
  have r11 := B6f45.EndpointRank.extend (p:=31) (z:=33) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r10
  rw [show 73*2*3*5*7*11*13*17*19*23*29*31 = 73*zh by decide] at r11
  exact FW r11
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem er_ok_73 : Q7 73 73 Q6 11 er_f_73 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem fs_ok_73 : Q0 73 5760 13031940 [(2,1),(3,1),(5,2),(7,5),(11,8),(13,5)] = true := by decide +kernel
theorem fs_qr_73 : Qr 73 zh ((zO:ℝ)/((zh:ℝ)*73)) 191 := by
  have h0 := B6f45.FastScan.sound (q:=73) (T:=5760) (E:=13031940) (psInv:=[(2,1),(3,1),(5,2),(7,5),(11,8),(13,5)]) (by decide) (by decide) (by decide) (by decide) (by decide) fs_ok_73
  have h1 := B6f45.Density.lift (p:=17) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := B6f45.Density.lift (p:=19) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := B6f45.Density.lift (p:=23) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := B6f45.Density.lift (p:=29) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5 := B6f45.Density.lift (p:=31) (by decide) (by decide) (by decide) (by decide +kernel) h4
  rw [show (73*([(2,1),(3,1),(5,2),(7,5),(11,8),(13,5)].map Prod.fst).prod)*17*19*23*29*31 = 73*zh by decide] at h5
  have hf := FE h5
  intro a ha hc t ht
  have h := hf a ha hc t ht
  norm_num [zO,zh] at h ⊢
  linarith only [h]
noncomputable def er_f_75 := (B6f45.EndpointRank.step 75 31 46 (B6f45.EndpointRank.step 75 29 44 (B6f45.EndpointRank.step 75 23 62 (B6f45.EndpointRank.step 75 19 4 (B6f45.EndpointRank.step 75 17 53 (B6f45.EndpointRank.step 75 13 52 (B6f45.EndpointRank.step 75 11 41 (B6f45.EndpointRank.step 75 7 43 (B6f45.EndpointRank.step 75 2 38 (QZ 75))))))))))
theorem er_qx_75 : Qx 75 zh er_f_75 := by
  have r0 := B6f45.EndpointRank.initial (q:=75) (by decide)
  have r1 := B6f45.EndpointRank.extend (p:=2) (z:=38) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r0
  have r2 := B6f45.EndpointRank.extend (p:=7) (z:=43) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r1
  have r3 := B6f45.EndpointRank.extend (p:=11) (z:=41) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r2
  have r4 := B6f45.EndpointRank.extend (p:=13) (z:=52) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r3
  have r5 := B6f45.EndpointRank.extend (p:=17) (z:=53) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r4
  have r6 := B6f45.EndpointRank.extend (p:=19) (z:=4) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r5
  have r7 := B6f45.EndpointRank.extend (p:=23) (z:=62) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r6
  have r8 := B6f45.EndpointRank.extend (p:=29) (z:=44) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r7
  have r9 := B6f45.EndpointRank.extend (p:=31) (z:=46) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r8
  rw [show 75*2*7*11*13*17*19*23*29*31 = 5*zh by decide] at r9
  exact Ur (k:=5) (by decide) r9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem er_ok_75 : Q7 75 40 Q6 10 er_f_75 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem fs_ok_75 : Q0 75 11520 15356580 [(2,1),(7,3),(11,5),(13,4),(17,5)] = true := by decide +kernel
theorem fs_qr_75 : Qr 75 zh ((zO:ℝ)/((zh:ℝ)*40)) 97 := by
  have h0 := B6f45.FastScan.sound (q:=75) (T:=11520) (E:=15356580) (psInv:=[(2,1),(7,3),(11,5),(13,4),(17,5)]) (by decide) (by decide) (by decide) (by decide) (by decide) fs_ok_75
  have h1 := B6f45.Density.lift (p:=19) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := B6f45.Density.lift (p:=23) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := B6f45.Density.lift (p:=29) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := B6f45.Density.lift (p:=31) (by decide) (by decide) (by decide) (by decide +kernel) h3
  rw [show (75*([(2,1),(7,3),(11,5),(13,4),(17,5)].map Prod.fst).prod)*19*23*29*31 = 5*zh by decide] at h4
  have hf := Uc (k:=5) (by decide) h4
  intro a ha hc t ht
  have h := hf a ha hc t ht
  norm_num [zO,zh] at h ⊢
  linarith only [h]
noncomputable def er_f_76 := (B6f45.EndpointRank.step 76 31 27 (B6f45.EndpointRank.step 76 29 21 (B6f45.EndpointRank.step 76 23 43 (B6f45.EndpointRank.step 76 17 9 (B6f45.EndpointRank.step 76 13 41 (B6f45.EndpointRank.step 76 11 7 (B6f45.EndpointRank.step 76 7 11 (B6f45.EndpointRank.step 76 5 61 (B6f45.EndpointRank.step 76 3 51 (QZ 76))))))))))
theorem er_qx_76 : Qx 76 zh er_f_76 := by
  have r0 := B6f45.EndpointRank.initial (q:=76) (by decide)
  have r1 := B6f45.EndpointRank.extend (p:=3) (z:=51) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r0
  have r2 := B6f45.EndpointRank.extend (p:=5) (z:=61) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r1
  have r3 := B6f45.EndpointRank.extend (p:=7) (z:=11) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r2
  have r4 := B6f45.EndpointRank.extend (p:=11) (z:=7) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r3
  have r5 := B6f45.EndpointRank.extend (p:=13) (z:=41) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r4
  have r6 := B6f45.EndpointRank.extend (p:=17) (z:=9) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r5
  have r7 := B6f45.EndpointRank.extend (p:=23) (z:=43) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r6
  have r8 := B6f45.EndpointRank.extend (p:=29) (z:=21) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r7
  have r9 := B6f45.EndpointRank.extend (p:=31) (z:=27) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r8
  rw [show 76*3*5*7*11*13*17*23*29*31 = 2*zh by decide] at r9
  exact Ur (k:=2) (by decide) r9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem er_ok_76 : Q7 76 36 Q6 17 er_f_76 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem fs_ok_76 : Q0 76 5760 6750840 [(3,1),(5,1),(7,6),(11,10),(13,6)] = true := by decide +kernel
theorem fs_qr_76 : Qr 76 zh ((zO:ℝ)/((zh:ℝ)*36)) 95 := by
  have h0 := B6f45.FastScan.sound (q:=76) (T:=5760) (E:=6750840) (psInv:=[(3,1),(5,1),(7,6),(11,10),(13,6)]) (by decide) (by decide) (by decide) (by decide) (by decide) fs_ok_76
  have h1 := B6f45.Density.lift (p:=17) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := B6f45.Density.lift (p:=23) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := B6f45.Density.lift (p:=29) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := B6f45.Density.lift (p:=31) (by decide) (by decide) (by decide) (by decide +kernel) h3
  rw [show (76*([(3,1),(5,1),(7,6),(11,10),(13,6)].map Prod.fst).prod)*17*23*29*31 = 2*zh by decide] at h4
  have hf := Uc (k:=2) (by decide) h4
  intro a ha hc t ht
  have h := hf a ha hc t ht
  norm_num [zO,zh] at h ⊢
  linarith only [h]
noncomputable def er_f_77 := (B6f45.EndpointRank.step 77 31 5 (B6f45.EndpointRank.step 77 29 8 (B6f45.EndpointRank.step 77 23 67 (B6f45.EndpointRank.step 77 19 73 (B6f45.EndpointRank.step 77 17 68 (B6f45.EndpointRank.step 77 13 6 (B6f45.EndpointRank.step 77 5 31 (B6f45.EndpointRank.step 77 3 26 (B6f45.EndpointRank.step 77 2 39 (QZ 77))))))))))
theorem er_qx_77 : Qx 77 zh er_f_77 := by
  have r0 := B6f45.EndpointRank.initial (q:=77) (by decide)
  have r1 := B6f45.EndpointRank.extend (p:=2) (z:=39) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r0
  have r2 := B6f45.EndpointRank.extend (p:=3) (z:=26) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r1
  have r3 := B6f45.EndpointRank.extend (p:=5) (z:=31) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r2
  have r4 := B6f45.EndpointRank.extend (p:=13) (z:=6) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r3
  have r5 := B6f45.EndpointRank.extend (p:=17) (z:=68) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r4
  have r6 := B6f45.EndpointRank.extend (p:=19) (z:=73) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r5
  have r7 := B6f45.EndpointRank.extend (p:=23) (z:=67) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r6
  have r8 := B6f45.EndpointRank.extend (p:=29) (z:=8) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r7
  have r9 := B6f45.EndpointRank.extend (p:=31) (z:=5) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r8
  rw [show 77*2*3*5*13*17*19*23*29*31 = zh by decide] at r9
  exact r9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem er_ok_77 : Q7 77 60 Q6 10 er_f_77 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem fs_ok_77 : Q0 77 1536 2234952 [(2,1),(3,2),(5,3),(13,12),(17,2)] = true := by decide +kernel
theorem fs_qr_77 : Qr 77 zh ((zO:ℝ)/((zh:ℝ)*60)) 71 := by
  have h0 := B6f45.FastScan.sound (q:=77) (T:=1536) (E:=2234952) (psInv:=[(2,1),(3,2),(5,3),(13,12),(17,2)]) (by decide) (by decide) (by decide) (by decide) (by decide) fs_ok_77
  have h1 := B6f45.Density.lift (p:=19) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := B6f45.Density.lift (p:=23) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := B6f45.Density.lift (p:=29) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := B6f45.Density.lift (p:=31) (by decide) (by decide) (by decide) (by decide +kernel) h3
  rw [show (77*([(2,1),(3,2),(5,3),(13,12),(17,2)].map Prod.fst).prod)*19*23*29*31 = zh by decide] at h4
  have hf := h4
  intro a ha hc t ht
  have h := hf a ha hc t ht
  norm_num [zO,zh] at h ⊢
  linarith only [h]
noncomputable def er_f_79 := (B6f45.EndpointRank.step 79 31 51 (B6f45.EndpointRank.step 79 29 30 (B6f45.EndpointRank.step 79 23 55 (B6f45.EndpointRank.step 79 19 25 (B6f45.EndpointRank.step 79 17 14 (B6f45.EndpointRank.step 79 13 73 (B6f45.EndpointRank.step 79 11 36 (B6f45.EndpointRank.step 79 7 34 (B6f45.EndpointRank.step 79 5 16 (B6f45.EndpointRank.step 79 3 53 (B6f45.EndpointRank.step 79 2 40 (QZ 79))))))))))))
theorem er_qx_79 : Qx 79 zh er_f_79 := by
  have r0 := B6f45.EndpointRank.initial (q:=79) (by decide)
  have r1 := B6f45.EndpointRank.extend (p:=2) (z:=40) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r0
  have r2 := B6f45.EndpointRank.extend (p:=3) (z:=53) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r1
  have r3 := B6f45.EndpointRank.extend (p:=5) (z:=16) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r2
  have r4 := B6f45.EndpointRank.extend (p:=7) (z:=34) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r3
  have r5 := B6f45.EndpointRank.extend (p:=11) (z:=36) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r4
  have r6 := B6f45.EndpointRank.extend (p:=13) (z:=73) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r5
  have r7 := B6f45.EndpointRank.extend (p:=17) (z:=14) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r6
  have r8 := B6f45.EndpointRank.extend (p:=19) (z:=25) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r7
  have r9 := B6f45.EndpointRank.extend (p:=23) (z:=55) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r8
  have r10 := B6f45.EndpointRank.extend (p:=29) (z:=30) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r9
  have r11 := B6f45.EndpointRank.extend (p:=31) (z:=51) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r10
  rw [show 79*2*3*5*7*11*13*17*19*23*29*31 = 79*zh by decide] at r11
  exact FW r11
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem er_ok_79 : Q7 79 79 Q6 12 er_f_79 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem fs_ok_79 : Q0 79 5760 14662110 [(2,1),(3,1),(5,4),(7,4),(11,6),(13,1)] = true := by decide +kernel
theorem fs_qr_79 : Qr 79 zh ((zO:ℝ)/((zh:ℝ)*79)) 198 := by
  have h0 := B6f45.FastScan.sound (q:=79) (T:=5760) (E:=14662110) (psInv:=[(2,1),(3,1),(5,4),(7,4),(11,6),(13,1)]) (by decide) (by decide) (by decide) (by decide) (by decide) fs_ok_79
  have h1 := B6f45.Density.lift (p:=17) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := B6f45.Density.lift (p:=19) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := B6f45.Density.lift (p:=23) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := B6f45.Density.lift (p:=29) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5 := B6f45.Density.lift (p:=31) (by decide) (by decide) (by decide) (by decide +kernel) h4
  rw [show (79*([(2,1),(3,1),(5,4),(7,4),(11,6),(13,1)].map Prod.fst).prod)*17*19*23*29*31 = 79*zh by decide] at h5
  have hf := FE h5
  intro a ha hc t ht
  have h := hf a ha hc t ht
  norm_num [zO,zh] at h ⊢
  linarith only [h]
noncomputable def er_f_80 := (B6f45.EndpointRank.step 80 31 31 (B6f45.EndpointRank.step 80 29 69 (B6f45.EndpointRank.step 80 23 7 (B6f45.EndpointRank.step 80 19 59 (B6f45.EndpointRank.step 80 17 33 (B6f45.EndpointRank.step 80 13 37 (B6f45.EndpointRank.step 80 11 51 (B6f45.EndpointRank.step 80 7 23 (B6f45.EndpointRank.step 80 3 27 (QZ 80))))))))))
theorem er_qx_80 : Qx 80 zh er_f_80 := by
  have r0 := B6f45.EndpointRank.initial (q:=80) (by decide)
  have r1 := B6f45.EndpointRank.extend (p:=3) (z:=27) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r0
  have r2 := B6f45.EndpointRank.extend (p:=7) (z:=23) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r1
  have r3 := B6f45.EndpointRank.extend (p:=11) (z:=51) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r2
  have r4 := B6f45.EndpointRank.extend (p:=13) (z:=37) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r3
  have r5 := B6f45.EndpointRank.extend (p:=17) (z:=33) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r4
  have r6 := B6f45.EndpointRank.extend (p:=19) (z:=59) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r5
  have r7 := B6f45.EndpointRank.extend (p:=23) (z:=7) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r6
  have r8 := B6f45.EndpointRank.extend (p:=29) (z:=69) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r7
  have r9 := B6f45.EndpointRank.extend (p:=31) (z:=31) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r8
  rw [show 80*3*7*11*13*17*19*23*29*31 = 8*zh by decide] at r9
  exact Ur (k:=8) (by decide) r9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem er_ok_80 : Q7 80 32 Q6 18 er_f_80 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem fs_ok_80 : Q0 80 1440 1156080 [(3,2),(7,5),(11,4),(13,7)] = true := by decide +kernel
theorem fs_qr_80 : Qr 80 zh ((zO:ℝ)/((zh:ℝ)*32)) 154 := by
  have h0 := B6f45.FastScan.sound (q:=80) (T:=1440) (E:=1156080) (psInv:=[(3,2),(7,5),(11,4),(13,7)]) (by decide) (by decide) (by decide) (by decide) (by decide) fs_ok_80
  have h1 := B6f45.Density.lift (p:=17) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := B6f45.Density.lift (p:=19) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := B6f45.Density.lift (p:=23) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := B6f45.Density.lift (p:=29) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5 := B6f45.Density.lift (p:=31) (by decide) (by decide) (by decide) (by decide +kernel) h4
  rw [show (80*([(3,2),(7,5),(11,4),(13,7)].map Prod.fst).prod)*17*19*23*29*31 = 8*zh by decide] at h5
  have hf := Uc (k:=8) (by decide) h5
  intro a ha hc t ht
  have h := hf a ha hc t ht
  norm_num [zO,zh] at h ⊢
  linarith only [h]
noncomputable def er_f_81 := (B6f45.EndpointRank.step 81 31 34 (B6f45.EndpointRank.step 81 29 14 (B6f45.EndpointRank.step 81 23 74 (B6f45.EndpointRank.step 81 19 64 (B6f45.EndpointRank.step 81 17 62 (B6f45.EndpointRank.step 81 13 25 (B6f45.EndpointRank.step 81 11 59 (B6f45.EndpointRank.step 81 7 58 (B6f45.EndpointRank.step 81 5 65 (B6f45.EndpointRank.step 81 2 41 (QZ 81)))))))))))
theorem er_qx_81 : Qx 81 zh er_f_81 := by
  have r0 := B6f45.EndpointRank.initial (q:=81) (by decide)
  have r1 := B6f45.EndpointRank.extend (p:=2) (z:=41) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r0
  have r2 := B6f45.EndpointRank.extend (p:=5) (z:=65) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r1
  have r3 := B6f45.EndpointRank.extend (p:=7) (z:=58) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r2
  have r4 := B6f45.EndpointRank.extend (p:=11) (z:=59) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r3
  have r5 := B6f45.EndpointRank.extend (p:=13) (z:=25) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r4
  have r6 := B6f45.EndpointRank.extend (p:=17) (z:=62) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r5
  have r7 := B6f45.EndpointRank.extend (p:=19) (z:=64) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r6
  have r8 := B6f45.EndpointRank.extend (p:=23) (z:=74) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r7
  have r9 := B6f45.EndpointRank.extend (p:=29) (z:=14) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r8
  have r10 := B6f45.EndpointRank.extend (p:=31) (z:=34) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r9
  rw [show 81*2*5*7*11*13*17*19*23*29*31 = 27*zh by decide] at r10
  exact Ur (k:=27) (by decide) r10
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem er_ok_81 : Q7 81 54 Q6 10 er_f_81 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem fs_ok_81 : Q0 81 2880 3907080 [(2,1),(5,1),(7,2),(11,3),(13,9)] = true := by decide +kernel
theorem fs_qr_81 : Qr 81 zh ((zO:ℝ)/((zh:ℝ)*54)) 155 := by
  have h0 := B6f45.FastScan.sound (q:=81) (T:=2880) (E:=3907080) (psInv:=[(2,1),(5,1),(7,2),(11,3),(13,9)]) (by decide) (by decide) (by decide) (by decide) (by decide) fs_ok_81
  have h1 := B6f45.Density.lift (p:=17) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := B6f45.Density.lift (p:=19) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := B6f45.Density.lift (p:=23) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := B6f45.Density.lift (p:=29) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5 := B6f45.Density.lift (p:=31) (by decide) (by decide) (by decide) (by decide +kernel) h4
  rw [show (81*([(2,1),(5,1),(7,2),(11,3),(13,9)].map Prod.fst).prod)*17*19*23*29*31 = 27*zh by decide] at h5
  have hf := Uc (k:=27) (by decide) h5
  intro a ha hc t ht
  have h := hf a ha hc t ht
  norm_num [zO,zh] at h ⊢
  linarith only [h]
noncomputable def er_f_83 := (B6f45.EndpointRank.step 83 31 75 (B6f45.EndpointRank.step 83 29 63 (B6f45.EndpointRank.step 83 23 65 (B6f45.EndpointRank.step 83 19 35 (B6f45.EndpointRank.step 83 17 44 (B6f45.EndpointRank.step 83 13 32 (B6f45.EndpointRank.step 83 11 68 (B6f45.EndpointRank.step 83 7 12 (B6f45.EndpointRank.step 83 5 50 (B6f45.EndpointRank.step 83 3 28 (B6f45.EndpointRank.step 83 2 42 (QZ 83))))))))))))
theorem er_qx_83 : Qx 83 zh er_f_83 := by
  have r0 := B6f45.EndpointRank.initial (q:=83) (by decide)
  have r1 := B6f45.EndpointRank.extend (p:=2) (z:=42) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r0
  have r2 := B6f45.EndpointRank.extend (p:=3) (z:=28) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r1
  have r3 := B6f45.EndpointRank.extend (p:=5) (z:=50) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r2
  have r4 := B6f45.EndpointRank.extend (p:=7) (z:=12) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r3
  have r5 := B6f45.EndpointRank.extend (p:=11) (z:=68) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r4
  have r6 := B6f45.EndpointRank.extend (p:=13) (z:=32) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r5
  have r7 := B6f45.EndpointRank.extend (p:=17) (z:=44) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r6
  have r8 := B6f45.EndpointRank.extend (p:=19) (z:=35) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r7
  have r9 := B6f45.EndpointRank.extend (p:=23) (z:=65) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r8
  have r10 := B6f45.EndpointRank.extend (p:=29) (z:=63) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r9
  have r11 := B6f45.EndpointRank.extend (p:=31) (z:=75) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r10
  rw [show 83*2*3*5*7*11*13*17*19*23*29*31 = 83*zh by decide] at r11
  exact FW r11
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem er_ok_83 : Q7 83 83 Q6 15 er_f_83 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem fs_ok_83 : Q0 83 5760 14097240 [(2,1),(3,2),(5,2),(7,6),(11,2),(13,8)] = true := by decide +kernel
theorem fs_qr_83 : Qr 83 zh ((zO:ℝ)/((zh:ℝ)*83)) 181 := by
  have h0 := B6f45.FastScan.sound (q:=83) (T:=5760) (E:=14097240) (psInv:=[(2,1),(3,2),(5,2),(7,6),(11,2),(13,8)]) (by decide) (by decide) (by decide) (by decide) (by decide) fs_ok_83
  have h1 := B6f45.Density.lift (p:=17) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := B6f45.Density.lift (p:=19) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := B6f45.Density.lift (p:=23) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := B6f45.Density.lift (p:=29) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5 := B6f45.Density.lift (p:=31) (by decide) (by decide) (by decide) (by decide +kernel) h4
  rw [show (83*([(2,1),(3,2),(5,2),(7,6),(11,2),(13,8)].map Prod.fst).prod)*17*19*23*29*31 = 83*zh by decide] at h5
  have hf := FE h5
  intro a ha hc t ht
  have h := hf a ha hc t ht
  norm_num [zO,zh] at h ⊢
  linarith only [h]
noncomputable def er_f_84 := (B6f45.EndpointRank.step 84 31 19 (B6f45.EndpointRank.step 84 29 29 (B6f45.EndpointRank.step 84 23 11 (B6f45.EndpointRank.step 84 19 31 (B6f45.EndpointRank.step 84 17 5 (B6f45.EndpointRank.step 84 13 13 (B6f45.EndpointRank.step 84 11 23 (B6f45.EndpointRank.step 84 5 17 (QZ 84)))))))))
theorem er_qx_84 : Qx 84 zh er_f_84 := by
  have r0 := B6f45.EndpointRank.initial (q:=84) (by decide)
  have r1 := B6f45.EndpointRank.extend (p:=5) (z:=17) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r0
  have r2 := B6f45.EndpointRank.extend (p:=11) (z:=23) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r1
  have r3 := B6f45.EndpointRank.extend (p:=13) (z:=13) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r2
  have r4 := B6f45.EndpointRank.extend (p:=17) (z:=5) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r3
  have r5 := B6f45.EndpointRank.extend (p:=19) (z:=31) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r4
  have r6 := B6f45.EndpointRank.extend (p:=23) (z:=11) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r5
  have r7 := B6f45.EndpointRank.extend (p:=29) (z:=29) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r6
  have r8 := B6f45.EndpointRank.extend (p:=31) (z:=19) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r7
  rw [show 84*5*11*13*17*19*23*29*31 = 2*zh by decide] at r8
  exact Ur (k:=2) (by decide) r8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem er_ok_84 : Q7 84 24 Q6 21 er_f_84 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem fs_ok_84 : Q0 84 7680 5459460 [(5,4),(11,8),(13,11),(17,16)] = true := by decide +kernel
theorem fs_qr_84 : Qr 84 zh ((zO:ℝ)/((zh:ℝ)*24)) 86 := by
  have h0 := B6f45.FastScan.sound (q:=84) (T:=7680) (E:=5459460) (psInv:=[(5,4),(11,8),(13,11),(17,16)]) (by decide) (by decide) (by decide) (by decide) (by decide) fs_ok_84
  have h1 := B6f45.Density.lift (p:=19) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := B6f45.Density.lift (p:=23) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := B6f45.Density.lift (p:=29) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := B6f45.Density.lift (p:=31) (by decide) (by decide) (by decide) (by decide +kernel) h3
  rw [show (84*([(5,4),(11,8),(13,11),(17,16)].map Prod.fst).prod)*19*23*29*31 = 2*zh by decide] at h4
  have hf := Uc (k:=2) (by decide) h4
  intro a ha hc t ht
  have h := hf a ha hc t ht
  norm_num [zO,zh] at h ⊢
  linarith only [h]
noncomputable def er_f_85 := (B6f45.EndpointRank.step 85 31 11 (B6f45.EndpointRank.step 85 29 44 (B6f45.EndpointRank.step 85 23 37 (B6f45.EndpointRank.step 85 19 9 (B6f45.EndpointRank.step 85 13 72 (B6f45.EndpointRank.step 85 11 31 (B6f45.EndpointRank.step 85 7 73 (B6f45.EndpointRank.step 85 3 57 (B6f45.EndpointRank.step 85 2 43 (QZ 85))))))))))
theorem er_qx_85 : Qx 85 zh er_f_85 := by
  have r0 := B6f45.EndpointRank.initial (q:=85) (by decide)
  have r1 := B6f45.EndpointRank.extend (p:=2) (z:=43) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r0
  have r2 := B6f45.EndpointRank.extend (p:=3) (z:=57) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r1
  have r3 := B6f45.EndpointRank.extend (p:=7) (z:=73) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r2
  have r4 := B6f45.EndpointRank.extend (p:=11) (z:=31) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r3
  have r5 := B6f45.EndpointRank.extend (p:=13) (z:=72) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r4
  have r6 := B6f45.EndpointRank.extend (p:=19) (z:=9) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r5
  have r7 := B6f45.EndpointRank.extend (p:=23) (z:=37) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r6
  have r8 := B6f45.EndpointRank.extend (p:=29) (z:=44) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r7
  have r9 := B6f45.EndpointRank.extend (p:=31) (z:=11) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r8
  rw [show 85*2*3*7*11*13*19*23*29*31 = zh by decide] at r9
  exact r9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem er_ok_85 : Q7 85 64 Q6 10 er_f_85 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem fs_ok_85 : Q0 85 1440 2426640 [(2,1),(3,1),(7,1),(11,7),(13,2)] = true := by decide +kernel
theorem fs_qr_85 : Qr 85 zh ((zO:ℝ)/((zh:ℝ)*64)) 77 := by
  have h0 := B6f45.FastScan.sound (q:=85) (T:=1440) (E:=2426640) (psInv:=[(2,1),(3,1),(7,1),(11,7),(13,2)]) (by decide) (by decide) (by decide) (by decide) (by decide) fs_ok_85
  have h1 := B6f45.Density.lift (p:=19) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := B6f45.Density.lift (p:=23) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := B6f45.Density.lift (p:=29) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := B6f45.Density.lift (p:=31) (by decide) (by decide) (by decide) (by decide +kernel) h3
  rw [show (85*([(2,1),(3,1),(7,1),(11,7),(13,2)].map Prod.fst).prod)*19*23*29*31 = zh by decide] at h4
  have hf := h4
  intro a ha hc t ht
  have h := hf a ha hc t ht
  norm_num [zO,zh] at h ⊢
  linarith only [h]
noncomputable def er_f_87 := (B6f45.EndpointRank.step 87 31 73 (B6f45.EndpointRank.step 87 23 53 (B6f45.EndpointRank.step 87 19 55 (B6f45.EndpointRank.step 87 17 41 (B6f45.EndpointRank.step 87 13 67 (B6f45.EndpointRank.step 87 11 8 (B6f45.EndpointRank.step 87 7 25 (B6f45.EndpointRank.step 87 5 35 (B6f45.EndpointRank.step 87 2 44 (QZ 87))))))))))
theorem er_qx_87 : Qx 87 zh er_f_87 := by
  have r0 := B6f45.EndpointRank.initial (q:=87) (by decide)
  have r1 := B6f45.EndpointRank.extend (p:=2) (z:=44) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r0
  have r2 := B6f45.EndpointRank.extend (p:=5) (z:=35) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r1
  have r3 := B6f45.EndpointRank.extend (p:=7) (z:=25) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r2
  have r4 := B6f45.EndpointRank.extend (p:=11) (z:=8) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r3
  have r5 := B6f45.EndpointRank.extend (p:=13) (z:=67) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r4
  have r6 := B6f45.EndpointRank.extend (p:=17) (z:=41) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r5
  have r7 := B6f45.EndpointRank.extend (p:=19) (z:=55) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r6
  have r8 := B6f45.EndpointRank.extend (p:=23) (z:=53) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r7
  have r9 := B6f45.EndpointRank.extend (p:=31) (z:=73) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r8
  rw [show 87*2*5*7*11*13*17*19*23*31 = zh by decide] at r9
  exact r9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem er_ok_87 : Q7 87 56 Q6 9 er_f_87 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem fs_ok_87 : Q0 87 2880 4570200 [(2,1),(5,3),(7,5),(11,10),(13,3)] = true := by decide +kernel
theorem fs_qr_87 : Qr 87 zh ((zO:ℝ)/((zh:ℝ)*56)) 84 := by
  have h0 := B6f45.FastScan.sound (q:=87) (T:=2880) (E:=4570200) (psInv:=[(2,1),(5,3),(7,5),(11,10),(13,3)]) (by decide) (by decide) (by decide) (by decide) (by decide) fs_ok_87
  have h1 := B6f45.Density.lift (p:=17) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := B6f45.Density.lift (p:=19) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := B6f45.Density.lift (p:=23) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := B6f45.Density.lift (p:=31) (by decide) (by decide) (by decide) (by decide +kernel) h3
  rw [show (87*([(2,1),(5,3),(7,5),(11,10),(13,3)].map Prod.fst).prod)*17*19*23*31 = zh by decide] at h4
  have hf := h4
  intro a ha hc t ht
  have h := hf a ha hc t ht
  norm_num [zO,zh] at h ⊢
  linarith only [h]
noncomputable def er_f_88 := (B6f45.EndpointRank.step 88 31 71 (B6f45.EndpointRank.step 88 29 85 (B6f45.EndpointRank.step 88 23 23 (B6f45.EndpointRank.step 88 19 51 (B6f45.EndpointRank.step 88 17 57 (B6f45.EndpointRank.step 88 13 61 (B6f45.EndpointRank.step 88 7 63 (B6f45.EndpointRank.step 88 5 53 (B6f45.EndpointRank.step 88 3 59 (QZ 88))))))))))
theorem er_qx_88 : Qx 88 zh er_f_88 := by
  have r0 := B6f45.EndpointRank.initial (q:=88) (by decide)
  have r1 := B6f45.EndpointRank.extend (p:=3) (z:=59) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r0
  have r2 := B6f45.EndpointRank.extend (p:=5) (z:=53) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r1
  have r3 := B6f45.EndpointRank.extend (p:=7) (z:=63) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r2
  have r4 := B6f45.EndpointRank.extend (p:=13) (z:=61) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r3
  have r5 := B6f45.EndpointRank.extend (p:=17) (z:=57) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r4
  have r6 := B6f45.EndpointRank.extend (p:=19) (z:=51) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r5
  have r7 := B6f45.EndpointRank.extend (p:=23) (z:=23) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r6
  have r8 := B6f45.EndpointRank.extend (p:=29) (z:=85) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r7
  have r9 := B6f45.EndpointRank.extend (p:=31) (z:=71) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r8
  rw [show 88*3*5*7*13*17*19*23*29*31 = 4*zh by decide] at r9
  exact Ur (k:=4) (by decide) r9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem er_ok_88 : Q7 88 40 Q6 10 er_f_88 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem fs_ok_88 : Q0 88 9216 12512688 [(3,1),(5,2),(7,2),(13,4),(17,6)] = true := by decide +kernel
theorem fs_qr_88 : Qr 88 zh ((zO:ℝ)/((zh:ℝ)*40)) 99 := by
  have h0 := B6f45.FastScan.sound (q:=88) (T:=9216) (E:=12512688) (psInv:=[(3,1),(5,2),(7,2),(13,4),(17,6)]) (by decide) (by decide) (by decide) (by decide) (by decide) fs_ok_88
  have h1 := B6f45.Density.lift (p:=19) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := B6f45.Density.lift (p:=23) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := B6f45.Density.lift (p:=29) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := B6f45.Density.lift (p:=31) (by decide) (by decide) (by decide) (by decide +kernel) h3
  rw [show (88*([(3,1),(5,2),(7,2),(13,4),(17,6)].map Prod.fst).prod)*19*23*29*31 = 4*zh by decide] at h4
  have hf := Uc (k:=4) (by decide) h4
  intro a ha hc t ht
  have h := hf a ha hc t ht
  norm_num [zO,zh] at h ⊢
  linarith only [h]
noncomputable def er_f_89 := (B6f45.EndpointRank.step 89 31 23 (B6f45.EndpointRank.step 89 29 43 (B6f45.EndpointRank.step 89 23 31 (B6f45.EndpointRank.step 89 19 75 (B6f45.EndpointRank.step 89 17 21 (B6f45.EndpointRank.step 89 13 48 (B6f45.EndpointRank.step 89 11 81 (B6f45.EndpointRank.step 89 7 51 (B6f45.EndpointRank.step 89 5 18 (B6f45.EndpointRank.step 89 3 30 (B6f45.EndpointRank.step 89 2 45 (QZ 89))))))))))))
theorem er_qx_89 : Qx 89 zh er_f_89 := by
  have r0 := B6f45.EndpointRank.initial (q:=89) (by decide)
  have r1 := B6f45.EndpointRank.extend (p:=2) (z:=45) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r0
  have r2 := B6f45.EndpointRank.extend (p:=3) (z:=30) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r1
  have r3 := B6f45.EndpointRank.extend (p:=5) (z:=18) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r2
  have r4 := B6f45.EndpointRank.extend (p:=7) (z:=51) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r3
  have r5 := B6f45.EndpointRank.extend (p:=11) (z:=81) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r4
  have r6 := B6f45.EndpointRank.extend (p:=13) (z:=48) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r5
  have r7 := B6f45.EndpointRank.extend (p:=17) (z:=21) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r6
  have r8 := B6f45.EndpointRank.extend (p:=19) (z:=75) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r7
  have r9 := B6f45.EndpointRank.extend (p:=23) (z:=31) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r8
  have r10 := B6f45.EndpointRank.extend (p:=29) (z:=43) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r9
  have r11 := B6f45.EndpointRank.extend (p:=31) (z:=23) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r10
  rw [show 89*2*3*5*7*11*13*17*19*23*29*31 = 89*zh by decide] at r11
  exact FW r11
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem er_ok_89 : Q7 89 89 Q6 13 er_f_89 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem fs_ok_89 : Q0 89 5760 14646330 [(2,1),(3,2),(5,4),(7,3),(11,1),(13,6)] = true := by decide +kernel
theorem fs_qr_89 : Qr 89 zh ((zO:ℝ)/((zh:ℝ)*89)) 176 := by
  have h0 := B6f45.FastScan.sound (q:=89) (T:=5760) (E:=14646330) (psInv:=[(2,1),(3,2),(5,4),(7,3),(11,1),(13,6)]) (by decide) (by decide) (by decide) (by decide) (by decide) fs_ok_89
  have h1 := B6f45.Density.lift (p:=17) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := B6f45.Density.lift (p:=19) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := B6f45.Density.lift (p:=23) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := B6f45.Density.lift (p:=29) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5 := B6f45.Density.lift (p:=31) (by decide) (by decide) (by decide) (by decide +kernel) h4
  rw [show (89*([(2,1),(3,2),(5,4),(7,3),(11,1),(13,6)].map Prod.fst).prod)*17*19*23*29*31 = 89*zh by decide] at h5
  have hf := FE h5
  intro a ha hc t ht
  have h := hf a ha hc t ht
  norm_num [zO,zh] at h ⊢
  linarith only [h]
noncomputable def er_f_91 := (B6f45.EndpointRank.step 91 31 47 (B6f45.EndpointRank.step 91 29 22 (B6f45.EndpointRank.step 91 23 4 (B6f45.EndpointRank.step 91 19 24 (B6f45.EndpointRank.step 91 17 75 (B6f45.EndpointRank.step 91 11 58 (B6f45.EndpointRank.step 91 5 73 (B6f45.EndpointRank.step 91 3 61 (B6f45.EndpointRank.step 91 2 46 (QZ 91))))))))))
theorem er_qx_91 : Qx 91 zh er_f_91 := by
  have r0 := B6f45.EndpointRank.initial (q:=91) (by decide)
  have r1 := B6f45.EndpointRank.extend (p:=2) (z:=46) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r0
  have r2 := B6f45.EndpointRank.extend (p:=3) (z:=61) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r1
  have r3 := B6f45.EndpointRank.extend (p:=5) (z:=73) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r2
  have r4 := B6f45.EndpointRank.extend (p:=11) (z:=58) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r3
  have r5 := B6f45.EndpointRank.extend (p:=17) (z:=75) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r4
  have r6 := B6f45.EndpointRank.extend (p:=19) (z:=24) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r5
  have r7 := B6f45.EndpointRank.extend (p:=23) (z:=4) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r6
  have r8 := B6f45.EndpointRank.extend (p:=29) (z:=22) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r7
  have r9 := B6f45.EndpointRank.extend (p:=31) (z:=47) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r8
  rw [show 91*2*3*5*11*17*19*23*29*31 = zh by decide] at r9
  exact r9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem er_ok_91 : Q7 91 72 Q6 12 er_f_91 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem fs_ok_91 : Q0 91 1280 2262950 [(2,1),(3,1),(5,1),(11,4),(17,3)] = true := by decide +kernel
theorem fs_qr_91 : Qr 91 zh ((zO:ℝ)/((zh:ℝ)*72)) 71 := by
  have h0 := B6f45.FastScan.sound (q:=91) (T:=1280) (E:=2262950) (psInv:=[(2,1),(3,1),(5,1),(11,4),(17,3)]) (by decide) (by decide) (by decide) (by decide) (by decide) fs_ok_91
  have h1 := B6f45.Density.lift (p:=19) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := B6f45.Density.lift (p:=23) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := B6f45.Density.lift (p:=29) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := B6f45.Density.lift (p:=31) (by decide) (by decide) (by decide) (by decide +kernel) h3
  rw [show (91*([(2,1),(3,1),(5,1),(11,4),(17,3)].map Prod.fst).prod)*19*23*29*31 = zh by decide] at h4
  have hf := h4
  intro a ha hc t ht
  have h := hf a ha hc t ht
  norm_num [zO,zh] at h ⊢
  linarith only [h]
noncomputable def er_f_92 := (B6f45.EndpointRank.step 92 31 3 (B6f45.EndpointRank.step 92 29 73 (B6f45.EndpointRank.step 92 19 63 (B6f45.EndpointRank.step 92 17 65 (B6f45.EndpointRank.step 92 13 85 (B6f45.EndpointRank.step 92 11 67 (B6f45.EndpointRank.step 92 7 79 (B6f45.EndpointRank.step 92 5 37 (B6f45.EndpointRank.step 92 3 31 (QZ 92))))))))))
theorem er_qx_92 : Qx 92 zh er_f_92 := by
  have r0 := B6f45.EndpointRank.initial (q:=92) (by decide)
  have r1 := B6f45.EndpointRank.extend (p:=3) (z:=31) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r0
  have r2 := B6f45.EndpointRank.extend (p:=5) (z:=37) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r1
  have r3 := B6f45.EndpointRank.extend (p:=7) (z:=79) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r2
  have r4 := B6f45.EndpointRank.extend (p:=11) (z:=67) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r3
  have r5 := B6f45.EndpointRank.extend (p:=13) (z:=85) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r4
  have r6 := B6f45.EndpointRank.extend (p:=17) (z:=65) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r5
  have r7 := B6f45.EndpointRank.extend (p:=19) (z:=63) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r6
  have r8 := B6f45.EndpointRank.extend (p:=29) (z:=73) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r7
  have r9 := B6f45.EndpointRank.extend (p:=31) (z:=3) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r8
  rw [show 92*3*5*7*11*13*17*19*29*31 = 2*zh by decide] at r9
  exact Ur (k:=2) (by decide) r9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem er_ok_92 : Q7 92 44 Q6 11 er_f_92 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem fs_ok_92 : Q0 92 5760 7422900 [(3,2),(5,3),(7,1),(11,3),(13,1)] = true := by decide +kernel
theorem fs_qr_92 : Qr 92 zh ((zO:ℝ)/((zh:ℝ)*44)) 86 := by
  have h0 := B6f45.FastScan.sound (q:=92) (T:=5760) (E:=7422900) (psInv:=[(3,2),(5,3),(7,1),(11,3),(13,1)]) (by decide) (by decide) (by decide) (by decide) (by decide) fs_ok_92
  have h1 := B6f45.Density.lift (p:=17) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := B6f45.Density.lift (p:=19) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := B6f45.Density.lift (p:=29) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := B6f45.Density.lift (p:=31) (by decide) (by decide) (by decide) (by decide +kernel) h3
  rw [show (92*([(3,2),(5,3),(7,1),(11,3),(13,1)].map Prod.fst).prod)*17*19*29*31 = 2*zh by decide] at h4
  have hf := Uc (k:=2) (by decide) h4
  intro a ha hc t ht
  have h := hf a ha hc t ht
  norm_num [zO,zh] at h ⊢
  linarith only [h]
noncomputable def er_f_93 := (B6f45.EndpointRank.step 93 29 77 (B6f45.EndpointRank.step 93 23 89 (B6f45.EndpointRank.step 93 19 49 (B6f45.EndpointRank.step 93 17 11 (B6f45.EndpointRank.step 93 13 43 (B6f45.EndpointRank.step 93 11 17 (B6f45.EndpointRank.step 93 7 40 (B6f45.EndpointRank.step 93 5 56 (B6f45.EndpointRank.step 93 2 47 (QZ 93))))))))))
theorem er_qx_93 : Qx 93 zh er_f_93 := by
  have r0 := B6f45.EndpointRank.initial (q:=93) (by decide)
  have r1 := B6f45.EndpointRank.extend (p:=2) (z:=47) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r0
  have r2 := B6f45.EndpointRank.extend (p:=5) (z:=56) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r1
  have r3 := B6f45.EndpointRank.extend (p:=7) (z:=40) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r2
  have r4 := B6f45.EndpointRank.extend (p:=11) (z:=17) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r3
  have r5 := B6f45.EndpointRank.extend (p:=13) (z:=43) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r4
  have r6 := B6f45.EndpointRank.extend (p:=17) (z:=11) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r5
  have r7 := B6f45.EndpointRank.extend (p:=19) (z:=49) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r6
  have r8 := B6f45.EndpointRank.extend (p:=23) (z:=89) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r7
  have r9 := B6f45.EndpointRank.extend (p:=29) (z:=77) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r8
  rw [show 93*2*5*7*11*13*17*19*23*29 = zh by decide] at r9
  exact r9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem er_ok_93 : Q7 93 60 Q6 9 er_f_93 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem fs_ok_93 : Q0 93 2880 4422510 [(2,1),(5,2),(7,4),(11,9),(13,7)] = true := by decide +kernel
theorem fs_qr_93 : Qr 93 zh ((zO:ℝ)/((zh:ℝ)*60)) 77 := by
  have h0 := B6f45.FastScan.sound (q:=93) (T:=2880) (E:=4422510) (psInv:=[(2,1),(5,2),(7,4),(11,9),(13,7)]) (by decide) (by decide) (by decide) (by decide) (by decide) fs_ok_93
  have h1 := B6f45.Density.lift (p:=17) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := B6f45.Density.lift (p:=19) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := B6f45.Density.lift (p:=23) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := B6f45.Density.lift (p:=29) (by decide) (by decide) (by decide) (by decide +kernel) h3
  rw [show (93*([(2,1),(5,2),(7,4),(11,9),(13,7)].map Prod.fst).prod)*17*19*23*29 = zh by decide] at h4
  have hf := h4
  intro a ha hc t ht
  have h := hf a ha hc t ht
  norm_num [zO,zh] at h ⊢
  linarith only [h]
noncomputable def er_f_95 := (B6f45.EndpointRank.step 95 31 46 (B6f45.EndpointRank.step 95 29 59 (B6f45.EndpointRank.step 95 23 62 (B6f45.EndpointRank.step 95 17 28 (B6f45.EndpointRank.step 95 13 22 (B6f45.EndpointRank.step 95 11 26 (B6f45.EndpointRank.step 95 7 68 (B6f45.EndpointRank.step 95 3 32 (B6f45.EndpointRank.step 95 2 48 (QZ 95))))))))))
theorem er_qx_95 : Qx 95 zh er_f_95 := by
  have r0 := B6f45.EndpointRank.initial (q:=95) (by decide)
  have r1 := B6f45.EndpointRank.extend (p:=2) (z:=48) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r0
  have r2 := B6f45.EndpointRank.extend (p:=3) (z:=32) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r1
  have r3 := B6f45.EndpointRank.extend (p:=7) (z:=68) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r2
  have r4 := B6f45.EndpointRank.extend (p:=11) (z:=26) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r3
  have r5 := B6f45.EndpointRank.extend (p:=13) (z:=22) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r4
  have r6 := B6f45.EndpointRank.extend (p:=17) (z:=28) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r5
  have r7 := B6f45.EndpointRank.extend (p:=23) (z:=62) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r6
  have r8 := B6f45.EndpointRank.extend (p:=29) (z:=59) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r7
  have r9 := B6f45.EndpointRank.extend (p:=31) (z:=46) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r8
  rw [show 95*2*3*7*11*13*17*23*29*31 = zh by decide] at r9
  exact r9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem er_ok_95 : Q7 95 72 Q6 10 er_f_95 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem fs_ok_95 : Q0 95 1440 2535480 [(2,1),(3,2),(7,2),(11,8),(13,10)] = true := by decide +kernel
theorem fs_qr_95 : Qr 95 zh ((zO:ℝ)/((zh:ℝ)*72)) 72 := by
  have h0 := B6f45.FastScan.sound (q:=95) (T:=1440) (E:=2535480) (psInv:=[(2,1),(3,2),(7,2),(11,8),(13,10)]) (by decide) (by decide) (by decide) (by decide) (by decide) fs_ok_95
  have h1 := B6f45.Density.lift (p:=17) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := B6f45.Density.lift (p:=23) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := B6f45.Density.lift (p:=29) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := B6f45.Density.lift (p:=31) (by decide) (by decide) (by decide) (by decide +kernel) h3
  rw [show (95*([(2,1),(3,2),(7,2),(11,8),(13,10)].map Prod.fst).prod)*17*23*29*31 = zh by decide] at h4
  have hf := h4
  intro a ha hc t ht
  have h := hf a ha hc t ht
  norm_num [zO,zh] at h ⊢
  linarith only [h]
noncomputable def er_f_96 := (B6f45.EndpointRank.step 96 31 31 (B6f45.EndpointRank.step 96 29 53 (B6f45.EndpointRank.step 96 23 71 (B6f45.EndpointRank.step 96 19 91 (B6f45.EndpointRank.step 96 17 17 (B6f45.EndpointRank.step 96 13 37 (B6f45.EndpointRank.step 96 11 35 (B6f45.EndpointRank.step 96 7 55 (B6f45.EndpointRank.step 96 5 77 (QZ 96))))))))))
theorem er_qx_96 : Qx 96 zh er_f_96 := by
  have r0 := B6f45.EndpointRank.initial (q:=96) (by decide)
  have r1 := B6f45.EndpointRank.extend (p:=5) (z:=77) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r0
  have r2 := B6f45.EndpointRank.extend (p:=7) (z:=55) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r1
  have r3 := B6f45.EndpointRank.extend (p:=11) (z:=35) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r2
  have r4 := B6f45.EndpointRank.extend (p:=13) (z:=37) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r3
  have r5 := B6f45.EndpointRank.extend (p:=17) (z:=17) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r4
  have r6 := B6f45.EndpointRank.extend (p:=19) (z:=91) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r5
  have r7 := B6f45.EndpointRank.extend (p:=23) (z:=71) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r6
  have r8 := B6f45.EndpointRank.extend (p:=29) (z:=53) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r7
  have r9 := B6f45.EndpointRank.extend (p:=31) (z:=31) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r8
  rw [show 96*5*7*11*13*17*19*23*29*31 = 16*zh by decide] at r9
  exact Ur (k:=16) (by decide) r9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem er_ok_96 : Q7 96 32 Q6 15 er_f_96 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem fs_ok_96 : Q0 96 2880 2422080 [(5,1),(7,3),(11,7),(13,8)] = true := by decide +kernel
theorem fs_qr_96 : Qr 96 zh ((zO:ℝ)/((zh:ℝ)*32)) 162 := by
  have h0 := B6f45.FastScan.sound (q:=96) (T:=2880) (E:=2422080) (psInv:=[(5,1),(7,3),(11,7),(13,8)]) (by decide) (by decide) (by decide) (by decide) (by decide) fs_ok_96
  have h1 := B6f45.Density.lift (p:=17) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := B6f45.Density.lift (p:=19) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := B6f45.Density.lift (p:=23) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := B6f45.Density.lift (p:=29) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5 := B6f45.Density.lift (p:=31) (by decide) (by decide) (by decide) (by decide +kernel) h4
  rw [show (96*([(5,1),(7,3),(11,7),(13,8)].map Prod.fst).prod)*17*19*23*29*31 = 16*zh by decide] at h5
  have hf := Uc (k:=16) (by decide) h5
  intro a ha hc t ht
  have h := hf a ha hc t ht
  norm_num [zO,zh] at h ⊢
  linarith only [h]
noncomputable def er_f_97 := (B6f45.EndpointRank.step 97 31 72 (B6f45.EndpointRank.step 97 29 87 (B6f45.EndpointRank.step 97 23 38 (B6f45.EndpointRank.step 97 19 46 (B6f45.EndpointRank.step 97 17 40 (B6f45.EndpointRank.step 97 13 15 (B6f45.EndpointRank.step 97 11 53 (B6f45.EndpointRank.step 97 7 14 (B6f45.EndpointRank.step 97 5 39 (B6f45.EndpointRank.step 97 3 65 (B6f45.EndpointRank.step 97 2 49 (QZ 97))))))))))))
theorem er_qx_97 : Qx 97 zh er_f_97 := by
  have r0 := B6f45.EndpointRank.initial (q:=97) (by decide)
  have r1 := B6f45.EndpointRank.extend (p:=2) (z:=49) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r0
  have r2 := B6f45.EndpointRank.extend (p:=3) (z:=65) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r1
  have r3 := B6f45.EndpointRank.extend (p:=5) (z:=39) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r2
  have r4 := B6f45.EndpointRank.extend (p:=7) (z:=14) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r3
  have r5 := B6f45.EndpointRank.extend (p:=11) (z:=53) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r4
  have r6 := B6f45.EndpointRank.extend (p:=13) (z:=15) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r5
  have r7 := B6f45.EndpointRank.extend (p:=17) (z:=40) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r6
  have r8 := B6f45.EndpointRank.extend (p:=19) (z:=46) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r7
  have r9 := B6f45.EndpointRank.extend (p:=23) (z:=38) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r8
  have r10 := B6f45.EndpointRank.extend (p:=29) (z:=87) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r9
  have r11 := B6f45.EndpointRank.extend (p:=31) (z:=72) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r10
  rw [show 97*2*3*5*7*11*13*17*19*23*29*31 = 97*zh by decide] at r11
  exact FW r11
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem er_ok_97 : Q7 97 97 Q6 16 er_f_97 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem fs_ok_97 : Q0 97 5760 16579650 [(2,1),(3,1),(5,3),(7,6),(11,5),(13,11)] = true := by decide +kernel
theorem fs_qr_97 : Qr 97 zh ((zO:ℝ)/((zh:ℝ)*97)) 183 := by
  have h0 := B6f45.FastScan.sound (q:=97) (T:=5760) (E:=16579650) (psInv:=[(2,1),(3,1),(5,3),(7,6),(11,5),(13,11)]) (by decide) (by decide) (by decide) (by decide) (by decide) fs_ok_97
  have h1 := B6f45.Density.lift (p:=17) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := B6f45.Density.lift (p:=19) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := B6f45.Density.lift (p:=23) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := B6f45.Density.lift (p:=29) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5 := B6f45.Density.lift (p:=31) (by decide) (by decide) (by decide) (by decide +kernel) h4
  rw [show (97*([(2,1),(3,1),(5,3),(7,6),(11,5),(13,11)].map Prod.fst).prod)*17*19*23*29*31 = 97*zh by decide] at h5
  have hf := FE h5
  intro a ha hc t ht
  have h := hf a ha hc t ht
  norm_num [zO,zh] at h ⊢
  linarith only [h]
noncomputable def er_f_99 := (B6f45.EndpointRank.step 99 31 16 (B6f45.EndpointRank.step 99 29 41 (B6f45.EndpointRank.step 99 23 56 (B6f45.EndpointRank.step 99 19 73 (B6f45.EndpointRank.step 99 17 35 (B6f45.EndpointRank.step 99 13 61 (B6f45.EndpointRank.step 99 7 85 (B6f45.EndpointRank.step 99 5 20 (B6f45.EndpointRank.step 99 2 50 (QZ 99))))))))))
theorem er_qx_99 : Qx 99 zh er_f_99 := by
  have r0 := B6f45.EndpointRank.initial (q:=99) (by decide)
  have r1 := B6f45.EndpointRank.extend (p:=2) (z:=50) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r0
  have r2 := B6f45.EndpointRank.extend (p:=5) (z:=20) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r1
  have r3 := B6f45.EndpointRank.extend (p:=7) (z:=85) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r2
  have r4 := B6f45.EndpointRank.extend (p:=13) (z:=61) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r3
  have r5 := B6f45.EndpointRank.extend (p:=17) (z:=35) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r4
  have r6 := B6f45.EndpointRank.extend (p:=19) (z:=73) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r5
  have r7 := B6f45.EndpointRank.extend (p:=23) (z:=56) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r6
  have r8 := B6f45.EndpointRank.extend (p:=29) (z:=41) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r7
  have r9 := B6f45.EndpointRank.extend (p:=31) (z:=16) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r8
  rw [show 99*2*5*7*13*17*19*23*29*31 = 3*zh by decide] at r9
  exact Ur (k:=3) (by decide) r9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem er_ok_99 : Q7 99 60 Q6 10 er_f_99 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem fs_ok_99 : Q0 99 4608 6769404 [(2,1),(5,4),(7,1),(13,5),(17,11)] = true := by decide +kernel
theorem fs_qr_99 : Qr 99 zh ((zO:ℝ)/((zh:ℝ)*60)) 71 := by
  have h0 := B6f45.FastScan.sound (q:=99) (T:=4608) (E:=6769404) (psInv:=[(2,1),(5,4),(7,1),(13,5),(17,11)]) (by decide) (by decide) (by decide) (by decide) (by decide) fs_ok_99
  have h1 := B6f45.Density.lift (p:=19) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := B6f45.Density.lift (p:=23) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := B6f45.Density.lift (p:=29) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := B6f45.Density.lift (p:=31) (by decide) (by decide) (by decide) (by decide +kernel) h3
  rw [show (99*([(2,1),(5,4),(7,1),(13,5),(17,11)].map Prod.fst).prod)*19*23*29*31 = 3*zh by decide] at h4
  have hf := Uc (k:=3) (by decide) h4
  intro a ha hc t ht
  have h := hf a ha hc t ht
  norm_num [zO,zh] at h ⊢
  linarith only [h]
noncomputable def er_f_100 := (B6f45.EndpointRank.step 100 31 71 (B6f45.EndpointRank.step 100 29 69 (B6f45.EndpointRank.step 100 23 87 (B6f45.EndpointRank.step 100 19 79 (B6f45.EndpointRank.step 100 17 53 (B6f45.EndpointRank.step 100 13 77 (B6f45.EndpointRank.step 100 11 91 (B6f45.EndpointRank.step 100 7 43 (B6f45.EndpointRank.step 100 3 67 (QZ 100))))))))))
theorem er_qx_100 : Qx 100 zh er_f_100 := by
  have r0 := B6f45.EndpointRank.initial (q:=100) (by decide)
  have r1 := B6f45.EndpointRank.extend (p:=3) (z:=67) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r0
  have r2 := B6f45.EndpointRank.extend (p:=7) (z:=43) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r1
  have r3 := B6f45.EndpointRank.extend (p:=11) (z:=91) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r2
  have r4 := B6f45.EndpointRank.extend (p:=13) (z:=77) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r3
  have r5 := B6f45.EndpointRank.extend (p:=17) (z:=53) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r4
  have r6 := B6f45.EndpointRank.extend (p:=19) (z:=79) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r5
  have r7 := B6f45.EndpointRank.extend (p:=23) (z:=87) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r6
  have r8 := B6f45.EndpointRank.extend (p:=29) (z:=69) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r7
  have r9 := B6f45.EndpointRank.extend (p:=31) (z:=71) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r8
  rw [show 100*3*7*11*13*17*19*23*29*31 = 10*zh by decide] at r9
  exact Ur (k:=10) (by decide) r9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem er_ok_100 : Q7 100 40 Q6 11 er_f_100 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem fs_ok_100 : Q0 100 1440 1264920 [(3,1),(7,4),(11,1),(13,3)] = true := by decide +kernel
theorem fs_qr_100 : Qr 100 zh ((zO:ℝ)/((zh:ℝ)*40)) 135 := by
  have h0 := B6f45.FastScan.sound (q:=100) (T:=1440) (E:=1264920) (psInv:=[(3,1),(7,4),(11,1),(13,3)]) (by decide) (by decide) (by decide) (by decide) (by decide) fs_ok_100
  have h1 := B6f45.Density.lift (p:=17) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := B6f45.Density.lift (p:=19) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := B6f45.Density.lift (p:=23) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := B6f45.Density.lift (p:=29) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5 := B6f45.Density.lift (p:=31) (by decide) (by decide) (by decide) (by decide +kernel) h4
  rw [show (100*([(3,1),(7,4),(11,1),(13,3)].map Prod.fst).prod)*17*19*23*29*31 = 10*zh by decide] at h5
  have hf := Uc (k:=10) (by decide) h5
  intro a ha hc t ht
  have h := hf a ha hc t ht
  norm_num [zO,zh] at h ⊢
  linarith only [h]
noncomputable def er_f_101 := (B6f45.EndpointRank.step 101 31 88 (B6f45.EndpointRank.step 101 29 7 (B6f45.EndpointRank.step 101 23 22 (B6f45.EndpointRank.step 101 19 16 (B6f45.EndpointRank.step 101 17 6 (B6f45.EndpointRank.step 101 13 70 (B6f45.EndpointRank.step 101 11 46 (B6f45.EndpointRank.step 101 7 29 (B6f45.EndpointRank.step 101 5 81 (B6f45.EndpointRank.step 101 3 34 (B6f45.EndpointRank.step 101 2 51 (QZ 101))))))))))))
theorem er_qx_101 : Qx 101 zh er_f_101 := by
  have r0 := B6f45.EndpointRank.initial (q:=101) (by decide)
  have r1 := B6f45.EndpointRank.extend (p:=2) (z:=51) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r0
  have r2 := B6f45.EndpointRank.extend (p:=3) (z:=34) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r1
  have r3 := B6f45.EndpointRank.extend (p:=5) (z:=81) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r2
  have r4 := B6f45.EndpointRank.extend (p:=7) (z:=29) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r3
  have r5 := B6f45.EndpointRank.extend (p:=11) (z:=46) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r4
  have r6 := B6f45.EndpointRank.extend (p:=13) (z:=70) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r5
  have r7 := B6f45.EndpointRank.extend (p:=17) (z:=6) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r6
  have r8 := B6f45.EndpointRank.extend (p:=19) (z:=16) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r7
  have r9 := B6f45.EndpointRank.extend (p:=23) (z:=22) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r8
  have r10 := B6f45.EndpointRank.extend (p:=29) (z:=7) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r9
  have r11 := B6f45.EndpointRank.extend (p:=31) (z:=88) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r10
  rw [show 101*2*3*5*7*11*13*17*19*23*29*31 = 101*zh by decide] at r11
  exact FW r11
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem er_ok_101 : Q7 101 101 Q6 14 er_f_101 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem fs_ok_101 : Q0 101 5760 17936700 [(2,1),(3,2),(5,1),(7,5),(11,6),(13,4)] = true := by decide +kernel
theorem fs_qr_101 : Qr 101 zh ((zO:ℝ)/((zh:ℝ)*101)) 190 := by
  have h0 := B6f45.FastScan.sound (q:=101) (T:=5760) (E:=17936700) (psInv:=[(2,1),(3,2),(5,1),(7,5),(11,6),(13,4)]) (by decide) (by decide) (by decide) (by decide) (by decide) fs_ok_101
  have h1 := B6f45.Density.lift (p:=17) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := B6f45.Density.lift (p:=19) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := B6f45.Density.lift (p:=23) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := B6f45.Density.lift (p:=29) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5 := B6f45.Density.lift (p:=31) (by decide) (by decide) (by decide) (by decide +kernel) h4
  rw [show (101*([(2,1),(3,2),(5,1),(7,5),(11,6),(13,4)].map Prod.fst).prod)*17*19*23*29*31 = 101*zh by decide] at h5
  have hf := FE h5
  intro a ha hc t ht
  have h := hf a ha hc t ht
  norm_num [zO,zh] at h ⊢
  linarith only [h]
noncomputable def er_f_103 := (B6f45.EndpointRank.step 103 31 10 (B6f45.EndpointRank.step 103 29 32 (B6f45.EndpointRank.step 103 23 9 (B6f45.EndpointRank.step 103 19 38 (B6f45.EndpointRank.step 103 17 97 (B6f45.EndpointRank.step 103 13 8 (B6f45.EndpointRank.step 103 11 75 (B6f45.EndpointRank.step 103 7 59 (B6f45.EndpointRank.step 103 5 62 (B6f45.EndpointRank.step 103 3 69 (B6f45.EndpointRank.step 103 2 52 (QZ 103))))))))))))
theorem er_qx_103 : Qx 103 zh er_f_103 := by
  have r0 := B6f45.EndpointRank.initial (q:=103) (by decide)
  have r1 := B6f45.EndpointRank.extend (p:=2) (z:=52) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r0
  have r2 := B6f45.EndpointRank.extend (p:=3) (z:=69) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r1
  have r3 := B6f45.EndpointRank.extend (p:=5) (z:=62) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r2
  have r4 := B6f45.EndpointRank.extend (p:=7) (z:=59) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r3
  have r5 := B6f45.EndpointRank.extend (p:=11) (z:=75) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r4
  have r6 := B6f45.EndpointRank.extend (p:=13) (z:=8) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r5
  have r7 := B6f45.EndpointRank.extend (p:=17) (z:=97) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r6
  have r8 := B6f45.EndpointRank.extend (p:=19) (z:=38) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r7
  have r9 := B6f45.EndpointRank.extend (p:=23) (z:=9) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r8
  have r10 := B6f45.EndpointRank.extend (p:=29) (z:=32) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r9
  have r11 := B6f45.EndpointRank.extend (p:=31) (z:=10) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r10
  rw [show 103*2*3*5*7*11*13*17*19*23*29*31 = 103*zh by decide] at r11
  exact FW r11
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem er_ok_103 : Q7 103 103 Q6 16 er_f_103 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem fs_ok_103 : Q0 103 5760 17909520 [(2,1),(3,1),(5,2),(7,3),(11,3),(13,12)] = true := by decide +kernel
theorem fs_qr_103 : Qr 103 zh ((zO:ℝ)/((zh:ℝ)*103)) 186 := by
  have h0 := B6f45.FastScan.sound (q:=103) (T:=5760) (E:=17909520) (psInv:=[(2,1),(3,1),(5,2),(7,3),(11,3),(13,12)]) (by decide) (by decide) (by decide) (by decide) (by decide) fs_ok_103
  have h1 := B6f45.Density.lift (p:=17) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := B6f45.Density.lift (p:=19) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := B6f45.Density.lift (p:=23) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := B6f45.Density.lift (p:=29) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5 := B6f45.Density.lift (p:=31) (by decide) (by decide) (by decide) (by decide +kernel) h4
  rw [show (103*([(2,1),(3,1),(5,2),(7,3),(11,3),(13,12)].map Prod.fst).prod)*17*19*23*29*31 = 103*zh by decide] at h5
  have hf := FE h5
  intro a ha hc t ht
  have h := hf a ha hc t ht
  norm_num [zO,zh] at h ⊢
  linarith only [h]
noncomputable def er_f_104 := (B6f45.EndpointRank.step 104 31 47 (B6f45.EndpointRank.step 104 29 61 (B6f45.EndpointRank.step 104 23 95 (B6f45.EndpointRank.step 104 19 11 (B6f45.EndpointRank.step 104 17 49 (B6f45.EndpointRank.step 104 11 19 (B6f45.EndpointRank.step 104 7 15 (B6f45.EndpointRank.step 104 5 21 (B6f45.EndpointRank.step 104 3 35 (QZ 104))))))))))
theorem er_qx_104 : Qx 104 zh er_f_104 := by
  have r0 := B6f45.EndpointRank.initial (q:=104) (by decide)
  have r1 := B6f45.EndpointRank.extend (p:=3) (z:=35) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r0
  have r2 := B6f45.EndpointRank.extend (p:=5) (z:=21) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r1
  have r3 := B6f45.EndpointRank.extend (p:=7) (z:=15) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r2
  have r4 := B6f45.EndpointRank.extend (p:=11) (z:=19) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r3
  have r5 := B6f45.EndpointRank.extend (p:=17) (z:=49) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r4
  have r6 := B6f45.EndpointRank.extend (p:=19) (z:=11) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r5
  have r7 := B6f45.EndpointRank.extend (p:=23) (z:=95) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r6
  have r8 := B6f45.EndpointRank.extend (p:=29) (z:=61) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r7
  have r9 := B6f45.EndpointRank.extend (p:=31) (z:=47) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r8
  rw [show 104*3*5*7*11*17*19*23*29*31 = 4*zh by decide] at r9
  exact Ur (k:=4) (by decide) r9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem er_ok_104 : Q7 104 48 Q6 19 er_f_104 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem fs_ok_104 : Q0 104 7680 13657200 [(3,2),(5,4),(7,6),(11,9),(17,9)] = true := by decide +kernel
theorem fs_qr_104 : Qr 104 zh ((zO:ℝ)/((zh:ℝ)*48)) 108 := by
  have h0 := B6f45.FastScan.sound (q:=104) (T:=7680) (E:=13657200) (psInv:=[(3,2),(5,4),(7,6),(11,9),(17,9)]) (by decide) (by decide) (by decide) (by decide) (by decide) fs_ok_104
  have h1 := B6f45.Density.lift (p:=19) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := B6f45.Density.lift (p:=23) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := B6f45.Density.lift (p:=29) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := B6f45.Density.lift (p:=31) (by decide) (by decide) (by decide) (by decide +kernel) h3
  rw [show (104*([(3,2),(5,4),(7,6),(11,9),(17,9)].map Prod.fst).prod)*19*23*29*31 = 4*zh by decide] at h4
  have hf := Uc (k:=4) (by decide) h4
  intro a ha hc t ht
  have h := hf a ha hc t ht
  norm_num [zO,zh] at h ⊢
  linarith only [h]
noncomputable def er_f_105 := (B6f45.EndpointRank.step 105 31 61 (B6f45.EndpointRank.step 105 29 29 (B6f45.EndpointRank.step 105 23 32 (B6f45.EndpointRank.step 105 19 94 (B6f45.EndpointRank.step 105 17 68 (B6f45.EndpointRank.step 105 13 97 (B6f45.EndpointRank.step 105 11 86 (B6f45.EndpointRank.step 105 2 53 (QZ 105)))))))))
theorem er_qx_105 : Qx 105 zh er_f_105 := by
  have r0 := B6f45.EndpointRank.initial (q:=105) (by decide)
  have r1 := B6f45.EndpointRank.extend (p:=2) (z:=53) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r0
  have r2 := B6f45.EndpointRank.extend (p:=11) (z:=86) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r1
  have r3 := B6f45.EndpointRank.extend (p:=13) (z:=97) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r2
  have r4 := B6f45.EndpointRank.extend (p:=17) (z:=68) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r3
  have r5 := B6f45.EndpointRank.extend (p:=19) (z:=94) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r4
  have r6 := B6f45.EndpointRank.extend (p:=23) (z:=32) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r5
  have r7 := B6f45.EndpointRank.extend (p:=29) (z:=29) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r6
  have r8 := B6f45.EndpointRank.extend (p:=31) (z:=61) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) r7
  rw [show 105*2*11*13*17*19*23*29*31 = zh by decide] at r8
  exact r8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem er_ok_105 : Q7 105 48 Q6 11 er_f_105 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem fs_ok_105 : Q0 105 1920 2115570 [(2,1),(11,2),(13,1),(17,6)] = true := by decide +kernel
theorem fs_qr_105 : Qr 105 zh ((zO:ℝ)/((zh:ℝ)*48)) 67 := by
  have h0 := B6f45.FastScan.sound (q:=105) (T:=1920) (E:=2115570) (psInv:=[(2,1),(11,2),(13,1),(17,6)]) (by decide) (by decide) (by decide) (by decide) (by decide) fs_ok_105
  have h1 := B6f45.Density.lift (p:=19) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := B6f45.Density.lift (p:=23) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := B6f45.Density.lift (p:=29) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := B6f45.Density.lift (p:=31) (by decide) (by decide) (by decide) (by decide +kernel) h3
  rw [show (105*([(2,1),(11,2),(13,1),(17,6)].map Prod.fst).prod)*19*23*29*31 = zh by decide] at h4
  have hf := h4
  intro a ha hc t ht
  have h := hf a ha hc t ht
  norm_num [zO,zh] at h ⊢
  linarith only [h]
set_option maxHeartbeats 1600000 in
theorem wheel_data_64 {q:ℕ} (hq:EffMod64 q) :
    let ρ := (zO:ℝ)/((zh:ℝ)*Y7 q)
    Qr q zh ρ (Yh64 q) ∧ zcL q zh ρ Q6 (Yg64 q) ∧
      39*(Yh64 q:ℝ)+29*(Yg64 q:ℝ) ≤ 29*(Y6_64 q:ℝ) := by
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simpa only [Yh64,Yg64,Y6_64] using B6f45.ScanData.wheel_data (q:=17) (by unfold B6f45.ScanData.EffMod; decide)
  · simpa only [Yh64,Yg64,Y6_64] using B6f45.ScanData.wheel_data (q:=19) (by unfold B6f45.ScanData.EffMod; decide)
  · simpa only [Yh64,Yg64,Y6_64] using B6f45.ScanData.wheel_data (q:=21) (by unfold B6f45.ScanData.EffMod; decide)
  · simpa only [Yh64,Yg64,Y6_64] using B6f45.ScanData.wheel_data (q:=23) (by unfold B6f45.ScanData.EffMod; decide)
  · simpa only [Yh64,Yg64,Y6_64] using B6f45.ScanData.wheel_data (q:=25) (by unfold B6f45.ScanData.EffMod; decide)
  · simpa only [Yh64,Yg64,Y6_64] using B6f45.ScanData.wheel_data (q:=27) (by unfold B6f45.ScanData.EffMod; decide)
  · simpa only [Yh64,Yg64,Y6_64] using B6f45.ScanData.wheel_data (q:=29) (by unfold B6f45.ScanData.EffMod; decide)
  · simpa only [Yh64,Yg64,Y6_64] using B6f45.ScanData.wheel_data (q:=31) (by unfold B6f45.ScanData.EffMod; decide)
  · simpa only [Yh64,Yg64,Y6_64] using B6f45.ScanData.wheel_data (q:=32) (by unfold B6f45.ScanData.EffMod; decide)
  · simpa only [Yh64,Yg64,Y6_64] using B6f45.ScanData.wheel_data (q:=33) (by unfold B6f45.ScanData.EffMod; decide)
  · simpa only [Yh64,Yg64,Y6_64] using B6f45.ScanData.wheel_data (q:=35) (by unfold B6f45.ScanData.EffMod; decide)
  · simpa only [Yh64,Yg64,Y6_64] using B6f45.ScanData.wheel_data (q:=36) (by unfold B6f45.ScanData.EffMod; decide)
  · simpa only [Yh64,Yg64,Y6_64] using B6f45.ScanData.wheel_data (q:=37) (by unfold B6f45.ScanData.EffMod; decide)
  · simpa only [Yh64,Yg64,Y6_64] using B6f45.ScanData.wheel_data (q:=39) (by unfold B6f45.ScanData.EffMod; decide)
  · simpa only [Yh64,Yg64,Y6_64] using B6f45.ScanData.wheel_data (q:=40) (by unfold B6f45.ScanData.EffMod; decide)
  · simpa only [Yh64,Yg64,Y6_64] using B6f45.ScanData.wheel_data (q:=41) (by unfold B6f45.ScanData.EffMod; decide)
  · simpa only [Yh64,Yg64,Y6_64] using B6f45.ScanData.wheel_data (q:=43) (by unfold B6f45.ScanData.EffMod; decide)
  · simpa only [Yh64,Yg64,Y6_64] using B6f45.ScanData.wheel_data (q:=44) (by unfold B6f45.ScanData.EffMod; decide)
  · simpa only [Yh64,Yg64,Y6_64] using B6f45.ScanData.wheel_data (q:=45) (by unfold B6f45.ScanData.EffMod; decide)
  · simpa only [Yh64,Yg64,Y6_64] using B6f45.ScanData.wheel_data (q:=47) (by unfold B6f45.ScanData.EffMod; decide)
  · simpa only [Yh64,Yg64,Y6_64] using B6f45.ScanData.wheel_data (q:=48) (by unfold B6f45.ScanData.EffMod; decide)
  · simpa only [Yh64,Yg64,Y6_64] using B6f45.ScanData.wheel_data (q:=49) (by unfold B6f45.ScanData.EffMod; decide)
  · simpa only [Yh64,Yg64,Y6_64] using B6f45.ScanData.wheel_data (q:=51) (by unfold B6f45.ScanData.EffMod; decide)
  · simpa only [Yh64,Yg64,Y6_64] using B6f45.ScanData.wheel_data (q:=52) (by unfold B6f45.ScanData.EffMod; decide)
  · simpa only [Yh64,Yg64,Y6_64] using B6f45.ScanData.wheel_data (q:=53) (by unfold B6f45.ScanData.EffMod; decide)
  · simpa only [Yh64,Yg64,Y6_64] using B6f45.ScanData.wheel_data (q:=55) (by unfold B6f45.ScanData.EffMod; decide)
  · simpa only [Yh64,Yg64,Y6_64] using B6f45.ScanData.wheel_data (q:=56) (by unfold B6f45.ScanData.EffMod; decide)
  · simpa only [Yh64,Yg64,Y6_64] using B6f45.ScanData.wheel_data (q:=57) (by unfold B6f45.ScanData.EffMod; decide)
  · simpa only [Yh64,Yg64,Y6_64] using B6f45.ScanData.wheel_data (q:=59) (by unfold B6f45.ScanData.EffMod; decide)
  · simpa only [Yh64,Yg64,Y6_64] using B6f45.ScanData.wheel_data (q:=60) (by unfold B6f45.ScanData.EffMod; decide)
  · simpa only [Yh64,Yg64,Y6_64] using B6f45.ScanData.wheel_data (q:=61) (by unfold B6f45.ScanData.EffMod; decide)
  · simpa only [Yh64,Yg64,Y6_64] using B6f45.ScanData.wheel_data (q:=63) (by unfold B6f45.ScanData.EffMod; decide)
  · simpa only [Yh64,Yg64,Y6_64] using B6f45.ScanData.wheel_data (q:=64) (by unfold B6f45.ScanData.EffMod; decide)
  · simpa only [Yh64,Yg64,Y6_64] using B6f45.ScanData.wheel_data (q:=65) (by unfold B6f45.ScanData.EffMod; decide)
  · simpa only [Yh64,Yg64,Y6_64] using B6f45.ScanData.wheel_data (q:=67) (by unfold B6f45.ScanData.EffMod; decide)
  · have heff : Y7 68 = 32 := by decide
    refine ⟨?_,?_,by exact_mod_cast (by decide : 39*(Yh64 68)+29*(Yg64 68) ≤ 29*(Y6_64 68))⟩
    · simpa only [heff,Yh64,Nat.cast_ofNat] using fs_qr_68
    · intro a ha hc; simpa only [heff,Yg64,zO,zh,Nat.cast_ofNat] using B6f45.EndpointRank.cutoff (by decide) er_qx_68 er_ok_68 ha hc
  · have heff : Y7 69 = 44 := by decide
    refine ⟨?_,?_,by exact_mod_cast (by decide : 39*(Yh64 69)+29*(Yg64 69) ≤ 29*(Y6_64 69))⟩
    · simpa only [heff,Yh64,Nat.cast_ofNat] using fs_qr_69
    · intro a ha hc; simpa only [heff,Yg64,zO,zh,Nat.cast_ofNat] using B6f45.EndpointRank.cutoff (by decide) er_qx_69 er_ok_69 ha hc
  · have heff : Y7 71 = 71 := by decide
    refine ⟨?_,?_,by exact_mod_cast (by decide : 39*(Yh64 71)+29*(Yg64 71) ≤ 29*(Y6_64 71))⟩
    · simpa only [heff,Yh64,Nat.cast_ofNat] using fs_qr_71
    · intro a ha hc; simpa only [heff,Yg64,zO,zh,Nat.cast_ofNat] using B6f45.EndpointRank.cutoff (by decide) er_qx_71 er_ok_71 ha hc
  · have heff : Y7 72 = 24 := by decide
    refine ⟨?_,?_,by exact_mod_cast (by decide : 39*(Yh64 72)+29*(Yg64 72) ≤ 29*(Y6_64 72))⟩
    · simpa only [heff,Yh64,Nat.cast_ofNat] using fs_qr_72
    · intro a ha hc; simpa only [heff,Yg64,zO,zh,Nat.cast_ofNat] using B6f45.EndpointRank.cutoff (by decide) er_qx_72 er_ok_72 ha hc
  · have heff : Y7 73 = 73 := by decide
    refine ⟨?_,?_,by exact_mod_cast (by decide : 39*(Yh64 73)+29*(Yg64 73) ≤ 29*(Y6_64 73))⟩
    · simpa only [heff,Yh64,Nat.cast_ofNat] using fs_qr_73
    · intro a ha hc; simpa only [heff,Yg64,zO,zh,Nat.cast_ofNat] using B6f45.EndpointRank.cutoff (by decide) er_qx_73 er_ok_73 ha hc
  · have heff : Y7 75 = 40 := by decide
    refine ⟨?_,?_,by exact_mod_cast (by decide : 39*(Yh64 75)+29*(Yg64 75) ≤ 29*(Y6_64 75))⟩
    · simpa only [heff,Yh64,Nat.cast_ofNat] using fs_qr_75
    · intro a ha hc; simpa only [heff,Yg64,zO,zh,Nat.cast_ofNat] using B6f45.EndpointRank.cutoff (by decide) er_qx_75 er_ok_75 ha hc
  · have heff : Y7 76 = 36 := by decide
    refine ⟨?_,?_,by exact_mod_cast (by decide : 39*(Yh64 76)+29*(Yg64 76) ≤ 29*(Y6_64 76))⟩
    · simpa only [heff,Yh64,Nat.cast_ofNat] using fs_qr_76
    · intro a ha hc; simpa only [heff,Yg64,zO,zh,Nat.cast_ofNat] using B6f45.EndpointRank.cutoff (by decide) er_qx_76 er_ok_76 ha hc
  · have heff : Y7 77 = 60 := by decide
    refine ⟨?_,?_,by exact_mod_cast (by decide : 39*(Yh64 77)+29*(Yg64 77) ≤ 29*(Y6_64 77))⟩
    · simpa only [heff,Yh64,Nat.cast_ofNat] using fs_qr_77
    · intro a ha hc; simpa only [heff,Yg64,zO,zh,Nat.cast_ofNat] using B6f45.EndpointRank.cutoff (by decide) er_qx_77 er_ok_77 ha hc
  · have heff : Y7 79 = 79 := by decide
    refine ⟨?_,?_,by exact_mod_cast (by decide : 39*(Yh64 79)+29*(Yg64 79) ≤ 29*(Y6_64 79))⟩
    · simpa only [heff,Yh64,Nat.cast_ofNat] using fs_qr_79
    · intro a ha hc; simpa only [heff,Yg64,zO,zh,Nat.cast_ofNat] using B6f45.EndpointRank.cutoff (by decide) er_qx_79 er_ok_79 ha hc
  · have heff : Y7 80 = 32 := by decide
    refine ⟨?_,?_,by exact_mod_cast (by decide : 39*(Yh64 80)+29*(Yg64 80) ≤ 29*(Y6_64 80))⟩
    · simpa only [heff,Yh64,Nat.cast_ofNat] using fs_qr_80
    · intro a ha hc; simpa only [heff,Yg64,zO,zh,Nat.cast_ofNat] using B6f45.EndpointRank.cutoff (by decide) er_qx_80 er_ok_80 ha hc
  · have heff : Y7 81 = 54 := by decide
    refine ⟨?_,?_,by exact_mod_cast (by decide : 39*(Yh64 81)+29*(Yg64 81) ≤ 29*(Y6_64 81))⟩
    · simpa only [heff,Yh64,Nat.cast_ofNat] using fs_qr_81
    · intro a ha hc; simpa only [heff,Yg64,zO,zh,Nat.cast_ofNat] using B6f45.EndpointRank.cutoff (by decide) er_qx_81 er_ok_81 ha hc
  · have heff : Y7 83 = 83 := by decide
    refine ⟨?_,?_,by exact_mod_cast (by decide : 39*(Yh64 83)+29*(Yg64 83) ≤ 29*(Y6_64 83))⟩
    · simpa only [heff,Yh64,Nat.cast_ofNat] using fs_qr_83
    · intro a ha hc; simpa only [heff,Yg64,zO,zh,Nat.cast_ofNat] using B6f45.EndpointRank.cutoff (by decide) er_qx_83 er_ok_83 ha hc
  · have heff : Y7 84 = 24 := by decide
    refine ⟨?_,?_,by exact_mod_cast (by decide : 39*(Yh64 84)+29*(Yg64 84) ≤ 29*(Y6_64 84))⟩
    · simpa only [heff,Yh64,Nat.cast_ofNat] using fs_qr_84
    · intro a ha hc; simpa only [heff,Yg64,zO,zh,Nat.cast_ofNat] using B6f45.EndpointRank.cutoff (by decide) er_qx_84 er_ok_84 ha hc
  · have heff : Y7 85 = 64 := by decide
    refine ⟨?_,?_,by exact_mod_cast (by decide : 39*(Yh64 85)+29*(Yg64 85) ≤ 29*(Y6_64 85))⟩
    · simpa only [heff,Yh64,Nat.cast_ofNat] using fs_qr_85
    · intro a ha hc; simpa only [heff,Yg64,zO,zh,Nat.cast_ofNat] using B6f45.EndpointRank.cutoff (by decide) er_qx_85 er_ok_85 ha hc
  · have heff : Y7 87 = 56 := by decide
    refine ⟨?_,?_,by exact_mod_cast (by decide : 39*(Yh64 87)+29*(Yg64 87) ≤ 29*(Y6_64 87))⟩
    · simpa only [heff,Yh64,Nat.cast_ofNat] using fs_qr_87
    · intro a ha hc; simpa only [heff,Yg64,zO,zh,Nat.cast_ofNat] using B6f45.EndpointRank.cutoff (by decide) er_qx_87 er_ok_87 ha hc
  · have heff : Y7 88 = 40 := by decide
    refine ⟨?_,?_,by exact_mod_cast (by decide : 39*(Yh64 88)+29*(Yg64 88) ≤ 29*(Y6_64 88))⟩
    · simpa only [heff,Yh64,Nat.cast_ofNat] using fs_qr_88
    · intro a ha hc; simpa only [heff,Yg64,zO,zh,Nat.cast_ofNat] using B6f45.EndpointRank.cutoff (by decide) er_qx_88 er_ok_88 ha hc
  · have heff : Y7 89 = 89 := by decide
    refine ⟨?_,?_,by exact_mod_cast (by decide : 39*(Yh64 89)+29*(Yg64 89) ≤ 29*(Y6_64 89))⟩
    · simpa only [heff,Yh64,Nat.cast_ofNat] using fs_qr_89
    · intro a ha hc; simpa only [heff,Yg64,zO,zh,Nat.cast_ofNat] using B6f45.EndpointRank.cutoff (by decide) er_qx_89 er_ok_89 ha hc
  · have heff : Y7 91 = 72 := by decide
    refine ⟨?_,?_,by exact_mod_cast (by decide : 39*(Yh64 91)+29*(Yg64 91) ≤ 29*(Y6_64 91))⟩
    · simpa only [heff,Yh64,Nat.cast_ofNat] using fs_qr_91
    · intro a ha hc; simpa only [heff,Yg64,zO,zh,Nat.cast_ofNat] using B6f45.EndpointRank.cutoff (by decide) er_qx_91 er_ok_91 ha hc
  · have heff : Y7 92 = 44 := by decide
    refine ⟨?_,?_,by exact_mod_cast (by decide : 39*(Yh64 92)+29*(Yg64 92) ≤ 29*(Y6_64 92))⟩
    · simpa only [heff,Yh64,Nat.cast_ofNat] using fs_qr_92
    · intro a ha hc; simpa only [heff,Yg64,zO,zh,Nat.cast_ofNat] using B6f45.EndpointRank.cutoff (by decide) er_qx_92 er_ok_92 ha hc
  · have heff : Y7 93 = 60 := by decide
    refine ⟨?_,?_,by exact_mod_cast (by decide : 39*(Yh64 93)+29*(Yg64 93) ≤ 29*(Y6_64 93))⟩
    · simpa only [heff,Yh64,Nat.cast_ofNat] using fs_qr_93
    · intro a ha hc; simpa only [heff,Yg64,zO,zh,Nat.cast_ofNat] using B6f45.EndpointRank.cutoff (by decide) er_qx_93 er_ok_93 ha hc
  · have heff : Y7 95 = 72 := by decide
    refine ⟨?_,?_,by exact_mod_cast (by decide : 39*(Yh64 95)+29*(Yg64 95) ≤ 29*(Y6_64 95))⟩
    · simpa only [heff,Yh64,Nat.cast_ofNat] using fs_qr_95
    · intro a ha hc; simpa only [heff,Yg64,zO,zh,Nat.cast_ofNat] using B6f45.EndpointRank.cutoff (by decide) er_qx_95 er_ok_95 ha hc
  · have heff : Y7 96 = 32 := by decide
    refine ⟨?_,?_,by exact_mod_cast (by decide : 39*(Yh64 96)+29*(Yg64 96) ≤ 29*(Y6_64 96))⟩
    · simpa only [heff,Yh64,Nat.cast_ofNat] using fs_qr_96
    · intro a ha hc; simpa only [heff,Yg64,zO,zh,Nat.cast_ofNat] using B6f45.EndpointRank.cutoff (by decide) er_qx_96 er_ok_96 ha hc
  · have heff : Y7 97 = 97 := by decide
    refine ⟨?_,?_,by exact_mod_cast (by decide : 39*(Yh64 97)+29*(Yg64 97) ≤ 29*(Y6_64 97))⟩
    · simpa only [heff,Yh64,Nat.cast_ofNat] using fs_qr_97
    · intro a ha hc; simpa only [heff,Yg64,zO,zh,Nat.cast_ofNat] using B6f45.EndpointRank.cutoff (by decide) er_qx_97 er_ok_97 ha hc
  · have heff : Y7 99 = 60 := by decide
    refine ⟨?_,?_,by exact_mod_cast (by decide : 39*(Yh64 99)+29*(Yg64 99) ≤ 29*(Y6_64 99))⟩
    · simpa only [heff,Yh64,Nat.cast_ofNat] using fs_qr_99
    · intro a ha hc; simpa only [heff,Yg64,zO,zh,Nat.cast_ofNat] using B6f45.EndpointRank.cutoff (by decide) er_qx_99 er_ok_99 ha hc
  · have heff : Y7 100 = 40 := by decide
    refine ⟨?_,?_,by exact_mod_cast (by decide : 39*(Yh64 100)+29*(Yg64 100) ≤ 29*(Y6_64 100))⟩
    · simpa only [heff,Yh64,Nat.cast_ofNat] using fs_qr_100
    · intro a ha hc; simpa only [heff,Yg64,zO,zh,Nat.cast_ofNat] using B6f45.EndpointRank.cutoff (by decide) er_qx_100 er_ok_100 ha hc
  · have heff : Y7 101 = 101 := by decide
    refine ⟨?_,?_,by exact_mod_cast (by decide : 39*(Yh64 101)+29*(Yg64 101) ≤ 29*(Y6_64 101))⟩
    · simpa only [heff,Yh64,Nat.cast_ofNat] using fs_qr_101
    · intro a ha hc; simpa only [heff,Yg64,zO,zh,Nat.cast_ofNat] using B6f45.EndpointRank.cutoff (by decide) er_qx_101 er_ok_101 ha hc
  · have heff : Y7 103 = 103 := by decide
    refine ⟨?_,?_,by exact_mod_cast (by decide : 39*(Yh64 103)+29*(Yg64 103) ≤ 29*(Y6_64 103))⟩
    · simpa only [heff,Yh64,Nat.cast_ofNat] using fs_qr_103
    · intro a ha hc; simpa only [heff,Yg64,zO,zh,Nat.cast_ofNat] using B6f45.EndpointRank.cutoff (by decide) er_qx_103 er_ok_103 ha hc
  · have heff : Y7 104 = 48 := by decide
    refine ⟨?_,?_,by exact_mod_cast (by decide : 39*(Yh64 104)+29*(Yg64 104) ≤ 29*(Y6_64 104))⟩
    · simpa only [heff,Yh64,Nat.cast_ofNat] using fs_qr_104
    · intro a ha hc; simpa only [heff,Yg64,zO,zh,Nat.cast_ofNat] using B6f45.EndpointRank.cutoff (by decide) er_qx_104 er_ok_104 ha hc
  · have heff : Y7 105 = 48 := by decide
    refine ⟨?_,?_,by exact_mod_cast (by decide : 39*(Yh64 105)+29*(Yg64 105) ≤ 29*(Y6_64 105))⟩
    · simpa only [heff,Yh64,Nat.cast_ofNat] using fs_qr_105
    · intro a ha hc; simpa only [heff,Yg64,zO,zh,Nat.cast_ofNat] using B6f45.EndpointRank.cutoff (by decide) er_qx_105 er_ok_105 ha hc
end ScanData64

end
