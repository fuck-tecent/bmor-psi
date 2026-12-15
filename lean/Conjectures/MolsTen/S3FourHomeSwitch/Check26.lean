import Conjectures.MolsTen.S3FourHomeSwitch.Data26

namespace Switch.Cert26
open Net Compact
def T : Compact.Summary := ⟨934,316,off,veto,Nat.lor (Nat.shiftLeft hi 192) 0x001600000020000000008020000000240080000400080000⟩
def xs0 : List Nat := [0x870961581076956,0x856790511978066,0x609651877918054,0x866051977918050,0x79661598018756,0x670196598018752,0x580961177086958,0x586109177086951,0x756906519018876,0x671051758998060,0x679659718015084,0x601791857958060,0x66915917058874,0x670991751058862,0x866750711998054,0x876001751996582,0x566905711098874,0x566105791098874,0x866951177095089,0x650759711098869,0x576901751098864,0x560790817968151,0x79056817968154,0x609701851956784,0x876001951956780,0x876091157908562,0x506991751786084,0x77619519068852,0x77651199068852,0x657051199786082,0x59016798761584,0x800765711956981,0x800761751956981,0x77661598018951,0x67950851791680,0x850960719756181,0x681051977906852,0x650750711986982,0x76051751986982,0x701659859761081]
def xs1 : List Nat := [0x809156177908654,0x877650910918650,0x601905987186570,0x86051177996859,0x706991851756087,0x680750159186792,0x67169871095580,0x866790511908756,0x651659718097083,0x576091850918764,0x571690718968054,0x679056817915080,0x869061577915089,0x581601978065794,0x679015710958862,0x650156798097182,0x59160177958861,0x59061177958861,0x56091177958866,0x56110977958866,0x51061977958860,0x66051759817899,0x609701751958869,0x671650718995081,0x759609518067186,0x750659918067180,0x59651798067184,0x567009158761988,0x86156178095796,0x851906719067581,0x851609719067581,0x761905819067581,0x851601799067581,0x789106598067156,0x589106798067155,0x806105177958969,0x800751751968969,0x809661170975581,0x769150188965075,0x567069859801170]
def xs2 : List Nat := [0x79651758069189,0x856706519079186,0x856106579079186,0x560719817865905,0x680659711085972,0x680651791085970,0x856009711756982,0x579061150978864,0x651650718997082,0x607659819718050,0x89765711950865,0x689601758059174,0x567160978915080,0x809651751967087,0x809156751967087,0x856056710997186,0x567190850967182,0x566901758017984,0x560961758017981,0x680150791786952,0x709605811967588,0x709601851967588,0x860915517067985,0x560915817067985,0x51956817067988,0x51659817067988,0x860159157067980,0x860115597067980,0x607956918715087,0x566190798715084,0x51659718067983,0x761009578168951,0x851669577091081,0x561965877091081,0x589006718967154,0x587006918967150,0x600615718997582,0x576091851876094,0x689015718907564,0x789061158907560]
def xs3 : List Nat := [0x769051198765089,0x81659719067852,0x81651799067853,0x760961589017856,0x780661599017856,0x500691758967181,0x687150190786952,0x687051190786952,0x780965511786909,0x769001588765196,0x681651798007950,0x570190781965865,0x577006811965985,0x679001581975864,0x750169188057961,0x860159751067981,0x760159851067981,0x57991581067867,0x586901977015866,0x677951859016080,0x650156897017981,0x671609857091582,0x69150798765184,0x567009851768915,0x769160588907155,0x569160788907155,0x789609511067855,0x89659711067855,0x586995711086070,0x586195791086074,0x561095718967085,0x86715798091569,0x87095518967162,0x679001751856894,0x659110780957864,0x576016957981084,0x677901859016580,0x77961859016580,0x677059910886152,0x706759910886156]
def xs4 : List Nat := [0x577069910886152,0x67091581967859,0x507106981967859,0x760961581095879,0x570661988975109,0x609605578971186,0x561905978061780,0x579605198061782,0x866991751058075,0x677901588096151,0x77695198061583,0x561905789061875,0x560915789061874,0x580615799061874,0x579061758916084,0x859761591078069,0x709165871956087,0x850756719068190,0x89765811056795,0x679150851976084,0x860950711765985,0x507609811765988,0x786009511795866,0x609706587981156,0x560169758098171,0x859760710956181,0x876095710956181,0x677095810956182,0x706751851996087,0x801605977961580,0x76150958976186,0x56091578976186,0x67119958068573,0x576009711896852,0x780965911056870,0x86195791056876,0x61950857167988,0x869001751769589,0x856156799018077,0x580961179086752]
def xs5 : List Nat := [0x689750711986054,0x850160971976580,0x677901158098562,0x879609581061754,0x600715817996580,0x501761850996781,0x766190851958075,0x769061158759089,0x809651751968070,0x86751791096859,0x81961577096850,0x670159187096852,0x570169187096852,0x867069159751081,0x866015799751086,0x856016799751084,0x576990158176086,0x677051958918060,0x657091578918060,0x657051978918060,0x709761851958068,0x571091857968060]
def stages : List (List Nat) := [xs0,xs1,xs2,xs3,xs4,xs5]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem agree : Compact.survivors T 0 (T.cap+1) =
    stages.flatten.map (fun x => x >>> 4) := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem end0 : Late.approve ds xs0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem end1 : Late.approve ds xs1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem end2 : Late.approve ds xs2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem end3 : Late.approve ds xs3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem end4 : Late.approve ds xs4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem end5 : Late.approve ds xs5 = true := by decide +kernel
theorem finish : ∀ ys ∈ stages, Late.approve ds ys = true :=
  Late.approve_cons end0 (
  Late.approve_cons end1 (
  Late.approve_cons end2 (
  Late.approve_cons end3 (
  Late.approve_cons end4 (
  Late.approve_cons end5 (
  Late.approve_nil ds))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h6b0 : blockOK T 0 r6.val 0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h6b1 : blockOK T 0 r6.val 1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h6b2 : blockOK T 0 r6.val 2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h6b3 : blockOK T 0 r6.val 3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h6b4 : blockOK T 0 r6.val 4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h6b5 : blockOK T 0 r6.val 5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h6b6 : blockOK T 0 r6.val 6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h6b7 : blockOK T 0 r6.val 7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h6b8 : blockOK T 0 r6.val 8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h6b9 : blockOK T 0 r6.val 9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h6b10 : blockOK T 0 r6.val 10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h6b11 : blockOK T 0 r6.val 11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h6b12 : blockOK T 0 r6.val 12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h6b13 : blockOK T 0 r6.val 13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h6b14 : blockOK T 0 r6.val 14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h6b15 : blockOK T 0 r6.val 15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h6b16 : blockOK T 0 r6.val 16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h6b17 : blockOK T 0 r6.val 17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h6b18 : blockOK T 0 r6.val 18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h6b19 : blockOK T 0 r6.val 19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h6b20 : blockOK T 0 r6.val 20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h6b21 : blockOK T 0 r6.val 21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h6b22 : blockOK T 0 r6.val 22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h6b23 : blockOK T 0 r6.val 23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h6b24 : blockOK T 0 r6.val 24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h6b25 : blockOK T 0 r6.val 25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h6b26 : blockOK T 0 r6.val 26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h6b27 : blockOK T 0 r6.val 27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h6b28 : blockOK T 0 r6.val 28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h6b29 : blockOK T 0 r6.val 29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h6b30 : blockOK T 0 r6.val 30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h6b31 : blockOK T 0 r6.val 31 = true := by decide +kernel
theorem group6 : groupOK T 0 (Matrix.build pool (quartet 6)) :=
  change_rows r6.property (byBlocks h6b0 h6b1 h6b2 h6b3 h6b4 h6b5 h6b6 h6b7 h6b8 h6b9 h6b10 h6b11 h6b12 h6b13 h6b14 h6b15 h6b16 h6b17 h6b18 h6b19 h6b20 h6b21 h6b22 h6b23 h6b24 h6b25 h6b26 h6b27 h6b28 h6b29 h6b30 h6b31)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h7b0 : blockOK T 1 r7.val 0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h7b1 : blockOK T 1 r7.val 1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h7b2 : blockOK T 1 r7.val 2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h7b3 : blockOK T 1 r7.val 3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h7b4 : blockOK T 1 r7.val 4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h7b5 : blockOK T 1 r7.val 5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h7b6 : blockOK T 1 r7.val 6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h7b7 : blockOK T 1 r7.val 7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h7b8 : blockOK T 1 r7.val 8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h7b9 : blockOK T 1 r7.val 9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h7b10 : blockOK T 1 r7.val 10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h7b11 : blockOK T 1 r7.val 11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h7b12 : blockOK T 1 r7.val 12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h7b13 : blockOK T 1 r7.val 13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h7b14 : blockOK T 1 r7.val 14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h7b15 : blockOK T 1 r7.val 15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h7b16 : blockOK T 1 r7.val 16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h7b17 : blockOK T 1 r7.val 17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h7b18 : blockOK T 1 r7.val 18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h7b19 : blockOK T 1 r7.val 19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h7b20 : blockOK T 1 r7.val 20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h7b21 : blockOK T 1 r7.val 21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h7b22 : blockOK T 1 r7.val 22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h7b23 : blockOK T 1 r7.val 23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h7b24 : blockOK T 1 r7.val 24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h7b25 : blockOK T 1 r7.val 25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h7b26 : blockOK T 1 r7.val 26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h7b27 : blockOK T 1 r7.val 27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h7b28 : blockOK T 1 r7.val 28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h7b29 : blockOK T 1 r7.val 29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h7b30 : blockOK T 1 r7.val 30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h7b31 : blockOK T 1 r7.val 31 = true := by decide +kernel
theorem group7 : groupOK T 1 (Matrix.build pool (quartet 7)) :=
  change_rows r7.property (byBlocks h7b0 h7b1 h7b2 h7b3 h7b4 h7b5 h7b6 h7b7 h7b8 h7b9 h7b10 h7b11 h7b12 h7b13 h7b14 h7b15 h7b16 h7b17 h7b18 h7b19 h7b20 h7b21 h7b22 h7b23 h7b24 h7b25 h7b26 h7b27 h7b28 h7b29 h7b30 h7b31)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h8b0 : blockOK T 2 r8.val 0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h8b1 : blockOK T 2 r8.val 1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h8b2 : blockOK T 2 r8.val 2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h8b3 : blockOK T 2 r8.val 3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h8b4 : blockOK T 2 r8.val 4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h8b5 : blockOK T 2 r8.val 5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h8b6 : blockOK T 2 r8.val 6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h8b7 : blockOK T 2 r8.val 7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h8b8 : blockOK T 2 r8.val 8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h8b9 : blockOK T 2 r8.val 9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h8b10 : blockOK T 2 r8.val 10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h8b11 : blockOK T 2 r8.val 11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h8b12 : blockOK T 2 r8.val 12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h8b13 : blockOK T 2 r8.val 13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h8b14 : blockOK T 2 r8.val 14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h8b15 : blockOK T 2 r8.val 15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h8b16 : blockOK T 2 r8.val 16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h8b17 : blockOK T 2 r8.val 17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h8b18 : blockOK T 2 r8.val 18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h8b19 : blockOK T 2 r8.val 19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h8b20 : blockOK T 2 r8.val 20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h8b21 : blockOK T 2 r8.val 21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h8b22 : blockOK T 2 r8.val 22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h8b23 : blockOK T 2 r8.val 23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h8b24 : blockOK T 2 r8.val 24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h8b25 : blockOK T 2 r8.val 25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h8b26 : blockOK T 2 r8.val 26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h8b27 : blockOK T 2 r8.val 27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h8b28 : blockOK T 2 r8.val 28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h8b29 : blockOK T 2 r8.val 29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h8b30 : blockOK T 2 r8.val 30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h8b31 : blockOK T 2 r8.val 31 = true := by decide +kernel
theorem group8 : groupOK T 2 (Matrix.build pool (quartet 8)) :=
  change_rows r8.property (byBlocks h8b0 h8b1 h8b2 h8b3 h8b4 h8b5 h8b6 h8b7 h8b8 h8b9 h8b10 h8b11 h8b12 h8b13 h8b14 h8b15 h8b16 h8b17 h8b18 h8b19 h8b20 h8b21 h8b22 h8b23 h8b24 h8b25 h8b26 h8b27 h8b28 h8b29 h8b30 h8b31)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h9b0 : blockOK T 3 r9.val 0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h9b1 : blockOK T 3 r9.val 1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h9b2 : blockOK T 3 r9.val 2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h9b3 : blockOK T 3 r9.val 3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h9b4 : blockOK T 3 r9.val 4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h9b5 : blockOK T 3 r9.val 5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h9b6 : blockOK T 3 r9.val 6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h9b7 : blockOK T 3 r9.val 7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h9b8 : blockOK T 3 r9.val 8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h9b9 : blockOK T 3 r9.val 9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h9b10 : blockOK T 3 r9.val 10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h9b11 : blockOK T 3 r9.val 11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h9b12 : blockOK T 3 r9.val 12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h9b13 : blockOK T 3 r9.val 13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h9b14 : blockOK T 3 r9.val 14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h9b15 : blockOK T 3 r9.val 15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h9b16 : blockOK T 3 r9.val 16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h9b17 : blockOK T 3 r9.val 17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h9b18 : blockOK T 3 r9.val 18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h9b19 : blockOK T 3 r9.val 19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h9b20 : blockOK T 3 r9.val 20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h9b21 : blockOK T 3 r9.val 21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h9b22 : blockOK T 3 r9.val 22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h9b23 : blockOK T 3 r9.val 23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h9b24 : blockOK T 3 r9.val 24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h9b25 : blockOK T 3 r9.val 25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h9b26 : blockOK T 3 r9.val 26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h9b27 : blockOK T 3 r9.val 27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h9b28 : blockOK T 3 r9.val 28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h9b29 : blockOK T 3 r9.val 29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h9b30 : blockOK T 3 r9.val 30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 150000000 in
theorem h9b31 : blockOK T 3 r9.val 31 = true := by decide +kernel
theorem group9 : groupOK T 3 (Matrix.build pool (quartet 9)) :=
  change_rows r9.property (byBlocks h9b0 h9b1 h9b2 h9b3 h9b4 h9b5 h9b6 h9b7 h9b8 h9b9 h9b10 h9b11 h9b12 h9b13 h9b14 h9b15 h9b16 h9b17 h9b18 h9b19 h9b20 h9b21 h9b22 h9b23 h9b24 h9b25 h9b26 h9b27 h9b28 h9b29 h9b30 h9b31)
theorem proven : Result q := by
  intro s g hl
  obtain ⟨c,mc,hc⟩ := reaches g hl pool_eq bounded group6 group7 group8 group9
  rw [agree] at mc
  exact Late.rejectAll g hl pool_eq valid_ds finish mc hc
end Switch.Cert26
