import Conjectures.Goldbach.AlpogeAquilaFixedWideSplineHighRankVariation.FastEval29
import Conjectures.Goldbach.AlpogeAquilaFixedWideSplineHighRankVariation.NodeEndpoints29
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.ValidRange

namespace WideSpline29

open AquilaSpline AquilaSpline.KernelCert AquilaSpline.NodeCert

def oneValues29 : Array ℕ := #[
  0, 9234291784697904, 18433758165043855, 27614108276792633, 36770374699911078, 45897420705080791,
  54988741667393995, 64036317488640681, 73033669667276426, 81974334385365786, 90858699088589148, 99673759439777996,
  108412390436177909, 117068751032013953, 125637034759072652, 134111577682078182, 142487262921443437, 150758938946009203,
  158921674497116391, 166970345634155458, 174900772917664419, 182708903109742934, 190390756358204184, 197942332889001164,
  205358846939434170, 212638767045716413, 219779144645247663, 226777292478337240, 233629490960445072, 240333947313543342,
  246889739595605208, 253295215680119349, 259548972453774072
]

def oneCheck29 (j : ℕ) : Bool := fieldTick29 wide29 wide29 wide29 (sampleV wide29 j) 1 == oneValues29[j]?.getD 0

def shortCheck29 (k : ℕ) : Bool := decide (calcShort29 k ≤ shortTick29 k)

set_option maxRecDepth 32768 in
theorem noneChecked29 : calcNone29 ≤ noneTick29 := by decide +kernel

set_option maxRecDepth 32768 in
theorem oneCheck29Chunk0 : (List.range (2-0)).all (fun j ↦ oneCheck29 (0+j)) = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem oneCheck29Chunk2 : (List.range (4-2)).all (fun j ↦ oneCheck29 (2+j)) = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem oneCheck29Chunk4 : (List.range (6-4)).all (fun j ↦ oneCheck29 (4+j)) = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem oneCheck29Chunk6 : (List.range (8-6)).all (fun j ↦ oneCheck29 (6+j)) = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem oneCheck29Chunk8 : (List.range (10-8)).all (fun j ↦ oneCheck29 (8+j)) = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem oneCheck29Chunk10 : (List.range (12-10)).all (fun j ↦ oneCheck29 (10+j)) = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem oneCheck29Chunk12 : (List.range (14-12)).all (fun j ↦ oneCheck29 (12+j)) = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem oneCheck29Chunk14 : (List.range (16-14)).all (fun j ↦ oneCheck29 (14+j)) = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem oneCheck29Chunk16 : (List.range (18-16)).all (fun j ↦ oneCheck29 (16+j)) = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem oneCheck29Chunk18 : (List.range (20-18)).all (fun j ↦ oneCheck29 (18+j)) = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem oneCheck29Chunk20 : (List.range (22-20)).all (fun j ↦ oneCheck29 (20+j)) = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem oneCheck29Chunk22 : (List.range (24-22)).all (fun j ↦ oneCheck29 (22+j)) = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem oneCheck29Chunk24 : (List.range (26-24)).all (fun j ↦ oneCheck29 (24+j)) = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem oneCheck29Chunk26 : (List.range (28-26)).all (fun j ↦ oneCheck29 (26+j)) = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem oneCheck29Chunk28 : (List.range (30-28)).all (fun j ↦ oneCheck29 (28+j)) = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem oneCheck29Chunk30 : (List.range (32-30)).all (fun j ↦ oneCheck29 (30+j)) = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem oneCheck29Chunk32 : (List.range (33-32)).all (fun j ↦ oneCheck29 (32+j)) = true := by decide +kernel

theorem oneCheck29Range0_4 : validRange oneCheck29 0 4 := validRange_join (validRange_list (a := 0) (b := 2) oneCheck29Chunk0) (validRange_list (a := 2) (b := 4) oneCheck29Chunk2)
theorem oneCheck29Range4_8 : validRange oneCheck29 4 8 := validRange_join (validRange_list (a := 4) (b := 6) oneCheck29Chunk4) (validRange_list (a := 6) (b := 8) oneCheck29Chunk6)
theorem oneCheck29Range8_12 : validRange oneCheck29 8 12 := validRange_join (validRange_list (a := 8) (b := 10) oneCheck29Chunk8) (validRange_list (a := 10) (b := 12) oneCheck29Chunk10)
theorem oneCheck29Range12_16 : validRange oneCheck29 12 16 := validRange_join (validRange_list (a := 12) (b := 14) oneCheck29Chunk12) (validRange_list (a := 14) (b := 16) oneCheck29Chunk14)
theorem oneCheck29Range16_20 : validRange oneCheck29 16 20 := validRange_join (validRange_list (a := 16) (b := 18) oneCheck29Chunk16) (validRange_list (a := 18) (b := 20) oneCheck29Chunk18)
theorem oneCheck29Range20_24 : validRange oneCheck29 20 24 := validRange_join (validRange_list (a := 20) (b := 22) oneCheck29Chunk20) (validRange_list (a := 22) (b := 24) oneCheck29Chunk22)
theorem oneCheck29Range24_28 : validRange oneCheck29 24 28 := validRange_join (validRange_list (a := 24) (b := 26) oneCheck29Chunk24) (validRange_list (a := 26) (b := 28) oneCheck29Chunk26)
theorem oneCheck29Range28_32 : validRange oneCheck29 28 32 := validRange_join (validRange_list (a := 28) (b := 30) oneCheck29Chunk28) (validRange_list (a := 30) (b := 32) oneCheck29Chunk30)
theorem oneCheck29Range0_8 : validRange oneCheck29 0 8 := validRange_join oneCheck29Range0_4 oneCheck29Range4_8
theorem oneCheck29Range8_16 : validRange oneCheck29 8 16 := validRange_join oneCheck29Range8_12 oneCheck29Range12_16
theorem oneCheck29Range16_24 : validRange oneCheck29 16 24 := validRange_join oneCheck29Range16_20 oneCheck29Range20_24
theorem oneCheck29Range24_32 : validRange oneCheck29 24 32 := validRange_join oneCheck29Range24_28 oneCheck29Range28_32
theorem oneCheck29Range0_16 : validRange oneCheck29 0 16 := validRange_join oneCheck29Range0_8 oneCheck29Range8_16
theorem oneCheck29Range16_32 : validRange oneCheck29 16 32 := validRange_join oneCheck29Range16_24 oneCheck29Range24_32
theorem oneCheck29Range0_32 : validRange oneCheck29 0 32 := validRange_join oneCheck29Range0_16 oneCheck29Range16_32
theorem oneCheck29Range0_33 : validRange oneCheck29 0 33 := validRange_join oneCheck29Range0_32 (validRange_list (a := 32) (b := 33) oneCheck29Chunk32)

theorem oneTickValue29 (j : ℕ) (hj : j < 33) : fieldTick29 wide29 wide29 wide29 (sampleV wide29 j) 1 = oneValues29[j]?.getD 0 :=
  beq_iff_eq.mp (oneCheck29Range0_33 j (Nat.zero_le j) hj)

theorem hatTick29_congr {a b : ℕ → ℕ} (h : ∀ j, j < 33 → a j = b j) : hatTick a = hatTick b := by
  unfold hatTick
  apply congrArg (fun t : ℕ ↦ ceilDiv t NodeCert.normUnit)
  apply Finset.sum_congr rfl
  intro j hj
  rw [h j (Finset.mem_range.mp hj)]

set_option maxRecDepth 32768 in
theorem oneChecked29 : calcOne29 ≤ oneTick29 := by
  have he : calcOne29 = hatTick (fun j ↦ oneValues29[j]?.getD 0) := hatTick29_congr oneTickValue29
  rw [he]
  decide +kernel

set_option maxRecDepth 32768 in
theorem shortCheck29Chunk0 : (List.range (8-0)).all (fun j ↦ shortCheck29 (0+j)) = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem shortCheck29Chunk8 : (List.range (16-8)).all (fun j ↦ shortCheck29 (8+j)) = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem shortCheck29Chunk16 : (List.range (24-16)).all (fun j ↦ shortCheck29 (16+j)) = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem shortCheck29Chunk24 : (List.range (32-24)).all (fun j ↦ shortCheck29 (24+j)) = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem shortCheck29Chunk32 : (List.range (40-32)).all (fun j ↦ shortCheck29 (32+j)) = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem shortCheck29Chunk40 : (List.range (48-40)).all (fun j ↦ shortCheck29 (40+j)) = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem shortCheck29Chunk48 : (List.range (56-48)).all (fun j ↦ shortCheck29 (48+j)) = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem shortCheck29Chunk56 : (List.range (64-56)).all (fun j ↦ shortCheck29 (56+j)) = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem shortCheck29Chunk64 : (List.range (72-64)).all (fun j ↦ shortCheck29 (64+j)) = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem shortCheck29Chunk72 : (List.range (80-72)).all (fun j ↦ shortCheck29 (72+j)) = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem shortCheck29Chunk80 : (List.range (88-80)).all (fun j ↦ shortCheck29 (80+j)) = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem shortCheck29Chunk88 : (List.range (96-88)).all (fun j ↦ shortCheck29 (88+j)) = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem shortCheck29Chunk96 : (List.range (104-96)).all (fun j ↦ shortCheck29 (96+j)) = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem shortCheck29Chunk104 : (List.range (112-104)).all (fun j ↦ shortCheck29 (104+j)) = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem shortCheck29Chunk112 : (List.range (120-112)).all (fun j ↦ shortCheck29 (112+j)) = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem shortCheck29Chunk120 : (List.range (128-120)).all (fun j ↦ shortCheck29 (120+j)) = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem shortCheck29Chunk128 : (List.range (136-128)).all (fun j ↦ shortCheck29 (128+j)) = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem shortCheck29Chunk136 : (List.range (144-136)).all (fun j ↦ shortCheck29 (136+j)) = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem shortCheck29Chunk144 : (List.range (152-144)).all (fun j ↦ shortCheck29 (144+j)) = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem shortCheck29Chunk152 : (List.range (160-152)).all (fun j ↦ shortCheck29 (152+j)) = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem shortCheck29Chunk160 : (List.range (168-160)).all (fun j ↦ shortCheck29 (160+j)) = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem shortCheck29Chunk168 : (List.range (176-168)).all (fun j ↦ shortCheck29 (168+j)) = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem shortCheck29Chunk176 : (List.range (184-176)).all (fun j ↦ shortCheck29 (176+j)) = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem shortCheck29Chunk184 : (List.range (192-184)).all (fun j ↦ shortCheck29 (184+j)) = true := by decide +kernel

theorem shortCheck29Range0_16 : validRange shortCheck29 0 16 := validRange_join (validRange_list (a := 0) (b := 8) shortCheck29Chunk0) (validRange_list (a := 8) (b := 16) shortCheck29Chunk8)
theorem shortCheck29Range16_32 : validRange shortCheck29 16 32 := validRange_join (validRange_list (a := 16) (b := 24) shortCheck29Chunk16) (validRange_list (a := 24) (b := 32) shortCheck29Chunk24)
theorem shortCheck29Range32_48 : validRange shortCheck29 32 48 := validRange_join (validRange_list (a := 32) (b := 40) shortCheck29Chunk32) (validRange_list (a := 40) (b := 48) shortCheck29Chunk40)
theorem shortCheck29Range48_64 : validRange shortCheck29 48 64 := validRange_join (validRange_list (a := 48) (b := 56) shortCheck29Chunk48) (validRange_list (a := 56) (b := 64) shortCheck29Chunk56)
theorem shortCheck29Range64_80 : validRange shortCheck29 64 80 := validRange_join (validRange_list (a := 64) (b := 72) shortCheck29Chunk64) (validRange_list (a := 72) (b := 80) shortCheck29Chunk72)
theorem shortCheck29Range80_96 : validRange shortCheck29 80 96 := validRange_join (validRange_list (a := 80) (b := 88) shortCheck29Chunk80) (validRange_list (a := 88) (b := 96) shortCheck29Chunk88)
theorem shortCheck29Range96_112 : validRange shortCheck29 96 112 := validRange_join (validRange_list (a := 96) (b := 104) shortCheck29Chunk96) (validRange_list (a := 104) (b := 112) shortCheck29Chunk104)
theorem shortCheck29Range112_128 : validRange shortCheck29 112 128 := validRange_join (validRange_list (a := 112) (b := 120) shortCheck29Chunk112) (validRange_list (a := 120) (b := 128) shortCheck29Chunk120)
theorem shortCheck29Range128_144 : validRange shortCheck29 128 144 := validRange_join (validRange_list (a := 128) (b := 136) shortCheck29Chunk128) (validRange_list (a := 136) (b := 144) shortCheck29Chunk136)
theorem shortCheck29Range144_160 : validRange shortCheck29 144 160 := validRange_join (validRange_list (a := 144) (b := 152) shortCheck29Chunk144) (validRange_list (a := 152) (b := 160) shortCheck29Chunk152)
theorem shortCheck29Range160_176 : validRange shortCheck29 160 176 := validRange_join (validRange_list (a := 160) (b := 168) shortCheck29Chunk160) (validRange_list (a := 168) (b := 176) shortCheck29Chunk168)
theorem shortCheck29Range176_192 : validRange shortCheck29 176 192 := validRange_join (validRange_list (a := 176) (b := 184) shortCheck29Chunk176) (validRange_list (a := 184) (b := 192) shortCheck29Chunk184)
theorem shortCheck29Range0_32 : validRange shortCheck29 0 32 := validRange_join shortCheck29Range0_16 shortCheck29Range16_32
theorem shortCheck29Range32_64 : validRange shortCheck29 32 64 := validRange_join shortCheck29Range32_48 shortCheck29Range48_64
theorem shortCheck29Range64_96 : validRange shortCheck29 64 96 := validRange_join shortCheck29Range64_80 shortCheck29Range80_96
theorem shortCheck29Range96_128 : validRange shortCheck29 96 128 := validRange_join shortCheck29Range96_112 shortCheck29Range112_128
theorem shortCheck29Range128_160 : validRange shortCheck29 128 160 := validRange_join shortCheck29Range128_144 shortCheck29Range144_160
theorem shortCheck29Range160_192 : validRange shortCheck29 160 192 := validRange_join shortCheck29Range160_176 shortCheck29Range176_192
theorem shortCheck29Range0_64 : validRange shortCheck29 0 64 := validRange_join shortCheck29Range0_32 shortCheck29Range32_64
theorem shortCheck29Range64_128 : validRange shortCheck29 64 128 := validRange_join shortCheck29Range64_96 shortCheck29Range96_128
theorem shortCheck29Range128_192 : validRange shortCheck29 128 192 := validRange_join shortCheck29Range128_160 shortCheck29Range160_192
theorem shortCheck29Range0_128 : validRange shortCheck29 0 128 := validRange_join shortCheck29Range0_64 shortCheck29Range64_128
theorem shortCheck29Range0_192 : validRange shortCheck29 0 192 := validRange_join shortCheck29Range0_128 shortCheck29Range128_192

theorem shortChecked29 (k : ℕ) (hk : k < 192) : calcShort29 k ≤ shortTick29 k :=
  of_decide_eq_true (shortCheck29Range0_192 k (Nat.zero_le k) hk)

theorem allEndpointTicks29
    (hl : ∀ k : ℕ, 192 ≤ k → k < 440 → calcLeft29 k ≤ leftTick29 k)
    (hr : ∀ k : ℕ, 192 ≤ k → k < 440 → calcRight29 k ≤ rightTick29 k) : EndpointTicks29 :=
  ⟨noneChecked29, oneChecked29, shortChecked29, hl, hr⟩

end WideSpline29
