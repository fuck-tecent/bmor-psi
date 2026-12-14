import Conjectures.Goldbach.AlpogeAquilaFixedWideSplineFiniteRankVariation.NodeTicksG
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.ValidRange

noncomputable section

namespace AquilaSpline
namespace FiniteWideG

open KernelCert

open NodeCert

def oneValuesG : Array ℕ := #[
  0, 12604736582752061, 25124155977778328, 37597824219578984, 50019870416741340, 62370520140798248,
  74633942356740307, 86809529024042738, 98874450087103281, 110805533120955920, 122589567614894953, 134213920774592508,
  145667170477772322, 156937595740168210, 168013593070893581, 178886744641215733, 189547937975320207, 199983385997791956,
  210191433805542614, 220165383482435268, 229894035286737100, 239376488568404656, 248609744439650548, 257586417105161670,
  266304928625337715, 274765558327385603, 282964658701129778, 290900185030928453, 298574681466642688, 305987494943926727,
  313137068542826092, 320027020958509873, 326658676615474160
]

def oneCheckG (j : ℕ) := fieldTickG wide wide wide (sampleV wide j) 1 == oneValuesG[j]?.getD 0

def dyadicShortCheckG (i : ℕ) := decide (calcDyadicShortG i ≤ dyadicShortTickG i)

def shortCheckG (k : ℕ) := decide (calcShortG k ≤ shortTickG k)

set_option maxRecDepth 16384 in
theorem noneCheckedG : calcNoneG ≤ noneTickG := by decide +kernel

set_option maxRecDepth 16384 in
theorem oneCheckChunkG0 : (List.range (2-0)).all (fun j ↦ oneCheckG (0+j)) = true := by decide +kernel

set_option maxRecDepth 16384 in
theorem oneCheckChunkG2 : (List.range (4-2)).all (fun j ↦ oneCheckG (2+j)) = true := by decide +kernel

set_option maxRecDepth 16384 in
theorem oneCheckChunkG4 : (List.range (6-4)).all (fun j ↦ oneCheckG (4+j)) = true := by decide +kernel

set_option maxRecDepth 16384 in
theorem oneCheckChunkG6 : (List.range (8-6)).all (fun j ↦ oneCheckG (6+j)) = true := by decide +kernel

set_option maxRecDepth 16384 in
theorem oneCheckChunkG8 : (List.range (10-8)).all (fun j ↦ oneCheckG (8+j)) = true := by decide +kernel

set_option maxRecDepth 16384 in
theorem oneCheckChunkG10 : (List.range (12-10)).all (fun j ↦ oneCheckG (10+j)) = true := by decide +kernel

set_option maxRecDepth 16384 in
theorem oneCheckChunkG12 : (List.range (14-12)).all (fun j ↦ oneCheckG (12+j)) = true := by decide +kernel

set_option maxRecDepth 16384 in
theorem oneCheckChunkG14 : (List.range (16-14)).all (fun j ↦ oneCheckG (14+j)) = true := by decide +kernel

set_option maxRecDepth 16384 in
theorem oneCheckChunkG16 : (List.range (18-16)).all (fun j ↦ oneCheckG (16+j)) = true := by decide +kernel

set_option maxRecDepth 16384 in
theorem oneCheckChunkG18 : (List.range (20-18)).all (fun j ↦ oneCheckG (18+j)) = true := by decide +kernel

set_option maxRecDepth 16384 in
theorem oneCheckChunkG20 : (List.range (22-20)).all (fun j ↦ oneCheckG (20+j)) = true := by decide +kernel

set_option maxRecDepth 16384 in
theorem oneCheckChunkG22 : (List.range (24-22)).all (fun j ↦ oneCheckG (22+j)) = true := by decide +kernel

set_option maxRecDepth 16384 in
theorem oneCheckChunkG24 : (List.range (26-24)).all (fun j ↦ oneCheckG (24+j)) = true := by decide +kernel

set_option maxRecDepth 16384 in
theorem oneCheckChunkG26 : (List.range (28-26)).all (fun j ↦ oneCheckG (26+j)) = true := by decide +kernel

set_option maxRecDepth 16384 in
theorem oneCheckChunkG28 : (List.range (30-28)).all (fun j ↦ oneCheckG (28+j)) = true := by decide +kernel

set_option maxRecDepth 16384 in
theorem oneCheckChunkG30 : (List.range (32-30)).all (fun j ↦ oneCheckG (30+j)) = true := by decide +kernel

set_option maxRecDepth 16384 in
theorem oneCheckChunkG32 : (List.range (33-32)).all (fun j ↦ oneCheckG (32+j)) = true := by decide +kernel

theorem oneCheckRangeG0_4 : validRange oneCheckG 0 4 := validRange_join (validRange_list (a := 0) (b := 2) oneCheckChunkG0) (validRange_list (a := 2) (b := 4) oneCheckChunkG2)
theorem oneCheckRangeG4_8 : validRange oneCheckG 4 8 := validRange_join (validRange_list (a := 4) (b := 6) oneCheckChunkG4) (validRange_list (a := 6) (b := 8) oneCheckChunkG6)
theorem oneCheckRangeG8_12 : validRange oneCheckG 8 12 := validRange_join (validRange_list (a := 8) (b := 10) oneCheckChunkG8) (validRange_list (a := 10) (b := 12) oneCheckChunkG10)
theorem oneCheckRangeG12_16 : validRange oneCheckG 12 16 := validRange_join (validRange_list (a := 12) (b := 14) oneCheckChunkG12) (validRange_list (a := 14) (b := 16) oneCheckChunkG14)
theorem oneCheckRangeG16_20 : validRange oneCheckG 16 20 := validRange_join (validRange_list (a := 16) (b := 18) oneCheckChunkG16) (validRange_list (a := 18) (b := 20) oneCheckChunkG18)
theorem oneCheckRangeG20_24 : validRange oneCheckG 20 24 := validRange_join (validRange_list (a := 20) (b := 22) oneCheckChunkG20) (validRange_list (a := 22) (b := 24) oneCheckChunkG22)
theorem oneCheckRangeG24_28 : validRange oneCheckG 24 28 := validRange_join (validRange_list (a := 24) (b := 26) oneCheckChunkG24) (validRange_list (a := 26) (b := 28) oneCheckChunkG26)
theorem oneCheckRangeG28_32 : validRange oneCheckG 28 32 := validRange_join (validRange_list (a := 28) (b := 30) oneCheckChunkG28) (validRange_list (a := 30) (b := 32) oneCheckChunkG30)
theorem oneCheckRangeG0_8 : validRange oneCheckG 0 8 := validRange_join oneCheckRangeG0_4 oneCheckRangeG4_8
theorem oneCheckRangeG8_16 : validRange oneCheckG 8 16 := validRange_join oneCheckRangeG8_12 oneCheckRangeG12_16
theorem oneCheckRangeG16_24 : validRange oneCheckG 16 24 := validRange_join oneCheckRangeG16_20 oneCheckRangeG20_24
theorem oneCheckRangeG24_32 : validRange oneCheckG 24 32 := validRange_join oneCheckRangeG24_28 oneCheckRangeG28_32
theorem oneCheckRangeG0_16 : validRange oneCheckG 0 16 := validRange_join oneCheckRangeG0_8 oneCheckRangeG8_16
theorem oneCheckRangeG16_32 : validRange oneCheckG 16 32 := validRange_join oneCheckRangeG16_24 oneCheckRangeG24_32
theorem oneCheckRangeG0_32 : validRange oneCheckG 0 32 := validRange_join oneCheckRangeG0_16 oneCheckRangeG16_32
theorem oneCheckRangeG0_33 : validRange oneCheckG 0 33 := validRange_join oneCheckRangeG0_32 (validRange_list (a := 32) (b := 33) oneCheckChunkG32)

theorem oneTickValueG (j : ℕ) (hj : j < 33) : fieldTickG wide wide wide (sampleV wide j) 1 = oneValuesG[j]?.getD 0 :=
  beq_iff_eq.mp (oneCheckRangeG0_33 j (Nat.zero_le j) hj)

theorem hatTick_congr_G {a b : ℕ → ℕ} (h : ∀ j, j < 33 → a j = b j) : hatTick a = hatTick b := by
  unfold hatTick
  apply congrArg (fun t : ℕ ↦ ceilDiv t normUnit)
  apply Finset.sum_congr rfl
  intro j hj
  rw [h j (Finset.mem_range.mp hj)]

set_option maxRecDepth 16384 in
theorem oneCheckedG : calcOneG ≤ oneTickG := by
  have he : calcOneG = hatTick (fun j ↦ oneValuesG[j]?.getD 0) := hatTick_congr_G oneTickValueG
  rw [he]
  decide +kernel

set_option maxRecDepth 16384 in
theorem dyadicShortCheckedG : ∀ i : ℕ, i < 6 → calcDyadicShortG i ≤ dyadicShortTickG i := by
  have h : (List.range 6).all dyadicShortCheckG = true := by decide +kernel
  intro i hi
  exact of_decide_eq_true (List.all_eq_true.mp h i (List.mem_range.mpr hi))

set_option maxRecDepth 16384 in
theorem shortCheckChunkG0 : (List.range (8-0)).all (fun j ↦ shortCheckG (0+j)) = true := by decide +kernel

set_option maxRecDepth 16384 in
theorem shortCheckChunkG8 : (List.range (16-8)).all (fun j ↦ shortCheckG (8+j)) = true := by decide +kernel

set_option maxRecDepth 16384 in
theorem shortCheckChunkG16 : (List.range (24-16)).all (fun j ↦ shortCheckG (16+j)) = true := by decide +kernel

set_option maxRecDepth 16384 in
theorem shortCheckChunkG24 : (List.range (32-24)).all (fun j ↦ shortCheckG (24+j)) = true := by decide +kernel

set_option maxRecDepth 16384 in
theorem shortCheckChunkG32 : (List.range (40-32)).all (fun j ↦ shortCheckG (32+j)) = true := by decide +kernel

set_option maxRecDepth 16384 in
theorem shortCheckChunkG40 : (List.range (48-40)).all (fun j ↦ shortCheckG (40+j)) = true := by decide +kernel

set_option maxRecDepth 16384 in
theorem shortCheckChunkG48 : (List.range (56-48)).all (fun j ↦ shortCheckG (48+j)) = true := by decide +kernel

set_option maxRecDepth 16384 in
theorem shortCheckChunkG56 : (List.range (64-56)).all (fun j ↦ shortCheckG (56+j)) = true := by decide +kernel

set_option maxRecDepth 16384 in
theorem shortCheckChunkG64 : (List.range (72-64)).all (fun j ↦ shortCheckG (64+j)) = true := by decide +kernel

set_option maxRecDepth 16384 in
theorem shortCheckChunkG72 : (List.range (80-72)).all (fun j ↦ shortCheckG (72+j)) = true := by decide +kernel

set_option maxRecDepth 16384 in
theorem shortCheckChunkG80 : (List.range (88-80)).all (fun j ↦ shortCheckG (80+j)) = true := by decide +kernel

set_option maxRecDepth 16384 in
theorem shortCheckChunkG88 : (List.range (96-88)).all (fun j ↦ shortCheckG (88+j)) = true := by decide +kernel

set_option maxRecDepth 16384 in
theorem shortCheckChunkG96 : (List.range (104-96)).all (fun j ↦ shortCheckG (96+j)) = true := by decide +kernel

set_option maxRecDepth 16384 in
theorem shortCheckChunkG104 : (List.range (112-104)).all (fun j ↦ shortCheckG (104+j)) = true := by decide +kernel

set_option maxRecDepth 16384 in
theorem shortCheckChunkG112 : (List.range (120-112)).all (fun j ↦ shortCheckG (112+j)) = true := by decide +kernel

set_option maxRecDepth 16384 in
theorem shortCheckChunkG120 : (List.range (128-120)).all (fun j ↦ shortCheckG (120+j)) = true := by decide +kernel

set_option maxRecDepth 16384 in
theorem shortCheckChunkG128 : (List.range (136-128)).all (fun j ↦ shortCheckG (128+j)) = true := by decide +kernel

set_option maxRecDepth 16384 in
theorem shortCheckChunkG136 : (List.range (144-136)).all (fun j ↦ shortCheckG (136+j)) = true := by decide +kernel

set_option maxRecDepth 16384 in
theorem shortCheckChunkG144 : (List.range (152-144)).all (fun j ↦ shortCheckG (144+j)) = true := by decide +kernel

set_option maxRecDepth 16384 in
theorem shortCheckChunkG152 : (List.range (160-152)).all (fun j ↦ shortCheckG (152+j)) = true := by decide +kernel

set_option maxRecDepth 16384 in
theorem shortCheckChunkG160 : (List.range (168-160)).all (fun j ↦ shortCheckG (160+j)) = true := by decide +kernel

set_option maxRecDepth 16384 in
theorem shortCheckChunkG168 : (List.range (176-168)).all (fun j ↦ shortCheckG (168+j)) = true := by decide +kernel

set_option maxRecDepth 16384 in
theorem shortCheckChunkG176 : (List.range (184-176)).all (fun j ↦ shortCheckG (176+j)) = true := by decide +kernel

set_option maxRecDepth 16384 in
theorem shortCheckChunkG184 : (List.range (192-184)).all (fun j ↦ shortCheckG (184+j)) = true := by decide +kernel

theorem shortCheckRangeG0_16 : validRange shortCheckG 0 16 := validRange_join (validRange_list (a := 0) (b := 8) shortCheckChunkG0) (validRange_list (a := 8) (b := 16) shortCheckChunkG8)
theorem shortCheckRangeG16_32 : validRange shortCheckG 16 32 := validRange_join (validRange_list (a := 16) (b := 24) shortCheckChunkG16) (validRange_list (a := 24) (b := 32) shortCheckChunkG24)
theorem shortCheckRangeG32_48 : validRange shortCheckG 32 48 := validRange_join (validRange_list (a := 32) (b := 40) shortCheckChunkG32) (validRange_list (a := 40) (b := 48) shortCheckChunkG40)
theorem shortCheckRangeG48_64 : validRange shortCheckG 48 64 := validRange_join (validRange_list (a := 48) (b := 56) shortCheckChunkG48) (validRange_list (a := 56) (b := 64) shortCheckChunkG56)
theorem shortCheckRangeG64_80 : validRange shortCheckG 64 80 := validRange_join (validRange_list (a := 64) (b := 72) shortCheckChunkG64) (validRange_list (a := 72) (b := 80) shortCheckChunkG72)
theorem shortCheckRangeG80_96 : validRange shortCheckG 80 96 := validRange_join (validRange_list (a := 80) (b := 88) shortCheckChunkG80) (validRange_list (a := 88) (b := 96) shortCheckChunkG88)
theorem shortCheckRangeG96_112 : validRange shortCheckG 96 112 := validRange_join (validRange_list (a := 96) (b := 104) shortCheckChunkG96) (validRange_list (a := 104) (b := 112) shortCheckChunkG104)
theorem shortCheckRangeG112_128 : validRange shortCheckG 112 128 := validRange_join (validRange_list (a := 112) (b := 120) shortCheckChunkG112) (validRange_list (a := 120) (b := 128) shortCheckChunkG120)
theorem shortCheckRangeG128_144 : validRange shortCheckG 128 144 := validRange_join (validRange_list (a := 128) (b := 136) shortCheckChunkG128) (validRange_list (a := 136) (b := 144) shortCheckChunkG136)
theorem shortCheckRangeG144_160 : validRange shortCheckG 144 160 := validRange_join (validRange_list (a := 144) (b := 152) shortCheckChunkG144) (validRange_list (a := 152) (b := 160) shortCheckChunkG152)
theorem shortCheckRangeG160_176 : validRange shortCheckG 160 176 := validRange_join (validRange_list (a := 160) (b := 168) shortCheckChunkG160) (validRange_list (a := 168) (b := 176) shortCheckChunkG168)
theorem shortCheckRangeG176_192 : validRange shortCheckG 176 192 := validRange_join (validRange_list (a := 176) (b := 184) shortCheckChunkG176) (validRange_list (a := 184) (b := 192) shortCheckChunkG184)
theorem shortCheckRangeG0_32 : validRange shortCheckG 0 32 := validRange_join shortCheckRangeG0_16 shortCheckRangeG16_32
theorem shortCheckRangeG32_64 : validRange shortCheckG 32 64 := validRange_join shortCheckRangeG32_48 shortCheckRangeG48_64
theorem shortCheckRangeG64_96 : validRange shortCheckG 64 96 := validRange_join shortCheckRangeG64_80 shortCheckRangeG80_96
theorem shortCheckRangeG96_128 : validRange shortCheckG 96 128 := validRange_join shortCheckRangeG96_112 shortCheckRangeG112_128
theorem shortCheckRangeG128_160 : validRange shortCheckG 128 160 := validRange_join shortCheckRangeG128_144 shortCheckRangeG144_160
theorem shortCheckRangeG160_192 : validRange shortCheckG 160 192 := validRange_join shortCheckRangeG160_176 shortCheckRangeG176_192
theorem shortCheckRangeG0_64 : validRange shortCheckG 0 64 := validRange_join shortCheckRangeG0_32 shortCheckRangeG32_64
theorem shortCheckRangeG64_128 : validRange shortCheckG 64 128 := validRange_join shortCheckRangeG64_96 shortCheckRangeG96_128
theorem shortCheckRangeG128_192 : validRange shortCheckG 128 192 := validRange_join shortCheckRangeG128_160 shortCheckRangeG160_192
theorem shortCheckRangeG0_128 : validRange shortCheckG 0 128 := validRange_join shortCheckRangeG0_64 shortCheckRangeG64_128
theorem shortCheckRangeG0_192 : validRange shortCheckG 0 192 := validRange_join shortCheckRangeG0_128 shortCheckRangeG128_192

theorem shortCheckedG (k : ℕ) (hk : k < 192) : calcShortG k ≤ shortTickG k :=
  of_decide_eq_true (shortCheckRangeG0_192 k (Nat.zero_le k) hk)

theorem allEndpointTicksG
    (hl : ∀ k : ℕ, 192 ≤ k → k < 456 → calcLeftG k ≤ leftTickG k)
    (hr : ∀ k : ℕ, 192 ≤ k → k < 456 → calcRightG k ≤ rightTickG k) : EndpointTicksG :=
  ⟨noneCheckedG, oneCheckedG, dyadicShortCheckedG, shortCheckedG, hl, hr⟩

end FiniteWideG
end AquilaSpline
