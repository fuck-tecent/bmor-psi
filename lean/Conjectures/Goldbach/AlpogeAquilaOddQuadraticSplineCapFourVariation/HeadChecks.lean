import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.NodeIndices
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.ValidRange

noncomputable section

namespace AquilaSpline
namespace NodeCert

open KernelCert

def oneValues : Array ℕ := #[
  0, 11652874885141659, 23122199646400166, 34507706216630787, 45840281257340342, 57091972672645549,
  68234572778003933, 79303074868967118, 90268509587558536, 101076364075929400, 111740097191940306, 122250117071148525,
  132592188460243043, 142772139321739018, 152792781972928474, 162646168799136907, 172328217174573939, 181815913331444119,
  191128214049643316, 200264445891376508, 209221123214050549, 217997309557332631, 226593724896945312, 235001358215185900,
  243221131478937805, 251260371593156806, 259114374671529880, 266782562174218739, 274266450049443866, 281561921464850050,
  288664758921022633, 295577750740107048, 302300309125880260
]

def oneCheck (j : ℕ) := fieldTick wide wide wide (sampleV wide j) 1 == oneValues[j]?.getD 0

def shortCheck (k : ℕ) := decide (calcShort k ≤ Mesh.shortTick k)

set_option maxRecDepth 16384 in
theorem noneChecked : calcNone ≤ Mesh.noneTick := by decide +kernel

set_option maxRecDepth 16384 in
theorem oneCheckChunk0 : (List.range (2-0)).all (fun j ↦ oneCheck (0+j)) = true := by decide +kernel

set_option maxRecDepth 16384 in
theorem oneCheckChunk2 : (List.range (4-2)).all (fun j ↦ oneCheck (2+j)) = true := by decide +kernel

set_option maxRecDepth 16384 in
theorem oneCheckChunk4 : (List.range (6-4)).all (fun j ↦ oneCheck (4+j)) = true := by decide +kernel

set_option maxRecDepth 16384 in
theorem oneCheckChunk6 : (List.range (8-6)).all (fun j ↦ oneCheck (6+j)) = true := by decide +kernel

set_option maxRecDepth 16384 in
theorem oneCheckChunk8 : (List.range (10-8)).all (fun j ↦ oneCheck (8+j)) = true := by decide +kernel

set_option maxRecDepth 16384 in
theorem oneCheckChunk10 : (List.range (12-10)).all (fun j ↦ oneCheck (10+j)) = true := by decide +kernel

set_option maxRecDepth 16384 in
theorem oneCheckChunk12 : (List.range (14-12)).all (fun j ↦ oneCheck (12+j)) = true := by decide +kernel

set_option maxRecDepth 16384 in
theorem oneCheckChunk14 : (List.range (16-14)).all (fun j ↦ oneCheck (14+j)) = true := by decide +kernel

set_option maxRecDepth 16384 in
theorem oneCheckChunk16 : (List.range (18-16)).all (fun j ↦ oneCheck (16+j)) = true := by decide +kernel

set_option maxRecDepth 16384 in
theorem oneCheckChunk18 : (List.range (20-18)).all (fun j ↦ oneCheck (18+j)) = true := by decide +kernel

set_option maxRecDepth 16384 in
theorem oneCheckChunk20 : (List.range (22-20)).all (fun j ↦ oneCheck (20+j)) = true := by decide +kernel

set_option maxRecDepth 16384 in
theorem oneCheckChunk22 : (List.range (24-22)).all (fun j ↦ oneCheck (22+j)) = true := by decide +kernel

set_option maxRecDepth 16384 in
theorem oneCheckChunk24 : (List.range (26-24)).all (fun j ↦ oneCheck (24+j)) = true := by decide +kernel

set_option maxRecDepth 16384 in
theorem oneCheckChunk26 : (List.range (28-26)).all (fun j ↦ oneCheck (26+j)) = true := by decide +kernel

set_option maxRecDepth 16384 in
theorem oneCheckChunk28 : (List.range (30-28)).all (fun j ↦ oneCheck (28+j)) = true := by decide +kernel

set_option maxRecDepth 16384 in
theorem oneCheckChunk30 : (List.range (32-30)).all (fun j ↦ oneCheck (30+j)) = true := by decide +kernel

set_option maxRecDepth 16384 in
theorem oneCheckChunk32 : (List.range (33-32)).all (fun j ↦ oneCheck (32+j)) = true := by decide +kernel

theorem oneCheckRange0_4 : validRange oneCheck 0 4 := validRange_join (validRange_list (a := 0) (b := 2) oneCheckChunk0) (validRange_list (a := 2) (b := 4) oneCheckChunk2)

theorem oneCheckRange4_8 : validRange oneCheck 4 8 := validRange_join (validRange_list (a := 4) (b := 6) oneCheckChunk4) (validRange_list (a := 6) (b := 8) oneCheckChunk6)

theorem oneCheckRange8_12 : validRange oneCheck 8 12 := validRange_join (validRange_list (a := 8) (b := 10) oneCheckChunk8) (validRange_list (a := 10) (b := 12) oneCheckChunk10)

theorem oneCheckRange12_16 : validRange oneCheck 12 16 := validRange_join (validRange_list (a := 12) (b := 14) oneCheckChunk12) (validRange_list (a := 14) (b := 16) oneCheckChunk14)

theorem oneCheckRange16_20 : validRange oneCheck 16 20 := validRange_join (validRange_list (a := 16) (b := 18) oneCheckChunk16) (validRange_list (a := 18) (b := 20) oneCheckChunk18)

theorem oneCheckRange20_24 : validRange oneCheck 20 24 := validRange_join (validRange_list (a := 20) (b := 22) oneCheckChunk20) (validRange_list (a := 22) (b := 24) oneCheckChunk22)

theorem oneCheckRange24_28 : validRange oneCheck 24 28 := validRange_join (validRange_list (a := 24) (b := 26) oneCheckChunk24) (validRange_list (a := 26) (b := 28) oneCheckChunk26)

theorem oneCheckRange28_32 : validRange oneCheck 28 32 := validRange_join (validRange_list (a := 28) (b := 30) oneCheckChunk28) (validRange_list (a := 30) (b := 32) oneCheckChunk30)

theorem oneCheckRange0_8 : validRange oneCheck 0 8 := validRange_join (oneCheckRange0_4) (oneCheckRange4_8)

theorem oneCheckRange8_16 : validRange oneCheck 8 16 := validRange_join (oneCheckRange8_12) (oneCheckRange12_16)

theorem oneCheckRange16_24 : validRange oneCheck 16 24 := validRange_join (oneCheckRange16_20) (oneCheckRange20_24)

theorem oneCheckRange24_32 : validRange oneCheck 24 32 := validRange_join (oneCheckRange24_28) (oneCheckRange28_32)

theorem oneCheckRange0_16 : validRange oneCheck 0 16 := validRange_join (oneCheckRange0_8) (oneCheckRange8_16)

theorem oneCheckRange16_32 : validRange oneCheck 16 32 := validRange_join (oneCheckRange16_24) (oneCheckRange24_32)

theorem oneCheckRange0_32 : validRange oneCheck 0 32 := validRange_join (oneCheckRange0_16) (oneCheckRange16_32)

theorem oneCheckRange0_33 : validRange oneCheck 0 33 := validRange_join (oneCheckRange0_32) (validRange_list (a := 32) (b := 33) oneCheckChunk32)

theorem oneTickValue (j : ℕ) (hj : j < 33) : fieldTick wide wide wide (sampleV wide j) 1 = oneValues[j]?.getD 0 :=
  beq_iff_eq.mp (oneCheckRange0_33 j (Nat.zero_le j) hj)

theorem hatTick_congr {a b : ℕ → ℕ} (h : ∀ j, j < 33 → a j = b j) : hatTick a = hatTick b := by
  unfold hatTick
  apply congrArg (fun t : ℕ ↦ ceilDiv t normUnit)
  apply Finset.sum_congr rfl
  intro j hj
  rw [h j (Finset.mem_range.mp hj)]

set_option maxRecDepth 16384 in
theorem oneChecked : calcOne ≤ Mesh.oneTick := by
  have he : calcOne = hatTick (fun j ↦ oneValues[j]?.getD 0) := hatTick_congr oneTickValue
  rw [he]
  decide +kernel

set_option maxRecDepth 16384 in
theorem shortCheckChunk0 : (List.range (8-0)).all (fun j ↦ shortCheck (0+j)) = true := by decide +kernel

set_option maxRecDepth 16384 in
theorem shortCheckChunk8 : (List.range (16-8)).all (fun j ↦ shortCheck (8+j)) = true := by decide +kernel

set_option maxRecDepth 16384 in
theorem shortCheckChunk16 : (List.range (24-16)).all (fun j ↦ shortCheck (16+j)) = true := by decide +kernel

set_option maxRecDepth 16384 in
theorem shortCheckChunk24 : (List.range (32-24)).all (fun j ↦ shortCheck (24+j)) = true := by decide +kernel

set_option maxRecDepth 16384 in
theorem shortCheckChunk32 : (List.range (40-32)).all (fun j ↦ shortCheck (32+j)) = true := by decide +kernel

set_option maxRecDepth 16384 in
theorem shortCheckChunk40 : (List.range (48-40)).all (fun j ↦ shortCheck (40+j)) = true := by decide +kernel

set_option maxRecDepth 16384 in
theorem shortCheckChunk48 : (List.range (56-48)).all (fun j ↦ shortCheck (48+j)) = true := by decide +kernel

set_option maxRecDepth 16384 in
theorem shortCheckChunk56 : (List.range (64-56)).all (fun j ↦ shortCheck (56+j)) = true := by decide +kernel

set_option maxRecDepth 16384 in
theorem shortCheckChunk64 : (List.range (72-64)).all (fun j ↦ shortCheck (64+j)) = true := by decide +kernel

set_option maxRecDepth 16384 in
theorem shortCheckChunk72 : (List.range (80-72)).all (fun j ↦ shortCheck (72+j)) = true := by decide +kernel

set_option maxRecDepth 16384 in
theorem shortCheckChunk80 : (List.range (88-80)).all (fun j ↦ shortCheck (80+j)) = true := by decide +kernel

set_option maxRecDepth 16384 in
theorem shortCheckChunk88 : (List.range (96-88)).all (fun j ↦ shortCheck (88+j)) = true := by decide +kernel

set_option maxRecDepth 16384 in
theorem shortCheckChunk96 : (List.range (104-96)).all (fun j ↦ shortCheck (96+j)) = true := by decide +kernel

set_option maxRecDepth 16384 in
theorem shortCheckChunk104 : (List.range (112-104)).all (fun j ↦ shortCheck (104+j)) = true := by decide +kernel

set_option maxRecDepth 16384 in
theorem shortCheckChunk112 : (List.range (120-112)).all (fun j ↦ shortCheck (112+j)) = true := by decide +kernel

set_option maxRecDepth 16384 in
theorem shortCheckChunk120 : (List.range (128-120)).all (fun j ↦ shortCheck (120+j)) = true := by decide +kernel

set_option maxRecDepth 16384 in
theorem shortCheckChunk128 : (List.range (136-128)).all (fun j ↦ shortCheck (128+j)) = true := by decide +kernel

set_option maxRecDepth 16384 in
theorem shortCheckChunk136 : (List.range (144-136)).all (fun j ↦ shortCheck (136+j)) = true := by decide +kernel

set_option maxRecDepth 16384 in
theorem shortCheckChunk144 : (List.range (152-144)).all (fun j ↦ shortCheck (144+j)) = true := by decide +kernel

set_option maxRecDepth 16384 in
theorem shortCheckChunk152 : (List.range (160-152)).all (fun j ↦ shortCheck (152+j)) = true := by decide +kernel

set_option maxRecDepth 16384 in
theorem shortCheckChunk160 : (List.range (168-160)).all (fun j ↦ shortCheck (160+j)) = true := by decide +kernel

set_option maxRecDepth 16384 in
theorem shortCheckChunk168 : (List.range (176-168)).all (fun j ↦ shortCheck (168+j)) = true := by decide +kernel

set_option maxRecDepth 16384 in
theorem shortCheckChunk176 : (List.range (184-176)).all (fun j ↦ shortCheck (176+j)) = true := by decide +kernel

set_option maxRecDepth 16384 in
theorem shortCheckChunk184 : (List.range (192-184)).all (fun j ↦ shortCheck (184+j)) = true := by decide +kernel

theorem shortCheckRange0_16 : validRange shortCheck 0 16 := validRange_join (validRange_list (a := 0) (b := 8) shortCheckChunk0) (validRange_list (a := 8) (b := 16) shortCheckChunk8)

theorem shortCheckRange16_32 : validRange shortCheck 16 32 := validRange_join (validRange_list (a := 16) (b := 24) shortCheckChunk16) (validRange_list (a := 24) (b := 32) shortCheckChunk24)

theorem shortCheckRange32_48 : validRange shortCheck 32 48 := validRange_join (validRange_list (a := 32) (b := 40) shortCheckChunk32) (validRange_list (a := 40) (b := 48) shortCheckChunk40)

theorem shortCheckRange48_64 : validRange shortCheck 48 64 := validRange_join (validRange_list (a := 48) (b := 56) shortCheckChunk48) (validRange_list (a := 56) (b := 64) shortCheckChunk56)

theorem shortCheckRange64_80 : validRange shortCheck 64 80 := validRange_join (validRange_list (a := 64) (b := 72) shortCheckChunk64) (validRange_list (a := 72) (b := 80) shortCheckChunk72)

theorem shortCheckRange80_96 : validRange shortCheck 80 96 := validRange_join (validRange_list (a := 80) (b := 88) shortCheckChunk80) (validRange_list (a := 88) (b := 96) shortCheckChunk88)

theorem shortCheckRange96_112 : validRange shortCheck 96 112 := validRange_join (validRange_list (a := 96) (b := 104) shortCheckChunk96) (validRange_list (a := 104) (b := 112) shortCheckChunk104)

theorem shortCheckRange112_128 : validRange shortCheck 112 128 := validRange_join (validRange_list (a := 112) (b := 120) shortCheckChunk112) (validRange_list (a := 120) (b := 128) shortCheckChunk120)

theorem shortCheckRange128_144 : validRange shortCheck 128 144 := validRange_join (validRange_list (a := 128) (b := 136) shortCheckChunk128) (validRange_list (a := 136) (b := 144) shortCheckChunk136)

theorem shortCheckRange144_160 : validRange shortCheck 144 160 := validRange_join (validRange_list (a := 144) (b := 152) shortCheckChunk144) (validRange_list (a := 152) (b := 160) shortCheckChunk152)

theorem shortCheckRange160_176 : validRange shortCheck 160 176 := validRange_join (validRange_list (a := 160) (b := 168) shortCheckChunk160) (validRange_list (a := 168) (b := 176) shortCheckChunk168)

theorem shortCheckRange176_192 : validRange shortCheck 176 192 := validRange_join (validRange_list (a := 176) (b := 184) shortCheckChunk176) (validRange_list (a := 184) (b := 192) shortCheckChunk184)

theorem shortCheckRange0_32 : validRange shortCheck 0 32 := validRange_join (shortCheckRange0_16) (shortCheckRange16_32)

theorem shortCheckRange32_64 : validRange shortCheck 32 64 := validRange_join (shortCheckRange32_48) (shortCheckRange48_64)

theorem shortCheckRange64_96 : validRange shortCheck 64 96 := validRange_join (shortCheckRange64_80) (shortCheckRange80_96)

theorem shortCheckRange96_128 : validRange shortCheck 96 128 := validRange_join (shortCheckRange96_112) (shortCheckRange112_128)

theorem shortCheckRange128_160 : validRange shortCheck 128 160 := validRange_join (shortCheckRange128_144) (shortCheckRange144_160)

theorem shortCheckRange160_192 : validRange shortCheck 160 192 := validRange_join (shortCheckRange160_176) (shortCheckRange176_192)

theorem shortCheckRange0_64 : validRange shortCheck 0 64 := validRange_join (shortCheckRange0_32) (shortCheckRange32_64)

theorem shortCheckRange64_128 : validRange shortCheck 64 128 := validRange_join (shortCheckRange64_96) (shortCheckRange96_128)

theorem shortCheckRange128_192 : validRange shortCheck 128 192 := validRange_join (shortCheckRange128_160) (shortCheckRange160_192)

theorem shortCheckRange0_128 : validRange shortCheck 0 128 := validRange_join (shortCheckRange0_64) (shortCheckRange64_128)

theorem shortCheckRange0_192 : validRange shortCheck 0 192 := validRange_join (shortCheckRange0_128) (shortCheckRange128_192)

theorem shortChecked (k : ℕ) (hk : k < 192) : calcShort k ≤ Mesh.shortTick k :=
  of_decide_eq_true (shortCheckRange0_192 k (Nat.zero_le k) hk)

theorem allEndpointTicks
    (hl : ∀ k : ℕ, 192 ≤ k → k < 456 → calcLeft k ≤ Mesh.leftTick k)
    (hr : ∀ k : ℕ, 192 ≤ k → k < 456 → calcRight k ≤ Mesh.rightTick k) : EndpointTicks :=
  ⟨noneChecked,oneChecked,shortChecked,hl,hr⟩

end NodeCert
end AquilaSpline
