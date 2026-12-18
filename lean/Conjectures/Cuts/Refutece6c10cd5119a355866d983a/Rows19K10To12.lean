import Conjectures.Cuts.Refutece6c10cd5119a355866d983a.Rows11K6To9

/-
Adapted from helpscott/erdos-672-lean d0ccc2c54899f5123578501929eca24dfcf9ae2e
(Next672 and Step672; parts adapt openai/math d8a83e95f2784780115951f4e26343f0de305676, Apache-2.0,
and herakles-dev/erdos672-four-squares-lean 68adec55180c6103ac5511a5c91c84b25a5044f9, Apache-2.0).
SPDX-License-Identifier: Apache-2.0
Changes for Goldbach: port to v4.36.0, merge modules, use the accepted Oai14Beal modules.
-/

section

namespace Next672.Oct
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem class_13_10 : Classified 9 13 := by
  have fit : FitsRows 9 13 := by decide +kernel
  have h0 := start 9 13
  have h1 := extend fit h0 [2, 3, 5, 7] (seeds 9 13)
    ⟨53,4,16,0x80301050802040100000001040208050103080906060b020c040a090b0a05070007030c0c03070007050a0b090a040c020b06060908030105080204010000⟩ (by decide +kernel)
  exact finish fit h1 (by decide +kernel)
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem class_13_11 : Classified 10 13 := by
  have fit : FitsRows 10 13 := by decide +kernel
  have h0 := start 10 13
  have h1 := extend fit h0 [2, 3, 5, 7] (seeds 10 13)
    ⟨53,4,16,0x9080301050802040100000001040208050103080906060b020c040a090b0a05070007030c0c03070007050a0b090a040c020b06060908030105080204010000⟩ (by decide +kernel)
  exact finish fit h1 (by decide +kernel)
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem class_13_12 : Classified 11 13 := by
  have fit : FitsRows 11 13 := by decide +kernel
  have h0 := start 11 13
  have h1 := extend fit h0 [2, 3, 5, 7, 11] (seeds 11 13)
    ⟨53,4,16,0x609080301050802040100000001040208050103080906060b020c040a090b0a05070007030c0c03070007050a0b090a040c020b06060908030105080204010000⟩ (by decide +kernel)
  exact finish fit h1 (by decide +kernel)
end Next672.Oct

end

section

namespace Next672.Oct
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem class_13_6 : Classified 5 13 := by
  have fit : FitsRows 5 13 := by decide +kernel
  have h0 := start 5 13
  have h1 := extend fit h0 [2, 3, 5] (seeds 5 13)
    ⟨53,4,16,0x802040100000001040208050103080906060b020c040a090b0a05070007030c0c03070007050a0b090a040c020b06060908030105080204010000⟩ (by decide +kernel)
  exact finish fit h1 (by decide +kernel)
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem class_13_7 : Classified 6 13 := by
  have fit : FitsRows 6 13 := by decide +kernel
  have h0 := start 6 13
  have h1 := extend fit h0 [2, 3, 5] (seeds 6 13)
    ⟨53,4,16,0x50802040100000001040208050103080906060b020c040a090b0a05070007030c0c03070007050a0b090a040c020b06060908030105080204010000⟩ (by decide +kernel)
  exact finish fit h1 (by decide +kernel)
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem class_13_8 : Classified 7 13 := by
  have fit : FitsRows 7 13 := by decide +kernel
  have h0 := start 7 13
  have h1 := extend fit h0 [2, 3, 5, 7] (seeds 7 13)
    ⟨53,4,16,0x1050802040100000001040208050103080906060b020c040a090b0a05070007030c0c03070007050a0b090a040c020b06060908030105080204010000⟩ (by decide +kernel)
  exact finish fit h1 (by decide +kernel)
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem class_13_9 : Classified 8 13 := by
  have fit : FitsRows 8 13 := by decide +kernel
  have h0 := start 8 13
  have h1 := extend fit h0 [2, 3, 5, 7] (seeds 8 13)
    ⟨53,4,16,0x301050802040100000001040208050103080906060b020c040a090b0a05070007030c0c03070007050a0b090a040c020b06060908030105080204010000⟩ (by decide +kernel)
  exact finish fit h1 (by decide +kernel)
end Next672.Oct

end

section

namespace Next672.Oct
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem class_17_10 : Classified 9 17 := by
  have fit : FitsRows 9 17 := by decide +kernel
  have h0 := start 9 17
  have h1 := extend fit h0 [2, 3, 5, 7] (seeds 9 17)
    ⟨103,6,64,0x1030e0a0c0209010000000109020c0a0e03010d010b0e0f04040702080e0602100c070f0a100c0504050a0809030b09060f050706030d00000d0b081010080b0d00000d030607050f06090b0309080a0504050c100a0f070c1002060e08020704040f0e0b010d01030e0a0c0209010000⟩ (by decide +kernel)
  exact finish fit h1 (by decide +kernel)
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem class_17_11 : Classified 10 17 := by
  have fit : FitsRows 10 17 := by decide +kernel
  have h0 := start 10 17
  have h1 := extend fit h0 [2, 3, 5, 7] (seeds 10 17)
    ⟨103,6,64,0xd01030e0a0c0209010000000109020c0a0e03010d010b0e0f04040702080e0602100c070f0a100c0504050a0809030b09060f050706030d00000d0b081010080b0d00000d030607050f06090b0309080a0504050c100a0f070c1002060e08020704040f0e0b010d01030e0a0c0209010000⟩ (by decide +kernel)
  exact finish fit h1 (by decide +kernel)
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem class_17_12 : Classified 11 17 := by
  have fit : FitsRows 11 17 := by decide +kernel
  have h0 := start 11 17
  have h1 := extend fit h0 [2, 3, 5, 7, 11] (seeds 11 17)
    ⟨103,6,64,0x10d01030e0a0c0209010000000109020c0a0e03010d010b0e0f04040702080e0602100c070f0a100c0504050a0809030b09060f050706030d00000d0b081010080b0d00000d030607050f06090b0309080a0504050c100a0f070c1002060e08020704040f0e0b010d01030e0a0c0209010000⟩ (by decide +kernel)
  exact finish fit h1 (by decide +kernel)
end Next672.Oct

end

section

namespace Next672.Oct
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem class_17_6 : Classified 5 17 := by
  have fit : FitsRows 5 17 := by decide +kernel
  have h0 := start 5 17
  have h1 := extend fit h0 [2, 3, 5] (seeds 5 17)
    ⟨103,6,64,0xc0209010000000109020c0a0e03010d010b0e0f04040702080e0602100c070f0a100c0504050a0809030b09060f050706030d00000d0b081010080b0d00000d030607050f06090b0309080a0504050c100a0f070c1002060e08020704040f0e0b010d01030e0a0c0209010000⟩ (by decide +kernel)
  exact finish fit h1 (by decide +kernel)
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem class_17_7 : Classified 6 17 := by
  have fit : FitsRows 6 17 := by decide +kernel
  have h0 := start 6 17
  have h1 := extend fit h0 [2, 3, 5] (seeds 6 17)
    ⟨103,6,64,0xa0c0209010000000109020c0a0e03010d010b0e0f04040702080e0602100c070f0a100c0504050a0809030b09060f050706030d00000d0b081010080b0d00000d030607050f06090b0309080a0504050c100a0f070c1002060e08020704040f0e0b010d01030e0a0c0209010000⟩ (by decide +kernel)
  exact finish fit h1 (by decide +kernel)
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem class_17_8 : Classified 7 17 := by
  have fit : FitsRows 7 17 := by decide +kernel
  have h0 := start 7 17
  have h1 := extend fit h0 [2, 3, 5, 7] (seeds 7 17)
    ⟨103,6,64,0xe0a0c0209010000000109020c0a0e03010d010b0e0f04040702080e0602100c070f0a100c0504050a0809030b09060f050706030d00000d0b081010080b0d00000d030607050f06090b0309080a0504050c100a0f070c1002060e08020704040f0e0b010d01030e0a0c0209010000⟩ (by decide +kernel)
  exact finish fit h1 (by decide +kernel)
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem class_17_9 : Classified 8 17 := by
  have fit : FitsRows 8 17 := by decide +kernel
  have h0 := start 8 17
  have h1 := extend fit h0 [2, 3, 5, 7] (seeds 8 17)
    ⟨103,6,64,0x30e0a0c0209010000000109020c0a0e03010d010b0e0f04040702080e0602100c070f0a100c0504050a0809030b09060f050706030d00000d0b081010080b0d00000d030607050f06090b0309080a0504050c100a0f070c1002060e08020704040f0e0b010d01030e0a0c0209010000⟩ (by decide +kernel)
  exact finish fit h1 (by decide +kernel)
end Next672.Oct

end

section

namespace Next672.Oct
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem class_19_10 : Classified 9 19 := by
  have fit : FitsRows 9 19 := by decide +kernel
  have h0 := start 9 19
  have h1 := extend fit h0 [2, 3, 5, 7] (seeds 9 19)
    ⟨229,12,203,0x1203060a0b0209010000000109020b0a0603120c050b0b0701040b00080d0f06070c030c0808060205050e0c11010f09010e01100f070a08120d0c04010d090910091107040312060506030f120d10120e0203100c0a0b020d0f1102041103100f08000b11090e00000e100d04050702060e070a000a0411050a081212080a0511040a000a070e06020705040d100e00000e09110b00080f1003110402110f0d020b0a0c1003020e12100d120f030605061203040711091009090d01040c0d12080a070f10010e01090f01110c0e0505020608080c030c07060f0d08000b0401070b0b050c1203060a0b0209010000⟩ (by decide +kernel)
  exact finish fit h1 (by decide +kernel)
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem class_19_11 : Classified 10 19 := by
  have fit : FitsRows 10 19 := by decide +kernel
  have h0 := start 10 19
  have h1 := extend fit h0 [2, 3, 5, 7] (seeds 10 19)
    ⟨229,12,203,0xc1203060a0b0209010000000109020b0a0603120c050b0b0701040b00080d0f06070c030c0808060205050e0c11010f09010e01100f070a08120d0c04010d090910091107040312060506030f120d10120e0203100c0a0b020d0f1102041103100f08000b11090e00000e100d04050702060e070a000a0411050a081212080a0511040a000a070e06020705040d100e00000e09110b00080f1003110402110f0d020b0a0c1003020e12100d120f030605061203040711091009090d01040c0d12080a070f10010e01090f01110c0e0505020608080c030c07060f0d08000b0401070b0b050c1203060a0b0209010000⟩ (by decide +kernel)
  exact finish fit h1 (by decide +kernel)
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem class_19_12 : Classified 11 19 := by
  have fit : FitsRows 11 19 := by decide +kernel
  have h0 := start 11 19
  have h1 := extend fit h0 [2, 3, 5, 7, 11] (seeds 11 19)
    ⟨229,12,203,0x50c1203060a0b0209010000000109020b0a0603120c050b0b0701040b00080d0f06070c030c0808060205050e0c11010f09010e01100f070a08120d0c04010d090910091107040312060506030f120d10120e0203100c0a0b020d0f1102041103100f08000b11090e00000e100d04050702060e070a000a0411050a081212080a0511040a000a070e06020705040d100e00000e09110b00080f1003110402110f0d020b0a0c1003020e12100d120f030605061203040711091009090d01040c0d12080a070f10010e01090f01110c0e0505020608080c030c07060f0d08000b0401070b0b050c1203060a0b0209010000⟩ (by decide +kernel)
  exact finish fit h1 (by decide +kernel)
end Next672.Oct

end
