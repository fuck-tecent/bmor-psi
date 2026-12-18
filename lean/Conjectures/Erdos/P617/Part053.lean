import Mathlib
import Conjectures.Erdos.P617.Part052
/- Ported and split for v 4.36 from H0W4RD-dev/erdos-617-proof
609ef9b72d6d8bcdb7fa8d2207f61ee0ffe61cdf, Apache-2.0. See P617 for license. -/
namespace Bounty
namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A B C P L H F : Finset V}
  {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}
variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}
variable {J : Finset V} {θ A₀ : ℝ}
namespace Reed
lemma test32z2 : Willow.Trial 32 2 4 0 (Tundra.gate 32 2) := by
  refine ⟨0x278d0,0x12368,0,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x118b7,0xed3e,0xe7c0,0),(0xedaf,0xbe3b,0xb864,0),(0xc7ad,0x94fd,0x8ee5,0),(0xa65e,0x7110,0x6acd,0)],
    [],
    [(0,0,0,0),(0,0,0,0),(0x10e98,0x10e41,0x10e41,0),(0x10f94,0xea07,0xe570,0),(0xeb1c,0xbd17,0xb79b,0),(0xc62c,0x9520,0x8f6a,0),(0xa5dc,0x7260,0x6c82,0)],
    [(0,0,0,0),(0x100e5,0x10061,0x10061,0x10448),(0x1025b,0xfdb1,0xfd1f,0),(0xfe37,0xd2a6,0xcd7b,0),(0xd762,0xa894,0xa327,0),(0xb54e,0x83de,0x7e43,0),(0x97ae,0x6421,0x5e66,0)],
    [(0,0,0,0),(0xf547,0xf495,0xf495,0xf9b0),(0xf735,0xe60f,0xe408,0xfba3),(0xe981,0xbd02,0xb7e0,0),(0xc59a,0x9647,0x90f1,0),(0xa645,0x74aa,0x6f2e,0)],
    [(0,0,0,0),(0xeabb,0xe9dc,0xe9db,0xf021),(0xed20,0xd0ad,0xcd68,0xf28d),(0xd6c8,0xa9a3,0xa492,0),(0xb5b1,0x8617,0x80dc,0),(0x9901,0x676d,0x6215,0)],
    [(0,0,0,0),(0xe13c,0xe02d,0xe02c,0xe796),(0xe416,0xbd70,0xb91f,0xea7a),(0xc5f8,0x986e,0x9374,0),(0xa796,0x77e9,0x72ce,0)],
    [(0,0,0,0),(0xd8c2,0xcf67,0xce5c,0xe00b),(0xd71f,0xabb6,0xa6ff,0xe367),(0xb6ff,0x8949,0x846b,0),(0x9b3a,0x6baa,0x66b2,0)],
    [(0,0,0,0),(0xd149,0xbd62,0xbb3a,0xd97d),(0xc743,0x9b91,0x96f2,0xdd4f),(0xa9cf,0x7c1e,0x7760,0)],
    [(0,0,0,0),(0xcacc,0xad5c,0xaa43,0xd3e7),(0xb939,0x8d73,0x88f0,0xd830),(0x9e5a,0x70d9,0x6c3d,0)],
    [(0,0,0,0),(0xc546,0x9f41,0x9b5d,0xcf49),(0xacf1,0x8145,0x7ce1,0)],
    [(0,0,0,0),(0xbc5d,0x9292,0x8e67,0),(0xa25f,0x76f6,0x72b4,0)],
    [(0xb793,0xa2b1,0xa09f,0),(0xb0fb,0x875e,0x8352,0)],
    [(0xb472,0x977f,0x94b3,0),(0xa74c,0x7e02,0x7a17,0)],
    [(0xb23d,0x8e10,0x8aa8,0)],
    [(0xad23,0x85fe,0x8266,0)]],?_⟩
  decide +kernel

lemma test32z3 : Willow.Trial 32 3 8 0 (Tundra.gate 32 3) := by
  refine ⟨0x278d0,0x121d8,1,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x118bd,0xf22d,0xedd3,0),(0xf332,0xc98a,0xc4f1,0),(0xd275,0xa649,0xa181,0),(0xb639,0x8807,0x831e,0),(0x9e40,0x6e70,0x6971,0)],
    [],
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x10dc8,0x10d6a,0x10d6a,0),(0x10ec6,0xed82,0xe9e5,0),(0xef28,0xc6ce,0xc283,0),(0xcf85,0xa4d9,0xa065,0),(0xb454,0x87ca,0x8338,0),(0x9d58,0x6f51,0x6aab,0)],
    [(0,0,0,0),(0,0,0,0),(0x100bb,0x1002c,0x1002b,0),(0x10234,0xfdf7,0xfd82,0),(0xfecb,0xd86f,0xd464,0),(0xdd64,0xb48e,0xb055,0),(0xc089,0x95b2,0x9158,0),(0xa7f9,0x7b88,0x7716,0),(0x937c,0x65c9,0x6147,0)],
    [(0,0,0,0),(0xf3d3,0xf311,0xf311,0xfa2a),(0xf5c5,0xf504,0xf503,0xfc21),(0xf7b8,0xe88c,0xe6f5,0),(0xec1b,0xc527,0xc12a,0),(0xcd8b,0xa472,0xa050,0),(0xb35e,0x888c,0x8450,0),(0x9d59,0x712a,0x6cdb,0)],
    [(0,0,0,0),(0xe979,0xe884,0xe883,0xf142),(0xebe2,0xeaed,0xeaed,0xf3b4),(0xee4c,0xd54f,0xd2c5,0xf626),(0xdb5f,0xb410,0xb026,0),(0xbf8c,0x9663,0x925c,0),(0xa7f6,0x7d54,0x7937,0),(0x9469,0x689f,0x6474,0)],
    [(0,0,0,0),(0xe02b,0xdf03,0xdf02,0xe95f),(0xe30a,0xe1e3,0xe1e1,0xec4a),(0xe5ea,0xc429,0xc0d5,0xef37),(0xcc86,0xa511,0xa13f,0),(0xb356,0x8a4b,0x8661,0),(0x9e43,0x73f7,0x6ffc,0)],
    [(0,0,0,0),(0xd7e5,0xd689,0xd688,0xe27d),(0xdb39,0xd303,0xd235,0xe5e1),(0xda51,0xb49b,0xb0fd,0xe946),(0xbf7e,0x9813,0x945b,0),(0xa8dd,0x8017,0x7c4c,0),(0x963c,0x6c67,0x688e,0)],
    [(0,0,0,0),(0xd0a2,0xcf12,0xcf10,0xdc98),(0xd469,0xc313,0xc16d,0xe074),(0xcc71,0xa6b1,0xa32b,0xe453),(0xb43a,0x8d03,0x8968,0),(0xa015,0x77b7,0x740d,0)],
    [(0,0,0,0),(0xca5b,0xc898,0xc895,0xd7ae),(0xce95,0xb517,0xb2bc,0xdc02),(0xc05e,0x9abe,0x9753,0),(0xaaae,0x83ce,0x8052,0),(0x98f5,0x711d,0x6d95,0)],
    [(0,0,0,0),(0xc50e,0xc317,0xc30f,0xd3bc),(0xc9bb,0xa8fc,0xa60c,0xd889),(0xb609,0x90b0,0x8d62,0),(0xa2cf,0x7c67,0x790b,0)],
    [(0,0,0,0),(0xc0b7,0xb661,0xb576,0xd0c0),(0xc22c,0x9e61,0x9b41,0),(0xad68,0x8878,0x8548,0),(0x9c94,0x76c1,0x7386,0)],
    [(0,0,0,0),(0xbd52,0xab5e,0xa9d1,0xceba),(0xb8c4,0x9552,0x924e,0),(0xa670,0x8207,0x7ef6,0)],
    [(0,0,0,0),(0xbadd,0xa224,0xa010,0),(0xb10c,0x8e12,0x8b2b,0),(0xa11b,0x7d52,0x7a61,0)],
    [(0,0,0,0),(0xb957,0x9aa7,0x9824,0),(0xaafb,0x8895,0x85cc,0)],
    [(0xb1db,0xa6b5,0xa5cf,0),(0xb59a,0x949c,0x91fc,0),(0xa68a,0x84d1,0x8227,0)],
    [(0xb1b8,0xa03c,0x9edc,0),(0xb06f,0x9011,0x8d8e,0)],
    [(0xb280,0x9b70,0x99ac,0),(0xace3,0x8d3c,0x8ad6,0)],
    [(0xb432,0x984b,0x9637,0)],
    [(0xb428,0x9696,0x9471,0)]],?_⟩
  decide +kernel

lemma test32z4 : Willow.Trial 32 4 15 12 (Tundra.gate 32 4) := by
  refine ⟨0x278d0,0x12494,0,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x11cf9,0xfbbd,0xf871,0x12a69),(0xfcf1,0xd960,0xd5e9,0x12a69),(0xe186,0xbc13,0xb87b,0x12a69),(0xca79,0xa385,0x9fd5,0x12a69),(0xb793,0x8f73,0x8bb3,0x12a69),(0xa8a9,0x7fa6,0x7bd9,0)]],?_⟩
  decide +kernel

lemma test31z1 : Willow.Trial 31 1 3 0 (Tundra.gate 31 1) := by
  refine ⟨0x278d0,0x12c64,0,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x11e85,0xed58,0xe63c,0),(0xec92,0xb615,0xae71,0),(0xc045,0x857f,0x7d7e,0)],
    [],
    [(0,0,0,0),(0x114be,0x1146e,0x1146e,0),(0x115cb,0xeb66,0xe574,0),(0xeb50,0xb685,0xaf56,0),(0xc01b,0x8749,0x7fc4,0)],
    [(0x105d8,0x1055f,0x1055f,0),(0x10767,0x102d7,0x10233,0x1098d),(0x10273,0xd0d5,0xca16,0),(0xd512,0x9f1a,0x97f7,0),(0xad01,0x7389,0x6c23,0)],
    [(0xf92c,0xf88b,0xf88a,0),(0xfb3b,0xe820,0xe585,0xfe01),(0xeb14,0xb815,0xb158,0),(0xc0ef,0x8a24,0x8319,0)],
    [(0xeda7,0xecdd,0xecdc,0),(0xf034,0xcfe6,0xcba1,0xf390),(0xd5e0,0xa1de,0x9b31,0),(0xaed2,0x7783,0x7097,0)],
    [(0xe340,0xe24d,0xe24c,0),(0xe649,0xba09,0xb45d,0xea35),(0xc2be,0x8e0e,0x8779,0)],
    [(0xd9f1,0xcf94,0xce3f,0),(0xd7ae,0xa5b5,0x9f7b,0),(0xb19b,0x7c85,0x7611,0)],
    [(0xd1b5,0xbb09,0xb836,0),(0xc58a,0x9304,0x8ce4,0)],
    [(0xca86,0xa8b0,0xa497,0),(0xb55e,0x828f,0x7c8f,0)],
    [(0xc45f,0x9870,0x9344,0)],
    [(0xba1c,0x899e,0x840f,0)]],?_⟩
  decide +kernel

lemma test31z2 : Willow.Trial 31 2 4 0 (Tundra.gate 31 2) := by
  refine ⟨0x278d0,0x1255c,1,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x11a8f,0xee0e,0xe843,0),(0xee7e,0xbdcb,0xb79f,0),(0xc7c9,0x93b4,0x8d43,0),(0xa615,0x6f4a,0x68aa,0)],
    [],
    [(0,0,0,0),(0,0,0,0),(0x10ff3,0x10f96,0x10f95,0),(0x11101,0xea98,0xe5c4,0),(0xebbb,0xbc8f,0xb6c7,0),(0xc62c,0x93d9,0x8dd4,0),(0xa58b,0x70b2,0x6a82,0)],
    [(0,0,0,0),(0x101c7,0x1013a,0x1013a,0x1056a),(0x10359,0xfea7,0xfe10,0),(0xff2d,0xd297,0xcd27,0),(0xd79c,0xa7a3,0xa1ed,0),(0xb519,0x8266,0x7c7f,0),(0x9754,0x6275,0x5c6d,0)],
    [(0,0,0,0),(0xf5d8,0xf51a,0xf519,0xfa94),(0xf7ea,0xe660,0xe43e,0xfcab),(0xea02,0xbc76,0xb712,0),(0xc590,0x9515,0x8f78,0),(0xa5fb,0x7326,0x6d62,0)],
    [(0,0,0,0),(0xeb0e,0xea1f,0xea1e,0xf0d9),(0xed9f,0xd082,0xcd13,0xf372),(0xd6f6,0xa8c5,0xa374,0),(0xb584,0x84c8,0x7f4a,0),(0x98bf,0x65fd,0x6061,0)],
    [(0,0,0,0),(0xe163,0xe042,0xe041,0xe834),(0xe472,0xbcef,0xb869,0xeb4e),(0xc5f5,0x9763,0x922d,0),(0xa764,0x76a1,0x7147,0)],
    [(0,0,0,0),(0xd8d1,0xcf32,0xce19,0xe0a1),(0xd754,0xaafd,0xa60f,0xe43b),(0xb6ea,0x8835,0x831e,0),(0x9b21,0x6a89,0x6556,0)],
    [(0,0,0,0),(0xd150,0xbcef,0xbaad,0xda1c),(0xc758,0x9ac0,0x95ed,0xde36),(0xa9c6,0x7b23,0x762f,0)],
    [(0,0,0,0),(0xcade,0xaccd,0xa991,0xd4a2),(0xb94c,0x8cab,0x87f7,0),(0x9e78,0x7016,0x6b48,0)],
    [(0,0,0,0),(0xc574,0x9eb7,0x9aaa,0xd030),(0xad20,0x80a8,0x7c17,0)],
    [(0,0,0,0),(0xbca9,0x9228,0x8dd4,0),(0xa2c7,0x76a3,0x7237,0)],
    [(0xb7c5,0xa277,0xa04f,0),(0xb174,0x8730,0x82ff,0)],
    [(0xb4e8,0x977b,0x9496,0),(0xa80e,0x7e30,0x7a22,0)],
    [(0xb308,0x8e60,0x8add,0)],
    [(0xae4e,0x86bd,0x830a,0)]],?_⟩
  decide +kernel

lemma test31z3 : Willow.Trial 31 3 7 0 (Tundra.gate 31 3) := by
  refine ⟨0x278d0,0x12430,1,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x11b04,0xf3c6,0xef3b,0),(0xf4d0,0xca58,0xc589,0),(0xd3bb,0xa6a8,0xa1a8,0),(0xb774,0x884d,0x832a,0),(0x9fb4,0x6eeb,0x69b0,0)],
    [],
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x10f80,0x10f1b,0x10f1b,0),(0x11090,0xeec0,0xeafd,0),(0xf079,0xc763,0xc2ea,0),(0xd094,0xa51a,0xa075,0),(0xb56b,0x8809,0x8345,0),(0x9ebb,0x6fda,0x6b01,0)],
    [(0,0,0,0),(0,0,0,0),(0x10204,0x1016a,0x1016a,0),(0x10399,0xff63,0xfeec,0),(0x10036,0xd935,0xd501,0),(0xde71,0xb4e1,0xb07c,0),(0xc183,0x95e7,0x915f,0),(0xa927,0x7bec,0x774c,0),(0x9520,0x66a3,0x61f2,0)],
    [(0,0,0,0),(0xf4b0,0xf3e1,0xf3e0,0xfb80),(0xf6c6,0xf5f7,0xf5f7,0xfd9c),(0xf8dd,0xe978,0xe7d2,0),(0xed33,0xc59a,0xc176,0),(0xce75,0xa4aa,0xa05f,0),(0xb463,0x88d8,0x8471,0),(0x9ebc,0x71d3,0x6d58,0)],
    [(0,0,0,0),(0xea1a,0xe913,0xe912,0xf277),(0xecaf,0xebaa,0xeba9,0xf517),(0xef46,0xd5e4,0xd342,0xf7b7),(0xdc46,0xb458,0xb049,0),(0xc073,0x96a3,0x9276,0),(0xa923,0x7dd7,0x7994,0),(0x961d,0x69ac,0x6559,0)],
    [(0,0,0,0),(0xe0a3,0xdf66,0xdf65,0xea85),(0xe3b7,0xe27b,0xe279,0xeda7),(0xe6cd,0xc48b,0xc119,0xf0cb),(0xcd5c,0xa553,0xa15e,0),(0xb459,0x8ab5,0x86a8,0),(0x9fb6,0x74d2,0x70b3,0)],
    [(0,0,0,0),(0xd847,0xd6d2,0xd6d1,0xe3a7),(0xdbd8,0xd37c,0xd2a7,0xe74a),(0xdb23,0xb4eb,0xb12f,0xeaf0),(0xc063,0x9871,0x949a,0),(0xaa1a,0x80cc,0x7ce1,0),(0x9811,0x6db8,0x69c0,0)],
    [(0,0,0,0),(0xd0ff,0xcf53,0xcf51,0xddd8),(0xd50c,0xc371,0xc1bd,0xe1fc),(0xcd46,0xa70f,0xa36e,0),(0xb54d,0x8d9e,0x89e7,0),(0xa1a9,0x78d6,0x750f,0)],
    [(0,0,0,0),(0xcac6,0xc8e2,0xc8e0,0xd915),(0xcf4e,0xb57c,0xb30f,0xddbb),(0xc154,0x9b4c,0x97c9,0),(0xac0c,0x84c6,0x8132,0),(0x9afc,0x72c4,0x6f23,0)],
    [(0,0,0,0),(0xc598,0xc37d,0xc379,0xd55c),(0xca9a,0xa987,0xa684,0xda84),(0xb73e,0x918e,0x8e2b,0),(0xa495,0x7ddb,0x7a6a,0)],
    [(0,0,0,0),(0xc170,0xb6ef,0xb5fd,0xd2ac),(0xc342,0x9f31,0x9bff,0),(0xaef8,0x89c4,0x8682,0),(0x9ede,0x78ce,0x7581,0)],
    [(0,0,0,0),(0xbe4c,0xac26,0xaa8f,0xd103),(0xba2a,0x9684,0x9371,0),(0xa879,0x83e1,0x80c1,0)],
    [(0,0,0,0),(0xbc28,0xa345,0xa127,0),(0xb2df,0x8fc5,0x8cd2,0),(0xa3b9,0x7fd8,0x7cdb,0)],
    [(0,0,0,0),(0xbb04,0x9c3e,0x99b2,0),(0xad57,0x8ae6,0x8814,0)],
    [(0xb37a,0xa83b,0xa74f,0),(0xb7c0,0x96c6,0x941f,0),(0xa98c,0x87df,0x852f,0)],
    [(0xb3d3,0xa249,0xa0e5,0),(0xb330,0x92ec,0x9064,0)],
    [(0xb526,0x9e23,0x9c5d,0),(0xb05b,0x90e5,0x8e7d,0)],
    [(0xb775,0x9bbf,0x99ac,0)],
    [(0xb828,0x9aea,0x98c8,0)]],?_⟩
  decide +kernel

lemma test31z4 : Willow.Trial 31 4 14 12 (Tundra.gate 31 4) := by
  refine ⟨0x278d0,0x127b4,0,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x12005,0xfe7f,0xfb1b,0x12da6),(0xffb7,0xdbcb,0xd838,0x12da6),(0xe456,0xbe7e,0xbac9,0x12da6),(0xcd9b,0xa640,0xa274,0x12da6),(0xbb50,0x92cb,0x8eed,0),(0xad44,0x83e4,0x7ffa,0)]],?_⟩
  decide +kernel

lemma test30z1 : Willow.Trial 30 1 3 0 (Tundra.gate 30 1) := by
  refine ⟨0x278d0,0x12ebc,0,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x1205f,0xedcc,0xe63c,0),(0xecf1,0xb4b7,0xac90,0),(0xbf8e,0x82cd,0x7a42,0)],
    [],
    [(0,0,0,0),(0x11622,0x115cc,0x115cc,0),(0x11743,0xebb1,0xe561,0),(0xeb97,0xb52d,0xad88,0),(0xbf61,0x84ba,0x7cb8,0)],
    [(0x106b0,0x1062e,0x1062e,0),(0x1085c,0x103c5,0x1031a,0x10aad),(0x10354,0xd04a,0xc920,0),(0xd4cd,0x9d2a,0x9594,0),(0xabf3,0x70a6,0x68c8,0)],
    [(0xf9a2,0xf8f5,0xf8f5,0),(0xfbd8,0xe834,0xe571,0xfed4),(0xeb57,0xb6da,0xafb4,0),(0xc044,0x87cc,0x8051,0)],
    [(0xedd0,0xecf8,0xecf7,0),(0xf08d,0xcf50,0xcac9,0xf42a),(0xd5aa,0xa023,0x990f,0),(0xade5,0x74ec,0x6d95,0)],
    [(0xe332,0xe22e,0xe22d,0),(0xe675,0xb8f6,0xb2f4,0xeaab),(0xc236,0x8c01,0x8509,0)],
    [(0xd9c0,0xcf05,0xcd9a,0),(0xd79b,0xa444,0x9daf,0),(0xb0e3,0x7a4e,0x737b,0)],
    [(0xd174,0xba18,0xb719,0),(0xc536,0x9155,0x8ade,0)],
    [(0xca48,0xa783,0xa32f,0),(0xb4eb,0x80ca,0x7a77,0)],
    [(0xc436,0x972c,0x91ba,0)],
    [(0xba01,0x885f,0x8288,0)]],?_⟩
  decide +kernel

lemma test30z2 : Willow.Trial 30 2 4 0 (Tundra.gate 30 2) := by
  refine ⟨0x278d0,0x127b4,1,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x11c92,0xeefe,0xe8e0,0),(0xef6d,0xbd6d,0xb6e5,0),(0xc804,0x9279,0x8ba7,0),(0xa5f1,0x6d97,0x6694,0)],
    [],
    [(0,0,0,0),(0,0,0,0),(0x1116c,0x11109,0x11109,0),(0x1128f,0xeb43,0xe62d,0),(0xec74,0xbc15,0xb5fc,0),(0xc648,0x92a0,0x8c45,0),(0xa55d,0x6f1a,0x6891,0)],
    [(0,0,0,0),(0x102c0,0x10229,0x10228,0),(0x1046f,0xffb9,0xff1d,0),(0x1003f,0xd29a,0xcce1,0),(0xd7ee,0xa6bf,0xa0ba,0),(0xb503,0x8101,0x7ac8,0),(0x9725,0x60e8,0x5a8d,0)],
    [(0,0,0,0),(0xf67b,0xf5af,0xf5ae,0xfb93),(0xf8b5,0xe6c4,0xe486,0xfdd3),(0xea9a,0xbbf9,0xb64d,0),(0xc5a1,0x93f3,0x8e0b,0),(0xa5d6,0x71bc,0x6bab,0)],
    [(0,0,0,0),(0xeb71,0xea70,0xea6f,0xf1ac),(0xee33,0xd066,0xccca,0xf477),(0xd73c,0xa7f6,0xa261,0),(0xb576,0x8390,0x7dcb,0),(0x98ac,0x64b4,0x5ecf,0)],
    [(0,0,0,0),(0xe19b,0xe064,0xe063,0xe8ef),(0xe4e3,0xbc7d,0xb7bf,0xec45),(0xc60c,0x966d,0x90f5,0),(0xa759,0x757a,0x6fdd,0)],
    [(0,0,0,0),(0xd8f1,0xcf0d,0xcde5,0xe158),(0xd7a0,0xaa58,0xa52f,0xe537),(0xb6f6,0x873f,0x81ea,0),(0x9b3a,0x6996,0x6424,0)],
    [(0,0,0,0),(0xd16e,0xbc8e,0xba30,0xdae3),(0xc789,0x9a09,0x94ff,0xdf4b),(0xa9e8,0x7a51,0x7524,0)],
    [(0,0,0,0),(0xcb0b,0xac57,0xa8f6,0xd58c),(0xb985,0x8c09,0x8722,0),(0x9ed0,0x6f8c,0x6a8a,0)],
    [(0,0,0,0),(0xc5c3,0x9e50,0x9a19,0xd150),(0xad81,0x803f,0x7b7f,0)],
    [(0xbbbf,0xaf2f,0xadd8,0),(0xbd21,0x91ee,0x8d70,0),(0xa370,0x7695,0x71fe,0)],
    [(0xb822,0xa269,0xa02b,0),(0xb226,0x8743,0x82eb,0)],
    [(0xb595,0x97b4,0x94b4,0),(0xa91a,0x7eb1,0x7a81,0)],
    [(0xb418,0x8eff,0x8b5f,0)],
    [(0xafd0,0x87df,0x8412,0)]],?_⟩
  decide +kernel

lemma test30z3 : Willow.Trial 30 3 7 0 (Tundra.gate 30 3) := by
  refine ⟨0x278d0,0x126ec,1,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x11d89,0xf59d,0xf0df,0),(0xf6ab,0xcb61,0xc659,0),(0xd548,0xa74c,0xa210,0),(0xb905,0x88e9,0x8388,0),(0xa197,0x6fd3,0x6a59,0)],
    [],
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x11166,0x110fa,0x110fa,0),(0x1128c,0xf030,0xec46,0),(0xf1fe,0xc82d,0xc384,0),(0xd1e2,0xa59b,0xa0c4,0),(0xb6d4,0x889c,0x83a4,0),(0xa08a,0x70d1,0x6bc2,0)],
    [(0,0,0,0),(0,0,0,0),(0x10374,0x102cf,0x102cf,0),(0x10527,0x100fe,0x10086,0),(0x101ce,0xda2a,0xd5cb,0),(0xdfb3,0xb56c,0xb0d9,0),(0xc2c3,0x9664,0x91ad,0),(0xaab2,0x7cb0,0x77df,0),(0x973f,0x67fe,0x631c,0)],
    [(0,0,0,0),(0xf5ad,0xf4ce,0xf4cd,0xfd04),(0xf7ec,0xf70d,0xf70c,0xff49),(0xfa2b,0xea8f,0xe8da,0),(0xee77,0xc63e,0xc1f0,0),(0xcf9a,0xa520,0xa0aa,0),(0xb5b7,0x8978,0x84e5,0),(0xa08a,0x72ed,0x6e46,0)],
    [(0,0,0,0),(0xead8,0xe9be,0xe9bd,0xf3db),(0xed9f,0xec87,0xec86,0xf6ae),(0xf069,0xd6a3,0xd3e8,0xf982),(0xdd5d,0xb4d5,0xb0a1,0),(0xc19d,0x972c,0x92d7,0),(0xaaad,0x7ebe,0x7a53,0),(0x984f,0x6b3f,0x66c4,0)],
    [(0,0,0,0),(0xe139,0xdfe4,0xdfe2,0xebdd),(0xe488,0xe334,0xe332,0xef3d),(0xe7d9,0xc51c,0xc18c,0xf29e),(0xce6b,0xa5d3,0xa1bc,0),(0xb5ac,0x8b77,0x8746,0),(0xa196,0x7624,0x71e1,0)],
    [(0,0,0,0),(0xd8c8,0xd738,0xd736,0xe508),(0xdc9d,0xd41e,0xd341,0xe8f3),(0xdc24,0xb571,0xb197,0),(0xc18c,0x991a,0x9524,0),(0xabb6,0x81ea,0x7ddf,0),(0x9a68,0x6f96,0x6b7e,0)],
    [(0,0,0,0),(0xd180,0xcfb4,0xcfb2,0xdf55),(0xd5da,0xc3fe,0xc23c,0xe3cc),(0xce52,0xa7ae,0xa3f3,0),(0xb6b2,0x8e95,0x8ac3,0),(0xa3ae,0x7a72,0x7690,0)],
    [(0,0,0,0),(0xcb5a,0xc953,0xc950,0xdac3),(0xd039,0xb61a,0xb39c,0xdfc5),(0xc28e,0x9c2a,0x9890,0),(0xadcd,0x862e,0x8282,0),(0x9d8b,0x7501,0x7148,0)],
    [(0,0,0,0),(0xc653,0xc410,0xc40c,0xd750),(0xcbb5,0xaa5a,0xa744,0),(0xb8c6,0x92cf,0x8f58,0),(0xa6d1,0x7fd6,0x7c50,0)],
    [(0,0,0,0),(0xc264,0xb7bb,0xb6c2,0xd4f8),(0xc4a1,0xa058,0x9d16,0),(0xb0f0,0x8b8a,0x8837,0),(0xa1b7,0x7b7e,0x7820,0)],
    [(0,0,0,0),(0xbf8c,0xad3d,0xab9d,0),(0xbbea,0x9822,0x9502,0),(0xab00,0x864d,0x8320,0)],
    [(0,0,0,0),(0xbdc8,0xa4c7,0xa2a0,0),(0xb521,0x91fc,0x8eff,0),(0xa6ef,0x830c,0x8005,0)],
    [(0,0,0,0),(0xbd15,0x9e4c,0x9bba,0),(0xb03b,0x8dd8,0x8aff,0)],
    [(0xb581,0xaa2d,0xa93f,0),(0xba60,0x9981,0x96d6,0),(0xad33,0x8bac,0x88f8,0)],
    [(0xb667,0xa4dd,0xa376,0),(0xb685,0x9675,0x93ec,0)],
    [(0xb85a,0xa177,0x9fb0,0),(0xb486,0x955d,0x92f7,0)],
    [(0xbb5c,0x9ff4,0x9de4,0)],
    [(0xbcea,0xa021,0x9e05,0)]],?_⟩
  decide +kernel

lemma test30z4 : Willow.Trial 30 4 13 12 (Tundra.gate 30 4) := by
  refine ⟨0x278d0,0x12b38,0,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x1236e,0x101a9,0xfe2d,0x1313e),(0x102e5,0xdea8,0xdafb,0x1313e),(0xe7a0,0xc170,0xbda0,0x1313e),(0xd156,0xa9a2,0xa5b8,0x1313e),(0xbfc8,0x96f0,0x92f5,0),(0xb2c8,0x8920,0x8518,0)]],?_⟩
  decide +kernel

lemma test29z1 : Willow.Trial 29 1 3 0 (Tundra.gate 29 1) := by
  refine ⟨0x278d0,0x13178,0,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x12261,0xee54,0xe643,0),(0xed60,0xb34c,0xaa96,0),(0xbedb,0x8000,0x76db,0)],
    [],
    [(0,0,0,0),(0x117a2,0x11746,0x11745,0),(0x118d9,0xec0b,0xe554,0),(0xebeb,0xb3ca,0xaba4,0),(0xbeac,0x8212,0x7987,0)],
    [(0x10798,0x1070d,0x1070d,0),(0x10965,0x104c8,0x10416,0x10be6),(0x1044a,0xcfc0,0xc821,0),(0xd490,0x9b2a,0x9315,0),(0xaae9,0x6dac,0x654a,0)],
    [(0xfa23,0xf969,0xf968,0),(0xfc84,0xe850,0xe560,0xffbc),(0xeba6,0xb597,0xadfe,0),(0xbfa0,0x8562,0x7d6c,0)],
    [(0xee01,0xed18,0xed17,0),(0xf0f4,0xceba,0xc9eb,0xf4d9),(0xd57e,0x9e5e,0x96da,0),(0xad02,0x7248,0x6a7c,0)],
    [(0xe32b,0xe213,0xe211,0),(0xe6ac,0xb7e0,0xb181,0xeb37),(0xc1b8,0x89ea,0x8286,0)],
    [(0xd996,0xce78,0xccf4,0),(0xd794,0xa2d0,0x9bd9,0),(0xb039,0x7814,0x70da,0)],
    [(0xd13d,0xb929,0xb5fa,0),(0xc4f2,0x8fa8,0x88d2,0)],
    [(0xca19,0xa65c,0xa1c9,0),(0xb48f,0x7f10,0x7863,0)],
    [(0xc425,0x95f6,0x9039,0)],
    [(0xba07,0x873a,0x8116,0)]],?_⟩
  decide +kernel

lemma test29z2 : Willow.Trial 29 2 4 0 (Tundra.gate 29 2) := by
  refine ⟨0x278d0,0x12a70,1,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x11ec6,0xf016,0xe99f,0),(0xf082,0xbd26,0xb63a,0),(0xc864,0x9153,0x8a17,0),(0xa5fc,0x6c00,0x6490,0)],
    [],
    [(0,0,0,0),(0,0,0,0),(0x1130a,0x1129f,0x1129f,0),(0x11444,0xec0c,0xe6af,0),(0xed4d,0xbbb0,0xb53f,0),(0xc686,0x917b,0x8ac3,0),(0xa55d,0x6da0,0x66b8,0)],
    [(0,0,0,0),(0x103d3,0x10330,0x1032f,0),(0x105a4,0x100eb,0x1004b,0),(0x10170,0xd2b3,0xccab,0),(0xd85e,0xa5ee,0x9f94,0),(0xb514,0x7fb6,0x7925,0),(0x972d,0x5f87,0x58d1,0)],
    [(0,0,0,0),(0xf733,0xf657,0xf656,0xfcb3),(0xf999,0xe73f,0xe4e3,0xff20),(0xeb4e,0xbb8f,0xb597,0),(0xc5d2,0x92e7,0x8caf,0),(0xa5de,0x7076,0x6a12,0)],
    [(0,0,0,0),(0xebe7,0xead2,0xead1,0xf29f),(0xeedf,0xd05d,0xcc92,0xf5a3),(0xd79e,0xa73c,0xa15d,0),(0xb58f,0x8277,0x7c67,0),(0x98d1,0x639d,0x5d6b,0)],
    [(0,0,0,0),(0xe1e5,0xe097,0xe096,0xe9cd),(0xe56f,0xbc20,0xb727,0xed66),(0xc645,0x9591,0x8fd5,0),(0xa77f,0x747e,0x6e9a,0)],
    [(0,0,0,0),(0xd927,0xcefb,0xcdc3,0xe237),(0xd80a,0xa9cc,0xa466,0xe664),(0xb72d,0x866e,0x80da,0),(0x9b91,0x68df,0x632c,0)],
    [(0,0,0,0),(0xd1a5,0xbc45,0xb9ca,0xdbd8),(0xc7e0,0x9975,0x9431,0),(0xaa40,0x79b4,0x744c,0)],
    [(0,0,0,0),(0xcb59,0xac02,0xa87a,0xd6ad),(0xb9ed,0x8b97,0x867b,0),(0x9f6e,0x6f4a,0x6a11,0)],
    [(0,0,0,0),(0xc63d,0x9e15,0x99b2,0xd2b4),(0xae20,0x8017,0x7b26,0)],
    [(0xbc07,0xaf26,0xadbf,0),(0xbdd0,0x91f0,0x8d47,0),(0xa468,0x76dd,0x721a,0)],
    [(0xb8b4,0xa293,0xa03e,0),(0xb320,0x87a4,0x8326,0)],
    [(0xb687,0x9836,0x951c,0),(0xaa81,0x7f98,0x7b46,0)],
    [(0xb57d,0x8ffd,0x8c42,0)],
    [(0xb1bb,0x897a,0x8595,0)]],?_⟩
  decide +kernel

lemma test29z3 : Willow.Trial 29 3 7 0 (Tundra.gate 29 3) := by
  refine ⟨0x278d0,0x129a8,1,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x12056,0xf7be,0xf2ca,0),(0xf8d0,0xccb3,0xc770,0),(0xd728,0xa843,0xa2c8,0),(0xbafe,0x89ec,0x844a,0),(0xa400,0x7143,0x6b87,0)],
    [],
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x11384,0x11310,0x11310,0),(0x114c1,0xf1dd,0xedca,0),(0xf3c1,0xc937,0xc45b,0),(0xd37d,0xa66b,0xa15e,0),(0xb89f,0x8995,0x8466,0),(0xa2db,0x7250,0x6d0a,0)],
    [(0,0,0,0),(0,0,0,0),(0x10512,0x10460,0x10460,0),(0x106e8,0x102d1,0x10257,0),(0x1039c,0xdb58,0xd6cd,0),(0xe136,0xb63a,0xb178,0),(0xc457,0x9739,0x9251,0),(0xacad,0x7deb,0x78e9,0),(0x99f5,0x69f7,0x64e3,0)],
    [(0,0,0,0),(0xf6cf,0xf5df,0xf5de,0xfebe),(0xf93b,0xf84b,0xf84b,0x10132),(0xfba8,0xebd8,0xea13,0),(0xeff2,0xc71b,0xc2a5,0),(0xd105,0xa5e2,0xa140,0),(0xb76b,0x8a7e,0x85bf,0),(0xa2da,0x7493,0x6fbf,0)],
    [(0,0,0,0),(0xebb9,0xea8a,0xea89,0xf576),(0xeeb9,0xed8a,0xed89,0xf883),(0xf1ba,0xd795,0xd4c1,0),(0xdeb0,0xb594,0xb139,0),(0xc319,0x980e,0x9392,0),(0xaca7,0x8020,0x7b8c,0),(0x9b18,0x6d76,0x68d3,0)],
    [(0,0,0,0),(0xe1f1,0xe082,0xe080,0xed71),(0xe583,0xe415,0xe413,0xf116),(0xe917,0xc5e4,0xc236,0),(0xcfbd,0xa6a0,0xa266,0),(0xb75f,0x8ca3,0x884e,0),(0xa3fb,0x7807,0x73a0,0)],
    [(0,0,0,0),(0xd96f,0xd7c0,0xd7be,0xe6aa),(0xdd91,0xd4f0,0xd40b,0xeae6),(0xdd5d,0xb639,0xb242,0),(0xc306,0x9a20,0x960c,0),(0xadc4,0x8387,0x7f5e,0),(0x9d5a,0x7221,0x6dea,0)],
    [(0,0,0,0),(0xd22c,0xd03d,0xd03a,0xe11e),(0xd6dd,0xc4c5,0xc2f5,0xe5f0),(0xcfa2,0xa89e,0xa4c9,0),(0xb878,0x8ffd,0x8c10,0),(0xa63c,0x7ca8,0x78ab,0)],
    [(0,0,0,0),(0xcc21,0xc9f2,0xc9ef,0xdcc8),(0xd161,0xb6fd,0xb46e,0xe232),(0xc41b,0x9d6b,0x99ba,0),(0xb004,0x881f,0x845c,0),(0xa0bb,0x77f6,0x7426,0)],
    [(0,0,0,0),(0xc74a,0xc4db,0xc4d6,0xd9a7),(0xcd18,0xab82,0xa85b,0),(0xbab6,0x9489,0x90ff,0),(0xa99d,0x8275,0x7edd,0)],
    [(0,0,0,0),(0xc3a1,0xb8d4,0xb7d4,0xd7b9),(0xc657,0xa1ea,0x9e99,0),(0xb365,0x8de3,0x8a82,0),(0xa53b,0x7ef2,0x7b85,0)],
    [(0,0,0,0),(0xc123,0xaeb2,0xad0b,0),(0xbe18,0x9a43,0x9718,0),(0xae1f,0x896b,0x8633,0)],
    [(0,0,0,0),(0xbfcd,0xa6bf,0xa491,0),(0xb7e9,0x94d2,0x91ce,0),(0xaadb,0x8715,0x8407,0)],
    [(0xb79e,0xb350,0xb2f2,0),(0xbf9f,0xa0eb,0x9e54,0),(0xb3c3,0x9189,0x8ead,0)],
    [(0xb804,0xaca4,0xabb2,0),(0xbd91,0x9ceb,0x9a3f,0),(0xb19d,0x905e,0x8da9,0)],
    [(0xb98c,0xa811,0xa6a9,0),(0xba8b,0x9acf,0x9849,0)],
    [(0xbc39,0xa58c,0xa3c8,0),(0xb985,0x9acf,0x986e,0)],
    [(0xc009,0xa50e,0xa305,0)],
    [(0xc294,0xa667,0xa456,0)]],?_⟩
  decide +kernel

lemma test29z4 : Willow.Trial 29 4 15 5 (Tundra.gate 29 4) := by
  refine ⟨0x278d0,0x12f20,0,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x12742,0x1054e,0x101bb,0),(0x1068c,0xe20f,0xde49,0),(0xeb7e,0xc506,0xc11b,0),(0xd5c6,0xadcc,0xa9c6,0),(0xc523,0x9c0e,0x97f6,0),(0xb964,0x8f8d,0x8b6a,0)]],?_⟩
  decide +kernel

lemma test28z1 : Willow.Trial 28 1 3 0 (Tundra.gate 28 1) := by
  refine ⟨0x278d0,0x13434,0,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x1248e,0xeef2,0xe654,0),(0xede2,0xb1d6,0xa881,0),(0xbe31,0x7d16,0x7349,0)],
    [],
    [(0,0,0,0),(0x11940,0x118dd,0x118dd,0),(0x11a90,0xec75,0xe54d,0),(0xec50,0xb25c,0xa9a7,0),(0xbdfe,0x7f53,0x7631,0)],
    [(0x10893,0x107fd,0x107fd,0),(0x10a85,0x105e5,0x1052c,0x10d3b),(0x10558,0xcf37,0xc719,0),(0xd45d,0x9919,0x9079,0),(0xa9e9,0x6a9e,0x61ab,0)],
    [(0xfab0,0xf9e7,0xf9e6,0),(0xfd42,0xe876,0xe556,0x100bd),(0xec04,0xb44d,0xac35,0),(0xbf06,0x82e7,0x7a6c,0)],
    [(0xee3b,0xed40,0xed3f,0),(0xf16a,0xce26,0xc908,0xf5a0),(0xd55f,0x9c8f,0x9490,0),(0xac2b,0x6f98,0x674c,0)],
    [(0xe32b,0xe1fd,0xe1fb,0),(0xe6f4,0xb6c8,0xb005,0xebdc),(0xc147,0x87cd,0x7ff4,0)],
    [(0xd976,0xcdf0,0xcc51,0),(0xd79f,0xa15c,0x99fa,0),(0xafa3,0x75dc,0x6e32,0)],
    [(0xd114,0xb83e,0xb4dd,0),(0xc4c3,0x8e01,0x86c5,0)],
    [(0xc9ff,0xa540,0xa068,0),(0xb450,0x7d66,0x765a,0)],
    [(0xc431,0x94d5,0x8ec8,0)],
    [(0xba35,0x8636,0x7fc2,0)]],?_⟩
  decide +kernel

lemma test28z2 : Willow.Trial 28 2 4 0 (Tundra.gate 28 2) := by
  refine ⟨0x278d0,0x12d2c,1,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x12134,0xf15e,0xea85,0),(0xf1c5,0xbcfd,0xb5a5,0),(0xc8f3,0x9049,0x889b,0),(0xa641,0x6a91,0x62aa,0)],
    [],
    [(0,0,0,0),(0,0,0,0),(0x114d1,0x1145d,0x1145d,0),(0x11624,0xecf9,0xe750,0),(0xee4d,0xbb64,0xb494,0),(0xc6ee,0x9072,0x8956,0),(0xa595,0x6c51,0x6502,0)],
    [(0,0,0,0),(0x10504,0x10454,0x10453,0),(0x106fa,0x10244,0x1019e,0),(0x102c6,0xd2e7,0xcc8b,0),(0xd8f4,0xa536,0x9e82,0),(0xb553,0x7e8f,0x779f,0),(0x9779,0x5e5e,0x5748,0)],
    [(0,0,0,0),(0xf804,0xf717,0xf716,0xfdf9),(0xfa9b,0xe7d6,0xe55a,0x10099),(0xec24,0xbb3e,0xb4f4,0),(0xc62b,0x91fa,0x8b6c,0),(0xa620,0x6f61,0x68a5,0)],
    [(0,0,0,0),(0xec73,0xeb48,0xeb47,0xf3b9),(0xefa9,0xd06d,0xcc6f,0xf6fc),(0xd824,0xa69d,0xa071,0),(0xb5d8,0x8188,0x7b27,0),(0x993e,0x62c8,0x5c43,0)],
    [(0,0,0,0),(0xe247,0xe0df,0xe0dd,0xead5),(0xe619,0xbbde,0xb6a5,0xeeb9),(0xc6a8,0x94db,0x8ed6,0),(0xa7e3,0x73bb,0x6d8c,0)],
    [(0,0,0,0),(0xd978,0xcf03,0xcdb9,0xe345),(0xd898,0xa962,0xa3ba,0xe7ca),(0xb797,0x85d0,0x7ff8,0),(0x9c36,0x6875,0x627d,0)],
    [(0,0,0,0),(0xd1fd,0xbc1c,0xb981,0xdd06),(0xc863,0x990e,0x938e,0),(0xaadb,0x795c,0x73b6,0)],
    [(0,0,0,0),(0xcbd0,0xabd5,0xa825,0xd813),(0xba8f,0x8b62,0x860f,0),(0xa062,0x6f63,0x69f2,0)],
    [(0,0,0,0),(0xc6eb,0x9e12,0x9981,0),(0xaf0a,0x8041,0x7b1e,0)],
    [(0xbc82,0xaf51,0xadda,0),(0xbec1,0x923c,0x8d68,0),(0xa5c1,0x7791,0x72a2,0)],
    [(0xb988,0xa303,0xa097,0),(0xb470,0x8868,0x83c4,0)],
    [(0xb7cb,0x9914,0x95e0,0),(0xac56,0x80fe,0x7c8a,0)],
    [(0xb747,0x9170,0x8d9b,0)],
    [(0xb425,0x8ba9,0x87ad,0)]],?_⟩
  decide +kernel

lemma test28z3 : Willow.Trial 28 3 7 0 (Tundra.gate 28 3) := by
  refine ⟨0x278d0,0x12d2c,1,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x12377,0xfa36,0xf50a,0),(0xfb4b,0xce5e,0xc8dc,0),(0xd96f,0xa9a1,0xa3e4,0),(0xbd77,0x8b72,0x858c,0),(0xa70b,0x735b,0x6d59,0)],
    [],
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x115e3,0x11565,0x11565,0),(0x1173a,0xf3d3,0xef96,0),(0xf5cf,0xca90,0xc580,0),(0xd574,0xa79c,0xa258,0),(0xbae4,0x8b0d,0x85a6,0),(0xa5cc,0x7477,0x6ef8,0)],
    [(0,0,0,0),(0,0,0,0),(0x106e6,0x10627,0x10626,0),(0x108e3,0x104e5,0x1046b,0),(0x105a9,0xdccc,0xd813,0),(0xe306,0xb75c,0xb269,0),(0xc652,0x987d,0x9362,0),(0xaf32,0x7fb9,0x7a83,0),(0x9d60,0x6cb4,0x676c,0)],
    [(0,0,0,0),(0xf81d,0xf71a,0xf719,0x100b8),(0xfabc,0xf9ba,0xf9b9,0x10362),(0xfd5d,0xed5e,0xeb8a,0),(0xf1ad,0xc841,0xc3a1,0),(0xd2c7,0xa702,0xa234,0),(0xb995,0x8c05,0x8718,0),(0xa5c9,0x76e4,0x71e2,0)],
    [(0,0,0,0),(0xecc5,0xeb7d,0xeb7c,0xf754),(0xf003,0xeebd,0xeebc,0xfaa2),(0xf344,0xd8c5,0xd5d8,0),(0xe04a,0xb6a4,0xb222,0),(0xc4f9,0x995f,0x94ba,0),(0xaf2a,0x8217,0x7d5b,0),(0x9e9a,0x7077,0x6bab,0)],
    [(0,0,0,0),(0xe2d5,0xe149,0xe147,0xef4c),(0xe6b1,0xe527,0xe525,0xf33f),(0xea91,0xc6f2,0xc326,0),(0xd163,0xa7cc,0xa370,0),(0xb986,0x8e52,0x89db,0),(0xa700,0x7a9c,0x7612,0)],
    [(0,0,0,0),(0xda45,0xd874,0xd871,0xe89d),(0xdebd,0xd5fe,0xd512,0xed33),(0xdeda,0xb752,0xb33e,0),(0xc4e2,0x9b98,0x9766,0),(0xb05d,0x85c2,0x817b,0),(0xa10a,0x757f,0x712a,0)],
    [(0,0,0,0),(0xd30d,0xd0f7,0xd0f3,0xe341),(0xd820,0xc5d1,0xc3f4,0xe87b),(0xd145,0xa9f0,0xa602,0),(0xbab5,0x91ee,0x8de8,0),(0xa96f,0x7f9a,0x7b84,0)],
    [(0,0,0,0),(0xcd26,0xcacb,0xcac6,0xdf36),(0xd2d3,0xb836,0xb597,0),(0xc60d,0x9f25,0x9b5f,0),(0xb2cb,0x8ab6,0x86de,0),(0xa4b1,0x7bc9,0x77e6,0)],
    [(0,0,0,0),(0xc88a,0xc5ea,0xc5e5,0xdc78),(0xced1,0xad13,0xa9dd,0),(0xbd20,0x96d5,0x933b,0),(0xad16,0x85dc,0x8234,0)],
    [(0,0,0,0),(0xc534,0xba4a,0xb943,0xdb07),(0xc876,0xa3fe,0xa0a1,0),(0xb672,0x90ef,0x8d82,0),(0xa98f,0x8354,0x7fdc,0)],
    [(0,0,0,0),(0xc321,0xb09c,0xaeee,0),(0xc0c8,0x9d04,0x99d1,0),(0xb1f6,0x8d60,0x8a20,0)],
    [(0,0,0,0),(0xc24f,0xa946,0xa713,0),(0xbb54,0x986b,0x9562,0),(0xafa5,0x8c1d,0x890c,0)],
    [(0xba11,0xb5af,0xb54e,0),(0xc2ba,0xa438,0xa1a0,0),(0xb810,0x9624,0x9347,0)],
    [(0xbb1c,0xafba,0xaec7,0),(0xc171,0xa128,0x9e7f,0),(0xb6f5,0x9625,0x9374,0)],
    [(0xbd62,0xac06,0xaaa0,0),(0xbf65,0xa027,0x9da8,0)],
    [(0xc0e4,0xaa8a,0xa8cb,0),(0xbf84,0xa16c,0x9f16,0)],
    [(0xc5a2,0xab3d,0xa93f,0)],
    [(0xc953,0xadf2,0xabf1,0)]],?_⟩
  decide +kernel

lemma test27z1 : Willow.Trial 27 1 3 0 (Tundra.gate 27 1) := by
  refine ⟨0x278d0,0x13754,0,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x126ee,0xefac,0xe672,0),(0xee7c,0xb056,0xa650,0),(0xbd92,0x7a10,0x6f87,0)],
    [],
    [(0,0,0,0),(0x11b02,0x11a96,0x11a96,0),(0x11c6e,0xecf4,0xe54f,0),(0xecc8,0xb0e5,0xa793,0),(0xbd5b,0x7c7e,0x72b5,0)],
    [(0x109a3,0x10901,0x10901,0),(0x10bc0,0x1071f,0x1065f,0x10eb1),(0x10681,0xceb3,0xc608,0),(0xd439,0x96f9,0x8dc0,0),(0xa8f5,0x677d,0x5dea,0)],
    [(0xfb4b,0xfa72,0xfa71,0),(0xfe14,0xe8a9,0xe554,0x101dc),(0xec76,0xb2fd,0xaa5b,0),(0xbe79,0x805f,0x7750,0)],
    [(0xee80,0xed70,0xed6e,0),(0xf1f1,0xcd95,0xc820,0xf683),(0xd54f,0x9ab8,0x9234,0),(0xab67,0x6ce2,0x640a,0)],
    [(0xe335,0xe1ef,0xe1ed,0),(0xe74e,0xb5b2,0xae80,0xeca1),(0xc0ea,0x85ad,0x7d54,0)],
    [(0xd962,0xcd6e,0xcbb2,0),(0xd7be,0x9fec,0x9817,0),(0xaf27,0x73ab,0x6b89,0)],
    [(0xd0fe,0xb75c,0xb3c3,0),(0xc4ae,0x8c65,0x84bc,0)],
    [(0xca00,0xa434,0x9f12,0),(0xb437,0x7bd6,0x7462,0)],
    [(0xc462,0x93d1,0x8d6e,0)],
    [(0xba97,0x8561,0x7e96,0)]],?_⟩
  decide +kernel

lemma test27z2 : Willow.Trial 27 2 4 0 (Tundra.gate 27 2) := by
  refine ⟨0x278d0,0x1304c,1,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x123e5,0xf2de,0xeb9c,0),(0xf33f,0xbcfc,0xb52e,0),(0xc9bc,0x8f66,0x873b,0),(0xa6cf,0x6957,0x60f0,0)],
    [],
    [(0,0,0,0),(0,0,0,0),(0x116c7,0x1164a,0x1164a,0),(0x11838,0xee14,0xe818,0),(0xef7b,0xbb3b,0xb404,0),(0xc78b,0x8f90,0x8807,0),(0xa613,0x6b3c,0x637d,0)],
    [(0,0,0,0),(0x10658,0x10599,0x10599,0),(0x10879,0x103ca,0x10320,0),(0x10448,0xd33f,0xcc88,0),(0xd9b6,0xa4a1,0x9d8b,0),(0xb5cf,0x7d98,0x7642,0),(0x981a,0x5d80,0x5602,0)],
    [(0,0,0,0),(0xf8f2,0xf7f2,0xf7f1,0xff6c),(0xfbc2,0xe890,0xe5f3,0),(0xed22,0xbb0d,0xb46b,0),(0xc6b7,0x9138,0x8a4d,0),(0xa6ab,0x6e8c,0x6771,0)],
    [(0,0,0,0),(0xed1b,0xebd7,0xebd6,0xf502),(0xf096,0xd09d,0xcc68,0xf88c),(0xd8d5,0xa625,0x9fa6,0),(0xb65e,0x80d0,0x7a19,0),(0x9a05,0x6248,0x5b6b,0)],
    [(0,0,0,0),(0xe2c6,0xe13f,0xe13d,0xec10),(0xe6ea,0xbbbe,0xb642,0xf049),(0xc73e,0x9455,0x8e02,0),(0xa892,0x7342,0x6cc4,0)],
    [(0,0,0,0),(0xd9ea,0xcf2b,0xcdcf,0xe48f),(0xd952,0xa923,0xa337,0),(0xb842,0x8573,0x7f54,0),(0x9d3c,0x686e,0x622d,0)],
    [(0,0,0,0),(0xd27d,0xbc19,0xb95e,0xde7a),(0xc91d,0x98e1,0x9322,0),(0xabc9,0x795b,0x7374,0)],
    [(0,0,0,0),(0xcc7a,0xabdd,0xa803,0xd9cd),(0xbb7a,0x8b7c,0x85ef,0),(0xa1bf,0x6fef,0x6a44,0)],
    [(0,0,0,0),(0xc7d8,0x9e55,0x9997,0),(0xb051,0x80d2,0x7b7d,0)],
    [(0xbd3d,0xafbd,0xae35,0),(0xc004,0x92e7,0x8de7,0),(0xa791,0x78ca,0x73af,0)],
    [(0xbaad,0xa3ca,0xa147,0),(0xb629,0x89a7,0x84dc,0)],
    [(0xb974,0x9a63,0x9715,0),(0xaeb3,0x82ff,0x7e6c,0)],
    [(0xb98e,0x9374,0x8f87,0)],
    [(0xb728,0x8e8d,0x8a7c,0)]],?_⟩
  decide +kernel

lemma test27z3 : Willow.Trial 27 3 7 0 (Tundra.gate 27 3) := by
  refine ⟨0x278d0,0x130b0,1,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x126fd,0xfd19,0xf7b3,0),(0xfe2f,0xd076,0xcab3,0),(0xdc30,0xab80,0xa57d,0),(0xc08b,0x8d9a,0x876b,0),(0xaadd,0x7643,0x6ff8,0)],
    [],
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x1188e,0x11806,0x11806,0),(0x11a03,0xf61f,0xf1b8,0),(0xf836,0xcc49,0xc703,0),(0xd7db,0xa945,0xa3c8,0),(0xbdbd,0x8d24,0x8782,0),(0xa980,0x776f,0x71b5,0)],
    [(0,0,0,0),(0,0,0,0),(0x108fb,0x1082c,0x1082b,0),(0x10b24,0x10747,0x106cf,0),(0x10802,0xde93,0xd9ad,0),(0xe534,0xb8e5,0xb3c1,0),(0xc8c9,0x9a49,0x94fb,0),(0xb260,0x823e,0x7cd4,0),(0xa1ab,0x7061,0x6ae5,0)],
    [(0,0,0,0),(0xf9a1,0xf889,0xf888,0x10300),(0xfc7a,0xfb62,0xfb61,0x105e6),(0xff55,0xef2e,0xed4b,0),(0xf3b7,0xc9c0,0xc4f5,0),(0xd4f1,0xa898,0xa39d,0),(0xbc4e,0x8e2a,0x890f,0),(0xa97b,0x7a0a,0x74da,0)],
    [(0,0,0,0),(0xee04,0xeca1,0xec9f,0xf982),(0xf18a,0xf028,0xf027,0xfd1b),(0xf512,0xda42,0xd73c,0),(0xe23a,0xb817,0xb370,0),(0xc751,0x9b38,0x966c,0),(0xb254,0x84ca,0x7fe6,0),(0xa2fd,0x7470,0x6f7c,0)],
    [(0,0,0,0),(0xe3ee,0xe240,0xe23e,0xf17f),(0xe81e,0xe673,0xe671,0xf5ca),(0xec53,0xc856,0xc46d,0),(0xd36d,0xa96d,0xa4f0,0),(0xbc3c,0x90a4,0x8c0b,0),(0xaaca,0x7e0d,0x7962,0)],
    [(0,0,0,0),(0xdb54,0xd95c,0xd959,0xeaf0),(0xe02e,0xd756,0xd663,0xefee),(0xe0a9,0xb8d0,0xb4a1,0),(0xc737,0x9d9e,0x994f,0),(0xb3a0,0x88bf,0x845c,0),(0xa5a2,0x79e0,0x756f,0)],
    [(0,0,0,0),(0xd42f,0xd1ec,0xd1e8,0xe5d2),(0xd9b1,0xc734,0xc54b,0xeb82),(0xd34b,0xabbc,0xa7b8,0),(0xbd84,0x948a,0x906d,0),(0xad6d,0x8373,0x7f47,0)],
    [(0,0,0,0),(0xce76,0xcbea,0xcbe4,0xe222),(0xd4a0,0xb9d8,0xb72c,0),(0xc87a,0xa173,0x9d9c,0),(0xb641,0x8e1a,0x8a31,0),(0xa997,0x80af,0x7cba,0)],
    [(0,0,0,0),(0xca24,0xc74d,0xc747,0xdfdc),(0xd0f5,0xaf26,0xabe3,0),(0xc023,0x99d7,0x9631,0),(0xb163,0x8a39,0x8685,0)],
    [(0,0,0,0),(0xc733,0xbc32,0xbb27,0),(0xcb16,0xa6b1,0xa34c,0),(0xba37,0x94d5,0x9160,0),(0xaedf,0x88d9,0x855a,0)],
    [(0,0,0,0),(0xc59f,0xb314,0xb161,0),(0xc419,0xa088,0x9d51,0),(0xb6ad,0x925b,0x8f19,0)],
    [(0,0,0,0),(0xc566,0xac7c,0xaa48,0),(0xbf83,0x9cef,0x99e8,0),(0xb57b,0x925d,0x8f4e,0)],
    [(0xbd1f,0xb8ac,0xb849,0),(0xc686,0xa85a,0xa5c5,0),(0xbd4b,0x9bd9,0x9902,0)],
    [(0xbeea,0xb392,0xb29f,0),(0xc626,0xa666,0xa3c5,0),(0xbd6d,0x9d3c,0x9a95,0)],
    [(0xc20d,0xb0e7,0xaf84,0),(0xc542,0xa6b1,0xa43e,0)],
    [(0xc687,0xb0a1,0xaeec,0),(0xc6b9,0xa974,0xa72e,0)],
    [(0xcc5a,0xb2ba,0xb0cc,0)],
    [(0xd164,0xb707,0xb51c,0)]],?_⟩
  decide +kernel

lemma test26z1 : Willow.Trial 26 1 3 0 (Tundra.gate 26 1) := by
  refine ⟨0x278d0,0x13a74,0,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x12987,0xf088,0xe6a1,0),(0xef31,0xaecd,0xa404,0),(0xbd04,0x76f0,0x6b96,0)],
    [],
    [(0,0,0,0),(0x11ceb,0x11c77,0x11c76,0),(0x11e78,0xed8b,0xe55d,0),(0xed57,0xaf66,0xa566,0),(0xbcc9,0x7994,0x6f12,0)],
    [(0x10acc,0x10a1c,0x10a1c,0),(0x10d17,0x1087b,0x107b5,0x1104e),(0x107c9,0xce36,0xc4ef,0),(0xd426,0x94cb,0x8aea,0),(0xa816,0x644d,0x5a0b,0)],
    [(0xfbf7,0xfb0b,0xfb0b,0),(0xfefd,0xe8eb,0xe55c,0x1031c),(0xecfe,0xb1ab,0xa871,0),(0xbdff,0x7dcb,0x741b,0)],
    [(0xeed1,0xedaa,0xeda8,0),(0xf28f,0xcd0b,0xc737,0xf789),(0xd555,0x98de,0x8fc7,0),(0xaabd,0x6a2a,0x60ba,0)],
    [(0xe34d,0xe1eb,0xe1e9,0),(0xe7c0,0xb4a1,0xacf7,0xed8b),(0xc0a6,0x8390,0x7aac,0)],
    [(0xd95f,0xccf7,0xcb1a,0),(0xd7f9,0x9e86,0x9633,0),(0xaecf,0x718a,0x68e5,0)],
    [(0xd0fe,0xb688,0xb2b3,0),(0xc4bc,0x8ade,0x82be,0)],
    [(0xca22,0xa33f,0x9dce,0),(0xb44c,0x7a6a,0x7288,0)],
    [(0xc4c2,0x92f4,0x8c35,0)],
    [(0xbb38,0x84c8,0x7da2,0)]],?_⟩
  decide +kernel

lemma test26z2 : Willow.Trial 26 2 4 0 (Tundra.gate 26 2) := by
  refine ⟨0x278d0,0x133d0,1,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x126e3,0xf4a3,0xecef,0),(0xf4fb,0xbd2d,0xb4df,0),(0xcacc,0x8eb9,0x8605,0),(0xa7b8,0x6866,0x5f73,0)],
    [],
    [(0,0,0,0),(0,0,0,0),(0x118f6,0x1186f,0x1186e,0),(0x11a88,0xef64,0xe910,0),(0xf0e0,0xbb3d,0xb398,0),(0xc869,0x8ee3,0x86e5,0),(0xa6eb,0x6a73,0x623c,0)],
    [(0,0,0,0),(0x107d5,0x10706,0x10706,0),(0x10a27,0x10585,0x104d8,0),(0x105fd,0xd3c3,0xccaa,0),(0xdab1,0xa43a,0x9cba,0),(0xb695,0x7ce2,0x751f,0),(0x9926,0x5d05,0x5517,0)],
    [(0,0,0,0),(0xfa05,0xf8ee,0xf8ed,0x10115),(0xfd14,0xe975,0xe6b3,0),(0xee52,0xbb07,0xb408,0),(0xc782,0x90ad,0x895f,0),(0xa78f,0x6e0c,0x668b,0)],
    [(0,0,0,0),(0xede5,0xec85,0xec84,0xf683),(0xf1ae,0xd0f4,0xcc86,0xfa5e),(0xd9bb,0xa5dd,0x9f06,0),(0xb731,0x8061,0x794e,0),(0x9b3b,0x6236,0x5afd,0)],
    [(0,0,0,0),(0xe369,0xe1c0,0xe1be,0xed88),(0xe7e9,0xbbcb,0xb609,0xf223),(0xc814,0x940e,0x8d6a,0),(0xa9a1,0x732a,0x6c59,0)],
    [(0,0,0,0),(0xda85,0xcf7c,0xce0d,0xe61f),(0xda43,0xa91d,0xa2ea,0),(0xb93e,0x856a,0x7f01,0),(0x9eb9,0x68e4,0x6258,0)],
    [(0,0,0,0),(0xd330,0xbc4a,0xb96c,0xe042),(0xca1d,0x98fe,0x92ff,0),(0xad1f,0x79c9,0x73a0,0)],
    [(0,0,0,0),(0xcd62,0xac28,0xa824,0),(0xbcbd,0x8bf8,0x8632,0),(0xa3a1,0x710c,0x6b26,0)],
    [(0,0,0,0),(0xc915,0x9ef2,0x9a06,0),(0xb20b,0x81e6,0x7c5e,0)],
    [(0xbe46,0xb07c,0xaee3,0),(0xc1ac,0x9407,0x8edd,0),(0xa9f4,0x7aab,0x7564,0)],
    [(0xbc37,0xa4fe,0xa264,0),(0xb865,0x8b7d,0x868f,0)],
    [(0xbb9a,0x9c3f,0x98da,0),(0xb1b5,0x85c2,0x8111,0)],
    [(0xbc6e,0x962b,0x9228,0)],
    [(0xbae8,0x9250,0x8e2e,0)]],?_⟩
  decide +kernel

lemma test26z3 : Willow.Trial 26 3 6 70 (Tundra.gate 26 3) := by
  refine ⟨0x2a3c8,0x13308,2,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x13032,0x1012d,0xfaf2,0),(0x106a1,0xd3bc,0xcd23,0),(0xe477,0xae9e,0xa7c8,0),(0xc930,0x9125,0x8a26,0),(0xb462,0x7ac4,0x73ab,0)],
    [],
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x11ba1,0x11b00,0x11b00,0),(0x11d3a,0xf8d8,0xf444,0),(0xffc5,0xcf0e,0xc910,0),(0xdf68,0xac13,0xa5e0,0),(0xc5ce,0x9089,0x8a33,0),(0xb295,0x7bf0,0x7585,0)],
    [(0,0,0,0),(0,0,0,0),(0x10b72,0x10a7c,0x10a7b,0),(0x10dce,0x10a0b,0x10993,0),(0x10f59,0xe151,0xdbbf,0),(0xec58,0xbb78,0xb5aa,0),(0xd043,0x9d43,0x974d,0),(0xbab0,0x8626,0x8017,0),(0xab4d,0x75b7,0x6f99,0)],
    [(0,0,0,0),(0xfb81,0xfa35,0xfa34,0x105a6),(0xfe9c,0xfd51,0xfd50,0x108cf),(0x101b8,0xf15c,0xef67,0x10bfb),(0xfa88,0xcc30,0xc6c7,0),(0xdbe9,0xab3d,0xa5a8,0),(0xc3ef,0x918f,0x8bdb,0),(0xb242,0x7eaf,0x78e9,0)],
    [(0,0,0,0),(0xefa2,0xee00,0xedfe,0xfc12),(0xf379,0xf1d9,0xf1d7,0x10000),(0xf754,0xdc20,0xd8ff,0),(0xe8c7,0xba80,0xb549,0),(0xce59,0x9e30,0x98d8,0),(0xba56,0x88d5,0x8366,0),(0xac73,0x7a0c,0x7491,0)],
    [(0,0,0,0),(0xe56d,0xe375,0xe372,0xf41b),(0xe9fe,0xe808,0xe805,0xf8cb),(0xee93,0xca27,0xc61e,0),(0xd9f2,0xac10,0xa711,0),(0xc38e,0x942b,0x8f13,0),(0xb364,0x82f8,0x7dd0,0)],
    [(0,0,0,0),(0xdcd5,0xda87,0xda83,0xedba),(0xe21f,0xd90d,0xd810,0xf32d),(0xe6c2,0xbb34,0xb68e,0),(0xcdf0,0xa0b8,0x9bf5,0),(0xbb74,0x8d10,0x883a,0),(0xaf0b,0x7fe5,0x7b04,0)],
    [(0,0,0,0),(0xd5d2,0xd32d,0xd328,0xe8ea),(0xdbd2,0xc908,0xc70e,0xef21),(0xd980,0xae80,0xaa11,0),(0xc4a8,0x9857,0x93d2,0),(0xb5fa,0x88c6,0x8434,0)],
    [(0,0,0,0),(0xd05a,0xcd60,0xcd5a,0xe5a9),(0xd712,0xbc03,0xb946,0),(0xcf03,0xa4d1,0xa09d,0),(0xbe08,0x92d2,0x8e8d,0),(0xb315,0x873c,0x82ee,0)],
    [(0,0,0,0),(0xcc68,0xc919,0xc911,0xe3f4),(0xd3d6,0xb1de,0xae8e,0),(0xc739,0x9e0b,0x9a12,0),(0xba04,0x9014,0x8c10,0)],
    [(0,0,0,0),(0xc9f5,0xbeae,0xbd99,0),(0xd192,0xaa76,0xa6c7,0),(0xc211,0x9a15,0x9659,0),(0xb891,0x9010,0x8c4c,0)],
    [(0,0,0,0),(0xc8ff,0xb641,0xb486,0),(0xcb42,0xa542,0xa1cd,0),(0xbf81,0x98df,0x9560,0)],
    [(0,0,0,0),(0xc982,0xb08f,0xae57,0),(0xc790,0xa2d7,0x9f9b,0),(0xbf82,0x9a5e,0x971b,0)],
    [(0,0,0,0),(0xcb7d,0xad87,0xaaf5,0),(0xc674,0xa325,0xa023,0)],
    [(0xc3ee,0xb85f,0xb767,0),(0xce86,0xad14,0xaa50,0),(0xc7e9,0xa625,0xa35c,0)],
    [(0xc819,0xb6ee,0xb58c,0),(0xcee0,0xaee5,0xac57,0)],
    [(0xcdbd,0xb817,0xb669,0),(0xd1cc,0xb366,0xb10d,0)],
    [(0xd4dc,0xbbd5,0xb9f6,0)],
    [(0xdd2f,0xc221,0xc030,0)]],?_⟩
  decide +kernel

lemma test25z1 : Willow.Trial 25 1 3 0 (Tundra.gate 25 1) := by
  refine ⟨0x278d0,0x13df8,1,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x12c62,0xf18c,0xe6e6,0),(0xf00a,0xad3f,0xa19a,0),(0xbc8d,0x73b7,0x6774,0)],
    [],
    [(0,0,0,0),(0x11f03,0x11e84,0x11e84,0),(0x120b4,0xee41,0xe57b,0),(0xee04,0xade1,0xa320,0),(0xbc4d,0x7699,0x6b4a,0)],
    [(0x10c11,0x10b52,0x10b51,0),(0x10e92,0x109ff,0x10933,0),(0x10937,0xcdc3,0xc3d1,0),(0xd42b,0x9293,0x87f7,0),(0xa752,0x6114,0x560f,0)],
    [(0xfcb7,0xfbb6,0xfbb5,0),(0x10004,0xe942,0xe572,0x10486),(0xeda2,0xb059,0xa678,0),(0xbd9f,0x7b32,0x70d0,0)],
    [(0xef33,0xedf1,0xedf0,0),(0xf347,0xcc8c,0xc64f,0xf8b8),(0xd575,0x9705,0x8d4c,0),(0xaa36,0x677b,0x5d62,0)],
    [(0xe375,0xe1f3,0xe1f1,0),(0xe84e,0xb399,0xab6c,0xeea3),(0xc082,0x817d,0x7801,0)],
    [(0xd972,0xcc90,0xca8f,0),(0xd856,0x9d30,0x9454,0),(0xaea5,0x6f86,0x6651,0)],
    [(0xd11d,0xb5c9,0xb1b2,0),(0xc4f6,0x8975,0x80d5,0)],
    [(0xca6e,0xa26d,0x9ca6,0),(0xb49f,0x7932,0x70da,0)],
    [(0xc55d,0x924d,0x8b2d,0)],
    [(0xbc29,0x847f,0x7cf9,0)]],?_⟩
  decide +kernel

lemma test25z2 : Willow.Trial 25 2 4 0 (Tundra.gate 25 2) := by
  refine ⟨0x278d0,0x13754,1,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x12a3e,0xf6bd,0xee8d,0),(0xf709,0xbda1,0xb4c7,0),(0xcc36,0x8e53,0x850a,0),(0xa914,0x67d7,0x5e4a,0)],
    [],
    [(0,0,0,0),(0,0,0,0),(0x11b67,0x11ad3,0x11ad3,0),(0x11d1e,0xf0f6,0xea44,0),(0xf28a,0xbb7a,0xb35d,0),(0xc999,0x8e7c,0x85ff,0),(0xa834,0x6a10,0x6157,0)],
    [(0,0,0,0),(0x10985,0x108a3,0x108a3,0),(0x10c0e,0x10782,0x106d2,0),(0x107f1,0xd47e,0xccfd,0),(0xdbf2,0xa411,0x9c20,0),(0xb7ba,0x7c83,0x744a,0),(0x9ab9,0x5d0b,0x54a6,0)],
    [(0,0,0,0),(0xfb42,0xfa12,0xfa11,0x10300),(0xfe9a,0xea8e,0xe7a6,0),(0xefbe,0xbb38,0xb3d5,0),(0xc89c,0x906c,0x88b5,0),(0xa8e6,0x6dfa,0x660d,0)],
    [(0,0,0,0),(0xeed8,0xed59,0xed57,0xf848),(0xf2fb,0xd17e,0xccd3,0),(0xdae4,0xa5d6,0x9ea3,0),(0xb863,0x8051,0x78de,0),(0x9cfe,0x62b4,0x5b18,0)],
    [(0,0,0,0),(0xe437,0xe269,0xe266,0xef4d),(0xe922,0xbc12,0xb606,0),(0xc93b,0x941a,0x8d21,0),(0xab27,0x738e,0x6c65,0)],
    [(0,0,0,0),(0xdb54,0xd002,0xce7f,0xe808),(0xdb77,0xa95f,0xa2e2,0),(0xbaa0,0x85ce,0x7f18,0),(0xa0cd,0x69fc,0x6322,0)],
    [(0,0,0,0),(0xd422,0xbcbd,0xb9bc,0xe272),(0xcb73,0x997c,0x933a,0),(0xaef6,0x7ac6,0x7459,0)],
    [(0,0,0,0),(0xce99,0xacca,0xa89a,0),(0xbe70,0x8cf3,0x86f3,0),(0xa627,0x72e0,0x6cbf,0)],
    [(0,0,0,0),(0xcab3,0xa001,0x9ae7,0),(0xb455,0x839e,0x7de4,0)],
    [(0xbfb2,0xb1a4,0xaffa,0),(0xc3d2,0x95bd,0x9069,0),(0xad0e,0x7d5e,0x77ed,0)],
    [(0xbe3c,0xa6ba,0xa40b,0),(0xbb43,0x8e13,0x8903,0)],
    [(0xbe59,0x9ecb,0x9b50,0),(0xb584,0x8975,0x84ab,0)],
    [(0xc009,0x99bf,0x95aa,0)],
    [(0xbf8f,0x9725,0x92f9,0)]],?_⟩
  decide +kernel

lemma test25z3 : Willow.Trial 25 3 7 37 (Tundra.gate 25 3) := by
  refine ⟨0x2a3c8,0x137b8,2,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x134dc,0x10538,0xfeb7,0),(0x10abc,0xd70c,0xd026,0),(0xe8a8,0xb1ef,0xaac7,0),(0xce0c,0x951f,0x8dcc,0),(0xba78,0x8002,0x7895,0)],
    [],
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x11f16,0x11e66,0x11e66,0),(0x120d6,0xfc11,0xf752,0),(0x10332,0xd1db,0xcba0,0),(0xe318,0xaf17,0xa8a5,0),(0xca52,0x9465,0x8dce,0),(0xb879,0x813b,0x7a8f,0)],
    [(0,0,0,0),(0,0,0,0),(0x10e34,0x10d28,0x10d27,0),(0x110ca,0x10d40,0x10ccc,0),(0x1128d,0xe406,0xde42,0),(0xef97,0xbe29,0xb827,0),(0xd424,0xa095,0x9a69,0),(0xbfbe,0x8ab1,0x846b,0),(0xb212,0x7c10,0x75ba,0)],
    [(0,0,0,0),(0xfd97,0xfc2e,0xfc2c,0x108bd),(0x100fe,0xff95,0xff94,0),(0x10467,0xf3f5,0xf1f3,0),(0xfd72,0xceaa,0xc916,0),(0xdf3f,0xae21,0xa85d,0),(0xc842,0x9576,0x8f94,0),(0xb819,0x842e,0x7e3a,0)],
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0xebac,0xbd0f,0xb7b3,0),(0xd208,0xa18e,0x9c0f,0),(0xbf58,0x8d95,0x8801,0),(0xb350,0x80c1,0x7b20,0)],
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0xc7d4,0x9847,0x9311,0),(0xb953,0x88d4,0x838e,0)],
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0xb624,0x871c,0x8225,0)]],?_⟩
  decide +kernel

lemma test24z1 : Willow.Trial 24 1 3 0 (Tundra.gate 24 1) := by
  refine ⟨0x278d0,0x14244,1,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x12f8b,0xf2c3,0xe746,0),(0xf10c,0xabaf,0x9f14,0),(0xbc37,0x706a,0x6321,0)],
    [],
    [(0,0,0,0),(0x12150,0x120c5,0x120c5,0),(0x1232b,0xef1c,0xe5ae,0),(0xeed4,0xac5c,0xa0c4,0),(0xbbf0,0x7391,0x675e,0)],
    [(0x10d78,0x10ca6,0x10ca5,0),(0x11036,0x10bb4,0x10ae2,0),(0x10ad1,0xcd60,0xc2b1,0),(0xd44f,0x9056,0x84ea,0),(0xa6b5,0x5ddb,0x51fe,0)],
    [(0xfd8f,0xfc76,0xfc75,0),(0x1012c,0xe9b2,0xe59c,0x10620),(0xee69,0xaf0e,0xa472,0),(0xbd62,0x789b,0x6d74,0)],
    [(0xefa9,0xee49,0xee47,0),(0xf41f,0xcc1b,0xc56b,0xfa19),(0xd5b8,0x9534,0x8aca,0),(0xa9de,0x64dd,0x5a0c,0)],
    [(0xe3b3,0xe20d,0xe20a,0),(0xe901,0xb2a2,0xa9e5,0xeff4),(0xc08b,0x7f7f,0x755c,0)],
    [(0xd9a0,0xcc3e,0xca17,0),(0xd8de,0x9bf4,0x9284,0),(0xaeb7,0x6dab,0x63dc,0)],
    [(0xd163,0xb529,0xb0ca,0),(0xc569,0x8838,0x7f0e,0)],
    [(0xcaf1,0xa1ca,0x9ba7,0),(0xb540,0x7842,0x6f6a,0)],
    [(0xc643,0x91ee,0x8a67,0)],
    [(0xbd7e,0x849f,0x7cb5,0)]],?_⟩
  decide +kernel

lemma test24z2 : Willow.Trial 24 2 4 0 (Tundra.gate 24 2) := by
  refine ⟨0x278d0,0x13ba0,1,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x12e07,0xf93f,0xf088,0),(0xf97a,0xbe6a,0xb4f6,0),(0xce10,0x8e4d,0x8461,0),(0xab03,0x67cb,0x5d95,0)],
    [],
    [(0,0,0,0),(0,0,0,0),(0x11e27,0x11d86,0x11d85,0),(0x1200a,0xf2db,0xebc2,0),(0xf488,0xbc01,0xb364,0),(0xcb31,0x8e73,0x856d,0),(0xaa0b,0x6a34,0x60ee,0)],
    [(0,0,0,0),(0x10b70,0x10a7a,0x10a79,0),(0x10e3a,0x109cd,0x1091c,0),(0x10a31,0xd581,0xcd8f,0),(0xdd8a,0xa439,0x9bce,0),(0xb957,0x7c97,0x73e0,0),(0x9cf6,0x5dbb,0x54d5,0)],
    [(0,0,0,0),(0xfcb5,0xfb68,0xfb67,0x1053a),(0x10060,0xebea,0xe8da,0),(0xf174,0xbbb1,0xb3e5,0),(0xca1b,0x908e,0x8867,0),(0xaacd,0x6e7b,0x661b,0)],
    [(0,0,0,0),(0xefff,0xee5c,0xee59,0xfa61),(0xf488,0xd249,0xcd5e,0),(0xdc61,0xa625,0x9e8f,0),(0xba0f,0x80bf,0x78e6,0),(0x9f72,0x63eb,0x5be8,0)],
    [(0,0,0,0),(0xe53e,0xe344,0xe341,0xf16f),(0xeaa2,0xbca5,0xb64b,0),(0xcac8,0x9493,0x8d41,0),(0xad45,0x7495,0x6d11,0)],
    [(0,0,0,0),(0xdc63,0xd0cb,0xcf34,0xea5e),(0xdd01,0xaa01,0xa338,0),(0xbc82,0x86bf,0x7fbb,0),(0xa39e,0x6be2,0x64b8,0)],
    [(0,0,0,0),(0xd563,0xbd83,0xba5f,0xe525),(0xcd34,0x9a76,0x93f1,0),(0xb171,0x7c7a,0x75c9,0)],
    [(0,0,0,0),(0xd033,0xadda,0xa97f,0),(0xc0ae,0x8e91,0x8857,0),(0xa97b,0x759e,0x6f42,0)],
    [(0xc416,0xc0c2,0xc06e,0),(0xcccd,0xa1a1,0x9c5b,0),(0xb752,0x8628,0x803e,0)],
    [(0xc19b,0xb351,0xb197,0),(0xc693,0x982e,0x92b4,0),(0xb10b,0x811a,0x7b82,0)],
    [(0xc0dd,0xa924,0xa661,0),(0xbeea,0x919a,0x8c6d,0)],
    [(0xc1d9,0xa234,0x9ea7,0),(0xba52,0x8e56,0x8978,0)],
    [(0xc48e,0x9e69,0x9a48,0)],
    [(0xc556,0x9d52,0x9922,0)]],?_⟩
  decide +kernel

lemma test24z3 : Willow.Trial 24 3 8 20 (Tundra.gate 24 3) := by
  refine ⟨0x2a3c8,0x13d30,2,[
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x13a34,0x10a05,0x1033f,0),(0x10f97,0xdb2f,0xd3fc,0),(0xedc1,0xb640,0xaec5,0),(0xd412,0x9a5d,0x92b5,0),(0xc20f,0x86e3,0x7f20,0)],
    [],
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0x12310,0x12250,0x1224f,0),(0x124fe,0xffea,0xfb01,0x12b89),(0x10742,0xd563,0xceed,0),(0xe79b,0xb30a,0xac5a,0),(0xcff1,0x997c,0x92a6,0),(0xbfd4,0x8825,0x813a,0)],
    [(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0),(0xd8f2,0xa4f7,0x9e96,0),(0xc60f,0x90a8,0x8a2c,0),(0xba84,0x8447,0x7dbd,0)]],?_⟩
  decide +kernel
end Reed

end
end Packet617

/- Local estimates for the balanced colouring problem. -/

namespace Local617
open Finset SimpleGraph Erdos617.ColoredLists
open scoped Classical
noncomputable section

variable {V : Type} {r : ℕ} {G : SimpleGraph V} {U A I B X Y : Finset V}
    {s t d a b : ℕ} {x y z i j : V}

namespace Birch
variable {C L F : Finset V} {B m n K D p q u : ℕ}

lemma card_sum {T : Type} {P : Finset T} {U : V → Finset T}
    (sub : ∀ i ∈ X,U i ⊆ P)
    (sep : ∀ i ∈ X,∀ j ∈ X,i ≠ j → ∀ c ∈ U i, c ∈ U j → ∀ d ∈ U i,d ∈ U j → c=d) :
    (∑ i ∈ X,(U i).card*((U i).card-1)) ≤ P.card*(P.card-1) := by
  classical
  have dis : Set.PairwiseDisjoint (↑X:Set V) (fun i => (U i).offDiag) := by
    intro i hi j hj ne
    apply Finset.disjoint_left.mpr
    intro e ei ej
    obtain ⟨a,b,c⟩ := mem_offDiag.mp ei
    obtain ⟨d,f,_⟩ := mem_offDiag.mp ej
    exact c (sep i hi j hj ne _ a d _ b f)
  have le : X.biUnion (fun i => (U i).offDiag) ⊆ P.offDiag := by
    intro e he
    obtain ⟨i,hi,k⟩ := mem_biUnion.mp he
    exact offDiag_mono (sub i hi) k
  have h := card_le_card le
  rw [card_biUnion dis] at h
  simpa only [Nat.mul_sub_left_distrib,mul_one,offDiag_card] using h

lemma pair_cover (pal : Palette G r) (cl : ∀ i ∈ C,∀ j ∈ C,i ≠ j → G.Adj i j)
    (n : C.card+1=r) (out : x ∉ C) (dj : Disjoint C X) (abs : x ∉ X) :
    (∑ i ∈ X,(deg G C i-1)*(deg G C i-2)) ≤
      (C.card-deg G C x)*((C.card-deg G C x)-1) := by
  obtain ⟨color,c,no,rfl⟩ := pal.realized
  let A := univ.erase c
  let W := fun i => A.filter (fun k => deg (targetGraph color k) C i=0)
  let G := targetGraph color c
  have size : A.card=C.card := by
    simp only [A,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
    omega
  have ext (i : V) (ni : i ∉ C) : deg G C i ≤ (W i).card := by
    have b : Disjoint C ({i}:Finset V) := by simp [ni]
    have f := others_cnt color c b
    simp only [cnt,sum_singleton] at f
    have l : (A\W i).card ≤ ∑ k ∈ A\W i,deg (targetGraph color k) C i := by
      rw [← mul_one (A\W i).card,← smul_eq_mul,← sum_const]
      apply sum_le_sum
      intro k hk
      obtain ⟨v,w⟩ := mem_sdiff.mp hk
      exact Nat.one_le_iff_ne_zero.mpr fun h => w (mem_filter.mpr ⟨v,h⟩)
    have m := l.trans (sum_le_sum_of_subset (show A\W i ⊆ A from sdiff_subset))
    have g := card_sdiff_add_card_eq_card (show W i ⊆ A from filter_subset ..)
    have w := deg_compl G ni
    change (∑ k ∈ A,deg (targetGraph color k) C i) = deg Gᶜ C i at f
    omega
  have unique (i j : V) (a b : Fin r)
      (h : (targetGraph color a).Adj i j) (k : (targetGraph color b).Adj i j) : a=b := by
    obtain ⟨_,u⟩ := h
    obtain ⟨_,v⟩ := k
    exact u.symm.trans v
  have edge (i : V) (ni : i ∉ C) (j : V) (nj : j ∉ C) (ne : i ≠ j)
      (k : Fin r) (hi : k ∈ W i) (hj : k ∈ W j) : (targetGraph color k).Adj i j := by
    let F := targetGraph color k
    have nk : k ≠ c := (mem_erase.mp (mem_filter.mp hi).1).1
    have cc : F.IsIndepSet (↑C:Set V) := fun a ha b hb d link =>
      nk (unique _ _ _ _ link (cl _ ha _ hb d))
    have free (l : V) (hl : k ∈ W l) : ∀ t ∈ C,¬F.Adj l t := by
      intro t ht u
      have g : 0 < deg F C l := card_pos.mpr ⟨t,mem_filter.mpr ⟨ht,u⟩⟩
      exact g.ne' (mem_filter.mp hl).2
    by_contra h
    have cap := (palette_of_no color k pal.hr no).cap (insert i (insert j C)) _
      (Subset.refl _) (indep_insert (indep_insert cc (free j hj)) (fun t ht => by
        rcases mem_insert.mp ht with rfl|ht
        · exact h
        exact free i hi _ ht))
    rw [card_insert_of_notMem (by simp [ne,ni]),card_insert_of_notMem nj] at cap
    omega
  let D i := W i \ W x
  have l (i) (hi : i ∈ X) : deg G C i-1 ≤ (D i).card := by
    have u : (W i ∩ W x).card ≤ 1 := by
      apply card_le_one.mpr
      intro y hy z hz
      have v := disjoint_right.mp dj hi
      have e : i ≠ x := fun g => abs (g ▸ hi)
      exact unique i x _ _
        (edge _ v _ out e _ (mem_inter.mp hy).1 (mem_inter.mp hy).2)
        (edge _ v _ out e _ (mem_inter.mp hz).1 (mem_inter.mp hz).2)
    have t := card_sdiff_add_card_inter (W i) (W x)
    have a := ext i (disjoint_right.mp dj hi)
    unfold D
    omega
  have t := card_sum (P:=A\W x) (X:=X) (U:=D) (fun _ _ =>
    sdiff_subset_sdiff (filter_subset ..) (Subset.refl _)) (by
      intro i hi j hj ne a ai aj b bi bj
      have g := edge _ (disjoint_right.mp dj hi) _ (disjoint_right.mp dj hj) ne
      exact unique i j _ _ (g _ (mem_sdiff.mp ai).1 (mem_sdiff.mp aj).1)
        (g _ (mem_sdiff.mp bi).1 (mem_sdiff.mp bj).1))
  refine le_trans (sum_le_sum fun i hi => Nat.mul_le_mul (l i hi) (show deg G C i-2 ≤ (D i).card-1 by
    have := l i hi;omega)) (le_trans t ?_)
  have h := ext _ out
  unfold G at h
  have q := card_sdiff_add_card_eq_card (show W x ⊆ A from filter_subset ..)
  apply Nat.mul_le_mul <;> omega


lemma affine (pal : Palette G r) (cl : ∀ i ∈ C,∀ j ∈ C,i ≠ j → G.Adj i j)
    (n : C.card+1=r) (lc : L ⊆ C) (hi : x ∈ X\C)
    (size : ∀ j ∈ L,(block G X j\C).card=K)
    (floor : ∀ j ∈ L,s ≤ cnt G (block G X j\C) C)
    (ok : ∀ t ≤ C.card,(p*t-q)*t ≤ u*(t-1)*(t-2)) :
    L.card*(p*s-q*K) ≤ u*(C.card-deg G C x)*((C.card-deg G C x)-1)+
      min L.card (deg G C x)*(p*deg G C x-q) := by
  let R := X\C
  let w i := p*deg G C i-q
  have row (j : V) (hj : j ∈ L) : p*s-q*K ≤ ∑ i ∈ block G X j\C,w i := by
    apply Nat.sub_le_iff_le_add.mpr
    have a := Nat.mul_le_mul_left p (floor j hj)
    apply a.trans
    rw [cnt,mul_sum,← size j hj,Nat.mul_comm q,← smul_eq_mul,← sum_const,← sum_add_distrib]
    apply sum_le_sum
    intro i hi
    unfold w
    omega
  have equal (j : V) (hj : j ∈ L) : block G X j\C = R.filter (G.Adj j) := by
    ext i
    simp only [block,mem_sdiff,mem_insert,mem_filter,R]
    constructor
    · rintro ⟨e|⟨a,b⟩,g⟩
      · exact False.elim (g (e ▸ lc hj))
      exact ⟨⟨a,g⟩,b⟩
    rintro ⟨⟨a,g⟩,b⟩
    exact ⟨Or.inr ⟨a,b⟩,g⟩
  have sum : L.card*(p*s-q*K) ≤ ∑ i ∈ R,deg G L i*w i := by
    rw [← smul_eq_mul,← sum_const]
    refine le_trans (sum_le_sum row) ?_
    rw [sum_congr rfl (fun j hj => by rw [equal j hj,sum_filter]),sum_comm]
    apply sum_le_sum
    intro i _
    rw [deg,← smul_eq_mul,← sum_const,sum_filter]
    exact le_of_eq (sum_congr rfl fun j _ => by simp only [adj_comm (G:=G) (v:=j)])
  have l (i : V) : deg G L i ≤ min L.card (deg G C i) := by
    exact le_min (card_filter_le ..) (card_le_card (filter_subset_filter _ lc))
  have b := pair_cover (X:=R.erase x) pal cl n (mem_sdiff.mp hi).2
    (disjoint_sdiff_self_right.mono_right (erase_subset ..)) (notMem_erase _ _)
  rw [← add_sum_erase R _ hi,add_comm] at sum
  apply sum.trans
  apply Nat.add_le_add _ (Nat.mul_le_mul_right _ (l _))
  refine le_trans ?_ (show u*((∑ i ∈ R.erase x,(deg G C i-1)*(deg G C i-2))) ≤ _
    from (Nat.mul_le_mul_left u b).trans_eq (mul_assoc ..).symm)
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  rw [← mul_assoc]
  exact (Nat.mul_le_mul_right (w i) (le_trans (l i) (min_le_right ..))).trans
    ((Nat.mul_comm _ _).le.trans (ok _ (card_filter_le ..)))

end Birch

end
end Local617

/- Weighted elimination of closed neighbourhoods. -/

namespace Packet617
open Finset
open scoped Classical
noncomputable section

variable {V W : Type} {X Y Z A B C P L H F : Finset V}
  {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}

variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}

variable {J : Finset V} {θ A₀ : ℝ}

namespace Willow
open Local617 Quartz Gem
variable {N : SimpleGraph V} {Z H I : ℕ} {pay : Gate}

theorem rich_cluster [Fintype V] (P : Pivot N X r Z H a δ pay)
    (za : Z*a < r) (ok : Trial r Z H I pay) (hx : x ∈ X) (ny : (block N X x).card=r+Z) :
    Local N X (block N X x) r Z I → ∃ C : Finset V, Cluster N X C r Z ∧ Local N X C r Z I := by
  intro wc
  let Y := block N X x
  have sub : Y ⊆ X := block_subset N hx
  obtain ⟨D,m⟩ := obtain_balanced (fromGraph N) Y
  have v : x ∈ Y := mem_insert_self ..
  have e : D.pay x=0 := m.center v (fun j hj =>
    (mem_filter.mp (show j ∈ Packet617.row (fromGraph N) X x by
      rw [fromGraph_row _ hx]; exact hj)).2)
  have l := P.core.cl (low D Y) ((filter_subset _ _).trans sub)
    (fun i hi j hj ne => (m.full i hi j hj).resolve_left ne)
  have u := partition_card D Y
  change Y.card=r+Z at ny
  rw [ny] at u
  have nr := P.core.hr
  by_cases large : Z+2 ≤ (mid D Y).card+(high D Y).card
  · exact (trial m P.core sub ny P.mi P.pd P.ud P.rate ⟨x,v,e⟩
      (fun A s => P.few A (s.trans sub)) P.nz za wc (P.stop x hx ny) ok large).elim
  refine ⟨low D Y,⟨(filter_subset _ _).trans sub,m.full,by omega,x,mem_filter.mpr ⟨v,by linarith⟩,ny⟩,?_⟩
  exact wc.imp_right ((sum_le_sum_of_subset_of_nonneg (show low D Y ⊆ Y from filter_subset ..)
    (fun i hi _ => excess_nn P.mi i (sub hi))).trans_lt ·)


lemma rich_clump [Fintype V] (P : Pivot N X r Z H a δ pay)
    (za : Z*a < r) (pa : Z+3 ≤ a) (ok : Trial r Z H I pay) (ch : choice r Z I)
    (hx : x ∈ X) (ny : (block N X x).card=r+Z) :
    ∃ C : Finset V, Cluster N X C r Z ∧ Local N X C r Z I := by
  rw [choice,Bool.or_eq_true,decide_eq_true_eq,List.all_eq_true] at ch
  rcases ch with u|v
  · exact rich_cluster P za ok hx ny (Or.inl u)
  have ar := P.core.hi
  have t := v a (List.mem_range.mpr (by omega))
  rw [decide_eq_true_eq] at t
  obtain ⟨i,hi,j,l⟩ := select P.core P.mi
    ((t.resolve_left pa.not_gt).resolve_left za.not_ge)
  exact rich_cluster P za ok hi j l


end Willow

namespace Maple
open Local617 Quartz Gem Cedar
variable {N : SimpleGraph V} {Z H I m n T d E S : ℕ} {pay : Gate} {i : V}

def Economy (r Z I H S T d E : ℕ) : Prop :=
  H ≤ d ∧ d < r-1 ∧ d+T=r-1 ∧ (I=0 ∨ E<I) ∧
    T+Z ≤ S ∧ S ≤ (Z+1)*T ∧ 2*S ≤ 2*(r-1)+Z*(Z+1) ∧
    (d ≤ E ∨ 2*S ≤ 2*d+(Z+1)*(Z+2)) ∧
    ∀ n, n ≤ max 1 (r-1-E) → ∀ p q u : ℕ,
      (∀ t ≤ r-1,(p*t-q)*t ≤ u*(t-1)*(t-2)) →
      n*(p*S-q*(Z+1)) ≤ u*d*(d-1)+min n T*(p*T-q)

lemma orbit_sum (O : Orbit N X C Y F r Z H) : cnt N F C + miss N C F=(r-1)*(Z+1) := by
  rw [cnt,miss,← sum_add_distrib,← O.count,mul_comm,← smul_eq_mul,← sum_const]
  apply sum_congr rfl
  intro i hi
  rw [show Gem.holes N C i = deg Nᶜ C i from Pool.card_holes ..,
    deg_compl N (disjoint_left.mp O.sides hi)]
  have := O.size
  omega

lemma tax_eq (P : Pivot N X r Z H a δ pay) (A : Cluster N X C r Z) :
    ↑(∑ j ∈ C,Willow.tax N X r Z j) = ∑ j ∈ C,excess N X r Z j := by
  rw [Nat.cast_sum]
  apply sum_congr rfl
  intro j hj
  rw [Willow.tax,excess,Nat.cast_sub (P.mi j (A.sub hj))]
  push_cast
  rfl

theorem harvest (P : Pivot N X r Z H a δ pay) (A : Cluster N X C r Z)
    (cheap : Willow.Local N X C r Z I) :
    ∃ Y F i S T d,∃ E : ℕ,Best N X C Y F r Z H ∧ Stop (fromGraph N) Y (excess N X r Z) δ Z pay ∧
      i ∈ F ∧ Gem.holes N C i=d ∧ (∀ j ∈ F,d ≤ Gem.holes N C j) ∧
      (E:ℝ) = ∑ j ∈ C,excess N X r Z j ∧ S = cnt N F C ∧ Economy r Z I H S T d E := by
  let L := C.filter fun j => (block N X j).card=r+Z
  have h : L.Nonempty := by
    obtain ⟨j,hj,v⟩ := A.witness
    exact ⟨j,mem_filter.mpr ⟨hj,v⟩⟩
  obtain ⟨i,hi,top⟩ := L.exists_max_image (fun j => miss N C (block N X j\C)) h
  obtain ⟨ic,s⟩ := mem_filter.mp hi
  have O := orbit P A ic s
  have best : Best N X C (block N X i) (block N X i\C) r Z H := by
    refine ⟨O,?_⟩
    intro j hj
    let D := Pool.holes (fromGraph N) C j
    have dc : D ⊆ C := filter_subset ..
    by_cases f : ∀ k ∈ D,(1:ℝ) ≤ excess N X r Z k
    · left
      change (D.card:ℝ) ≤ _
      have u : (∑ _ ∈ D,(1:ℝ)) ≤ ∑ k ∈ D,excess N X r Z k := sum_le_sum f
      simp only [sum_const,nsmul_eq_mul,mul_one] at u
      exact u.trans (sum_le_sum_of_subset_of_nonneg dc fun k hk _ => excess_nn P.mi k (A.sub hk))
    push Not at f
    obtain ⟨k,hk,w⟩ := f
    have kc := dc hk
    have u : (block N X k).card=r+Z := by
      rw [block_card]
      have lo := P.mi k (A.sub kc)
      unfold excess at w
      have d : deg N X k+1 < 1+(r+Z) := by exact_mod_cast (sub_lt_iff_lt_add.mp w)
      omega
    have no : j ∉ block N X k := by
      rw [← fromGraph_row N (A.sub kc)]
      exact fun h => (mem_filter.mp hk).2 ((fromGraph N).sym (mem_filter.mp h).2)
    have up := added P (orbit P A kc u) no
    have t := top k (mem_filter.mpr ⟨kc,u⟩)
    right
    omega

  let F := block N X i\C
  let E := ∑ j ∈ C,Willow.tax N X r Z j
  have count : F.card = Z+1 := O.count
  have sz := O.size
  have sum := orbit_sum O
  have e : (E:ℝ) = ∑ j ∈ C,excess N X r Z j := tax_eq P A
  obtain ⟨x,hx,minx⟩ := F.exists_min_image (Gem.holes N C) (card_pos.mp (by omega))
  have f (j) (hj : j ∈ F) : deg N C j + Gem.holes N C j=C.card := by
    rw [show Gem.holes N C j=deg Nᶜ C j from Pool.card_holes ..,
      deg_compl N (disjoint_left.mp O.sides hj)]
  have h := f x hx
  refine ⟨_,_,x,_,deg N C x,_,E,best,P.stop _ (A.sub ic) s,hx,rfl,minx,e,rfl,
    O.small _ hx,by have := O.large _ hx; omega,by omega,?_,?_,?_,?_,?_,?_⟩
  · exact cheap.imp_right (fun w => Nat.cast_lt.mp (e.trans_lt w))
  · change _ ≤ ∑ j ∈ F,deg N C j
    rw [← add_sum_erase F _ hx]
    apply Nat.add_le_add_left
    have p : Z=(F.erase x).card := by have := card_erase_add_one hx; omega
    rw [p,← mul_one (F.erase x).card,← smul_eq_mul,← sum_const]
    apply sum_le_sum
    intro j hj
    have g := (mem_erase.mp hj).2
    have := f j g
    have := O.large _ g
    omega
  · rw [← O.count,← smul_eq_mul,← sum_const,cnt]
    apply sum_le_sum
    intro j hj
    have := f j hj
    have := minx j hj
    omega
  · have g := O.amount
    unfold miss at sum
    linarith only [g,sum]
  · rcases best.gain _ hx with a|a
    · exact Or.inl (Nat.cast_le.mp (a.trans_eq e.symm))
    right
    linarith only [sum,a]
  intro n hn p q u ok
  have lc : L ⊆ C := filter_subset ..
  have ea : (C\L).card ≤ E := by
    refine le_trans ?_ (sum_le_sum_of_subset (f:=Willow.tax N X r Z) (show C\L ⊆ C from sdiff_subset))
    rw [← mul_one (C\L).card,← smul_eq_mul,← sum_const]
    apply sum_le_sum
    intro j hj
    obtain ⟨c,l⟩ := mem_sdiff.mp hj
    have ne : (block N X j).card ≠ r+Z := fun z => l (mem_filter.mpr ⟨c,z⟩)
    rw [block_card] at ne
    have := P.mi _ (A.sub c)
    unfold Willow.tax
    omega
  have nl : n ≤ L.card := by
    have := card_sdiff_add_card_eq_card lc
    have := card_pos.mpr (show L.Nonempty from ⟨i,hi⟩)
    omega
  obtain ⟨R,rl,rr⟩ := L.exists_subset_card_eq nl
  have aux (j) (hj : j ∈ R) := orbit P A (lc (rl hj)) (mem_filter.mp (rl hj)).2
  rw [← rr,← show C.card-deg N C x=Gem.holes N C x by omega]
  apply Birch.affine P.core.pal (fun i hi j hj ne => (A.cl _ hi _ hj).resolve_left ne)
    A.size (rl.trans lc) (mem_sdiff.mpr ⟨O.sub (O.sf hx),disjoint_left.mp O.sides hx⟩)
    (fun j hj => (aux j hj).count) _ (by rw [show C.card=r-1 by omega]; exact ok)
  intro j hj
  have := orbit_sum (aux j hj)
  have := top j (rl hj)
  omega


def Offer (r Z H S d E : ℕ) (pay : Gate) : Prop :=
  ∀ {V : Type} [Fintype V] {N : SimpleGraph V} {X C Y F : Finset V}
    {a : ℕ} {δ : ℝ} {i : V},
    Pivot N X r Z H a δ pay → Orbit N X C Y F r Z H →
    Stop (fromGraph N) Y (excess N X r Z) δ Z pay →
    i ∈ F → Gem.holes N C i=d → (∀ j ∈ F,d ≤ Gem.holes N C j) →
    (E:ℝ) = ∑ j ∈ C,excess N X r Z j → S = cnt N F C → False

variable {L M e : ℕ}

lemma afford (l : L ≤ d) (ms : M+S ≤ (r-1)*(Z+1)) (le : e ≤ E)
    (ok : Elm.Flat r Z H L M e pay) : Offer r Z H S d E pay := by
  intro V _ N X C Y F a δ i P O s _ _ lo fund sum
  have h := orbit_sum O
  exact Elm.flat P O s (fun j hj => l.trans (lo j hj)) (by omega)
    ((Nat.cast_le.mpr le).trans_eq fund) ok

lemma spear (le : e ≤ E) (ok : Elm.Single r Z H d e pay) :
    Offer r Z H S d E pay := by
  intro V _ N X C Y F a δ i P O s hi eq _ fund _
  exact Elm.single P O s hi eq ((Nat.cast_le.mpr le).trans_eq fund) ok

def line (r Z n d m p q u : ℕ) : Bool :=
  (List.range r).all (fun t => decide ((p*t-q)*t ≤ u*(t-1)*(t-2))) &&
  decide (u*d*(d-1)+min n (r-1-d)*(p*(r-1-d)-q) < n*(p*(m+1)-q*(Z+1)))

lemma crop {p q u : ℕ} (b : Economy r Z I H S T d E)
    (l : n ≤ max 1 (r-1-E)) (v : line r Z n d m p q u) : S ≤ m := by
  rw [line,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at v
  obtain ⟨_,f,h,_,_,_,_,_,bound⟩ := b
  rw [show r-1-d=T by omega] at v
  have g := bound n l p q u (fun t ht => of_decide_eq_true (v.1 _ (List.mem_range.mpr (by omega))))
  by_contra! z
  exact v.2.not_ge ((Nat.mul_le_mul_left n (Nat.sub_le_sub_right (Nat.mul_le_mul_left p z) _)).trans g)

def Plan (r Z : ℕ) (pay : Gate) : Prop :=
  ∃ H I : ℕ, (H ≤ 3 ∨ Bloom.test r Z H) ∧ Willow.Trial r Z H I pay ∧ Willow.choice r Z I ∧
    (Elm.Close r Z H pay ∨ ∀ S T d E, Economy r Z I H S T d E → Offer r Z H S d E pay)

theorem run [Fintype V] (M : Core N r X a) (hr : 17 ≤ r) (nz : 1 ≤ Z)
    (za : Z*a < r) (pa : Z+3 ≤ a) (mi : ∀ i ∈ X,r+Z ≤ deg N X i+1)
    (hx : x ∈ X) (ny : (block N X x).card=r+Z)
    (set : ∀ H, Few N X r H → Pivot N X r Z H a δ pay)
    (ok : Plan r Z pay) : False := by
  obtain ⟨H,I,f,v,g,c⟩ := ok
  have w : Few N X r H := by
    rcases f with k|k
    · intro Y s t
      have e := M.three17 hr Y s t
      omega
    exact Bloom.tested M nz za pa mi k
  have P := set H w
  obtain ⟨C,h,l⟩ := Willow.rich_clump P za pa v g hx ny
  obtain ⟨Y,F,i,S,T,d,E,o,s,hi,di,lo,b,t,e⟩ := harvest P h l
  rcases c with c|c
  · exact c P o s
  exact c S T d E e P o.toOrbit s hi di lo b t


open Elm (old basic twins special)

lemma plan34 (p : 1 ≤ Z) (q : Z*(Z+3) < 34) : Plan 34 Z (Tundra.gate 34 Z) := by
  have u : Z ≤ 4 := by nlinarith
  interval_cases Z
  · refine ⟨3,0,Or.inl (by decide +kernel),Reed.test34z1,by decide +kernel,?_⟩
    left
    exact old (L:=5) (A:=0x124f8) (m:=0xb77) (n:=505) (by decide +kernel)
  · refine ⟨4,0,Or.inr (by decide +kernel),Reed.test34z2,by decide +kernel,?_⟩
    left
    exact old (L:=6) (A:=0x124f8) (m:=0xac2) (n:=478) (by decide +kernel)
  · refine ⟨7,0,Or.inr (by decide +kernel),Reed.test34z3,by decide +kernel,?_⟩
    left
    exact basic (M:=93) (by decide) ⟨0x11796,0xdf37,0x9ce,464,0x2a2240,by decide +kernel⟩
  · refine ⟨15,0,Or.inr (by decide +kernel),Reed.test34z4,by decide +kernel,?_⟩
    left
    exact basic (M:=122) (by decide) ⟨0x11a59,0x8236,0x8b8,287,0x340889,by decide +kernel⟩

lemma plan33 (p : 1 ≤ Z) (q : Z*(Z+3) < 33) : Plan 33 Z (Tundra.gate 33 Z) := by
  have u : Z ≤ 4 := by nlinarith
  interval_cases Z
  · refine ⟨3,0,Or.inl (by decide +kernel),Reed.test33z1,by decide +kernel,?_⟩
    left
    exact old (L:=5) (A:=0x124f8) (m:=0xbd0) (n:=522) (by decide +kernel)
  · refine ⟨4,0,Or.inr (by decide +kernel),Reed.test33z2,by decide +kernel,?_⟩
    left
    exact old (L:=6) (A:=0x124f8) (m:=0xb01) (n:=502) (by decide +kernel)
  · refine ⟨7,0,Or.inr (by decide +kernel),Reed.test33z3,by decide +kernel,?_⟩
    left
    exact basic (M:=90) (by decide) ⟨0x119ba,0xdf37,0x993,522,0x28ef36,by decide +kernel⟩
  · refine ⟨16,0,Or.inr (by decide +kernel),Reed.test33z4,by decide +kernel,?_⟩
    left
    exact basic (M:=118) (by decide) ⟨0x11d14,0x7a12,0x76b,384,0x32d995,by decide +kernel⟩

lemma plan32 (p : 1 ≤ Z) (q : Z*(Z+3) < 32) : Plan 32 Z (Tundra.gate 32 Z) := by
  have u : Z ≤ 4 := by nlinarith
  interval_cases Z
  · refine ⟨3,0,Or.inl (by decide +kernel),Reed.test32z1,by decide +kernel,?_⟩
    left
    exact old (L:=5) (A:=0x124f8) (m:=0xc2e) (n:=540) (by decide +kernel)
  · refine ⟨4,0,Or.inr (by decide +kernel),Reed.test32z2,by decide +kernel,?_⟩
    left
    exact old (L:=6) (A:=0x124f8) (m:=0xb31) (n:=535) (by decide +kernel)
  · refine ⟨8,0,Or.inr (by decide +kernel),Reed.test32z3,by decide +kernel,?_⟩
    left
    exact basic (M:=87) (by decide) ⟨0x11c15,0xc350,0xa0d,473,0x27bcb9,by decide +kernel⟩
  · refine ⟨15,12,Or.inr (by decide +kernel),Reed.test32z4,by decide +kernel,?_⟩
    left
    exact twins (M:=114) (m:=117) (by decide) (by decide)
      ⟨0x10a6c,0x8236,0x919,325,0x51bdc4,by decide +kernel⟩
      ⟨0x1201d,0x8236,0x9ae,301,0x31aca7,by decide +kernel⟩

lemma plan31 (p : 1 ≤ Z) (q : Z*(Z+3) < 31) : Plan 31 Z (Tundra.gate 31 Z) := by
  have u : Z ≤ 4 := by nlinarith
  interval_cases Z
  · refine ⟨3,0,Or.inl (by decide +kernel),Reed.test31z1,by decide +kernel,?_⟩
    left
    exact old (L:=5) (A:=0x124f8) (m:=0xc92) (n:=560) (by decide +kernel)
  · refine ⟨4,0,Or.inr (by decide +kernel),Reed.test31z2,by decide +kernel,?_⟩
    left
    exact old (L:=6) (A:=0x124f8) (m:=0xb45) (n:=578) (by decide +kernel)
  · refine ⟨7,0,Or.inr (by decide +kernel),Reed.test31z3,by decide +kernel,?_⟩
    right
    intro S T d E body
    obtain ⟨dl,du,dt,cost,ls,us,sz,gain,_⟩ := (show Economy _ _ _ _ _ _ _ _ from body)
    by_cases large : 9 ≤ d
    · exact afford (e:=0) (L:=9) (M:=84) (by omega) (by omega) (by omega) ⟨0x11eb0,0xad9d,0xa42,454,0x268ad6,by decide +kernel⟩
    interval_cases d
    · by_cases cost0 : E ≤ 20
      · have red := crop (m:=34) (n:=10) (p:=10) (q:=22) (u:=12) body (by omega) (by decide +kernel)
        exact afford (e:=0) (L:=7) (M:=86) (by omega) (by omega) (by omega) ⟨0x11eb0,0xdf37,0xa89,548,0x268ad6,by decide +kernel⟩
      exact afford (e:=21) (L:=7) (M:=84) (by omega) (by omega) (by omega) ⟨0x10b20,0xdf37,0xa94,533,0x41d84a,by decide +kernel⟩
    · by_cases cost0 : E ≤ 21
      · have red := crop (m:=35) (n:=9) (p:=18) (q:=42) (u:=20) body (by omega) (by decide +kernel)
        exact afford (e:=0) (L:=8) (M:=85) (by omega) (by omega) (by omega) ⟨0x11eb0,0xc350,0xa7a,491,0x268ad6,by decide +kernel⟩
      exact afford (e:=22) (L:=8) (M:=84) (by omega) (by omega) (by omega) ⟨0x10683,0xc350,0xa94,497,0x48583e,by decide +kernel⟩
  · refine ⟨14,12,Or.inr (by decide +kernel),Reed.test31z4,by decide +kernel,?_⟩
    right
    intro S T d E body
    obtain ⟨dl,du,dt,cost,ls,us,sz,gain,_⟩ := (show Economy _ _ _ _ _ _ _ _ from body)
    by_cases large : 23 ≤ d
    · exact afford (e:=0) (L:=23) (M:=115) (by omega) (by omega) (by omega) ⟨0x1237e,0x54ec,0xad9,132,0x30828c,by decide +kernel⟩
    interval_cases d
    · exact afford (e:=0) (L:=14) (M:=121) (by omega) (by omega) (by omega) ⟨0x1237e,0x8b83,0xd90,248,0x30828c,by decide +kernel⟩
    · exact afford (e:=0) (L:=15) (M:=120) (by omega) (by omega) (by omega) ⟨0x1237e,0x8236,0xd05,239,0x30828c,by decide +kernel⟩
    · exact afford (e:=0) (L:=16) (M:=119) (by omega) (by omega) (by omega) ⟨0x1237e,0x7a12,0xc85,232,0x30828c,by decide +kernel⟩
    · exact afford (e:=0) (L:=17) (M:=118) (by omega) (by omega) (by omega) ⟨0x1237e,0x72e4,0xc0e,227,0x30828c,by decide +kernel⟩
    · exact afford (e:=0) (L:=18) (M:=117) (by omega) (by omega) (by omega) ⟨0x1237e,0x6c82,0xba0,223,0x30828c,by decide +kernel⟩
    · exact afford (e:=0) (L:=19) (M:=116) (by omega) (by omega) (by omega) ⟨0x1237e,0x66cc,0xb39,216,0x30828c,by decide +kernel⟩
    · exact afford (e:=0) (L:=20) (M:=115) (by omega) (by omega) (by omega) ⟨0x1237e,0x61a8,0xad9,213,0x30828c,by decide +kernel⟩
    · exact afford (e:=0) (L:=21) (M:=114) (by omega) (by omega) (by omega) ⟨0x1237e,0x5d02,0xa80,219,0x30828c,by decide +kernel⟩
    · by_cases cost0 : E ≤ 8
      · have red := crop (m:=36) (n:=22) (p:=28) (q:=68) (u:=30) body (by omega) (by decide +kernel)
        exact afford (e:=0) (L:=22) (M:=114) (by omega) (by omega) (by omega) ⟨0x1237e,0x58c8,0xa80,189,0x30828c,by decide +kernel⟩
      exact afford (e:=9) (L:=22) (M:=113) (by omega) (by omega) (by omega) ⟨0x1131d,0x58c8,0xa2c,190,0x46ec04,by decide +kernel⟩

lemma plan30 (p : 1 ≤ Z) (q : Z*(Z+3) < 30) : Plan 30 Z (Tundra.gate 30 Z) := by
  have u : Z ≤ 4 := by nlinarith
  interval_cases Z
  · refine ⟨3,0,Or.inl (by decide +kernel),Reed.test30z1,by decide +kernel,?_⟩
    left
    exact old (L:=5) (A:=0x126ec) (m:=0xcfd) (n:=587) (by decide +kernel)
  · refine ⟨4,0,Or.inr (by decide +kernel),Reed.test30z2,by decide +kernel,?_⟩
    left
    exact old (L:=6) (A:=0x124f8) (m:=0xae7) (n:=648) (by decide +kernel)
  · refine ⟨7,0,Or.inr (by decide +kernel),Reed.test30z3,by decide +kernel,?_⟩
    right
    intro S T d E body
    obtain ⟨dl,du,dt,cost,ls,us,sz,gain,_⟩ := (show Economy _ _ _ _ _ _ _ _ from body)
    by_cases large : 10 ≤ d
    · exact afford (e:=0) (L:=10) (M:=81) (by omega) (by omega) (by omega) ⟨0x12195,0x9c40,0xa07,474,0x2559c9,by decide +kernel⟩
    interval_cases d
    · by_cases cost0 : E ≤ 17
      · have red := crop (m:=32) (n:=12) (p:=10) (q:=22) (u:=12) body (by omega) (by decide +kernel)
        exact afford (e:=0) (L:=7) (M:=84) (by omega) (by omega) (by omega) ⟨0x12195,0xdf37,0xb09,565,0x2559c9,by decide +kernel⟩
      exact afford (e:=18) (L:=7) (M:=81) (by omega) (by omega) (by omega) ⟨0x10f5c,0xdf37,0xad0,552,0x3ce51a,by decide +kernel⟩
    · by_cases cost0 : E ≤ 18
      · have red := crop (m:=33) (n:=11) (p:=10) (q:=22) (u:=12) body (by omega) (by decide +kernel)
        exact afford (e:=0) (L:=8) (M:=83) (by omega) (by omega) (by omega) ⟨0x12195,0xc350,0xae1,514,0x2559c9,by decide +kernel⟩
      exact afford (e:=19) (L:=8) (M:=81) (by omega) (by omega) (by omega) ⟨0x10ae6,0xc350,0xadc,508,0x42b502,by decide +kernel⟩
    · by_cases cost0 : E ≤ 18
      · have red := crop (m:=34) (n:=11) (p:=10) (q:=22) (u:=12) body (by omega) (by decide +kernel)
        exact afford (e:=0) (L:=9) (M:=82) (by omega) (by omega) (by omega) ⟨0x12195,0xad9d,0xa90,483,0x2559c9,by decide +kernel⟩
      exact afford (e:=19) (L:=9) (M:=81) (by omega) (by omega) (by omega) ⟨0x10835,0xad9d,0xadc,473,0x463a2e,by decide +kernel⟩
  · refine ⟨13,12,Or.inr (by decide +kernel),Reed.test30z4,by decide +kernel,?_⟩
    right
    intro S T d E body
    obtain ⟨dl,du,dt,cost,ls,us,sz,gain,_⟩ := (show Economy _ _ _ _ _ _ _ _ from body)
    by_cases large : 23 ≤ d
    · exact afford (e:=0) (L:=23) (M:=115) (by omega) (by omega) (by omega) ⟨0x12748,0x54ec,0xcee,143,0x2f5bb0,by decide +kernel⟩
    interval_cases d
    · exact afford (e:=0) (L:=13) (M:=117) (by omega) (by omega) (by omega) ⟨0x12748,0x963e,0xe0e,252,0x2f5bb0,by decide +kernel⟩
    · exact afford (e:=0) (L:=14) (M:=116) (by omega) (by omega) (by omega) ⟨0x12748,0x8b83,0xd78,246,0x2f5bb0,by decide +kernel⟩
    · exact afford (e:=0) (L:=15) (M:=115) (by omega) (by omega) (by omega) ⟨0x12748,0x8236,0xcee,243,0x2f5bb0,by decide +kernel⟩
    · exact afford (e:=0) (L:=16) (M:=114) (by omega) (by omega) (by omega) ⟨0x12748,0x7a12,0xc6f,242,0x2f5bb0,by decide +kernel⟩
    · exact afford (e:=0) (L:=17) (M:=113) (by omega) (by omega) (by omega) ⟨0x12748,0x72e4,0xbf9,238,0x2f5bb0,by decide +kernel⟩
    · exact afford (e:=0) (L:=18) (M:=112) (by omega) (by omega) (by omega) ⟨0x12748,0x6c82,0xad8,286,0x2f5bb0,by decide +kernel⟩
    · by_cases cost0 : E ≤ 8
      · have red := crop (m:=33) (n:=21) (p:=18) (q:=42) (u:=20) body (by omega) (by decide +kernel)
        exact afford (e:=0) (L:=19) (M:=112) (by omega) (by omega) (by omega) ⟨0x12748,0x66cc,0xb3d,254,0x2f5bb0,by decide +kernel⟩
      exact afford (e:=9) (L:=19) (M:=111) (by omega) (by omega) (by omega) ⟨0x1166d,0x66cc,0xb25,211,0x44ac9a,by decide +kernel⟩
    · by_cases cost0 : E ≤ 7
      · have red := crop (m:=33) (n:=22) (p:=18) (q:=42) (u:=20) body (by omega) (by decide +kernel)
        exact afford (e:=0) (L:=20) (M:=112) (by omega) (by omega) (by omega) ⟨0x12748,0x61a8,0xb8a,224,0x2f5bb0,by decide +kernel⟩
      exact afford (e:=8) (L:=20) (M:=110) (by omega) (by omega) (by omega) ⟨0x11802,0x61a8,0xac6,188,0x42a9b9,by decide +kernel⟩
    · by_cases cost0 : E ≤ 6
      · have red := crop (m:=33) (n:=23) (p:=18) (q:=42) (u:=20) body (by omega) (by decide +kernel)
        exact afford (e:=0) (L:=21) (M:=112) (by omega) (by omega) (by omega) ⟨0x12748,0x5d02,0xb8b,211,0x2f5bb0,by decide +kernel⟩
      exact afford (e:=7) (L:=21) (M:=109) (by omega) (by omega) (by omega) ⟨0x119af,0x5d02,0xa6d,164,0x4088a4,by decide +kernel⟩
    · by_cases cost0 : E ≤ 4
      · have red := crop (m:=33) (n:=25) (p:=18) (q:=42) (u:=20) body (by omega) (by decide +kernel)
        exact afford (e:=0) (L:=22) (M:=112) (by omega) (by omega) (by omega) ⟨0x12748,0x58c8,0xb8b,165,0x2f5bb0,by decide +kernel⟩
      exact afford (e:=5) (L:=22) (M:=110) (by omega) (by omega) (by omega) ⟨0x11d67,0x58c8,0xac6,142,0x3bd176,by decide +kernel⟩

lemma plan29 (p : 1 ≤ Z) (q : Z*(Z+3) < 29) : Plan 29 Z (Tundra.gate 29 Z) := by
  have u : Z ≤ 4 := by nlinarith
  interval_cases Z
  · refine ⟨3,0,Or.inl (by decide +kernel),Reed.test29z1,by decide +kernel,?_⟩
    right
    intro S T d E body
    obtain ⟨dl,du,dt,cost,ls,us,sz,gain,_⟩ := (show Economy _ _ _ _ _ _ _ _ from body)
    by_cases large : 5 ≤ d
    · exact afford (e:=0) (L:=5) (M:=27) (by omega) (by omega) (by omega) ⟨0x1296b,0x9c40,0xd6f,618,0x171cbd,by decide +kernel⟩
    interval_cases d
    · exact spear (e:=0) (by omega) ⟨0x127f8,0x6459,0x1818d,0x18e30b,by decide +kernel⟩
    · exact spear (e:=0) (by omega) ⟨0x1280c,0x506d,0x16cf8,0x18cac2,by decide +kernel⟩
  · refine ⟨4,0,Or.inr (by decide +kernel),Reed.test29z2,by decide +kernel,?_⟩
    left
    exact old (L:=7) (A:=0x124f8) (m:=0xc74) (n:=508) (by decide +kernel)
  · refine ⟨7,0,Or.inr (by decide +kernel),Reed.test29z3,by decide +kernel,?_⟩
    right
    intro S T d E body
    obtain ⟨dl,du,dt,cost,ls,us,sz,gain,_⟩ := (show Economy _ _ _ _ _ _ _ _ from body)
    by_cases large : 12 ≤ d
    · exact afford (e:=0) (L:=12) (M:=78) (by omega) (by omega) (by omega) ⟨0x124d0,0x8236,0x981,488,0x2429da,by decide +kernel⟩
    interval_cases d
    · by_cases cost0 : E ≤ 13
      · have red := crop (m:=30) (n:=15) (p:=10) (q:=22) (u:=12) body (by omega) (by decide +kernel)
        exact afford (e:=0) (L:=7) (M:=82) (by omega) (by omega) (by omega) ⟨0x124d0,0xdf37,0xb7d,589,0x2429da,by decide +kernel⟩
      by_cases cost14 : E ≤ 20
      · have red := crop (m:=33) (n:=8) (p:=10) (q:=22) (u:=12) body (by omega) (by decide +kernel)
        exact afford (e:=14) (L:=7) (M:=79) (by omega) (by omega) (by omega) ⟨0x11553,0xdf37,0xab3,621,0x369dd7,by decide +kernel⟩
      exact afford (e:=21) (L:=7) (M:=78) (by omega) (by omega) (by omega) ⟨0x10dd1,0xdf37,0xaea,595,0x3fa493,by decide +kernel⟩
    · by_cases cost0 : E ≤ 15
      · have red := crop (m:=31) (n:=13) (p:=10) (q:=22) (u:=12) body (by omega) (by decide +kernel)
        exact afford (e:=0) (L:=8) (M:=81) (by omega) (by omega) (by omega) ⟨0x124d0,0xc350,0xb36,544,0x2429da,by decide +kernel⟩
      exact afford (e:=16) (L:=8) (M:=78) (by omega) (by omega) (by omega) ⟨0x10ffb,0xc350,0xb29,519,0x3d0911,by decide +kernel⟩
    · by_cases cost0 : E ≤ 16
      · have red := crop (m:=32) (n:=12) (p:=10) (q:=22) (u:=12) body (by omega) (by decide +kernel)
        exact afford (e:=0) (L:=9) (M:=80) (by omega) (by omega) (by omega) ⟨0x124d0,0xad9d,0xa94,531,0x2429da,by decide +kernel⟩
      exact afford (e:=17) (L:=9) (M:=78) (by omega) (by omega) (by omega) ⟨0x10c18,0xad9d,0xb29,485,0x41b860,by decide +kernel⟩
    · by_cases cost0 : E ≤ 15
      · have red := crop (m:=32) (n:=13) (p:=10) (q:=22) (u:=12) body (by omega) (by decide +kernel)
        exact afford (e:=0) (L:=10) (M:=80) (by omega) (by omega) (by omega) ⟨0x124d0,0x9c40,0xba4,424,0x2429da,by decide +kernel⟩
      exact afford (e:=16) (L:=10) (M:=78) (by omega) (by omega) (by omega) ⟨0x10b89,0x9c40,0xb29,450,0x42644d,by decide +kernel⟩
    · by_cases cost0 : E ≤ 15
      · have red := crop (m:=33) (n:=13) (p:=10) (q:=22) (u:=12) body (by omega) (by decide +kernel)
        exact afford (e:=0) (L:=11) (M:=79) (by omega) (by omega) (by omega) ⟨0x124d0,0x8e0c,0xaf1,431,0x2429da,by decide +kernel⟩
      exact afford (e:=16) (L:=11) (M:=78) (by omega) (by omega) (by omega) ⟨0x109ed,0x8e0c,0xb29,417,0x4456c5,by decide +kernel⟩
  · refine ⟨15,5,Or.inr (by decide +kernel),Reed.test29z4,by decide +kernel,?_⟩
    right
    intro S T d E body
    obtain ⟨dl,du,dt,cost,ls,us,sz,gain,_⟩ := (show Economy _ _ _ _ _ _ _ _ from body)
    by_cases large : 22 ≤ d
    · exact afford (e:=0) (L:=22) (M:=110) (by omega) (by omega) (by omega) ⟨0x12b8b,0x58c8,0xcd5,101,0x2e3923,by decide +kernel⟩
    interval_cases d
    · exact afford (e:=0) (L:=15) (M:=110) (by omega) (by omega) (by omega) ⟨0x12b8b,0x8236,0x8da,469,0x2e3923,by decide +kernel⟩
    · have red := crop (m:=27) (n:=24) (p:=10) (q:=22) (u:=12) body (by omega) (by decide +kernel)
      exact afford (e:=0) (L:=16) (M:=113) (by omega) (by omega) (by omega) ⟨0x12b8b,0x7a12,0xe95,200,0x2e3923,by decide +kernel⟩
    · have red := crop (m:=28) (n:=24) (p:=10) (q:=22) (u:=12) body (by omega) (by decide +kernel)
      exact afford (e:=0) (L:=17) (M:=112) (by omega) (by omega) (by omega) ⟨0x12b8b,0x72e4,0xdf3,201,0x2e3923,by decide +kernel⟩
    · have red := crop (m:=28) (n:=24) (p:=28) (q:=68) (u:=30) body (by omega) (by decide +kernel)
      exact afford (e:=0) (L:=18) (M:=112) (by omega) (by omega) (by omega) ⟨0x12b8b,0x6c82,0xdf3,187,0x2e3923,by decide +kernel⟩
    · have red := crop (m:=29) (n:=24) (p:=28) (q:=68) (u:=30) body (by omega) (by decide +kernel)
      exact afford (e:=0) (L:=19) (M:=111) (by omega) (by omega) (by omega) ⟨0x12b8b,0x66cc,0xd5e,195,0x2e3923,by decide +kernel⟩
    · have red := crop (m:=30) (n:=24) (p:=28) (q:=68) (u:=30) body (by omega) (by decide +kernel)
      exact afford (e:=0) (L:=20) (M:=110) (by omega) (by omega) (by omega) ⟨0x12b8b,0x61a8,0xc7c,236,0x2e3923,by decide +kernel⟩
    · by_cases cost0 : E ≤ 2
      · have red := crop (m:=30) (n:=26) (p:=18) (q:=42) (u:=20) body (by omega) (by decide +kernel)
        exact afford (e:=0) (L:=21) (M:=110) (by omega) (by omega) (by omega) ⟨0x12b8b,0x5d02,0xcd5,202,0x2e3923,by decide +kernel⟩
      by_cases cost3 : E ≤ 3
      · have red := crop (m:=31) (n:=25) (p:=18) (q:=42) (u:=20) body (by omega) (by decide +kernel)
        exact afford (e:=3) (L:=21) (M:=109) (by omega) (by omega) (by omega) ⟨0x12528,0x5d02,0xc57,145,0x35a19a,by decide +kernel⟩
      have red := crop (m:=32) (n:=24) (p:=18) (q:=42) (u:=20) body (by omega) (by decide +kernel)
      exact afford (e:=4) (L:=21) (M:=108) (by omega) (by omega) (by omega) ⟨0x1230a,0x5d02,0xbe2,186,0x38187d,by decide +kernel⟩

lemma checked (hr : 29 ≤ r) (ur : r < 35) (p : 1 ≤ Z) (q : Z*(Z+3) < r) :
    Plan r Z (Tundra.gate r Z) := by
  interval_cases r
  · exact plan29 p q
  · exact plan30 p q
  · exact plan31 p q
  · exact plan32 p q
  · exact plan33 p q
  · exact plan34 p q

theorem impossible (c₄ : Tundra.Four) (c₅ : Tundra.Five) [Fintype V] {K : SimpleGraph V}
    (M : Local617.Core K r X (a+1)) (hr : 29 ≤ r) (ur : r < 35) : False := by
  have lo := M.lo
  have rp : (29:ℝ) ≤ r := by exact_mod_cast hr
  have pr : (0:ℝ) < r := by linarith
  let δ : ℝ := 1/r
  have pd : 0 < δ := by unfold δ; positivity
  have ld : 0.02941 ≤ δ := (le_div_iff₀ pr).mpr (by linarith only [show (r:ℝ)≤34 by exact_mod_cast (show r ≤ 34 by omega)])
  have ud : δ ≤ 0.04167 := (div_le_iff₀ pr).mpr (by linarith only [rp])
  have rate : (r:ℝ)*δ=1 := mul_div_cancel₀ _ pr.ne'
  obtain ⟨x,hx,Z,loz,s,mi,gap,za,pa,_,_⟩ := M.first (by omega)
  exact run M (by omega) loz za pa mi hx s
    (fun _ f => Tundra.first (Tundra.certify c₄ c₅) M (by omega) ⟨ld,ud⟩ rate loz mi f) (checked hr ur loz gap)

theorem twentyNine (c₄ : Tundra.Four) (c₅ : Tundra.Five) (r : ℕ) (hr : 29 ≤ r) (ur : r < 35) {V : Type} [Fintype V]
    (hn : Fintype.card V = r^2+1) (coloring : Sym2 V → Fin r) :
    ∃ (S : Finset V) (k : Fin r), S.card = r+1 ∧
      ∀ u ∈ S, ∀ v ∈ S, u ≠ v → coloring s(u,v) ≠ k := by
  change Erdos617.ColoredLists.Witness (fun e => coloring e.val)
  by_contra no
  obtain ⟨K,a,X,M⟩ := get_core (by omega) hn _ no
  cases a with
  | zero => have := M.lo; omega
  | succ a => exact impossible c₄ c₅ M hr ur


end Maple

end
end Packet617

/- Weighted elimination of closed neighbourhoods. -/

namespace Packet617
open Finset
open scoped Classical
noncomputable section

variable {V W : Type} {X Y Z A B C P L H F : Finset V}
  {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}

variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}

variable {J : Finset V} {θ A₀ : ℝ}

namespace Ash
open Local617 Quartz Gem Sprig Maple Wall Flower
variable {N : SimpleGraph V} {Z H I m n T d E S b h U M : ℕ} {pay : Gate} {i : V}

structure Lines where
  x : ℕ
  dx : ℕ
  y : ℕ
  dy : ℕ
  z : ℕ
  dz : ℕ

def atRow (b f k m : ℕ) (l : Lines) : Bool :=
  let h := 0x186a0*k
  let t := b-f
  let u := l.x+l.dx*(k*t)-l.dx*m
  let r := h*b+(b*u-h)*f
  decide (f ≤ b ∧ l.dx*m ≤ l.x+l.dx*(k*t) ∧ h ≤ b*u ∧
    h*h*t+l.dy*m*r ≤ (l.y+l.dy*(k*t))*r ∧
    h*b*u+l.dz*m*r ≤ (l.z+l.dz*(k*t))*r)

def evalLine (k m v w t : ℕ) : ℝ :=
  (↑v+(w:ℝ)*((k:ℝ)*t-m))/(0x186a0*k)

lemma row_valid {f : ℕ} {l : Lines} (pb : 0 < (b:ℝ)) (pk : 0 < k)
    (test : atRow b f k m l) :
    let y := evalLine k m l.x l.dx (b-f)
    1/(b:ℝ) ≤ y ∧ 1-(f:ℝ)*Flower.fee b f y ≤ evalLine k m l.y l.dy (b-f) ∧
      Flower.fee b f y ≤ evalLine k m l.z l.dz (b-f) := by
  unfold atRow at test
  obtain ⟨fb,j,x,y,z⟩ := of_decide_eq_true test
  rify [j,x] at y z
  rify [j] at x
  intro u
  have a : 1/(b:ℝ) ≤ u := by
    unfold u evalLine
    rw [div_le_div_iff₀ pb (by positivity)]
    linarith only [x]
  have t : 0 < 1+(u-1/b)*(f:ℝ) := by
    have := sub_nonneg.mpr a
    positivity
  refine ⟨a,?_,?_⟩
  · rw [sub_le_comm,Flower.fee,← mul_div_assoc,le_div_iff₀ t]
    unfold u evalLine
    rw [Nat.cast_sub fb] at y ⊢
    field_simp
    linarith only [y]
  rw [Flower.fee,div_le_iff₀ t]
  unfold u evalLine
  field_simp
  linarith only [z]

lemma sum_valid (v e : ℕ) {t : V → ℕ} (z : F.card=k) (pk : 0 < k)
    (t₁ : ∑ i ∈ F,t i ≤ m) :
    (∑ i ∈ F,evalLine k m v e (t i)) ≤ unit v := by
  simp only [evalLine,← sum_div,sum_add_distrib,← mul_sum,sum_sub_distrib,
    sum_const,nsmul_eq_mul,z,← Nat.cast_sum]
  rw [div_le_iff₀ (by positivity),unit]
  have g := Nat.cast_le (α:=ℝ) |>.mpr t₁
  linarith only [mul_le_mul_of_nonneg_left g (show 0 ≤ (e:ℝ)*k by positivity)]


def depth (G : Web V) (C : Finset V) (i : V) := (Pool.holes G C i).card

lemma piece {l : Lines} (G : Web V) (C : Finset V) (pb : 0 < (C.card:ℝ))
    (z : F.card=k) (pk : 0 < k) (s : (∑ i ∈ F,(C.card-depth G C i)) ≤ m)
    (ok : ∀ i ∈ F,atRow C.card (depth G C i) k m l) :
    ∃ y : V → ℝ,(∀ i ∈ F,1/(C.card:ℝ) ≤ y i) ∧ (∑ i ∈ F,y i) ≤ unit l.x ∧
      (∑ i ∈ F,(1-(depth G C i:ℝ)*Flower.fee C.card (depth G C i) (y i))) ≤ unit l.y ∧
      (∑ i ∈ F,Flower.fee C.card (depth G C i) (y i)) ≤ unit l.z := by
  have v (i) (hi : i ∈ F) := row_valid pb pk (ok i hi)
  exact ⟨fun i => evalLine k m l.x l.dx (C.card-depth G C i),fun i hi => (v i hi).1,
    sum_valid _ _ z pk s,
    (sum_le_sum fun i hi => (v i hi).2.1).trans (sum_valid _ _ z pk s),
    (sum_le_sum fun i hi => (v i hi).2.2).trans (sum_valid _ _ z pk s)⟩

lemma bunch [Fintype V] {u : V → ℝ} {c p : ℝ} (m : Weights G Y F C δ u)
    (amount : (∑ i ∈ F,(1-(depth G C i:ℝ)*Flower.fee C.card (depth G C i) (u i))) ≤
      F.card-p)
    (load : (∑ i ∈ F,Flower.fee C.card (depth G C i) (u i)) ≤ c) :
    Bunch G Y F C δ c p := by
  have s : Scatter (Flower.batch G F C u) F C c := by
    refine ⟨fun _ h => (Pool.edges_mem h).1,fun _ h => (Pool.edges_mem h).2.1,?_⟩
    intro j hj
    rw [Arcs.pay,Arcs.both,Pi.add_apply]
    simp only [Flower.batch,Pool.left,Pool.right,ite_eq_left hj,
      ite_eq_right (disjoint_right.mp m.group.dis hj),zero_add]
    refine (sum_le_sum fun i hi => ?_).trans load
    unfold Pool.val
    split
    · have w := sub_nonneg.mpr (m.price i hi)
      exact div_nonneg (m.pos.nn i hi) (by positivity)
    exact le_rfl
  refine ⟨_,inferInstance,_,s,m.valid,?_⟩
  rw [← s.front_sum m.group.dis]
  simp only [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one] at amount
  rw [sum_congr rfl (fun i hi => m.pay_high hi)]
  unfold depth at amount
  linarith only [amount]


lemma tail (O : Orbit N X C Y F r Z H) (hi : i ∈ F) (eq : Gem.holes N C i=d)
    (sum : cnt N F C=S) (amt : S+d ≤ (r-1)+m) :
    (F.erase i).card=Z ∧ (∑ j ∈ F.erase i,(C.card-Gem.holes N C j)) ≤ m ∧
      ∀ j ∈ F,j ≠ i → C.card-Gem.holes N C j + Z ≤ m+1 := by
  let R := F.erase i
  let t j := C.card-Gem.holes N C j
  have card : R.card=Z := by
    have a := card_erase_add_one hi
    rw [O.count] at a
    unfold R
    omega
  have f (j) (hj : j ∈ F) : t j = deg N C j := by
    have w := deg_compl N (disjoint_left.mp O.sides hj)
    unfold t
    rw [show Gem.holes N C j = deg Nᶜ C j from Pool.card_holes ..]
    omega
  have q : (∑ j ∈ R,t j) ≤ m := by
    have h : (∑ j ∈ F,t j)=S := (sum_congr rfl f).trans sum
    rw [← add_sum_erase _ _ hi] at h
    change t i + (∑ j ∈ R,t j) = S at h
    have g : t i=C.card-d := by unfold t; rw [eq]
    have := O.size
    omega
  refine ⟨card,q,?_⟩
  intro j hj ne
  have jr : j ∈ R := mem_erase.mpr ⟨ne,hj⟩
  have k : (R.erase j).card ≤ ∑ v ∈ R.erase j,t v := by
    rw [← mul_one (R.erase j).card,← smul_eq_mul,← sum_const]
    apply sum_le_sum
    intro v hv
    have := O.large v (mem_erase.mp (mem_erase.mp hv).2).2
    unfold t
    omega
  rw [← add_sum_erase _ _ jr] at q
  change t j + Z ≤ m+1
  have := card_erase_add_one jr
  omega

lemma merge [Fintype V] (b : Pool.Batch G Y F C δ C.card)
    (hi : i ∈ F) {u v : V → ℝ} {p j c t : ℝ}
    (h : 1/(C.card:ℝ) ≤ v i)
    (a : 1-(depth G C i:ℝ)*Flower.fee C.card (depth G C i) (v i) ≤ j)
    (l : Flower.fee C.card (depth G C i) (v i) ≤ t)
    (w : ∀ x ∈ F.erase i,1/(C.card:ℝ) ≤ u x)
    (s : (∑ x ∈ F.erase i,u x) ≤ 1-v i)
    (g : (∑ x ∈ F.erase i,(1-(depth G C x:ℝ)*Flower.fee C.card (depth G C x) (u x))) ≤
      F.card-p-j)
    (r : (∑ x ∈ F.erase i,Flower.fee C.card (depth G C x) (u x)) ≤ c-t) :
    Bunch G Y F C δ c p := by
  let y x := if x=i then v i else u x
  have yi : y i=v i := by simp [y]
  have yu (f : V → ℝ → ℝ) : (∑ x ∈ F,f x (y x)) =
      f i (v i) + ∑ x ∈ F.erase i,f x (u x) := by
    rw [← add_sum_erase _ _ hi,yi]
    exact congrArg (_ + ·) (sum_congr rfl fun x hx => by simp [y,(mem_erase.mp hx).1])
  have d : Weights G Y F C δ y := by
    refine ⟨b,?_,?_⟩
    · intro x hx
      by_cases e : x=i
      · rw [e,yi]; exact h
      rw [show y x=u x by simp [y,e]]
      exact w _ (mem_erase.mpr ⟨e,hx⟩)
    rw [yu (fun _ x => x)]
    linarith only [s]
  apply bunch d
  · rw [yu (fun x z => 1-(depth G C x:ℝ)*Flower.fee C.card (depth G C x) z)]
    linarith only [g,a]
  rw [yu (fun x z => Flower.fee C.card (depth G C x) z)]
  linarith only [r,l]


def data (r Z H d m e A U Q R J u : ℕ) (l : Lines) (pay : Gate) : Bool :=
  Elm.bill r Z H e A (R+l.z) J u pay && decide (Z+2 ≤ r ∧ U+l.x ≤ 0x186a0 ∧
    A+Q+l.y ≤ 0x186a0 ∧ (J=0 ∨ J+(R+l.z)*d ≤ 0x186a0*Z+A)) &&
  atRow (r-1) d 1 0 ⟨U,0,Q,0,R,0⟩ &&
  (List.range (r-1)).all fun f => decide (f < d ∨ d+f+1 < r-1 ∨ m+1 < r-1-f+Z) ||
    atRow (r-1) f Z m l

lemma head {Q R : ℕ} (pb : 0 < (b:ℝ)) (ok : atRow b d 1 0 ⟨U,0,Q,0,R,0⟩) :
    1/(b:ℝ) ≤ unit U ∧ 1-(d:ℝ)*Flower.fee b d (unit U) ≤ unit Q ∧
    Flower.fee b d (unit U) ≤ unit R := by
  simpa [evalLine,unit] using row_valid pb (by decide) ok

def Pass (r Z H d m e : ℕ) (pay : Gate) :=
  ∃ A U Q R J u l,data r Z H d m e A U Q R J u l pay

lemma best {e : ℕ} (amt : S+d ≤ (r-1)+m) (le : e ≤ E)
    (ok : Pass r Z H d m e pay) : Offer r Z H S d E pay := by
  obtain ⟨A,U,Q,R,J,u,l,test⟩ := ok
  simp only [data,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at test
  obtain ⟨⟨⟨bill,sz,uw,aq,j⟩,h0⟩,all⟩ := test
  intro V inst N X C Y F a δ i P O s hi eq lo fund sum
  refine Elm.stop P O s bill ?_ ((Nat.cast_le.mpr le).trans_eq fund)
    (j.imp id (fun g => ⟨i,hi,by rw [eq]; exact g⟩))
  have nz := P.nz
  have n := O.count
  have b := O.size
  have g := Oak.portion P O Subset.rfl Subset.rfl (by omega) (by omega)
  have bc : r-1=C.card := by omega
  rw [bc] at h0 all
  have di : depth (fromGraph N) C i=d := eq
  rw [← di] at h0
  obtain ⟨x,y,z⟩ := head g.pos h0
  obtain ⟨c,v,t⟩ := tail O hi eq sum.symm amt
  have good (j : V) (hj : j ∈ F.erase i) : atRow C.card (Gem.holes N C j) Z m l := by
    obtain ⟨ne,hj⟩ := mem_erase.mp hj
    have u := all _ (List.mem_range.mpr (O.large j hj))
    rw [Bool.or_eq_true,decide_eq_true_eq] at u
    have := lo _ hj
    have := O.pair _ hi _ hj (Ne.symm ne)
    have := t _ hj ne
    exact u.resolve_left (by omega)
  obtain ⟨w,pwi,pw,pq,pr⟩ := piece (fromGraph N) C g.pos c nz v good
  apply merge g hi (v:=fun _ => unit U) x y z pwi (pw.trans _) (pq.trans _) (pr.trans _)
  · unfold unit
    rify at uw
    linarith only [uw]
  · rw [n]
    unfold unit
    rify at aq
    push_cast
    linarith only [aq]
  unfold unit
  push_cast
  linarith


open Elm (bill)
variable {B T R l A J u : ℕ}

def fork (B Z d l T R : ℕ) : Bool :=
  let a := B+(B-1)*d
  let c := Z*B+(B-Z)*l
  decide (0 < d ∧ 0 < l ∧ 0x186a0*B ≤ R*a ∧ 0x186a0*Z ≤ R*l ∧
    T*a*c ≤ 0x186a0*(B*d*c+Z*B*l*a))

lemma combine (p : 0 < Z) (u : Z ≤ B) (f : fork B Z d l T R)
    : 0 < d ∧ 0 < l ∧ 1 ≤ unit R*(1+(1-1/(B:ℝ))*d) ∧
      (Z:ℝ) ≤ unit R*l ∧ unit T ≤ star 1 B d+star Z B l := by
  unfold fork at f
  obtain ⟨pd,pl,i,j,g⟩ := of_decide_eq_true f
  have w : 1 ≤ B := by omega
  have z : 0 < (Z:ℝ) := by exact_mod_cast p
  have k : (Z:ℝ) ≤ B := by exact_mod_cast u
  have m : (1:ℝ) ≤ B := by exact_mod_cast w
  have pb : 0 < (B:ℝ) := z.trans_le k
  refine ⟨pd,pl,?_,?_,?_⟩
  · rify [w] at i
    unfold unit
    field_simp
    linarith only [i]
  · rify at j; unfold unit; linarith only [j]
  rify [u,w] at g
  have b := sub_nonneg.mpr k
  have h := sub_nonneg.mpr m
  have eq := Orchid.one_star (Z:=1) (l:=d) (by decide) w
  norm_num at eq
  rw [Orchid.one_star p u,eq,div_add_div,unit,
    div_le_div_iff₀ (by norm_num) (by positivity)]
  linarith only [g]
  all_goals positivity


def spike (r Z H d l E A R J u : ℕ) (pay : Gate) :=
   bill r Z H E A R J u pay && decide (Z+2 ≤ r ∧ (J=0 ∨ J+R*d ≤ 0x186a0*Z+A)) &&
   fork (r-1) Z d l (0x186a0*Z+A) R

def Single (r Z H d l E : ℕ) (pay : Gate) :=
  ∃ A R J u,spike r Z H d l E A R J u pay

lemma lone {e : ℕ} (amt : S+d ≤ (r-1)+m)
    (less : l+d+m+1 ≤ (r-1)+Z) (le : e ≤ E) (ok : Single r Z H d l e pay) :
    Offer r Z H S d E pay := by
  intro V inst N X C Y F a δ i P O s hi eq _ fund sum
  obtain ⟨A,R,J,u,t⟩ := ok
  rw [spike,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at t
  obtain ⟨⟨g,sz,j⟩,v⟩ := t
  refine Elm.stop P O s g ?_ ((Nat.cast_le.mpr le).trans_eq fund) (j.imp id (fun y => ⟨i,hi,by rw [eq];exact y⟩))
  have b := O.size
  rw [show r-1=C.card by omega] at v
  obtain ⟨pd,pl,fc,sc,up⟩ := combine P.nz (by omega) v
  apply Oak.separate P O hi eq pd pl (by omega) _ fc sc up
  intro k hk ne
  have x := (tail O hi eq sum.symm amt).2.2 k hk ne
  omega


open Elm (old basic twins special)
lemma plan28 (p : 1 ≤ Z) (q : Z*(Z+3) < 28) : Plan 28 Z (Tundra.gate 28 Z) := by
  have u : Z ≤ 3 := by nlinarith
  interval_cases Z
  · refine ⟨3,0,Or.inl (by decide +kernel),Reed.test28z1,by decide +kernel,?_⟩
    right
    intro S T d E body
    obtain ⟨dl,du,dt,cost,ls,us,sz,gain,_⟩ := (show Economy _ _ _ _ _ _ _ _ from body)
    by_cases large : 6 ≤ d
    · exact afford (e:=0) (L:=6) (M:=26) (by omega) (by omega) (by omega) ⟨0x12c45,0x8236,0xde9,529,0x15e0d6,by decide +kernel⟩
    interval_cases d
    · by_cases cost0 : E ≤ 2
      · omega
      exact spear (e:=3) (by omega) ⟨0x12466,0x6473,0x17dad,0x1eccd8,by decide +kernel⟩
    · exact spear (e:=0) (by omega) ⟨0x12ac3,0x5083,0x16f57,0x1794a1,by decide +kernel⟩
    · exact spear (e:=0) (by omega) ⟨0x12ad2,0x432e,0x1618c,0x17842d,by decide +kernel⟩
  · refine ⟨4,0,Or.inr (by decide +kernel),Reed.test28z2,by decide +kernel,?_⟩
    right
    intro S T d E body
    obtain ⟨dl,du,dt,cost,ls,us,sz,gain,_⟩ := (show Economy _ _ _ _ _ _ _ _ from body)
    by_cases large : 7 ≤ d
    · exact afford (e:=0) (L:=7) (M:=51) (by omega) (by omega) (by omega) ⟨0x12705,0xa76a,0xc2c,594,0x1b739e,by decide +kernel⟩
    interval_cases d
    · exact spear (e:=0) (by omega) ⟨0x123fc,0x5083,0x2ef30,0x1ed499,by decide +kernel⟩
    · exact spear (e:=0) (by omega) ⟨0x1240a,0x432e,0x2e164,0x1ec4c0,by decide +kernel⟩
    · exact spear (e:=0) (by omega) ⟨0x12414,0x39a3,0x2d782,0x1eb967,by decide +kernel⟩
  · refine ⟨7,0,Or.inr (by decide +kernel),Reed.test28z3,by decide +kernel,?_⟩
    right
    intro S T d E body
    obtain ⟨dl,du,dt,cost,ls,us,sz,gain,_⟩ := (show Economy _ _ _ _ _ _ _ _ from body)
    by_cases large : 19 ≤ d
    · exact afford (e:=0) (L:=19) (M:=76) (by omega) (by omega) (by omega) ⟨0x12870,0x523d,0xbe2,151,0x22fb60,by decide +kernel⟩
    interval_cases d
    · by_cases cost0 : E ≤ 6
      · omega
      by_cases cost7 : E ≤ 19
      · have red := crop (m:=32) (n:=8) (p:=10) (q:=22) (u:=12) body (by omega) (by decide +kernel)
        exact best (e:=7) (m:=12) (by omega) (by omega) ⟨0x1175f,0xd33c,0x3fef,0x2eac,0x305ff,0x372de3,⟨0xb364,0x5aa,0x2f52,805,0x3214,157⟩,by decide +kernel⟩
      exact best (e:=20) (m:=13) (by omega) (by omega) ⟨0x112fd,0xce8e,0x4124,0x2e80,0x2fe86,0x53b99b,⟨0xb812,0x546,0x327f,773,0x32b1,155⟩,by decide +kernel⟩
    · by_cases cost0 : E ≤ 11
      · have red := crop (m:=29) (n:=16) (p:=10) (q:=22) (u:=12) body (by omega) (by decide +kernel)
        exact afford (e:=0) (L:=8) (M:=79) (by omega) (by omega) (by omega) ⟨0x12870,0xc350,0xb3b,595,0x22fb60,by decide +kernel⟩
      exact best (e:=12) (m:=14) (by omega) (by omega) ⟨0x1183a,0xc351,0x3a71,0x2986,0x2bdca,0x41f20b,⟨0xc34f,0x52d,0x33f5,768,0x3444,155⟩,by decide +kernel⟩
    · by_cases cost0 : E ≤ 13
      · have red := crop (m:=30) (n:=14) (p:=10) (q:=22) (u:=12) body (by omega) (by decide +kernel)
        exact best (e:=0) (m:=12) (by omega) (by omega) ⟨0x1289f,0xc5b0,0x31e1,0x25dd,0x29075,0x25866e,⟨0xc0f0,0x63a,0x2c20,745,0x345d,160⟩,by decide +kernel⟩
      exact afford (e:=14) (L:=9) (M:=75) (by omega) (by omega) (by omega) ⟨0x11225,0xad9d,0xb79,494,0x3b7a0a,by decide +kernel⟩
    · by_cases cost0 : E ≤ 14
      · have red := crop (m:=31) (n:=13) (p:=10) (q:=22) (u:=12) body (by omega) (by decide +kernel)
        exact best (e:=0) (m:=14) (by omega) (by omega) ⟨0x12758,0xb632,0x2e76,0x226b,0x24124,0x255cbc,⟨0xd06e,0x5a0,0x30d2,718,0x3697,166⟩,by decide +kernel⟩
      exact afford (e:=15) (L:=10) (M:=75) (by omega) (by omega) (by omega) ⟨0x10e94,0x9c40,0xb79,465,0x3f6eab,by decide +kernel⟩
    · by_cases cost0 : E ≤ 13
      · have red := crop (m:=31) (n:=14) (p:=18) (q:=42) (u:=20) body (by omega) (by decide +kernel)
        exact afford (e:=0) (L:=11) (M:=77) (by omega) (by omega) (by omega) ⟨0x12870,0x8e0c,0x9f2,540,0x22fb60,by decide +kernel⟩
      exact afford (e:=14) (L:=11) (M:=75) (by omega) (by omega) (by omega) ⟨0x10eb9,0x8e0c,0xb79,431,0x3f4640,by decide +kernel⟩
    · by_cases cost0 : E ≤ 12
      · have red := crop (m:=31) (n:=15) (p:=18) (q:=42) (u:=20) body (by omega) (by decide +kernel)
        exact afford (e:=0) (L:=12) (M:=77) (by omega) (by omega) (by omega) ⟨0x12870,0x8236,0xb77,423,0x22fb60,by decide +kernel⟩
      exact afford (e:=13) (L:=12) (M:=75) (by omega) (by omega) (by omega) ⟨0x10f52,0x8236,0xb79,397,0x3e9b64,by decide +kernel⟩
    · by_cases cost0 : E ≤ 12
      · exact afford (e:=0) (L:=13) (M:=85) (by omega) (by omega) (by omega) ⟨0x12870,0x7832,0x1183,246,0x22fb60,by decide +kernel⟩
      exact afford (e:=13) (L:=13) (M:=75) (by omega) (by omega) (by omega) ⟨0x10e50,0x7832,0xb79,360,0x3fba36,by decide +kernel⟩
    · by_cases cost0 : E ≤ 13
      · exact afford (e:=0) (L:=14) (M:=84) (by omega) (by omega) (by omega) ⟨0x12870,0x6f9c,0x10a3,232,0x22fb60,by decide +kernel⟩
      exact afford (e:=14) (L:=14) (M:=75) (by omega) (by omega) (by omega) ⟨0x10b6e,0x6f9c,0xb79,313,0x42ef9e,by decide +kernel⟩
    · by_cases cost0 : E ≤ 14
      · exact afford (e:=0) (L:=15) (M:=83) (by omega) (by omega) (by omega) ⟨0x12870,0x682b,0xfd8,221,0x22fb60,by decide +kernel⟩
      exact afford (e:=15) (L:=15) (M:=75) (by omega) (by omega) (by omega) ⟨0x1088f,0x682b,0xb79,301,0x462345,by decide +kernel⟩
    · by_cases cost0 : E ≤ 15
      · exact afford (e:=0) (L:=16) (M:=82) (by omega) (by omega) (by omega) ⟨0x12870,0x61a8,0xf20,211,0x22fb60,by decide +kernel⟩
      exact afford (e:=16) (L:=16) (M:=75) (by omega) (by omega) (by omega) ⟨0x105b3,0x61a8,0xb79,313,0x495533,by decide +kernel⟩
    · by_cases cost0 : E ≤ 16
      · exact afford (e:=0) (L:=17) (M:=81) (by omega) (by omega) (by omega) ⟨0x12870,0x5bea,0xe77,202,0x22fb60,by decide +kernel⟩
      exact afford (e:=17) (L:=17) (M:=75) (by omega) (by omega) (by omega) ⟨0x102db,0x5bea,0xb79,326,0x4c850b,by decide +kernel⟩
    · by_cases cost0 : E ≤ 17
      · exact afford (e:=0) (L:=18) (M:=80) (by omega) (by omega) (by omega) ⟨0x12870,0x56cf,0xddd,193,0x22fb60,by decide +kernel⟩
      exact afford (e:=18) (L:=18) (M:=75) (by omega) (by omega) (by omega) ⟨0x10006,0x56cf,0xb79,338,0x4fb314,by decide +kernel⟩

lemma plan27 (p : 1 ≤ Z) (q : Z*(Z+3) < 27) : Plan 27 Z (Tundra.gate 27 Z) := by
  have u : Z ≤ 3 := by nlinarith
  interval_cases Z
  · refine ⟨3,0,Or.inl (by decide +kernel),Reed.test27z1,by decide +kernel,?_⟩
    right
    intro S T d E body
    obtain ⟨dl,du,dt,cost,ls,us,sz,gain,_⟩ := (show Economy _ _ _ _ _ _ _ _ from body)
    by_cases large : 6 ≤ d
    · exact afford (e:=0) (L:=6) (M:=25) (by omega) (by omega) (by omega) ⟨0x12f6a,0x8236,0xe6c,570,0x14a3c5,by decide +kernel⟩
    interval_cases d
    · by_cases cost0 : E ≤ 2
      · omega
      exact spear (e:=3) (by omega) ⟨0x126c7,0x648f,0x17fba,0x1da715,by decide +kernel⟩
    · exact spear (e:=0) (by omega) ⟨0x12dc2,0x509b,0x171f6,0x165d88,by decide +kernel⟩
    · exact spear (e:=0) (by omega) ⟨0x12dd1,0x4343,0x16422,0x164d29,by decide +kernel⟩
  · refine ⟨4,0,Or.inr (by decide +kernel),Reed.test27z2,by decide +kernel,?_⟩
    right
    intro S T d E body
    obtain ⟨dl,du,dt,cost,ls,us,sz,gain,_⟩ := (show Economy _ _ _ _ _ _ _ _ from body)
    by_cases large : 8 ≤ d
    · exact afford (e:=0) (L:=8) (M:=49) (by omega) (by omega) (by omega) ⟨0x12a53,0x927c,0xc85,567,0x1a3f47,by decide +kernel⟩
    interval_cases d
    · by_cases cost0 : E ≤ 16
      · have red := crop (m:=27) (n:=10) (p:=4) (q:=8) (u:=6) body (by omega) (by decide +kernel)
        exact lone (e:=0) (m:=5) (l:=18) (by omega) (by omega) (by omega) ⟨0x126fe,0x509b,0x2f1d2,0x1da732,by decide +kernel⟩
      exact spear (e:=17) (by omega) ⟨0xfe72,0x509b,0x2c946,0x47d080,by decide +kernel⟩
    · by_cases cost0 : E ≤ 16
      · have red := crop (m:=27) (n:=10) (p:=10) (q:=22) (u:=12) body (by omega) (by decide +kernel)
        exact lone (e:=0) (m:=6) (l:=16) (by omega) (by omega) (by omega) ⟨0x1270e,0x4343,0x2e3ff,0x1d9727,by decide +kernel⟩
      exact spear (e:=17) (by omega) ⟨0xfca4,0x4343,0x2b995,0x49b861,by decide +kernel⟩
    · by_cases cost0 : E ≤ 18
      · have red := crop (m:=28) (n:=8) (p:=10) (q:=22) (u:=12) body (by omega) (by decide +kernel)
        exact best (e:=0) (m:=8) (by omega) (by omega) ⟨0x12840,0xfe09,0x4054,0x3663,0x21d3a,0x1ca601,⟨0x8897,0x6a8,0x1e0c,764,0x22fe,158⟩,by decide +kernel⟩
      exact spear (e:=19) (by omega) ⟨0xf6ed,0x3c19,0x29b97,0x4fc66e,by decide +kernel⟩
    · exact best (e:=0) (m:=10) (by omega) (by omega) ⟨0x12a86,0xeaa3,0x39d7,0x2f8b,0x1eb80,0x1c23b9,⟨0x9bfd,0x5e7,0x2243,734,0x247f,174⟩,by decide +kernel⟩
  · refine ⟨7,0,Or.inr (by decide +kernel),Reed.test27z3,by decide +kernel,?_⟩
    right
    intro S T d E body
    obtain ⟨dl,du,dt,cost,ls,us,sz,gain,_⟩ := (show Economy _ _ _ _ _ _ _ _ from body)
    by_cases large : 19 ≤ d
    · exact afford (e:=0) (L:=19) (M:=76) (by omega) (by omega) (by omega) ⟨0x12c88,0x523d,0xdc5,160,0x21cec5,by decide +kernel⟩
    interval_cases d
    · by_cases cost0 : E ≤ 6
      · omega
      by_cases cost7 : E ≤ 16
      · have red := crop (m:=30) (n:=10) (p:=10) (q:=22) (u:=12) body (by omega) (by decide +kernel)
        exact best (e:=7) (m:=11) (by omega) (by omega) ⟨0x11917,0xd3b9,0x3f17,0x2ecb,0x2f4f5,0x35ecaa,⟨0xb2e7,0x645,0x2e72,825,0x34a3,154⟩,by decide +kernel⟩
      exact best (e:=17) (m:=13) (by omega) (by omega) ⟨0x10f9d,0xc9f7,0x41a0,0x2e6e,0x2eba5,0x4c4407,⟨0xbca9,0x562,0x3563,827,0x34fa,169⟩,by decide +kernel⟩
    · by_cases cost0 : E ≤ 7
      · omega
      by_cases cost8 : E ≤ 17
      · have red := crop (m:=31) (n:=9) (p:=18) (q:=42) (u:=20) body (by omega) (by decide +kernel)
        exact best (e:=8) (m:=13) (by omega) (by omega) ⟨0x11957,0xc2ff,0x39b7,0x299e,0x2af3f,0x3802a2,⟨0xc3a1,0x5a5,0x3392,795,0x3621,170⟩,by decide +kernel⟩
      exact afford (e:=18) (L:=8) (M:=72) (by omega) (by omega) (by omega) ⟨0x110ac,0xc350,0xa8d,672,0x3de838,by decide +kernel⟩
    · by_cases cost0 : E ≤ 9
      · have red := crop (m:=28) (n:=17) (p:=10) (q:=22) (u:=12) body (by omega) (by decide +kernel)
        exact best (e:=0) (m:=11) (by omega) (by omega) ⟨0x12a66,0xc5e5,0x30fe,0x25f6,0x286cf,0x249005,⟨0xc0bb,0x6eb,0x2b3c,761,0x3589,166⟩,by decide +kernel⟩
      exact best (e:=10) (m:=15) (by omega) (by omega) ⟨0x1189c,0xb3b7,0x3546,0x257c,0x2652a,0x3c597e,⟨0xd2e9,0x52e,0x38be,816,0x37c6,187⟩,by decide +kernel⟩
    · by_cases cost0 : E ≤ 9
      · exact afford (e:=0) (L:=10) (M:=84) (by omega) (by omega) (by omega) ⟨0x12c88,0x9c40,0x14a8,291,0x21cec5,by decide +kernel⟩
      exact afford (e:=10) (L:=10) (M:=72) (by omega) (by omega) (by omega) ⟨0x1197d,0x9c40,0x93e,663,0x34f2a6,by decide +kernel⟩
    · by_cases cost0 : E ≤ 10
      · exact afford (e:=0) (L:=11) (M:=83) (by omega) (by omega) (by omega) ⟨0x12c88,0x8e0c,0x1371,272,0x21cec5,by decide +kernel⟩
      exact afford (e:=11) (L:=11) (M:=72) (by omega) (by omega) (by omega) ⟨0x1164c,0x8e0c,0xbcd,443,0x382f1f,by decide +kernel⟩
    · by_cases cost0 : E ≤ 11
      · exact afford (e:=0) (L:=12) (M:=82) (by omega) (by omega) (by omega) ⟨0x12c88,0x8236,0x125c,254,0x21cec5,by decide +kernel⟩
      exact afford (e:=12) (L:=12) (M:=72) (by omega) (by omega) (by omega) ⟨0x1131f,0x8236,0xbcd,414,0x3b6967,by decide +kernel⟩
    · by_cases cost0 : E ≤ 12
      · exact afford (e:=0) (L:=13) (M:=81) (by omega) (by omega) (by omega) ⟨0x12c88,0x7832,0x1165,238,0x21cec5,by decide +kernel⟩
      exact afford (e:=13) (L:=13) (M:=72) (by omega) (by omega) (by omega) ⟨0x10ff6,0x7832,0xbcd,377,0x3ea1cc,by decide +kernel⟩
    · by_cases cost0 : E ≤ 13
      · exact afford (e:=0) (L:=14) (M:=80) (by omega) (by omega) (by omega) ⟨0x12c88,0x6f9c,0x1086,223,0x21cec5,by decide +kernel⟩
      exact afford (e:=14) (L:=14) (M:=72) (by omega) (by omega) (by omega) ⟨0x10cd1,0x6f9c,0xbcd,324,0x41d824,by decide +kernel⟩
    · by_cases cost0 : E ≤ 14
      · exact afford (e:=0) (L:=15) (M:=79) (by omega) (by omega) (by omega) ⟨0x12c88,0x682b,0xfbd,208,0x21cec5,by decide +kernel⟩
      exact afford (e:=15) (L:=15) (M:=72) (by omega) (by omega) (by omega) ⟨0x109b0,0x682b,0xbcd,295,0x450c6a,by decide +kernel⟩
    · by_cases cost0 : E ≤ 15
      · exact afford (e:=0) (L:=16) (M:=78) (by omega) (by omega) (by omega) ⟨0x12c88,0x61a8,0xf06,191,0x21cec5,by decide +kernel⟩
      exact afford (e:=16) (L:=16) (M:=72) (by omega) (by omega) (by omega) ⟨0x10692,0x61a8,0xbcd,311,0x483edb,by decide +kernel⟩
    · by_cases cost0 : E ≤ 16
      · exact afford (e:=0) (L:=17) (M:=77) (by omega) (by omega) (by omega) ⟨0x12c88,0x5bea,0xe5e,167,0x21cec5,by decide +kernel⟩
      exact afford (e:=17) (L:=17) (M:=72) (by omega) (by omega) (by omega) ⟨0x10379,0x5bea,0xbcd,325,0x4b6f21,by decide +kernel⟩
    · by_cases cost0 : E ≤ 17
      · exact afford (e:=0) (L:=18) (M:=76) (by omega) (by omega) (by omega) ⟨0x12c88,0x56cf,0xdc5,160,0x21cec5,by decide +kernel⟩
      exact afford (e:=18) (L:=18) (M:=72) (by omega) (by omega) (by omega) ⟨0x10064,0x56cf,0xbcd,339,0x4e9d65,by decide +kernel⟩
lemma checked (hr : 27 ≤ r) (ur : r < 35) (p : 1 ≤ Z) (q : Z*(Z+3) < r) :
    Plan r Z (Tundra.gate r Z) := by
  by_cases a : 29 ≤ r
  · exact Maple.checked a ur p q
  interval_cases r
  · exact plan27 p q
  · exact plan28 p q

theorem impossible (c₄ : Tundra.Four) (c₅ : Tundra.Five) [Fintype V] {K : SimpleGraph V}
    (M : Local617.Core K r X (a+1)) (hr : 27 ≤ r) (ur : r < 35) : False := by
  have lo := M.lo
  have rp : (27:ℝ) ≤ r := by exact_mod_cast hr
  have pr : (0:ℝ) < r := by linarith
  let δ : ℝ := 1/r
  have pd : 0 < δ := by unfold δ; positivity
  have ld : 0.02941 ≤ δ := (le_div_iff₀ pr).mpr (by linarith only [show (r:ℝ)≤34 by exact_mod_cast (show r ≤ 34 by omega)])
  have ud : δ ≤ 0.04167 := (div_le_iff₀ pr).mpr (by linarith only [rp])
  have rate : (r:ℝ)*δ=1 := mul_div_cancel₀ _ pr.ne'
  obtain ⟨x,hx,Z,loz,s,mi,gap,za,pa,_,_⟩ := M.first (by omega)
  exact run M (by omega) loz za pa mi hx s
    (fun _ f => Tundra.first (Tundra.certify c₄ c₅) M (by omega) ⟨ld,ud⟩ rate loz mi f) (checked hr ur loz gap)

theorem twentySeven (c₄ : Tundra.Four) (c₅ : Tundra.Five) (r : ℕ) (hr : 27 ≤ r) (ur : r < 35) {V : Type} [Fintype V]
    (hn : Fintype.card V = r^2+1) (coloring : Sym2 V → Fin r) :
    ∃ (S : Finset V) (k : Fin r), S.card = r+1 ∧
      ∀ u ∈ S, ∀ v ∈ S, u ≠ v → coloring s(u,v) ≠ k := by
  change Erdos617.ColoredLists.Witness (fun e => coloring e.val)
  by_contra no
  obtain ⟨K,a,X,M⟩ := get_core (by omega) hn _ no
  cases a with
  | zero => have := M.lo; omega
  | succ a => exact impossible c₄ c₅ M hr ur



end Ash

end
end Packet617

/- Local estimates for the balanced colouring problem. -/

namespace Local617
open Finset SimpleGraph Erdos617.ColoredLists
open scoped Classical
noncomputable section

variable {V : Type} {r : ℕ} {G : SimpleGraph V} {U A I B X Y : Finset V}
    {s t d a b : ℕ} {x y z i j : V}

namespace Juniper
open Bloom
variable {C L F J P : Finset V} {Z m n K D u v p q h E : ℕ}

lemma star (pal : Palette G r) (cl : ∀ i ∈ C,∀ j ∈ C,i ≠ j → G.Adj i j)
    (n : C.card+1=r) (out : x ∉ C) (dj : Disjoint C X) (abs : x ∉ X) :
    (∑ i ∈ X,(deg G (insert x C) i-1)*(deg G (insert x C) i-2)) ≤
      (C.card-deg G C x)*((C.card-deg G C x)-1) := by
  obtain ⟨color,c,no,rfl⟩ := pal.realized
  let A := univ.erase c
  let W := fun i => A.filter (fun k => deg (targetGraph color k) C i=0)
  let G := targetGraph color c
  have size : A.card=C.card := by
    simp only [A,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
    omega
  have ext (i : V) (ni : i ∉ C) : deg G C i ≤ (W i).card := by
    have b : Disjoint C ({i}:Finset V) := by simp [ni]
    have f := others_cnt color c b
    simp only [cnt,sum_singleton] at f
    have l : (A\W i).card ≤ ∑ k ∈ A\W i,deg (targetGraph color k) C i := by
      rw [← mul_one (A\W i).card,← smul_eq_mul,← sum_const]
      apply sum_le_sum
      intro k hk
      obtain ⟨v,w⟩ := mem_sdiff.mp hk
      exact Nat.one_le_iff_ne_zero.mpr fun h => w (mem_filter.mpr ⟨v,h⟩)
    have m := l.trans (sum_le_sum_of_subset (show A\W i ⊆ A from sdiff_subset))
    have g := card_sdiff_add_card_eq_card (show W i ⊆ A from filter_subset ..)
    have w := deg_compl G ni
    change (∑ k ∈ A,deg (targetGraph color k) C i) = deg Gᶜ C i at f
    omega
  have unique (i j : V) (a b : Fin r)
      (h : (targetGraph color a).Adj i j) (k : (targetGraph color b).Adj i j) : a=b := by
    obtain ⟨_,u⟩ := h
    obtain ⟨_,v⟩ := k
    exact u.symm.trans v
  have edge (i : V) (ni : i ∉ C) (j : V) (nj : j ∉ C) (ne : i ≠ j)
      (k : Fin r) (hi : k ∈ W i) (hj : k ∈ W j) : (targetGraph color k).Adj i j := by
    let F := targetGraph color k
    have nk : k ≠ c := (mem_erase.mp (mem_filter.mp hi).1).1
    have cc : F.IsIndepSet (↑C:Set V) := fun a ha b hb d link =>
      nk (unique _ _ _ _ link (cl _ ha _ hb d))
    have free (l : V) (hl : k ∈ W l) : ∀ t ∈ C,¬F.Adj l t := by
      intro t ht u
      have g : 0 < deg F C l := card_pos.mpr ⟨t,mem_filter.mpr ⟨ht,u⟩⟩
      exact g.ne' (mem_filter.mp hl).2
    by_contra h
    have cap := (palette_of_no color k pal.hr no).cap (insert i (insert j C)) _
      (Subset.refl _) (indep_insert (indep_insert cc (free j hj)) (fun t ht => by
        rcases mem_insert.mp ht with rfl|ht
        · exact h
        exact free i hi _ ht))
    rw [card_insert_of_notMem (by simp [ne,ni]),card_insert_of_notMem nj] at cap
    omega
  let D i := W i \ W x
  have l (i) (hi : i ∈ X) : deg G (insert x C) i-1 ≤ (D i).card := by
    have u : (W i ∩ W x).card ≤ 1 := by
      apply card_le_one.mpr
      intro y hy z hz
      have v := disjoint_right.mp dj hi
      have e : i ≠ x := fun g => abs (g ▸ hi)
      exact unique i x _ _
        (edge _ v _ out e _ (mem_inter.mp hy).1 (mem_inter.mp hy).2)
        (edge _ v _ out e _ (mem_inter.mp hz).1 (mem_inter.mp hz).2)
    have t := card_sdiff_add_card_inter (W i) (W x)
    have a := ext i (disjoint_right.mp dj hi)
    have v := disjoint_right.mp dj hi
    have e : i ≠ x := fun g => abs (g ▸ hi)
    unfold D
    by_cases b : G.Adj i x
    · have z : W i ∩ W x = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro k hk
        obtain ⟨ki,kx⟩ := mem_inter.mp hk
        exact (mem_erase.mp (mem_filter.mp ki).1).1
          (unique i x _ _ (edge _ v _ out e _ ki kx) b)
      rw [z,card_empty] at t
      have y : deg G (insert x C) i = deg G C i+1 := by
        simp only [deg,filter_insert,b,ite_true]
        rw [card_insert_of_notMem (by simp [out])]
      omega
    have y : deg G (insert x C) i = deg G C i := by simp [deg,filter_insert,b]
    omega
  have t := Birch.card_sum (P:=A\W x) (X:=X) (U:=D) (fun _ _ =>
    sdiff_subset_sdiff (filter_subset ..) (Subset.refl _)) (by
      intro i hi j hj ne a ai aj b bi bj
      have g := edge _ (disjoint_right.mp dj hi) _ (disjoint_right.mp dj hj) ne
      exact unique i j _ _ (g _ (mem_sdiff.mp ai).1 (mem_sdiff.mp aj).1)
        (g _ (mem_sdiff.mp bi).1 (mem_sdiff.mp bj).1))
  refine le_trans (sum_le_sum fun i hi => Nat.mul_le_mul (l i hi) (show deg G (insert x C) i-2 ≤ (D i).card-1 by
    have := l i hi;omega)) (le_trans t ?_)
  have h := ext _ out
  unfold G at h
  have q := card_sdiff_add_card_eq_card (show W x ⊆ A from filter_subset ..)
  apply Nat.mul_le_mul <;> omega




open Packet617.Willow

structure Near (G : SimpleGraph V) (X C : Finset V) (r Z d : ℕ) (x : V) : Prop where
  sub : C ⊆ X
  cl : ∀ i ∈ C,∀ j ∈ C,i ≠ j → G.Adj i j
  n : C.card+1=r
  out : x ∈ X\C
  count : deg Gᶜ C x=d
  pos : 1 ≤ d
  mi : ∀ i ∈ X,r+Z ≤ deg G X i+1
  bill : d ≤ ∑ j ∈ C,tax G X r Z j

lemma Near.small (N : Near G X C r Z d x) :
    mass Gᶜ (insert x C) ≤ 2*d := by
  rw [mass_insert _ (mem_sdiff.mp N.out).2,N.count]
  have h : mass Gᶜ C = 0 := indep_mass ((isIndepSet_compl G).mpr (fun i hi j hj ne => N.cl _ hi _ hj ne))
  omega

lemma Near.inner (N : Near G X C r Z d x) (M : Core G r X a) :
    r ≤ (∑ j ∈ insert x C,tax G X r Z j)+2*Z+1 := by
  let B := C.filter (Gᶜ.Adj x)
  have bc : B ⊆ C := filter_subset ..
  have n : B.card=d := by simpa [B,deg] using N.count
  obtain ⟨y,hy,low⟩ := B.exists_min_image (tax G X r Z)
    (card_pos.mp (n.symm ▸ N.pos))
  have u : d * tax G X r Z y ≤ ∑ j ∈ C,tax G X r Z j := by
    rw [← n,← smul_eq_mul,← sum_const]
    exact (sum_le_sum low).trans (sum_le_sum_of_subset bc)
  have v := N.pos
  have b : d+tax G X r Z y ≤ (∑ j ∈ C,tax G X r Z j)+1 := by
    by_cases w : tax G X r Z y=0
    · have := N.bill
      omega
    nlinarith only [u,v,show 1 ≤ tax G X r Z y by omega]
  obtain ⟨hx,ox⟩ := mem_sdiff.mp N.out
  have ny := bc hy
  have nn : y ≠ x := by rintro rfl; contradiction
  have g := pair M (insert_subset_iff.mpr ⟨hx,N.sub⟩)
    ((card_insert_of_notMem ox).trans N.n) N.small (mem_insert_self x C)
    (mem_insert_of_mem ny) nn (mem_filter.mp hy).2.2
  rw [sum_insert ox]
  have i := N.mi _ hx
  have j := N.mi _ (N.sub ny)
  unfold tax at b ⊢
  omega

lemma Near.sq (N : Near G X C r Z d x) (M : Core G r X a) (sp : P ⊆ X\insert x C) :
    (∑ i ∈ P,(deg G (insert x C) i-1)*(deg G (insert x C) i-2)) ≤ d*(d-1) := by
  have out := (mem_sdiff.mp N.out).2
  have dj : Disjoint C P := disjoint_right.mpr fun _ hi h =>
    (mem_sdiff.mp (sp hi)).2 (mem_insert_of_mem h)
  have z : x ∉ P := fun hi => (mem_sdiff.mp (sp hi)).2 (mem_insert_self ..)
  have eq := deg_compl G out
  rw [N.count] at eq
  rw [← show C.card-deg G C x=d by omega]
  exact star M.pal N.cl N.n out dj z


def test (r d p q u v : ℕ) : Bool :=
  (List.range d).all fun j =>
    decide (p*(j+2+d/(j+1))+u*(j+1)+v ≤ p*r+q*((j+1)*j))

structure Count (r Z a d m : ℕ) : Prop where
  ma : m ≤ a
  bal : ∀ t : ℕ, 2*t*r+m ≤ 2*t*a+m^2+d*t*(t+1)
  dual : ∀ t : ℕ, 2*t*r ≤ 2*t*a+d*(d-1)+m*t*(t+1)
  fine : ∀ p q u v, test r d p q u v →
    p*(r+1)+u*r+v*m ≤ p*(limit r Z a+(a+2)*Z)+u*a+q*(d*(d-1))

lemma line (M : Core G r X a) (n : A.card=r)
    (small : mass Gᶜ A ≤ 2*d) (si : I ⊆ X\A)
    (b : Base G X I) (f : first G X A I) (hi : i ∈ I) (x : 2 ≤ deg G A i)
    (ok : test r d p q u v) :
    p*(row G (X\A) I i).card+p*deg G A i+u*deg G A i+v ≤
      p*r+u+q*((deg G A i-1)*(deg G A i-2)) := by
  let R := (row G (X\A) I i).card
  have c := Bloom.charge M n small si b f hi
  have l := row_bound M n small si b f hi x
  have w : Base G (X\A) I := ⟨si,b.ind,b.cap.mono sdiff_subset⟩
  have k : 0 < R := card_pos.mpr ⟨i,w.row_mem hi⟩
  change R * _ ≤ R + d at c
  change R + _ ≤ d + 2 at l
  obtain ⟨j,g⟩ := Nat.exists_eq_add_of_le x
  rw [show deg G A i=j+2 by omega] at c l ⊢
  have h : R ≤ d/(j+1) := (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith only [c])
  rw [test,List.all_eq_true] at ok
  have a := of_decide_eq_true (ok j (List.mem_range.mpr (by omega)))
  rw [show j+2-1=j+1 by omega,show j+2-2=j by omega]
  change p*R+_+_+_ ≤ _
  linarith only [a,Nat.mul_le_mul_left p h]

lemma tangent (k t : ℕ) (x : 2 ≤ k) :
    2*t*k ≤ 2*t+(k-1)*(k-2)+t*(t+1) := by
  obtain ⟨j,g⟩ := Nat.exists_eq_add_of_le x
  rw [show k=j+2 by omega,show j+2-1=j+1 by omega,show j+2-2=j by omega]
  rcases lt_or_ge j t with u|u
  · nlinarith [sq_nonneg ((t:ℤ)-j-1)]
  nlinarith


lemma pressure (M : Core G r X a) (sub : A ⊆ X) (n : A.card=r)
    (si : I ⊆ X\A) (na : I.card=a) (b : Base G X I)
    (mi : ∀ i ∈ X,r+Z ≤ deg G X i+1)
    (inner : r ≤ (∑ j ∈ A,tax G X r Z j)+2*Z+1)
    (cover : r ≤ cnt G I A) :
    a*r+(r+1) ≤ (∑ i ∈ I,(row G (X\A) I i).card)+cnt G I A+
      (limit r Z a+(a+2)*Z) := by
  have hr := M.hr
  have w : Base G (X\A) I := ⟨si,b.ind,b.cap.mono sdiff_subset⟩
  have o := row_total w
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one,na,card_sdiff_of_subset sub,n,M.n] at o
  have fc : cnt G I (X\A) + cnt G I A = cnt G I X := by
    unfold cnt
    rw [← sum_add_distrib]
    exact sum_congr rfl (fun i _ => deg_split G sub i)
  change 2*(a*r+1-r) ≤ (∑ i ∈ I, (row G (X\A) I i).card)+(cnt G I (X\A)+a) at o
  have dj : Disjoint A I := disjoint_right.mpr fun _ hy => (mem_sdiff.mp (si hy)).2
  have sx : A∪I ⊆ X := union_subset sub b.sub
  have all := (sum_le_sum_of_subset (f:=tax G X r Z) sx).trans (Packet617.Willow.cost M mi)
  rw [sum_union dj] at all
  have y : (∑ i ∈ I,tax G X r Z i)+a*(r+Z)=cnt G I X+a := by
    rw [← na,← smul_eq_mul,← sum_const,← sum_add_distrib]
    calc
      _ = ∑ i ∈ I,(deg G X i+1) := sum_congr rfl fun i hi =>
        Nat.sub_add_cancel (mi i (b.sub hi))
      _ = _ := by rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one,cnt]
  have j := Nat.sub_add_cancel (show r ≤ a*r+1 by have := M.lo; nlinarith)
  linarith only [j,o,fc,all,inner,y,cover]


lemma Near.counted (N : Near G X C r Z d x) (M : Core G r X a) :
    ∃ m, Count r Z a d m := by
  let A := insert x C
  have n : A.card=r := (card_insert_of_notMem (mem_sdiff.mp N.out).2).trans N.n
  have sub : A ⊆ X := insert_subset_iff.mpr ⟨(mem_sdiff.mp N.out).1,N.sub⟩
  have small : mass Gᶜ A ≤ 2*d := N.small
  obtain ⟨I,si,na,b,f⟩ := pick M sub n
  have si' := si.trans sdiff_subset
  have hr := M.hr
  let P := I.filter (fun i => 2 ≤ deg G A i)
  have sp : P ⊆ I := filter_subset ..
  have cn := card_sdiff_add_card_eq_card sp
  have c : cnt G (I\P) A ≤ a-P.card := by
    refine le_trans (sum_le_card_nsmul _ _ 1 ?_) ?_
    · intro i hi
      obtain ⟨u,v⟩ := mem_sdiff.mp hi
      simp [P,u] at v
      omega
    rw [smul_eq_mul,mul_one]
    omega
  have cover := M.cap.le_of_cover b.sub b.ind na
    (B:=A) (fun _ v => mem_sdiff.mpr ⟨sub v,fun u => (mem_sdiff.mp (si u)).2 v⟩)
  rw [symm_cnt,n] at cover
  have k := cnt_sdiff (G:=G) sp A
  have l : r + P.card ≤ a + cnt G P A := by omega
  have sq : (∑ i ∈ P,(deg G A i-1)*(deg G A i-2)) ≤ d*(d-1) := N.sq M (sp.trans si)
  refine ⟨P.card,by rw [← na]; exact card_le_card sp,?_,?_,?_⟩
  · intro t
    have dj : Disjoint A P :=
      disjoint_right.mpr fun _ hy => (mem_sdiff.mp (si (sp hy))).2
    have g := M.pal.mixed dj (d:=0) (by omega) t
    linarith only [g,mass_upper Gᶜ P,Nat.mul_le_mul_left (4*t) l,
      Nat.mul_le_mul_right (t*(t+1)) small]
  · intro t
    have h := sum_le_sum (s:=P) (fun i hi => tangent (deg G A i) t (mem_filter.mp hi).2)
    rw [← mul_sum,sum_add_distrib,sum_add_distrib,sum_const,sum_const,
      smul_eq_mul,smul_eq_mul] at h
    unfold cnt at l
    linarith only [h,sq,Nat.mul_le_mul_left (2*t) l]
  intro p q u v ok
  let R := row G (X\A) I
  have w : Base G (X\A) I := ⟨si,b.ind,b.cap.mono sdiff_subset⟩
  have main := sum_le_sum (s:=P) fun i hi => line M n small si b f (sp hi) (mem_filter.mp hi).2 ok
  simp only [sum_add_distrib,sum_const,smul_eq_mul,← mul_sum] at main
  have sf : (∑ i ∈ I\P,(R i).card) ≤ (I\P).card*(r-1) :=
    sum_le_card_nsmul _ _ _ (fun i hi => M.cl _ ((row_sub G _ _ _).trans sdiff_subset)
      (w.row_cl (mem_sdiff.mp hi).1))
  have rs := sum_sdiff (f:=fun i => (R i).card) sp
  have nr : (I\P).card*(r-1)+(I\P).card = (I\P).card*r := by
    rw [← mul_add_one,Nat.sub_add_cancel (by omega)]
  have aux : (∑ i ∈ I\P,(R i).card)+cnt G (I\P) A ≤ (I\P).card*r := by omega
  have pr := pressure M sub n si na b N.mi (N.inner M) cover
  have e : (I\P).card+P.card=a := cn.trans na
  unfold R at rs aux
  unfold cnt at k l pr aux
  linarith only [Nat.mul_le_mul_left p pr,Nat.mul_le_mul_left p aux,
    congrArg (p * ·) rs,congrArg (p * ·) k,congrArg (· * (p*r)) e,
    main,Nat.mul_le_mul_left u l,Nat.mul_le_mul_left q sq]


def ban (r Z d p q u v : ℕ) : Bool :=
  test r d p q u v &&
  (List.range r).all fun a =>
    decide (a < Z+3 ∨ r ≤ Z*a ∨ r ≤ 2*a) ||
    (List.range (a+1)).all fun m =>
      let t := (r-a)/d
      let s := (r-a)/max 1 m
      decide (2*t*a+m^2+d*t*(t+1)<2*t*r+m ∨ 2*s*a+d*(d-1)+m*s*(s+1)<2*s*r ∨
        p*(limit r Z a+(a+2)*Z)+u*a+q*(d*(d-1)) < p*(r+1)+u*r+v*m)

theorem Near.banned (N : Near G X C r Z d x) (M : Core G r X a)
    (za : Z*a < r) (ha : 2*a < r) (pa : Z+3 ≤ a) (ok : ban r Z d p q u v) : False := by
  obtain ⟨m,c⟩ := N.counted M
  rw [ban,Bool.and_eq_true,List.all_eq_true] at ok
  have x := ok.2 a (List.mem_range.mpr (by omega))
  rw [Bool.or_eq_true,decide_eq_true_eq,List.all_eq_true] at x
  have g := x.resolve_left (by omega) m (List.mem_range.mpr (by have := c.ma;omega))
  have y := of_decide_eq_true g
  exact y.elim (c.bal _).not_gt (fun z => z.elim (c.dual _).not_gt (c.fine _ _ _ _ ok.1).not_gt)


def marks (G : SimpleGraph V) (Y L : Finset V) :=
  Y.filter (fun j => ∃ y ∈ L,G.Adj y j)

lemma fixed (s : A ⊆ X) (M : Core G r X a)
    (l : L ⊆ A) (one : ∀ y ∈ L, deg G (X\A) y ≤ 1)
    (si : I ⊆ X\A) (na : I.card=a) (ind : G.IsIndepSet (I:Set V)) :
    marks G (X\A) L ⊆ I := by
  intro i hi
  obtain ⟨iy,y,hy,e⟩ := mem_filter.mp hi
  have u := M.cap.dominates (si.trans sdiff_subset) ind na
    (mem_sdiff.mpr ⟨s (l hy),fun h => (mem_sdiff.mp (si h)).2 (l hy)⟩)
  obtain ⟨j,hj⟩ := card_pos.mp u
  obtain ⟨ji,d⟩ := mem_filter.mp hj
  have ij := card_le_one.mp (one y hy) i (mem_filter.mpr ⟨iy,e⟩) j
    (mem_filter.mpr ⟨si ji,d⟩)
  exact ij.symm ▸ ji

lemma alone (si : I ⊆ X\A) (m : Base G X I) (hi : i ∈ I)
    (cap : IndepCap G ((X\A).erase i) (I.card-1)) : (row G (X\A) I i).card ≤ 1 := by
  have : Nonempty V := ⟨i⟩
  apply card_le_one_iff_subset_singleton.mpr
  refine ⟨i,?_⟩
  intro x hx
  rw [mem_singleton]
  by_contra ne
  obtain ⟨xx,px⟩ := mem_filter.mp hx
  have y (u : V) (hu : u ∈ I.erase i) : x ≠ u ∧ ¬ G.Adj x u := by
    obtain ⟨ni,vi⟩ := mem_erase.mp hu
    have n : u ∉ Davis617.support G I x := by simpa [px] using ni
    exact ⟨fun e => n (mem_filter.mpr ⟨vi,.inl e.symm⟩),
      fun e => n (mem_filter.mpr ⟨vi,.inr e.symm⟩)⟩
  have nx : x ∉ I.erase i := fun h => (y x h).1 rfl
  have p : G.IsIndepSet (↑(insert x (I.erase i)) : Set V) :=
    indep_insert (fun _ u _ v => m.ind (mem_erase.mp u).2 (mem_erase.mp v).2)
      (fun _ h => (y _ h).2)
  have sub : insert x (I.erase i) ⊆ (X\A).erase i :=
    insert_subset_iff.mpr ⟨mem_erase.mpr ⟨ne,xx⟩,erase_subset_erase _ si⟩
  have a := cap _ sub p
  rw [card_insert_of_notMem nx,card_erase_add_one hi] at a
  have u := card_pos.mpr (show I.Nonempty from ⟨i,hi⟩)
  omega

lemma forced (s : A ⊆ X) (M : Core G r X a)
    (l : L ⊆ A) (one : ∀ y ∈ L, deg G (X\A) y ≤ 1)
    (hi : i ∈ marks G (X\A) L) :
    IndepCap G ((X\A).erase i) (a-1) := by
  intro I hI ind
  have sy := hI.trans (erase_subset _ _)
  have u := M.cap I (sy.trans sdiff_subset) ind
  by_contra! n
  have m := fixed s M l one sy (by omega) ind hi
  exact (mem_erase.mp (hI m)).1 rfl

lemma Near.dual (N : Near G X C r Z d x) (M : Core G r X a) (sp : P ⊆ X\insert x C) :
    2*cnt G P (insert x C) ≤ 4*P.card+d*(d-1) := by
  have t (i : V) (hi : i ∈ P) :
      2*deg G (insert x C) i ≤ 4+(deg G (insert x C) i-1)*(deg G (insert x C) i-2) := by
    by_cases c : 2 ≤ deg G (insert x C) i
    · have := tangent _ 1 c; omega
    omega
  have y := sum_le_sum t
  rw [← mul_sum,sum_add_distrib,sum_const,smul_eq_mul] at y
  unfold cnt
  linarith only [y,N.sq M sp]


lemma Near.mass_out (N : Near G X C 24 1 3 x) (M : Core G 24 X 11) :
    mass G (X\insert x C) ≤ 0x1788 := by
  let A := insert x C
  have n : A.card=24 := (card_insert_of_notMem (mem_sdiff.mp N.out).2).trans N.n
  have sub : A ⊆ X := insert_subset_iff.mpr ⟨(mem_sdiff.mp N.out).1,N.sub⟩
  have e : (∑ i ∈ A,tax G X 24 1 i)+A.card*24=cnt G A X := by
    rw [← smul_eq_mul,← sum_const,cnt,← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    have := N.mi _ (sub hi)
    unfold tax
    omega
  have u : 24 ≤ (∑ i ∈ A,tax G X 24 1 i)+2*1+1 := N.inner M
  have h := M.pay
  rw [M.n] at h
  have p : mass Gᶜ A=6 := by
    have c : mass Gᶜ C = 0 := indep_mass ((isIndepSet_compl G).mpr
      (fun i hi j hj ne => N.cl _ hi _ hj ne))
    unfold A
    rw [mass_insert _ (mem_sdiff.mp N.out).2,N.count,c]
  have t := mass_compl G A
  rw [n] at t e
  have o := part_cnt G sub
  change mass G (X\A) ≤ _
  omega

lemma cap_sum (M : Core G 24 X 11) (s : Y ⊆ X) (n : Y.card=241)
    (b : mass G Y ≤ 0x1788) (si : I ⊆ Y) (ni : I.card=11)
    (ind : G.IsIndepSet (I:Set V)) (sj : J ⊆ I) (nj : J.card=8)
    (cap : ∀ j ∈ J, IndepCap G (Y.erase j) 10) :
    cnt G I Y ≤ 428 := by
  have t (j : V) (hj : j ∈ J) : deg G Y j ≤ 37 := by
    have h := Half.restricted M (by decide) (by decide : 10 < 11)
      ((erase_subset _ _).trans s) (cap _ hj)
    have hjy := si (sj hj)
    have x := card_erase_add_one hjy
    have v := mass_erase G hjy
    unfold Half.Bound at h
    omega
  obtain ⟨j,hj,top⟩ := J.exists_max_image (deg G Y) (card_pos.mp (by omega))
  have u := t _ hj
  have v (i : V) (hi : i ∈ I\J) : deg G Y i ≤ 81-deg G Y j := by
    obtain ⟨ii,ej⟩ := mem_sdiff.mp hi
    have ne : i ≠ j := by rintro rfl; contradiction
    have dj := si (sj hj)
    have di := mem_erase.mpr ⟨ne,si ii⟩
    have h := Half.restricted M (by decide) (by decide : 10 < 11)
      ((erase_subset _ _).trans ((erase_subset _ _).trans s)) ((cap _ hj).mono (erase_subset i _))
    have w := card_erase_add_one dj
    have z := card_erase_add_one di
    have f := mass_erase G dj
    have g := mass_erase G di
    have l : ¬G.Adj i j := ind ii (sj hj) ne
    have d : deg G (Y.erase j) i=deg G Y i := by
      unfold deg
      rw [filter_erase,erase_eq_of_notMem (by simp [l])]
    unfold Half.Bound at h
    omega
  have a := cnt_ub G J Y _ top
  have c := cnt_ub G (I\J) Y _ v
  have e := cnt_sdiff (G:=G) sj Y
  rw [nj] at a
  rw [card_sdiff_of_subset sj,ni,nj] at c
  omega


lemma near_rows (M : Core G 24 X 11) (n : A.card=24)
    (small : mass Gᶜ A ≤ 2*3)
    (si : I ⊆ X\A) (na : I.card=11) (b : Base G X I) (f : first G X A I)
    (sq : ∀ P ⊆ I,2*cnt G P A ≤ 4*P.card+6) (cover : 24 ≤ cnt G I A)
    (sj : J ⊆ I) (nj : J.card=8)
    (cap : ∀ j ∈ J,IndepCap G ((X\A).erase j) 10) :
    (∑ i ∈ I,(row G (X\A) I i).card) ≤ 37 := by
  let R i := (row G (X\A) I i).card
  have w : Base G (X\A) I := ⟨si,b.ind,b.cap.mono sdiff_subset⟩
  have j : (∑ i ∈ J,R i) ≤ 8 := by
    rw [← nj,← mul_one J.card,← smul_eq_mul,← sum_const]
    exact sum_le_sum fun i hi => alone si b (sj hi) (by rw [na];exact cap _ hi)
  let P := (I\J).filter (fun i => deg G A i ≤ 1)
  have sp : P ⊆ I\J := filter_subset ..
  have pi : P ⊆ I := sp.trans sdiff_subset
  have l : P.card ≤ 1 := by
    have m := cnt_ub G P A 1 (fun _ hi => (mem_filter.mp hi).2)
    have g := sq (I\P) sdiff_subset
    have h := cnt_sdiff (G:=G) pi A
    have k := card_sdiff_add_card_eq_card pi
    omega
  have s : (∑ i ∈ P,R i) ≤ P.card*23 :=
    sum_le_card_nsmul _ _ _ fun i hi => M.cl _ ((row_sub G _ _ _).trans sdiff_subset)
      (w.row_cl (pi hi))
  have t : (∑ i ∈ (I\J)\P,R i) ≤ ((I\J)\P).card*3 := by
    refine sum_le_card_nsmul _ _ _ fun i hi => ?_
    obtain ⟨hI,hP⟩ := mem_sdiff.mp hi
    have high : 2 ≤ deg G A i := by
      by_contra! low
      exact hP (mem_filter.mpr ⟨hI,by omega⟩)
    have v := row_bound M n small si b f (mem_sdiff.mp hI).1 high
    unfold R
    omega
  have e := sum_sdiff (f:=R) sp
  have g := sum_sdiff (f:=R) sj
  have q := card_sdiff_add_card_eq_card sp
  have u := card_sdiff_add_card_eq_card sj
  change (∑ i ∈ I,R i) ≤ _
  omega

end Juniper
end
end Local617
end Bounty
