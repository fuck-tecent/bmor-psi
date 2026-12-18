import Mathlib
import Conjectures.Erdos.P617.Part045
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
namespace Bay.Ridge
open Haven
open Bits
open Cascade (cv cv_m cv_n cv_u cv_pos)
def wave0RLRRLLRLRPage1 : Entry := .page
  ⟨⟨0x13214,0,0x114e,0xf96,0,0x34aa,0xc28⟩,Move.read,
  (Bits.readTree 5 0xb6c0c350000000c3500000004920000004327186a000000186a0000000c80000002f078c299800000c2998000000042807a122809c00927c2cb000000129b22eb76000002eb760000017b00000034108581c800000581c8000000021c0249f16424000002203225a020000025a020000019450000012b660df03000000df03000000008900493e59c74000004f9f02830000000283000000026a20000014aa1073160000007316000000008a00249f596000000055c68104a800000104a80000026bb00000164af02cc600000018e1000000008a000c355014000186a502ac0030d4504160061a85057b00c3505)⟩


def wave0RLRRLLRLRPage2 : Entry := .page
  ⟨⟨0x1274d,814,0x542,0x3341,0,0x404a,0x1cfa⟩,Move.read,
  (Bits.readTree 6 0x655186a000000186a0000000e14061a800000061a800000033f7824df0c350000000c350000000003b8086472cb3c000001905861a800000061a80000000022403d091406e80493e16d58000001235c30d400000030d40000001d6b000000c38c186a000000186a0000000879061a803b86461a800000061a8000fa40022801e849404fc0249f16a95186a01052c14c2b0000014c2b000000c07c61a8042444532080000053208000003487186a01109910c540000010c54000000008a004f58501400055735db1861a8047c6436c5c0000036c5c0000020698c3500950505a4f0000005a4f0000000045801e84a80a080249f2c8a8186a013cad0766a000000766a00000093fa30d40287d006dea0000006dea000001c95186a015a7d0265600000016aa0000000089000c355014000186a501f70030d4505860061a8507a600c3505)⟩


def wave0RLRRLLRLRPage3 : Entry := .page
  ⟨⟨0x127b9,6,0x1105,0x1e30,0,0x254d,0x1366⟩,Move.read,
  (Bits.readTree 5 0x288030d400000030d4000000120d04f29186a000000186a0000000830120d067281853103b5018531000000008400f424501250124f85861a80286f05dac8000005dac80000020d0000001a07830d400000030d4000000001120124f8b8cf186a0116e0124b700000124b700000087d461a804b018369c400000369c400000002280124f972f2186a01418207fe70000007fe7000000cf5461a80567981043c000001043c00000355e186a01665802a7c00000017bc000000008a000c355014000186a501f60030d4503610061a8504c000c3505)⟩


def wave0RLRRLLRLRPage4 : Entry := .page
  ⟨⟨0x1296f,28,0x930,0x3c3c,0,0x33ab,0x2137⟩,Move.read,
  (Bits.readTree 5 0x1ab8c350000000c35000000043e8186a000000186a0000000b1200000032d30c350000000c3500000000044807a122808c00927c2e960000002560c61a800000061a800000023262a29a1c98c301ba00000301ba0010012ca8c35007c808c350000000c35000dac00045003d092809f80493e2e25830d4020666294ec00000294ec000001b828c3500880f0861880000086188000000045002ab9afe2230d402379a1bca8000001bca8000001294c61a8049bb02dd08000002dd08000000022c00f425405040124f968580c3500a11003d2a8000003d2a8000004d4030d402b51a094760000e09476000001ba8186a0163bb021f800000015900000000089000c355013f00186a501f60030d4504cf0061a8506ef00c3505)⟩

def wave0RLRRLLRLRList : ℕ → Entry :=
  Bits.lookupD (wave0RLRRLLRLRPage4)
    [wave0RLRRLLRLRPage0,
     wave0RLRRLLRLRPage1,
     wave0RLRRLLRLRPage2,
     wave0RLRRLLRLRPage3]

def wave0RLRRLLRLRTree : Tree 4 :=
  (Bits.readTree 3 0x103000060276dc2820000a04edb84006e007acc60001000f141)

theorem wave0RLRRLLRLR : Covers ![(0xde2,0x1047),(0x21b10,0x2d2a8),(0x3b92,0x3f3b),(0x4805,0x566d)] :=
  cover wave0RLRRLLRLRList wave0RLRRLLRLRTree _ (by decide +kernel)

theorem wave0RLRRLLRL : Covers ![(0xde2,0x1047),(0x21b10,0x2d2a8),(0x3b92,0x3f3b),(0x399e,0x566d)] := by
  refine Covers.join 3 0x4805 ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x21b10,0x2d2a8),(0x3b92,0x3f3b),(0x399e,0x566d)] 3 0x4805 = ![(0xde2,0x1047),(0x21b10,0x2d2a8),(0x3b92,0x3f3b),(0x399e,0x4805)] by
      funext i; fin_cases i <;> rfl]
    exact wave0RLRRLLRLL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x21b10,0x2d2a8),(0x3b92,0x3f3b),(0x399e,0x566d)] 3 0x4805 = ![(0xde2,0x1047),(0x21b10,0x2d2a8),(0x3b92,0x3f3b),(0x4805,0x566d)] by
      funext i; fin_cases i <;> rfl]
    exact wave0RLRRLLRLR

def wave0RLRRLLRRPage0 : Entry := .void

def wave0RLRRLLRRPage1 : Entry := .page
  ⟨⟨0x13178,62,0xfb8,0x1b59,0,0x2ab7,0xf58⟩,Move.read,
  (Bits.readTree 5 0x1646186a000000186a00000008100000004895186a000000186a00000008120e0359f8c278800000c278800000003e807a122809880927c2e5c80000048b68c350000000c350000000454c0000035bc461a800000061a8000000002240249f1773c30d4022bbe24cb40000024cb400000135f0c3500914a8789d000000789d0000005d9430d4025b081911400000191140000000114007a12a028000927cb86b8c3500a0260420880000042088000005ba030d402aa54090d800000090d8000001dd6186a0164290277f00000018160000000089000c355013f00186a501f50030d4504160061a85057f00c3505)⟩


def wave0RLRRLLRRPage2 : Entry := .page
  ⟨⟨0x10c6e,0x1b57,0x21b0,0x37f1,0,0x375d,0x24b4⟩,Move.read,
  (Bits.readTree 7 0x152d02edd186a000000186a0000000ab96049de1869c000001869c000000bf8b05fea1869b000001869b0000000078010c8e5a1f8742d036e60c350000000c3500000000044807a12280e880927c2dd903a19029efc61a800000061a80000003f142beae1875430d400000030d400000011ad8c350078208c31c800000c31c8083400045003d092809f80493e2dc9e30d401f69a2b76c000002b76c0000018680c350080dc89d4a0000009d4a0000000045002dc6ae78230d40213182519c000002519c000001c0a8c3500864e88fa80000008fa8000000739630d4022102220fc00000220fc0000000114009896a0280009eb0a03ec00aae6bd560c35008b94078b200000078b20000004005186a011a7b0ee15000000ee15000000008b0043235868430d4024fc416d3e0000016d3e0000000116007a12a03f000927cb340461a804fdac1e768000001e7680000027338c3500a1a581c598000001c598000005073186a01533c0274300000015cb000000008b000c355014200186a501f90030d4507ab0061a8509cb00c3505)⟩


def wave0RLRRLLRRPage3 : Entry := .page
  ⟨⟨0x11e9d,0x629,0x4d9,0x5138,0,0x261b,0x2274⟩,Move.read,
  (Bits.readTree 7 0xc0b68c3500c0b6800000400c30d400000030d4000000000c402ab98bdc20c350000000c3500000004671186a000000186a000000000630118c35a19030d400000030d400000016adc61a800000061a80000000018c040165403c80432396b90000000c57630d400000030d40000000011201e848a05880249f0b0a78000004b0e0c350000000c35000000056f81c338188a430d400000030d400000019c08c35006f818c350000000c3500071e071b230d401e3a02ed6c000002ed6c0170e0011400dbbaa028000f424a03ec0124f8b032461a803dda05394400000539440000022a10c32e07da409f2c8000009f2c800010477f186a00fe0d12eac0000012eac000000008b00588050142005b8d592c630d402013a262640000026264000001312861a8041264440d000000440d0000000022c014995671e0c350085a4878f400000078f400000000458027ac280fc802ab9ad2c2186a0118c50d01e000000d01e000000c58830d40244d81518a000001518a0000000116007a12a028400927cb9be061a804edd41c290000001c29000000344b8c3500a1c3019bc80000019bc80000069c4186a015448023a000000013c5000000008b000c355014200186a501f90030d4507b10061a850a8900c3505)⟩


def wave0RLRRLLRRPage4 : Entry := .page
  ⟨⟨0x11e50,0x4bb,0x640,0x60e8,0,0x1fc8,0x2183⟩,Move.read,
  (Bits.readTree 6 0x180ca186a0180ca000000de40c350000000c350000000003080aae62f47a30d400000030d400000012c0461a7c0000061a7c000000018c0432397b08000000b5f630d400000030d40000000011201e848a034c0249f0b3bb80000047878c350000000c350000000660e00dc8188b030d400000030d40014c21eb28c35006a240c350000000c3500098b842c4186a00ebe9186a000000186a002e4b0008b006ddd50141007a12501f700927c597e030d401ebec285b000000285b000000142b861a803f0e848a900000048a90000000022c016e356a858c350084b20760200000076020000000045802ab9ae14b186a011ad50c8e3000000c8e3000000e9d630d40241741475200000147520000000116007a12a028400927cbd7f061a804e1a41a6e4000001a6e4000003bb30c3500a1028185780000018578000007852186a0154110230300000012cd000000008b000c355014200186a501f90030d45058c0061a85086500c3505)⟩

def wave0RLRRLLRRList : ℕ → Entry :=
  Bits.lookupD (wave0RLRRLLRRPage4)
    [wave0RLRRLLRRPage0,
     wave0RLRRLLRRPage1,
     wave0RLRRLLRRPage2,
     wave0RLRRLLRRPage3]

def wave0RLRRLLRRTree : Tree 4 :=
  (Bits.readTree 4 0x1030820000a04edb84006e00822060001000f14100960048054)

theorem wave0RLRRLLRR : Covers ![(0xde2,0x1047),(0x21b10,0x2d2a8),(0x3f3b,0x42e5),(0x399e,0x566d)] :=
  cover wave0RLRRLLRRList wave0RLRRLLRRTree _ (by decide +kernel)

theorem wave0RLRRLLR : Covers ![(0xde2,0x1047),(0x21b10,0x2d2a8),(0x3b92,0x42e5),(0x399e,0x566d)] := by
  refine Covers.join 2 0x3f3b ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x21b10,0x2d2a8),(0x3b92,0x42e5),(0x399e,0x566d)] 2 0x3f3b = ![(0xde2,0x1047),(0x21b10,0x2d2a8),(0x3b92,0x3f3b),(0x399e,0x566d)] by
      funext i; fin_cases i <;> rfl]
    exact wave0RLRRLLRL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x21b10,0x2d2a8),(0x3b92,0x42e5),(0x399e,0x566d)] 2 0x3f3b = ![(0xde2,0x1047),(0x21b10,0x2d2a8),(0x3f3b,0x42e5),(0x399e,0x566d)] by
      funext i; fin_cases i <;> rfl]
    exact wave0RLRRLLRR

theorem wave0RLRRLL : Covers ![(0xb7d,0x1047),(0x21b10,0x2d2a8),(0x3b92,0x42e5),(0x399e,0x566d)] := by
  refine Covers.join 0 0xde2 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x21b10,0x2d2a8),(0x3b92,0x42e5),(0x399e,0x566d)] 0 0xde2 = ![(0xb7d,0xde2),(0x21b10,0x2d2a8),(0x3b92,0x42e5),(0x399e,0x566d)] by
      funext i; fin_cases i <;> rfl]
    exact wave0RLRRLLL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x21b10,0x2d2a8),(0x3b92,0x42e5),(0x399e,0x566d)] 0 0xde2 = ![(0xde2,0x1047),(0x21b10,0x2d2a8),(0x3b92,0x42e5),(0x399e,0x566d)] by
      funext i; fin_cases i <;> rfl]
    exact wave0RLRRLLR

def wave0RLRRLRPage0 : Entry := .void

def wave0RLRRLRPage1 : Entry := .page
  ⟨⟨0x1188f,0,0x47c,0x5afd,0,0x2e3b,0x1b0f⟩,Move.read,
  (Bits.readTree 10 0x3057230d4030572000001101186a000000186a00000009ae061a800000061a80000000018804f589403bc0557317575186a000000186a0000000f3b061a800000061a800000020cb8c350000000c350000000003180895428078808c61ac629186a000000186a0000000955230d400000030d4000000000c6020ce6bb3e0000009bd430d400000030d4000000001100200b2a034c02191cbdd60000005124186a000000186a0000000008900f424504060124f85923400000202dc61a800000061a80000003000000000b1f6186a000000186a000ac80e394000003485861a800000061a800772c3e26000000ed03186a000000186a0032ca0008a006ddd50140007a12501f600927c58dee000001e2ec2ab52000002ab5203c1812500000003d5e45097000000509700620c0022c017a6966068000007b9e0947600006094760022f84d71000000f73e128c500000128c50075309c88000001ee7a247aa00000247aa001e20011600b286a028400b40cb3b3c000003e3a846c980000046c980014827c70000007c9908d358000008d358000000045802bde2d013000000fb2c111300000011130000000a0ba000001fe5e220a000000220a0000000011600ac6ca028400adf2a056000b100a09aa00b71ab45cc000003f320425c400000425c40000029128000007ede082d880000082d88000000045802a57ad2e4000000fe2f101890000010189000000a74e000001fd761fe30000001fe30000000011600a650a028400a7d8b515c000004014c3f30c000003f30c000002a91000000806a07d648000007d6480000000458028d0ad5cd00000102d10f67c000000f67c000000008b0050de501f90052655aeb000000209d01e47a000001e47a000001641c0000041a083b7d8000003b7d8000000022c0137456d4b00000084c9872c100000072c10000000045802625a80fc8027ac2837d002ab9ade410000010caf0dcf4000000dcf4000000c46600000220201a88a000001a88a0000000116008c60b8c080000044770310700000031070000000022c010c8d77c90000008fa58522480000052248000000045801e84a815800249f2f1f400000131dd080250000008025000000e4ec00000279440cfd6000000cfd6000001c9d40000050d10151c400000151c4000000022c007a114050800927d7934800000a502820460000002046000000724700000150c702c300000002c30000000008b00124f5e372000002b93c02f1e0000002f1e000001c77c0000057f8402edc0000002edc0000038ed800000b132802f180000002f180000071a90000016450003010000000301000000e31e000002ca8e003040000000304000001d85000001670a0004800000000250000000089000061501400000c3501f7000186502ae00030d5036500061a5041c000c355058a00186a507af0030d4518200061a851af800c3505)⟩

def wave0RLRRLRList : ℕ → Entry :=
  Bits.lookupD (wave0RLRRLRPage1)
    [wave0RLRRLRPage0]

def wave0RLRRLRTree : Tree 4 :=
  (Bits.readTree 1 0x200001000de21)

theorem wave0RLRRLR : Covers ![(0xb7d,0x1047),(0x21b10,0x2d2a8),(0x3b92,0x42e5),(0x566d,0x733c)] :=
  cover wave0RLRRLRList wave0RLRRLRTree _ (by decide +kernel)

theorem wave0RLRRL : Covers ![(0xb7d,0x1047),(0x21b10,0x2d2a8),(0x3b92,0x42e5),(0x399e,0x733c)] := by
  refine Covers.join 3 0x566d ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x21b10,0x2d2a8),(0x3b92,0x42e5),(0x399e,0x733c)] 3 0x566d = ![(0xb7d,0x1047),(0x21b10,0x2d2a8),(0x3b92,0x42e5),(0x399e,0x566d)] by
      funext i; fin_cases i <;> rfl]
    exact wave0RLRRLL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x21b10,0x2d2a8),(0x3b92,0x42e5),(0x399e,0x733c)] 3 0x566d = ![(0xb7d,0x1047),(0x21b10,0x2d2a8),(0x3b92,0x42e5),(0x566d,0x733c)] by
      funext i; fin_cases i <;> rfl]
    exact wave0RLRRLR

def wave0RLRRRPage0 : Entry := .void
def wave0RLRRRList : ℕ → Entry := fun _ => wave0RLRRRPage0

def wave0RLRRRTree : Tree 4 :=
  (.leaf 0)

theorem wave0RLRRR : Covers ![(0xb7d,0x1047),(0x21b10,0x2d2a8),(0x42e5,0x4a38),(0x399e,0x733c)] :=
  cover wave0RLRRRList wave0RLRRRTree _ (by decide +kernel)

theorem wave0RLRR : Covers ![(0xb7d,0x1047),(0x21b10,0x2d2a8),(0x3b92,0x4a38),(0x399e,0x733c)] := by
  refine Covers.join 2 0x42e5 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x21b10,0x2d2a8),(0x3b92,0x4a38),(0x399e,0x733c)] 2 0x42e5 = ![(0xb7d,0x1047),(0x21b10,0x2d2a8),(0x3b92,0x42e5),(0x399e,0x733c)] by
      funext i; fin_cases i <;> rfl]
    exact wave0RLRRL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x21b10,0x2d2a8),(0x3b92,0x4a38),(0x399e,0x733c)] 2 0x42e5 = ![(0xb7d,0x1047),(0x21b10,0x2d2a8),(0x42e5,0x4a38),(0x399e,0x733c)] by
      funext i; fin_cases i <;> rfl]
    exact wave0RLRRR

theorem wave0RLR : Covers ![(0xb7d,0x1047),(0x21b10,0x2d2a8),(0x3b92,0x4a38),(0,0x733c)] := by
  refine Covers.join 3 0x399e ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x21b10,0x2d2a8),(0x3b92,0x4a38),(0,0x733c)] 3 0x399e = ![(0xb7d,0x1047),(0x21b10,0x2d2a8),(0x3b92,0x4a38),(0,0x399e)] by
      funext i; fin_cases i <;> rfl]
    exact wave0RLRL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x21b10,0x2d2a8),(0x3b92,0x4a38),(0,0x733c)] 3 0x399e = ![(0xb7d,0x1047),(0x21b10,0x2d2a8),(0x3b92,0x4a38),(0x399e,0x733c)] by
      funext i; fin_cases i <;> rfl]
    exact wave0RLRR

theorem wave0RL : Covers ![(0xb7d,0x1047),(0x21b10,0x2d2a8),(0x2cec,0x4a38),(0,0x733c)] := by
  refine Covers.join 2 0x3b92 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x21b10,0x2d2a8),(0x2cec,0x4a38),(0,0x733c)] 2 0x3b92 = ![(0xb7d,0x1047),(0x21b10,0x2d2a8),(0x2cec,0x3b92),(0,0x733c)] by
      funext i; fin_cases i <;> rfl]
    exact wave0RLL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x21b10,0x2d2a8),(0x2cec,0x4a38),(0,0x733c)] 2 0x3b92 = ![(0xb7d,0x1047),(0x21b10,0x2d2a8),(0x3b92,0x4a38),(0,0x733c)] by
      funext i; fin_cases i <;> rfl]
    exact wave0RLR


def wave0RRLLLPage0 : Entry := .page
  ⟨⟨0x12989,0,0x16fe,0x912,0,0x6462,0xbd8⟩,Move.read,
  (Bits.readTree 8 0x1c65186a000000186a0000000a8206190400000619040000037d4186a000000186a00000000062013d62500f00155cc5874000001033861a800000061a80000002990000005558186a000000186a0000000008600f424501380124f85d64000001c47061a800000061a800000025c00000049a00c350000000c3500000005af000000b44d186a000000186a0012eb00087007a125013a00927c5e96000001a4bc30d400000030d400536e10f0000001ced42d016000002d0160517e1254000001f3ee21dda0000021dda00e8000110009eb0a027800aae6b3ee0000020a741dd04000001dd040000015da00000217001cdb4000001cdb40000016fe00000221501b328000001b328000000011000802ca0278008646b832000002296019f6a0000019f6a00000198800000230f418b860000018b8600000001100073f6bb06000002380a177760000017776000001cb20000023e9e16334000001633400000001100067c2a0278006ddca0548007a12a098000927cbe9800000244b414ebe0000014ebe000001060000001252509d0b0000009d0b0000000089002dc658c70000009464845b600000045b6000000004480155cad298000004b4781d720000001d72000000320000000261380befe000000befe0000000112003d08a027c00493ebc3e0000013ce0041270000003b6b000000df3000000a34b0154500000011b78000006cc000000529740525000000048c80000035ac000002993e0144e0000001274000001f630000014ff700619000000026e00000000890001865013e00030d501f300061a502a8000c355035d00186a506e50030d450dec0061a85100400c3505)⟩


def wave0RRLLLPage1 : Entry := .page
  ⟨⟨0x123e6,0,0x172a,0x108d,0,0x5338,0x1308⟩,Move.read,
  (Bits.readTree 7 0x689461a800000061a80000002e0b186a000000186a0000000df5861a800000061a80000000018804f589403c005573172c0000004023186a000000186a0000000ef80000014bb461a800000061a80000000021803d091404e00493e164400000037880c350000000c3500000005ea0000008fa8186a000000186a0000000d36000001624030d400000030d4003d040010e00f424a02740124f8bfa00000033cb461a800000061a800d6182180000003ce68402a000000402a0000002420000003de3c45b500000045b5005c0400220013d61404f00155cd65f40000041aa837eb40000037eb4000002908000004354c34e640000034e64000002aa800000445503298400000329840000000220010059404f0010c8d6c7c0000045468304600000030460000002e9000000462942defc000002defc000000022000e7ed70e40000046fcc2b958000002b95800000338c0000047c10293640000029364000000022000cf85404f000dbb940a9000f425413000124f976340000048d28256000000025600000003db0000004a0fc2071c000002071c000000022000aae56340000002616e0c018000000c018000000011200493ebaca000001350c046b500000046b50000008d58000004ef700e79c000000d3fc000000022800493d62a100000145520270f00000020f40000008860000005270804c5c000000438c0000025960000014fe700a86000000043d000000008a00030d5014000061a501f6000c355036100186a5057e0030d450c850061a850e9e00c3505)⟩

def wave0RRLLLList : ℕ → Entry :=
  Bits.lookupD (wave0RRLLLPage1)
    [wave0RRLLLPage0]

def wave0RRLLLTree : Tree 4 :=
  (Bits.readTree 1 0x20000100900b4)

theorem wave0RRLLL : Covers ![(0xb7d,0x1047),(0x21b10,0x2d2a8),(0x2cec,0x343f),(0x733c,0xacda)] :=
  cover wave0RRLLLList wave0RRLLLTree _ (by decide +kernel)


def wave0RRLLRPage0 : Entry := .page
  ⟨⟨0x12317,0,0x113a,0x4319,0,0x1df3,0x1874⟩,Move.read,
  (Bits.readTree 5 0x544861a800000061a80000002130000000fe9c61a7c0000061a7c00000256a0000009c2430d400000030d40000000011201e848a027a0249f0b6d500000074d3186a000000186a0000000e138000004de30c350000000c350000000458a0000018b1c2f29e000002f29e027460011400f424a027e0124f8b4e30000007d5f0829600000082960000006cd000000237b4185cc00000185cc000000011400927cb42e4000004c5041b1e4000001b1e4000002a500000009f6901a1d0000001a1d000000555500000153f102a1d0000001558000000008b000c355014200186a501f90030d4503650061a85058500c3505)⟩


def wave0RRLLRPage1 : Entry := .page
  ⟨⟨0x124d6,0,0xe93,0x1e4c,0,0x3ee2,0x12c0⟩,Move.read,
  (Bits.readTree 6 0x8c630d400000030d400000012fd0c350000000c350000000003100aae62f390000003c9b186a000000186a00000008af000000523c186a000000186a0000000008800f4245013b0124f85add000000708f186a000000186a0000000e8e00000098ea186a000000186a00000008808000005eb90c350000000c3500108b80044803d092809e80493e2d4480000037efc61a800000061a800e5c02f30000001fa402096600000209660001a0011200aae6bb4a000001156b0d4e3000000d4e3000000829c0000048b082c134000002c134000000022800f425404fc0124f968ec0000012c05088510000008851000000cf94000004cd20177080000017708000000022800927d730c00000140ad034900000003490000000cea000000522ec08f2400000079bc0000038f70000015410015d5000000085e000000008a00061a50140000c35501f600186a503620030d4506370061a85085400c3505)⟩


def wave0RRLLRPage2 : Entry := .page
  ⟨⟨0x1253d,0,0x12dd,0x3f71,0,0x24eb,0x1633⟩,Move.read,
  (Bits.readTree 5 0x30d430d400000030d4000000162c0000007c7e30d400000030d400000016f40616940000061694000000018c03d0914045c0493e16fa2000000f28030d400000030d40000001c200000009fe0186a000000186a00039f09498000003211c61a800000061a8009d280022801e849404fc0249f16ddf000000eee915c030000015c0302ae00cf7c000003fe4044fbc0000044fbc00000002280155cd7c7b00000115b50ce63000000ce6300000090940000024306151ac00000151ac0000000116007a12a028200927cb4e54000004dec419cec0000019cec000002a41800000a25d0185800000018580000005551000001587d0297100000014f8000000008b000c355014200186a501f90030d4504d20061a8506f200c3505)⟩

def wave0RRLLRPage3 : Entry := .void
def wave0RRLLRList : ℕ → Entry :=
  Bits.lookupD (wave0RRLLRPage3)
    [wave0RRLLRPage0,
     wave0RRLLRPage1,
     wave0RRLLRPage2]

def wave0RRLLRTree : Tree 4 :=
  (Bits.readTree 3 0x30820000a006fd060001000de21006400900b4)

theorem wave0RRLLR : Covers ![(0xb7d,0x1047),(0x21b10,0x2d2a8),(0x343f,0x3b92),(0x733c,0xacda)] :=
  cover wave0RRLLRList wave0RRLLRTree _ (by decide +kernel)

theorem wave0RRLL : Covers ![(0xb7d,0x1047),(0x21b10,0x2d2a8),(0x2cec,0x3b92),(0x733c,0xacda)] := by
  refine Covers.join 2 0x343f ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x21b10,0x2d2a8),(0x2cec,0x3b92),(0x733c,0xacda)] 2 0x343f = ![(0xb7d,0x1047),(0x21b10,0x2d2a8),(0x2cec,0x343f),(0x733c,0xacda)] by
      funext i; fin_cases i <;> rfl]
    exact wave0RRLLL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x21b10,0x2d2a8),(0x2cec,0x3b92),(0x733c,0xacda)] 2 0x343f = ![(0xb7d,0x1047),(0x21b10,0x2d2a8),(0x343f,0x3b92),(0x733c,0xacda)] by
      funext i; fin_cases i <;> rfl]
    exact wave0RRLLR

def wave0RRLRPage0 : Entry := .void
def wave0RRLRList : ℕ → Entry := fun _ => wave0RRLRPage0

def wave0RRLRTree : Tree 4 :=
  (.leaf 0)

theorem wave0RRLR : Covers ![(0xb7d,0x1047),(0x21b10,0x2d2a8),(0x2cec,0x3b92),(0xacda,0xe678)] :=
  cover wave0RRLRList wave0RRLRTree _ (by decide +kernel)

theorem wave0RRL : Covers ![(0xb7d,0x1047),(0x21b10,0x2d2a8),(0x2cec,0x3b92),(0x733c,0xe678)] := by
  refine Covers.join 3 0xacda ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x21b10,0x2d2a8),(0x2cec,0x3b92),(0x733c,0xe678)] 3 0xacda = ![(0xb7d,0x1047),(0x21b10,0x2d2a8),(0x2cec,0x3b92),(0x733c,0xacda)] by
      funext i; fin_cases i <;> rfl]
    exact wave0RRLL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x21b10,0x2d2a8),(0x2cec,0x3b92),(0x733c,0xe678)] 3 0xacda = ![(0xb7d,0x1047),(0x21b10,0x2d2a8),(0x2cec,0x3b92),(0xacda,0xe678)] by
      funext i; fin_cases i <;> rfl]
    exact wave0RRLR

def wave0RRRPage0 : Entry := .void
def wave0RRRList : ℕ → Entry := fun _ => wave0RRRPage0

def wave0RRRTree : Tree 4 :=
  (.leaf 0)

theorem wave0RRR : Covers ![(0xb7d,0x1047),(0x21b10,0x2d2a8),(0x3b92,0x4a38),(0x733c,0xe678)] :=
  cover wave0RRRList wave0RRRTree _ (by decide +kernel)

theorem wave0RR : Covers ![(0xb7d,0x1047),(0x21b10,0x2d2a8),(0x2cec,0x4a38),(0x733c,0xe678)] := by
  refine Covers.join 2 0x3b92 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x21b10,0x2d2a8),(0x2cec,0x4a38),(0x733c,0xe678)] 2 0x3b92 = ![(0xb7d,0x1047),(0x21b10,0x2d2a8),(0x2cec,0x3b92),(0x733c,0xe678)] by
      funext i; fin_cases i <;> rfl]
    exact wave0RRL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x21b10,0x2d2a8),(0x2cec,0x4a38),(0x733c,0xe678)] 2 0x3b92 = ![(0xb7d,0x1047),(0x21b10,0x2d2a8),(0x3b92,0x4a38),(0x733c,0xe678)] by
      funext i; fin_cases i <;> rfl]
    exact wave0RRR

theorem wave0R : Covers ![(0xb7d,0x1047),(0x21b10,0x2d2a8),(0x2cec,0x4a38),(0,0xe678)] := by
  refine Covers.join 3 0x733c ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x21b10,0x2d2a8),(0x2cec,0x4a38),(0,0xe678)] 3 0x733c = ![(0xb7d,0x1047),(0x21b10,0x2d2a8),(0x2cec,0x4a38),(0,0x733c)] by
      funext i; fin_cases i <;> rfl]
    exact wave0RL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x21b10,0x2d2a8),(0x2cec,0x4a38),(0,0xe678)] 3 0x733c = ![(0xb7d,0x1047),(0x21b10,0x2d2a8),(0x2cec,0x4a38),(0x733c,0xe678)] by
      funext i; fin_cases i <;> rfl]
    exact wave0RR

theorem wave0 : Covers ![(0xb7d,0x1047),(0x21b10,0x2d2a8),(0xfa0,0x4a38),(0,0xe678)] := by
  refine Covers.join 2 0x2cec ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x21b10,0x2d2a8),(0xfa0,0x4a38),(0,0xe678)] 2 0x2cec = ![(0xb7d,0x1047),(0x21b10,0x2d2a8),(0xfa0,0x2cec),(0,0xe678)] by
      funext i; fin_cases i <;> rfl]
    exact wave0L
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x21b10,0x2d2a8),(0xfa0,0x4a38),(0,0xe678)] 2 0x2cec = ![(0xb7d,0x1047),(0x21b10,0x2d2a8),(0x2cec,0x4a38),(0,0xe678)] by
      funext i; fin_cases i <;> rfl]
    exact wave0R



def wave1LPage0 : Entry := .page
  ⟨⟨0x145c0,0,0x1bfa,1,0x1922,0x20eb,0xacf⟩,Move.read,
  (Bits.readTree 5 0x32c030d3e26cd830d3e00000148b8c350000000c350000000003100927c2f370161be186a0161be00acd0b1581051103ecb105110000a0bfdc0e281000000e28101ae90006400493e5e35f0a0a0000000a0a000c2108000007cfb036068001c03606000000003e80124fac000000438ac1110c000001110c000003c0000012a14043f600000019a20000000082000c355012f00186a502680030d4503880061a85041700c3505)⟩


def wave1LPage1 : Entry := .page
  ⟨⟨0x11cd6,0xb02,0x1b87,0,0x140b,0x5a8d,0xd1a⟩,Move.read,
  (Bits.readTree 6 0xfb1186a000000186a0000000eda019a30c350000000c350000000003a80927c2d5870247ac5319c21d685319c00000385c40c351143c158000003c1580000030c35007844864448000006444800950003f80249f2d186a010bad0a198000000a198000000c35008dcd83def0000003def000000003c80124fac619fc4a86c15b940000815b940000030d4026e1806040000000604000000186a014617016550000000c82000000007900061a5011e000c35501c700186a503170030d45046e0061a85051300c3505)⟩


def wave1LPage2 : Entry := .page
  ⟨⟨0xcca3,0x20c1,0xc37,0,0x1103,0x6b8c,0x11e4⟩,Move.read,
  (Bits.readTree 6 0x28b6e19b1428b6e0000016a8703c050f7bc000000f75400000000790124f85ea2c11c5624fd20000024fd209c401e2ebd419d941506c000441506c000041d830b8e200b40e078000200e078009081a461a80476a00ec68000000ec68000003a30d402507c03fe60000003fe600000186a01314d010e600000009e7000000007900061a50126000c35501d500186a502850030d4503310061a8503d400c3505)⟩


def wave1LPage3 : Entry := .page
  ⟨⟨0x13f72,0,0x12fb,3,0x2698,0x655a,0xd19⟩,Move.read,
  (Bits.readTree 7 0x112f0c350000000c3500000004d21186a000000186a000000000630124f8580000025a405b5ac5fcc05b5ac0000026000000b37517b430000017b4302f1f0ee990ef8e000000ef8e018540006400493e587a9852d500000052d500194847e5c1ea10000001ea10000000019400927d70000012a7c05f480000805f48000000992a0220000000022000000000032800927ace84c0a008000000a0080000027e1e025600000002560000001450100f550000000788000000006500030d500f600061a50187000c35502c200186a503e40030d4505220061a8505cc00c3505)⟩


def wave1LPage4 : Entry := .page
  ⟨⟨0x15749,0x1a08,4,3,0x8c09,0x74c1,0x11bc⟩,Move.read,
  (Bits.readTree 6 0x30d400228430d400000030d40000001cf186a00394b186a000000186a000000000850124f85840b00f09aa2186a000000186a0000000811f0734809c6a8000009c6a817f987d0c350083dd856df00000056df01189861a8048fac14ee40000014ee40000030d40255bc0572c000000572c00000186a0132d901fd80000001127000000007900061a5011e000c35501c300186a502730030d4503180061a8503c800c3505)⟩

def wave1LList : ℕ → Entry :=
  Bits.lookupD (wave1LPage4)
    [wave1LPage0,
     wave1LPage1,
     wave1LPage2,
     wave1LPage3]

def wave1LTree : Tree 4 :=
  (Bits.readTree 3 0x103000060476c62820000a08ed8c4006e00733c80001001af43)

theorem wave1L : Covers ![(0xb7d,0x1047),(0x2d2a8,0x61ae4),(0xfa0,0x2648),(0,0x733c)] :=
  cover wave1LList wave1LTree _ (by decide +kernel)


def wave1RLPage0 : Entry := .page
  ⟨⟨0x14559,0,0xa48,0,0x233a,0x51f3,0xc57⟩,Move.read,
  (Bits.readTree 8 0xa768c34b800000c34b80000070000002fd6186a000000186a0000000007f0124f85e3f02cc9a30d402cc9a0184018000002a0b052bc861a8052bc80dcf828000005d8a8a4470c3500a4470297b0627686aef8000006aef80cfb00032001e84a808780249f2e98205e858000005e8580cbe0725c846c100000046c10021c0003200155caf76c83ac98000003ac98000007bba030ff00000030ff0000000032000f422807a00124fac00e8135340000013534000002130607cb0000000732200000000ca00249eb0ea0031740000002c6d00000089b68185300000012900000000032800493ac6188064e80000004c94000002363a01e3e00000014d40000011d7d0000200000000000000000065000186500f600030d5018700061a502a9000c35503cb00186a5060b0030d4507f10061a85088000c3505)⟩

def wave1RLList : ℕ → Entry := fun _ => wave1RLPage0

def wave1RLTree : Tree 4 :=
  (.leaf 0)

theorem wave1RL : Covers ![(0xb7d,0x1047),(0x2d2a8,0x61ae4),(0xfa0,0x1af4),(0x733c,0xe678)] :=
  cover wave1RLList wave1RLTree _ (by decide +kernel)


def wave1RRPage0 : Entry := .page
  ⟨⟨0x13fa1,0,0x25ed,0,0xdf8,0x7782,0xcaf⟩,Move.read,
  (Bits.readTree 5 0x8d4861a800000061a800000021270c350000000c350000000003180927c2c63f8b48a8c3500b48a807c8048000005dbb8934d000000934d00bc406fd2874c480000074c48129c8003200249f2ff1a05377800000537780ae80441e01a9b4000001a9b4000000019400927d63e5a07d4e0000007d4e0000013367041730000001ae50000000065000c35500f600186a502170030d4503530061a8503e300c3505)⟩


def wave1RRPage1 : Entry := .page
  ⟨⟨0x138bf,0,0x1370,3,0x2046,0x8a6c,0xebe⟩,Move.read,
  (Bits.readTree 7 0xa23061a800000061a80000003000000027cc0c350000000c350000000004180927c2cb0000009bc716df2186a016df2000bf0a7000000cf4812ad40000012ad4010f20a6000001f0a81e676000001e676048100010600927cb98000008d9484cac8000004cac8000007500000122a20848100000084810005608200000257880d3d4000000d3d40000000106003d08a026400493eba800000991482a530000002a5300000070000004e2180f538000000f538000000020400493d6801a0573e0000004d64000001a000002828a0235a000000235a0000014700010f200000007e2000000006500030d5011100061a501a2000c35502fd00186a505090030d4506680061a85071700c3505)⟩


def wave1RRPage2 : Entry := .page
  ⟨⟨0x15533,0xf2c,19,14,0x86b6,0xacf7,0x12a1⟩,Move.read,
  (Bits.readTree 6 0x30d400300230d400000030d40000001220c35001fb50c350000000c350000000004300927c2f9040d1850260c350000000c350000000680d49d0efc4130480000013048022a709a8c35008a690586e000000586e01790870861a804ae801472800000147280000030d402708205192000000519200000186a013f54020c300000011c9000000007900061a5011e000c35501cf00186a502800030d45032f0061a8503df00c3505)⟩


def wave1RRPage3 : Entry := .page
  ⟨⟨0x13f9e,0,0x1999,0,0x1aa4,0x7864,0xd54⟩,Move.read,
  (Bits.readTree 6 0x10a98c350000000c35000000064000001139c61a800000061a8000000002040493e17000000226945b03861a805b0380366033000000b920121900000012190015350c00000379ac3b4cc000003b4cc0a9a0001f80124f97ea982eb58000002eb580b1ec219c40e618000000e61800000113a205f790000005f790000000065001e84500f600249f58d28825680000002568000000486540e4e8000000d928000000019400493d654ae06f560000004db60000013144028070000000f27000000006500061a500f6000c355021800186a503ca0030d4505220061a8505ce00c3505)⟩


def wave1RRPage4 : Entry := .page
  ⟨⟨0x12e55,0,0x1e9f,0x557,0xf1a,0xaed6,0x12e7⟩,Move.read,
  (Bits.readTree 7 0x15f58c350000000c350000000594000001326861a800000061a8000000002140493e1744000000e8102f2f60009e2f2f00000010f8000004c150c0880c3500c08800f578004300493e2d600000017bc230d400000030d400a3a817e8000006f6a8c350000000c35003a7a0622000001eb182d0d4000002d0d40f1d2170800000832f0706880000070688197700043001b772809c001e84a80f500249f2e080000021d9618dbc0000018dbc053c41838000008a218563f800000563f80e8a000430016e32e1c0000023454106320000010632002f819c0000008e6c83cba0000003cba00000000430013d62809c00155cae9400000242380d930000000d930000001e480000092fb82d7b0000002d7b0000000043000f422809c00124fac880000012ab2048190000004819000000b0a00000265c808c4a0000007526000000010e00249ebf70000004e3680ee0c000000a7c80000021f20000026fd4032320000002688000001f9f0000013c340116e000000050e000000008900030d5013e00061a501f1000c355035700186a507830030d450a4b0061a850bae00c3505)⟩


def wave1RRPage5 : Entry := .page
  ⟨⟨0x13b57,204,523,0x15a9,0x591b,0xe18e,0x1faf⟩,Move.read,
  (Bits.readTree 5 0xc35001e018c1a5800000c1a580000061a802967c5477c000005477c0000021f0000003c98c42c4c0000042c4c094b02ab061a80493cc29d3c0000029d3c11360230030d4025aae0b84a000000b84a00be017a5186a014da3031090000001b800000000089000c355013e00186a501f20030d4502a60061a85034b00c3505)⟩

def wave1RRList : ℕ → Entry :=
  Bits.lookupD (wave1RRPage5)
    [wave1RRPage0,
     wave1RRPage1,
     wave1RRPage2,
     wave1RRPage3,
     wave1RRPage4]

def wave1RRTree : Tree 4 :=
  (Bits.readTree 3 0xa1030000600209e300390476c62820000100209e300320476c62006400acda4)

theorem wave1RR : Covers ![(0xb7d,0x1047),(0x2d2a8,0x61ae4),(0x1af4,0x2648),(0x733c,0xe678)] :=
  cover wave1RRList wave1RRTree _ (by decide +kernel)

theorem wave1R : Covers ![(0xb7d,0x1047),(0x2d2a8,0x61ae4),(0xfa0,0x2648),(0x733c,0xe678)] := by
  refine Covers.join 2 0x1af4 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x2d2a8,0x61ae4),(0xfa0,0x2648),(0x733c,0xe678)] 2 0x1af4 = ![(0xb7d,0x1047),(0x2d2a8,0x61ae4),(0xfa0,0x1af4),(0x733c,0xe678)] by
      funext i; fin_cases i <;> rfl]
    exact wave1RL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x2d2a8,0x61ae4),(0xfa0,0x2648),(0x733c,0xe678)] 2 0x1af4 = ![(0xb7d,0x1047),(0x2d2a8,0x61ae4),(0x1af4,0x2648),(0x733c,0xe678)] by
      funext i; fin_cases i <;> rfl]
    exact wave1RR

theorem wave1 : Covers ![(0xb7d,0x1047),(0x2d2a8,0x61ae4),(0xfa0,0x2648),(0,0xe678)] := by
  refine Covers.join 3 0x733c ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x2d2a8,0x61ae4),(0xfa0,0x2648),(0,0xe678)] 3 0x733c = ![(0xb7d,0x1047),(0x2d2a8,0x61ae4),(0xfa0,0x2648),(0,0x733c)] by
      funext i; fin_cases i <;> rfl]
    exact wave1L
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x2d2a8,0x61ae4),(0xfa0,0x2648),(0,0xe678)] 3 0x733c = ![(0xb7d,0x1047),(0x2d2a8,0x61ae4),(0xfa0,0x2648),(0x733c,0xe678)] by
      funext i; fin_cases i <;> rfl]
    exact wave1R

end Bay.Ridge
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

namespace Gale
open Strong Soft Arcs Track Infer
variable {c b z n A Q T u γ ν β k e P J E H R t₀ K B N L : ℝ}

def Shift (G : Web V) (X : Finset V) (w l g : V → ℝ) (δ t₀ K : ℝ) : Prop :=
  ∀ v, Nonneg X v →
    sq G X v + 2*t₀*(∑ i ∈ X, v i * g i) ≤
      (1-δ)*normCost X w v + δ*(∑ i ∈ X,l i*v i)^2 + t₀^2*K

lemma Shift.subset (h : Shift G X w l g δ t₀ K) (sub : Y ⊆ X) : Shift G Y w l g δ t₀ K := by
  intro v nv
  let u := fun i => if i ∈ Y then v i else 0
  have p := h u fun i _hi => by unfold u; split; exact nv _ ‹_›; exact le_rfl
  have a : sq G X u = sq G Y v := by
    have k (i : V) : ∑ j ∈ Y, u i * v j * G.hit i j = ∑ j ∈ X, u i * u j * G.hit i j := by
      rw [← sum_sdiff sub (f:=fun j => u i * u j * G.hit i j)]
      rw [sum_eq_zero (s:=X\Y) (fun j hj => by simp [u,(mem_sdiff.mp hj).2]),zero_add]
      exact sum_congr rfl fun j hj => by simp [u,hj]
    rw [sq,rect,sq,rect]
    simp_rw [← k]
    rw [← sum_sdiff sub (f:=fun i => ∑ j ∈ Y, u i * v j * G.hit i j)]
    rw [sum_eq_zero (s:=X\Y) (fun i hi => by simp [u,(mem_sdiff.mp hi).2]),zero_add]
    exact sum_congr rfl fun i hi => by simp [u,hi]
  have b : normCost X w u = normCost Y w v := by
    rw [normCost,← sum_sdiff sub]
    rw [sum_eq_zero (s:=X\Y) (fun i hi => by simp [u,(mem_sdiff.mp hi).2]),zero_add]
    exact sum_congr rfl fun i hi => by simp [u,hi]
  have e : (∑ i ∈ X, l i * u i) = ∑ i ∈ Y, l i * v i := by
    rw [← sum_sdiff sub]
    rw [sum_eq_zero (s:=X\Y) (fun i hi => by simp [u,(mem_sdiff.mp hi).2]),zero_add]
    exact sum_congr rfl fun i hi => by simp [u,hi]
  have f : (∑ i ∈ X, u i * g i) = ∑ i ∈ Y, v i * g i := by
    rw [← sum_sdiff sub]
    rw [sum_eq_zero (s:=X\Y) (fun i hi => by simp [u,(mem_sdiff.mp hi).2]),zero_add]
    exact sum_congr rfl fun i hi => by simp [u,hi]
  rwa [a,b,e,f] at p


lemma Shift.copy (h : Shift G X w l g δ t₀ K) (d : Cut X t) (pw : Positive X w) (ud : δ ≤ 1) :
    Shift (double G) (copies X t) (divide w t) (l ∘ orig) (g ∘ orig) δ t₀ K := by
  intro v nv
  have eq : (∑ i ∈ copies X t,v i * (g ∘ orig) i) = ∑ i ∈ X,combine t v i * g i := by
    rw [sum_fold]
    exact sum_congr rfl fun i _ => fold_mul _ _ _ _
  rw [fold_len,fold_sq,eq]
  exact (h _ (combine_nn nv)).trans (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (d.copy_norm pw v) (sub_nonneg.mpr ud)) le_rfl) le_rfl)

lemma global_shift (sys : WeightSys G X w l δ a)
    (b : 0 ≤ t₀) (ld : δ*(n+T) ≤ L) (wt : ∑ i ∈ X,w i = n)
    (len : lengthCost X w l = T) (k : (1-δ)*n+δ*(n+T)^2-sq G X w ≤ K) :
    Shift G X w l (fun i => load G X w i-(1-δ)-L*l i) δ t₀ K := by
  intro v nv
  let p := fun i => t₀*w i
  have h := sys.pal (v+p) (fun i hi => add_nonneg (nv i hi) (mul_nonneg b (sys.pos.nn i hi)))
  have q : sq G X p = t₀^2 * sq G X w := by
    unfold sq rect p
    simp only [mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have e : rect G X X v p = t₀ * ∑ i ∈ X,v i * load G X w i := by
    rw [← rect_load]
    unfold rect p
    simp only [mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have f : normCost X w (v+p) =
      normCost X w v+2*t₀*(∑ i ∈ X,v i)+t₀^2*n := by
    rw [← wt]
    unfold normCost p
    simp only [Pi.add_apply,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    have := sys.pos i hi
    field_simp
    ring
  have u : (∑ i ∈ X,l i*(v+p) i) = (∑ i ∈ X,l i*v i) + t₀*(n+T) := by
    rw [← len,← wt,lengthCost,← sum_add_distrib,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun i _ => by simp only [p,Pi.add_apply]; ring
  have r : (∑ i ∈ X,v i * (load G X w i-(1-δ)-L*l i)) =
      (∑ i ∈ X,v i * load G X w i) - (1-δ)*(∑ i ∈ X,v i) - L*(∑ i ∈ X,l i*v i) := by
    simp only [mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [sq_add,q,e,f,u] at h
  rw [r]
  have l₀ : 0 ≤ ∑ i ∈ X,l i*v i :=
    sum_nonneg fun i hi => mul_nonneg (zero_le_one.trans (sys.len _ hi)) (nv i hi)
  linarith only [h,mul_le_mul_of_nonneg_left k (sq_nonneg t₀),
    mul_le_mul_of_nonneg_right ld (mul_nonneg b l₀)]


open Strong.Sample
variable {Λ : ℝ}

lemma square {h s : V → ℝ} (m : Sample G Y C w l h c k T)
    (p : Shift G Y w l g δ t₀ K) (pd : 0 ≤ δ)
    (ret : 2*(∑ i ∈ Y\C, weighted w h i*s i) - Q ≤ sq G (Y\C) (weighted w h)) :
    (∑ i ∈ Y\C, w i * (sqFee δ c k T (lengthCost C w l)
      (holes G C w i) (l i-1) (h i) (s i) + 2*t₀*h i*g i)) ≤
      (1-δ)*c*(1-c) + δ*(2*c+T)*lengthCost C w l + Q +
        (t₀^2*K-2*t₀*(∑ i ∈ C,w i*g i)) := by
  have t := p _ m.pn
  have a₀ : (∑ i ∈ Y,probe C w h i*g i) =
      (∑ i ∈ Y\C,weighted w h i*g i) + ∑ i ∈ C,w i*g i := by
    rw [← sum_sdiff m.sub]
    exact congrArg₂ (·+·) (sum_congr rfl fun i hi => by rw [outside _ hi])
      (sum_congr rfl fun i hi => by rw [inside _ hi])
  rw [m.weight,m.form,m.norm,a₀] at t
  obtain ⟨a,b,e,j,d⟩ := m.bounds
  have r := charge (c:=c) a b e j
  apply le_trans (b := 2*((1-δ)*c-δ*lengthCost C w l)*(∑ i ∈ Y\C, weighted w h i) -
    2*fee G Y C w h + 2*(∑ i ∈ Y\C, weighted w h i*s i) -
    (1-δ+δ*k)*(∑ i ∈ Y\C, w i*(h i)^2) -
    δ*(2*(c+k)+T)*extra (Y\C) w l h + 2*t₀*(∑ i ∈ Y\C,weighted w h i*g i))
  · unfold fee extra
    simp only [mul_sum,← sum_sub_distrib,← sum_add_distrib]
    exact le_of_eq (sum_congr rfl fun i _ => by unfold sqFee weighted; ring)
  · linarith only [t,ret,mul_le_mul_of_nonneg_left r pd,mul_le_mul_of_nonneg_left d pd]


open Boost (Grant reward box_bound)
variable {h u : V → ℝ} {j₀ : ℕ} {E₀ ρ : ℝ}

def field (G : Web V) (X : Finset V) (w l : V → ℝ) (z δ Λ : ℝ) :=
  fun i => z+δ-Λ + surplus G X w z i - Λ*(l i-1)

lemma shift (sys : WeightSys G X w l δ a)
    (b : 0 ≤ t₀) (ld : δ*(n+T) ≤ Λ) (wt : ∑ i ∈ X,w i = n)
    (len : lengthCost X w l = T) (k : (1-δ)*n+δ*(n+T)^2-sq G X w ≤ K) :
    Shift G X w l (field G X w l z δ Λ) δ t₀ K := by
  have e : field G X w l z δ Λ = fun i => load G X w i-(1-δ)-Λ*l i := by
    funext i
    unfold field surplus
    ring
  rw [e]
  exact global_shift sys b ld wt len k

lemma sq_bound (m : Survey G X Y w l t δ c k b T) (cap : Cap G X j₀) (nn : (j₀:ℝ) ≤ n)
    (a : Nonneg (tail Y t) h) (d : ∀ i ∈ tail Y t, h i ≤ 1)
    (y : Grant G X Y w t u c b z ρ A) (len : lengthCost (part Y t) (main w t) l = E₀)
    (gap : (∑ i ∈ part Y t,main w t i * surplus G X w z i) = J)
    (s : Shift G X w l (field G X w l z δ Λ) δ t₀ K) :
    (∑ i ∈ tail Y t, rem w t i * (Sample.sqFee δ c k T E₀
      (holes G (part Y t) (main w t) i) (l i-1) (h i) (u i) +
      2*t₀*h i*field G X w l z δ Λ i)) ≤
      (1-δ)*c*(1-c)+δ*(2*c+T)*E₀+(ρ*c+A*n)+
        (t₀^2*K-2*t₀*((z+δ-Λ)*c+J-Λ*E₀)) := by
  have j := m.sample a d
  have x := square j ((s.subset m.sub).copy m.cut (m.pos.mono m.sub) m.hi)
    m.lo ((reward m cap nn y).quad j.wn)
  have eq : (∑ i ∈ Soft.front Y t,divide w t i * (field G X w l z δ Λ ∘ orig) i) =
      (z+δ-Λ)*c+J-Λ*E₀ := by
    rw [front_sum,← m.mass,← gap,← len,lengthCost,mul_sum,mul_sum,← sum_add_distrib,
      ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [divide,Sum.elim_inl,Function.comp_apply,orig,id_eq,field]
    ring
  rw [front_cost,len,back_sum,eq] at x
  simp only [front_holes] at x
  exact x

def capCost (t₀ Λ K A B₀ n : ℝ) (a : Rates) (δ z _γ c k T E P B J F H : ℝ) :=
    a.S*((1-δ)*c*(1-c)+δ*(2*c+T)*E+(a.Q*c+A*n)+
      (t₀^2*K-2*t₀*((z+δ-Λ)*c+J-Λ*E))) +
    a.B*(2*(1-δ)*(1-c)+(2*(c-(1-δ))+T)*E+(a.O*c+B₀*n)) +
    a.L*(T-E)+a.H*(H-J)+a.Y*(2*(z-0.24999*k-P-B))-a.V*F

def tariff (t₀ Λ ν β z : ℝ) (a : Rates) (δ γ c k T E u h f x y s t : ℝ) :=
    a.S*(sqFee δ c k T E f u x s+2*t₀*x*(z+δ-Λ+h-Λ*u)) + a.B*boxFee δ c k T E f u y t +
    a.L*u+a.H*h+a.Y*(γ*u+ν*h+β*max 0 (f-z))-a.V*Infer.Plan.exact0 f

def Suffices (t₀ Λ K A B₀ n : ℝ) (a : Rates) (δ z γ ν β c k e T E P B J F H R : ℝ) : Prop :=
  a.Good ∧ 0 ≤ A ∧ 0 ≤ B₀ ∧ ∀ u h f r, Point δ z γ ν β c k e P B F J u h f r →
    ∃ x y s t : ℝ, 0 ≤ x ∧ x ≤ 1 ∧ 0 ≤ y ∧ y ≤ 1 ∧
      s^2 ≤ a.Q * max 0 (c-z+e-f-h) + A ∧
      t^2 ≤ a.O * max 0 (c-z+e-f-h) + B₀ ∧
      k*(r-tariff t₀ Λ ν β z a δ γ c k T E u h f x y s t) + capCost t₀ Λ K A B₀ n a δ z γ c k T E P B J F H ≤
        R + (k-z)+P+B

section
variable {B₀ : ℝ} (m : Plan G X Y w l t g δ z γ ν β c k e T E P J H D)
include m

def job (t₀ Λ ν β : ℝ) (G : Web V) (X Y : Finset V) (w l t : V → ℝ)
    (δ z γ c k T E : ℝ) (a : Rates) (x y p q : V → ℝ) (i : V) :=
  tariff t₀ Λ ν β z a δ γ c k T E (l i-1) (surplus G X w z i) (Track.front G Y w t i) (x i) (y i) (p i) (q i)

lemma sum_rate (s : Shift G X w l (field G X w l z δ Λ) δ t₀ K)
    (cap : Cap G X j₀) (nn : (j₀:ℝ) ≤ n) {a : Rates} {x y p q : V → ℝ} (good : a.Good)
    (nk : Nonneg (tail Y t) x) (u : ∀ i ∈ tail Y t, x i ≤ 1)
    (n' : Nonneg (tail Y t) y) (u' : ∀ i ∈ tail Y t, y i ≤ 1)
    (p' : Grant G X Y w t p c (1+e) z a.Q A) (q' : Grant G X Y w t q c (1+e) z a.O B₀) :
    (∑ i ∈ tail Y t,rem w t i * job t₀ Λ ν β G X Y w l t δ z γ c k T E a x y p q i) ≤
      capCost t₀ Λ K A B₀ n a δ z γ c k T E P (γ*E+ν*J) J (variance Y w t) H := by
  obtain ⟨as',ab,_,_,al,ah,ay,av⟩ := good
  have v : variance Y w t ≤ ∑ i ∈ tail Y t,rem w t i * Infer.Plan.exact0 (Track.front G Y w t i) := by
    simpa using m.variance_dual 1
  unfold capCost
  apply le_trans _ (sub_le_sub (add_le_add (add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (sq_bound m.survey cap nn nk u p' m.len m.gap s) as')
    (mul_le_mul_of_nonneg_left (box_bound m.survey cap nn n' u' q' m.len) ab))
    (mul_le_mul_of_nonneg_left m.length al)) (mul_le_mul_of_nonneg_left m.degree ah))
    (mul_le_mul_of_nonneg_left (show (∑ i ∈ tail Y t,rem w t i * price G X Y w l z γ ν β t i) ≤
      2*(z-0.24999*k-P-(γ*E+ν*J)) by linarith only [m.cost]) ay))
    (mul_le_mul_of_nonneg_left v av))
  simp only [mul_sum,← sum_add_distrib,← sum_sub_distrib]
  exact le_of_eq (sum_congr rfl fun i _ => by
    unfold job tariff field
    rw [price,deep,front_eq m.book.cut]
    ring)

theorem apply_charge (s : Shift G X w l (field G X w l z δ Λ) δ t₀ K)
    (cp : Cap G X j₀) (nn : (j₀:ℝ) ≤ n) (pk : 0 < k) {a : Rates}
    (claim : Suffices t₀ Λ K A B₀ n a δ z γ ν β c k e T E P (γ*E+ν*J) J (variance Y w t) H R) :
    z ≤ D.total+D.margin Y w (price G X Y w l z γ ν β t)+R := by
  choose! x y p q nx ux ny uy u v done using
    fun i (hi : i ∈ tail Y t) => claim.2.2.2 _ _ _ _ (m.point hi)
  let cap := capCost t₀ Λ K A B₀ n a δ z γ c k T E P (γ*E+ν*J) J (variance Y w t) H
  let cost := job t₀ Λ ν β G X Y w l t δ z γ c k T E a x y p q
  have bp : Grant G X Y w t p c (1+e) z a.Q A := by
    refine ⟨claim.1.2.2.1,claim.2.1,fun i hi => ?_⟩
    simpa only [front_eq m.book.cut,add_sub_cancel_left] using u i hi
  have bq : Grant G X Y w t q c (1+e) z a.O B₀ := by
    refine ⟨claim.1.2.2.2.1,claim.2.2.1,fun i hi => ?_⟩
    simpa only [front_eq m.book.cut,add_sub_cancel_left] using v i hi
  have pc : (∑ i ∈ tail Y t,rem w t i * cost i) ≤ cap :=
    sum_rate m s cp nn claim.1 nx ux ny uy bp bq
  let L := price G X Y w l z γ ν β t
  have dg : (∑ i ∈ tail Y t,rem w t i * (k*(1-g i-L i-cost i)+cap)) ≤
      ∑ i ∈ tail Y t,rem w t i * (R+(k-z)+P+(γ*E+ν*J)) :=
    sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (done i hi) (m.wk.nn _ hi)
  have ll : (∑ i ∈ tail Y t,rem w t i * (g i+L i)) + P+(γ*E+ν*J) ≤ D.total+D.margin Y w L := m.last
  change z ≤ D.total+D.margin Y w L+R
  change (_ : ℝ) ≤ ∑ i ∈ tail Y t,rem w t i * _ at dg
  rw [← sum_mul,m.survey.other] at dg
  refine le_of_mul_le_mul_left ?_ pk
  linarith only [dg,mul_le_mul_of_nonneg_left pc pk.le,mul_le_mul_of_nonneg_left ll pk.le,
    show (∑ i ∈ tail Y t,rem w t i * (k*(1-g i-L i-cost i)+cap)) =
       k*k - k*(∑ i ∈ tail Y t,rem w t i * (g i+L i)) -
       k*(∑ i ∈ tail Y t,rem w t i * cost i) + k*cap by
      conv_rhs => lhs; lhs; lhs; rhs; rw [← m.survey.other]
      conv_rhs => rhs; lhs; rw [← m.survey.other]
      rw [mul_sum,mul_sum,mul_sum,sum_mul,← sum_sub_distrib,← sum_sub_distrib,
        ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring]


end

open Bay (den hit al total share overall amount charge pick pick_fits extraPay Stage between Mix balance menu)

variable {δ γ ν z c k e T E P F J H n h f r U B u d a w x y j p t o : ℝ}
variable {s b m M Y v i L R H₀ : ℝ}

def quote (t₀ Λ K δ z k e T γ R H₀ L s b m M Y w v j : ℝ) :=
  let c := 1+z-k
  L+(k-z)*(1-(1-δ)*(s*c+b))-(2*Y+j)*(z-0.24999*k) -
    overall s b*(extraPay (w*z) v (1-k+e)*c + w^2*z*R) - m*γ*T - M*H₀ + s*t₀*(2*(z+δ-Λ)*c-t₀*K)

def test (t₀ Λ δ z k e s b w v x y i f : ℝ) :=
  let c := 1+z-k
  k*(s*x*(2*((1-δ)*c-f)-(1-δ+δ*k)*x)+b*y*(1-δ-k/2-f) +
    charge s b x y*(w*z+v*(1-k+e-f))) + i*f*(1-k-z+2*e-f) + 2*k*t₀*s*x*(z+δ-Λ)

def mark (t₀ Λ δ z k T γ s b m a x y : ℝ) :=
  let c := 1+z-k
  (a+m)*γ-s*δ*(2*c+T+2*k*x)-b*(c-(1-δ)+T/2+k*y)-2*s*t₀*Λ

def slope (t₀ Λ δ z T γ s b m Y x y : ℝ) :=
  (m+Y)*γ-s*x*δ*(2*(1+z)+T)-b*y*(z+δ+T/2)-2*t₀*s*x*Λ

def primary (t₀ Λ K δ z k e T γ R H₀ L s b m M Y w v j p o t x y i f E : ℝ) :=
  let a := 1+2*Y+j
  let W := den a t k f
  W*(quote t₀ Λ K δ z k e T γ R H₀ L s b m M Y w v j+test t₀ Λ δ z k e s b w v x y i f+
      mark t₀ Λ δ z k T γ s b m a x y*E) - (k*total p o a t k f + share p a k * γ * E)

def secondary (t₀ Λ δ z k T γ s b m Y j p o t x y f : ℝ) :=
  let a := 1+2*Y+j
  den a t k f*slope t₀ Λ δ z T γ s b m Y x y+al p o a t k f*γ

def third (t₀ z k ν s b M Y w v j p o t x y i f : ℝ) :=
  let a := 1+2*Y+j
  den a t k f*(k*(amount M s b w z + 2*t₀*s*x + ν*Y-charge s b x y*v)-i*f)+al p o a t k f*ν*k

def fourth (t₀ z k ν s b M Y w j p t i f : ℝ) :=
  let a := 1+2*Y+j
  den a t k f*(amount M s b w z + 2*t₀*s + ν*a-i)-share p a k * ν

structure Pass (t₀ Λ K δ z k e T γ ν R H₀ L s b m M Y w v j p o t x y i f : ℝ) : Prop where
  nj : 0 ≤ j
  np : 0 ≤ p
  pt : p ≤ t
  nt : 0 < t
  ut : t ≤ 1
  no : 0 ≤ o
  uo : o ≤ 1
  nx : 0 ≤ x
  ux : x ≤ 1
  ny : 0 ≤ y
  uy : y ≤ 1
  ni : 0 ≤ i
  first : 0 ≤ primary t₀ Λ K δ z k e T γ R H₀ L s b m M Y w v j p o t x y i f 0
  last : 0 ≤ primary t₀ Λ K δ z k e T γ R H₀ L s b m M Y w v j p o t x y i f T
  two : 0 ≤ secondary t₀ Λ δ z k T γ s b m Y j p o t x y f
  three : 0 ≤ third t₀ z k ν s b M Y w v j p o t x y i f
  four : 0 ≤ fourth t₀ z k ν s b M Y w j p t i f

structure Table (t₀ Λ K δ z k e T γ ν R H₀ L s b m M Y w v : ℝ) : Prop where
  ns : 0 ≤ s
  nb : 0 ≤ b
  nm : 0 ≤ m
  nM : 0 ≤ M
  nY : 0 ≤ Y
  nw : 0 ≤ w
  nv : 0 ≤ v
  get : ∀ f : ℝ, 0 ≤ f → f ≤ 1 → ∃ j p o t x y i,
    Pass t₀ Λ K δ z k e T γ ν R H₀ L s b m M Y w v j p o t x y i f

def award (t₀ Λ K δ z k e T γ ν R H₀ L s b m M Y w v x y f E P J h u : ℝ) :=
  (1+2*Y)*P +
  (quote t₀ Λ K δ z k e T γ R H₀ L s b m M Y w v 0 + test t₀ Λ δ z k e s b w v x y 0 f +
      mark t₀ Λ δ z k T γ s b m (1+2*Y) x y*E) +
    k*slope t₀ Λ δ z T γ s b m Y x y*u +
    k*(amount M s b w z + 2*t₀*s*x + ν*Y-charge s b x y*v)*h +
    (amount M s b w z + 2*t₀*s + ν*(1+2*Y))*J

lemma net {δ z k e T γ ν R H₀ L s b m M Y w v j x y i f E P J h u r : ℝ}
    (common : f*(1-k-z+2*e-f-h) ≤ J) (ni : 0 ≤ i) (nj : 0 ≤ j)
    (price : 0.24999*k+P+(γ*E+ν*J) ≤ z)
    (cost :
    k*r ≤ (1+2*Y+j)*P+
      (quote t₀ Λ K δ z k e T γ R H₀ L s b m M Y w v j + test t₀ Λ δ z k e s b w v x y i f +
        mark t₀ Λ δ z k T γ s b m (1+2*Y+j) x y*E)+
      k*slope t₀ Λ δ z T γ s b m Y x y*u+
      (k*(amount M s b w z + 2*t₀*s*x + ν*Y-charge s b x y*v)-i*f)*h+
      (amount M s b w z + 2*t₀*s + ν*(1+2*Y+j)-i)*J) :
    k*r ≤ award t₀ Λ K δ z k e T γ ν R H₀ L s b m M Y w v x y f E P J h u := by
  unfold award quote test mark at *
  dsimp only at cost ⊢
  linarith only [cost,mul_le_mul_of_nonneg_left common ni,mul_le_mul_of_nonneg_left price nj]

lemma proceed (d : Stage δ z k e T γ ν R H₀ c E J P F H n)
    (r₀ : Point δ z γ ν 0 c k e P (γ*E+ν*J) F J u h f r)
    (ny : 0 ≤ Y)
    (p₀ : Pass t₀ Λ K δ z k e T γ ν R H₀ L s b m M Y w v j p o t x y i f) :
    k*r ≤ award t₀ Λ K δ z k e T γ ν R H₀ L s b m M Y w v x y f E P J h u := by
  have g : Mix p t o (1+2*Y+j) k f := ⟨p₀.np,p₀.pt,p₀.nt,p₀.ut,p₀.no,p₀.uo,
    by linarith only [ny,p₀.nj],d.pk,d.uk,r₀.zero,r₀.full.trans d.uc⟩
  have v := g.cash r₀ d.np d.nv
    (add_nonneg (mul_nonneg d.pg.le d.nE) (mul_nonneg d.nv d.nJ)) d.uc d.var
  have common : f*(1-k-z+2*e-f-h) ≤ J := by
    rw [show 1-k-z+2*e-f-h=c+2*e-2*z-f-h by linarith only [d.edge]]
    exact r₀.common
  apply Gale.net common p₀.ni p₀.nj d.price
  exact balance g.positive r₀.extra r₀.length d.nJ d.pk.le v g.clip
    (between d.nE d.et p₀.first p₀.last) p₀.two p₀.three p₀.four


lemma settle (g : Stage δ z k e T γ ν R H₀ c E J P F H n)
    (ns : 0 ≤ s) (nb : 0 ≤ b) (nM : 0 ≤ M) (nv : 0 ≤ v)
    (nx : 0 ≤ x) (ny : 0 ≤ y)
    (ok : k*r ≤ award t₀ Λ K δ z k e T γ ν R H₀ L s b m M Y w v x y f E P J h u) :
    let q := pick (w*z) v (c-z+e-f-h)
    let m₀ := menu z k e γ s b m M Y w v
    k*(r-tariff t₀ Λ ν 0 z m₀ δ γ c k T E u h f x y q q)+
      capCost t₀ Λ K ((w*z)^2) ((w*z)^2) n m₀ δ z γ c k T E P (γ*E+ν*J) J F H ≤
      L+(k-z)+P+(γ*E+ν*J) := by
  intro q m₀
  have e₁ : 1-k+e-f-h = c-z+e-f-h := by linarith only [g.edge]
  have r₁ : w*z+v*(1-k+e-f-h) ≤ q := by
    rw [e₁]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_max_right ..) nv)
  have q₁ := mul_le_mul_of_nonneg_left r₁
    (mul_nonneg g.pk.le (show 0 ≤ charge s b x y by unfold Bay.charge; positivity))
  have w₁ := mul_le_mul_of_nonneg_left g.bound
    (mul_nonneg (mul_nonneg (show 0 ≤ overall s b by unfold overall; positivity) (sq_nonneg w)) g.nz)
  have h₁ := mul_le_mul_of_nonneg_left g.small nM
  have e₂ : k-z = 1-c := by linarith only [g.edge]
  simp only [award,quote,test,mark,slope,amount,overall,zero_mul,add_zero,
    show 1+z = c+k from g.edge.symm,show z+δ=c+k-(1-δ) by linarith only [g.edge]] at ok
  simp only [capCost,m₀,menu,tariff,sqFee,boxFee,amount,overall,zero_mul,add_zero,sub_zero,
    show z+δ=c+k-(1-δ) by linarith only [g.edge]]
  unfold overall at w₁
  unfold Bay.charge at q₁ ok
  have v₀ := congrArg (fun a => a*((1-δ)*(s*c+b))) e₂
  linarith only [q₁,ok,h₁,w₁,v₀]

theorem deliver (g : Stage δ z k e T γ ν R H₀ c E J P F H n)
    (tab : Table t₀ Λ K δ z k e T γ ν R H₀ L s b m M Y w v) :
    Suffices t₀ Λ K ((w*z)^2) ((w*z)^2) n (menu z k e γ s b m M Y w v)
       δ z γ ν 0 c k e T E P (γ*E+ν*J) J F H L := by
  have n : 0 ≤ 1-k+e := by linarith only [g.uk,g.ne]
  have w₀ := mul_nonneg tab.nw g.nz
  have q : 0 ≤ extraPay (w*z) v (1-k+e) := by
    unfold extraPay
    have := tab.nv
    positivity
  have a : 0 ≤ amount M s b w z := by
    have := tab.nM
    have := tab.ns
    have := tab.nb
    have := g.nz
    unfold amount overall
    positivity
  refine ⟨⟨tab.ns,div_nonneg tab.nb (by norm_num),q,q,mul_nonneg tab.nm g.pg.le,a,tab.nY,le_rfl⟩,
    sq_nonneg _,sq_nonneg _,?_⟩
  intro u h f r r₀
  obtain ⟨j,p,o,t,x,y,i,d⟩ := tab.get f r₀.zero (r₀.full.trans g.uc)
  have p₁ := pick_fits (d:=w*z) (v:=v) n
    (show c-z+e-f-h ≤ 1-k+e by linarith only [g.edge,r₀.zero,r₀.extra])
  exact ⟨x,y,_,_,d.nx,d.ux,d.ny,d.uy,p₁,p₁,
    settle g tab.ns tab.nb tab.nM tab.nv d.nx d.ny (proceed g r₀ tab.nY d)⟩


open Bay.Haven (lerp lerp_nonneg reach rate fee)
open Bay.Slate (loss)
variable {R₀ R₁ H₁ L₀ L₁ γ₀ γ₁ Δ : ℝ}

lemma one (nt : 0 ≤ u) (ut : u ≤ 1)
    (l : 0 ≤ primary t₀ Λ (Δ-R₀) δ z k e T γ₀ R₀ 0 L₀ s b m M Y w v j p o t x y i f E)
    (r : 0 ≤ primary t₀ Λ (Δ-R₁) δ z k e T γ₁ R₁ H₁ L₁ s b m M Y w v j p o t x y i f E) :
    0 ≤ primary t₀ Λ (Δ-(lerp u R₀ R₁)) δ z k e T (lerp u γ₀ γ₁) (lerp u R₀ R₁) (u*H₁)
      (lerp u L₀ L₁) s b m M Y w v j p o t x y i f E := by
  refine (lerp_nonneg nt ut l r).trans_eq ?_
  unfold primary quote mark lerp
  dsimp only
  ring

lemma two (nt : 0 ≤ u) (ut : u ≤ 1)
    (l : 0 ≤ secondary t₀ Λ δ z k T γ₀ s b m Y j p o t x y f)
    (r : 0 ≤ secondary t₀ Λ δ z k T γ₁ s b m Y j p o t x y f) :
    0 ≤ secondary t₀ Λ δ z k T (lerp u γ₀ γ₁) s b m Y j p o t x y f := by
  refine (lerp_nonneg nt ut l r).trans_eq ?_
  unfold secondary slope lerp
  dsimp only
  ring

def Pair (t₀ Λ Δ δ z k e T γ₀ γ₁ ν R₀ R₁ H₁ L₀ L₁ s b m M Y w v j p o t x y i f : ℝ) :=
   Pass t₀ Λ (Δ-R₀) δ z k e T γ₀ ν R₀ 0 L₀ s b m M Y w v j p o t x y i f ∧
   0 ≤ primary t₀ Λ (Δ-R₁) δ z k e T γ₁ R₁ H₁ L₁ s b m M Y w v j p o t x y i f 0 ∧
   0 ≤ primary t₀ Λ (Δ-R₁) δ z k e T γ₁ R₁ H₁ L₁ s b m M Y w v j p o t x y i f T ∧
   0 ≤ secondary t₀ Λ δ z k T γ₁ s b m Y j p o t x y f

theorem Pair.sound (nt : 0 ≤ u) (ut : u ≤ 1)
    (g : Pair t₀ Λ Δ δ z k e T γ₀ γ₁ ν R₀ R₁ H₁ L₀ L₁ s b m M Y w v j p o t x y i f) :
    Pass t₀ Λ (Δ-lerp u R₀ R₁) δ z k e T (lerp u γ₀ γ₁) ν (lerp u R₀ R₁) (u*H₁)
      (lerp u L₀ L₁) s b m M Y w v j p o t x y i f := by
  obtain ⟨l,r,q,t'⟩ := g
  exact ⟨l.nj,l.np,l.pt,l.nt,l.ut,l.no,l.uo,l.nx,l.ux,l.ny,l.uy,l.ni,
    one nt ut l.first r,one nt ut l.last q,two nt ut l.two t',l.three,l.four⟩


variable {a : ℝ}
def Joint (t₀ Λ Δ δ a z T R₀ R₁ H₁ : ℝ) :=
    ∃ s b m M Y w v, 0 ≤ s ∧ 0 ≤ b ∧ 0 ≤ m ∧ 0 ≤ M ∧ 0 ≤ Y ∧ 0 ≤ w ∧ 0 ≤ v ∧
      ∀ f, 0 ≤ f → f ≤ 1 → ∃ j p o t x y i,
        Pair t₀ Λ Δ δ z (z*a) (reach δ z) T (fee δ T R₀) (fee δ T R₁) (rate δ z T)
          R₀ R₁ H₁ (loss δ z R₀) (loss δ z R₁) s b m M Y w v j p o t x y i f

lemma Joint.table (g : Joint t₀ Λ Δ δ a z T R₀ R₁ H₁)
    (nt : 0 ≤ u) (ut : u ≤ 1) (eq : R = lerp u R₀ R₁) :
    ∃ s b m M Y w v, Table t₀ Λ (Δ-R) δ z (z*a) (reach δ z) T (fee δ T R) (rate δ z T)
      R (u*H₁) (loss δ z R) s b m M Y w v := by
  obtain ⟨s,b,m,M,Y,w,v,ns,nb,nm,nM,nY,nw,nv,job⟩ := g
  refine ⟨s,b,m,M,Y,w,v,ns,nb,nm,nM,nY,nw,nv,?_⟩
  intro f nf uf
  obtain ⟨j,p,o,t,x,y,i,pass⟩ := job f nf uf
  have f₁ : fee δ T R = lerp u (fee δ T R₀) (fee δ T R₁) := by rw [eq]; unfold Bay.Haven.fee lerp; ring
  have l₁ : loss δ z R = lerp u (loss δ z R₀) (loss δ z R₁) := by rw [eq]; unfold loss lerp; ring
  rw [f₁,l₁,eq]
  exact ⟨j,p,o,t,x,y,i,pass.sound nt ut⟩

end Gale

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

namespace Bay.Jet
open Haven (fee rate reach Pair lerp interpolate)
open Slate (loss Joint)
open Bits
open Cascade (cv cv_m cv_n cv_u cv_pos)







def lift0 (gY rJ rT capB gS gB gW gV gM rX rY rI rP rO : ℕ) (B : Block 5) : Bool :=
  let b := 265
  let a0 := IntWord.const 1
  let a1 := IntWord.const 2
  let a2 := IntWord.const gY
  let a3 := IntWord.const 1
  let a4 := a2.times a3
  let a5 := a1.times a4
  let a6 := a0.times (IntWord.const 0x186a0)
  let a7 := a6.plus a5
  let a8 := IntWord.const rJ
  let a9 := a8.times a3
  let a10 := a7.plus a9
  let a11 := IntWord.aff b 1 (B 4).1 (B 4).2
  let a12 := a10.times a11
  let a13 := IntWord.const rT
  let a14 := a13.times a3
  let a15 := IntWord.aff b 12 (B 2).1 (B 2).2
  let a16 := IntWord.aff b 60 (B 1).1 (B 1).2
  let a17 := a15.times a16
  let a18 := a14.times a17
  let a19 := a6.bump b 1
  let a20 := a19.minus a11
  let a21 := a18.times a20
  let a22 := a12.times (IntWord.const 0x2540be400)
  let a23 := a22.bump b 60
  let a24 := a23.bump b 12
  let a25 := a24.plus a21
  let a26 := IntWord.const 31
  let a27 := IntWord.aff b 240 (B 0).1 (B 0).2
  let a28 := a26.times a27
  let a29 := a28.times a15
  let a30 := IntWord.const capB
  let a31 := a30.times a15
  let a32 := a29.times a31
  let a33 := a15.times (IntWord.const 0x186a0)
  let a34 := a33.bump b 60
  let a35 := a17.minus a34
  let a36 := a6.bump b 240
  let a37 := a36.minus a27
  let a38 := IntWord.const gS
  let a39 := a38.times a3
  let a40 := a6.bump b 12
  let a41 := a40.plus a15
  let a42 := a41.times (IntWord.const 0x186a0)
  let a43 := a42.bump b 60
  let a44 := a43.minus a17
  let a45 := a39.times a44
  let a46 := IntWord.const gB
  let a47 := a46.times a3
  let a48 := a47.times (IntWord.const 0x2540be400)
  let a49 := a48.bump b 60
  let a50 := a49.bump b 12
  let a51 := a45.plus a50
  let a52 := a37.times a51
  let a53 := a0.times (IntWord.const 0x56bc75e2d63100000)
  let a54 := a53.bump b 240
  let a55 := a54.bump b 60
  let a56 := a55.bump b 12
  let a57 := a56.minus a52
  let a58 := a35.times a57
  let a59 := a32.times (IntWord.const 0x9184e72a000)
  let a60 := a59.bump b 60
  let a61 := a60.bump b 60
  let a62 := a61.plus a58
  let a63 := a5.plus a9
  let a64 := IntWord.const 0x61a7
  let a65 := a64.times a17
  let a66 := a15.times (IntWord.const 0x2540be400)
  let a67 := a66.bump b 60
  let a68 := a67.minus a65
  let a69 := a63.times a68
  let a70 := a69.times (IntWord.const 0x2540be400)
  let a71 := a70.bump b 240
  let a72 := a71.bump b 60
  let a73 := a72.bump b 12
  let a74 := a62.minus a73
  let a75 := IntWord.const 1
  let a76 := a47.times a75
  let a77 := a39.times (IntWord.const 2)
  let a78 := a77.plus a76
  let a79 := IntWord.const gW
  let a80 := a79.times a3
  let a81 := a80.times a15
  let a82 := a1.times a81
  let a83 := IntWord.const gV
  let a84 := a83.times a3
  let a85 := a82.times a84
  let a86 := a84.times a84
  let a87 := a0.times (IntWord.const 0x2540be400)
  let a88 := a87.bump b 60
  let a89 := a88.bump b 12
  let a90 := a89.minus a17
  let a91 := a27.times a15
  let a92 := IntWord.const 26
  let a93 := IntWord.const 37
  let a94 := a93.times a15
  let a95 := a92.times (IntWord.const 0x13880)
  let a96 := a95.bump b 12
  let a97 := a96.plus a94
  let a98 := a91.times a97
  let a99 := a90.times (IntWord.const 0x1e8480)
  let a100 := a99.bump b 240
  let a101 := a100.bump b 12
  let a102 := a98.bump b 60
  let a103 := a101.plus a102
  let a104 := a86.times a103
  let a105 := a85.times (IntWord.const 0x2e90edd000)
  let a106 := a105.bump b 240
  let a107 := a106.bump b 60
  let a108 := a107.bump b 12
  let a109 := a108.plus a104
  let a110 := a109.times a44
  let a111 := a80.times a80
  let a112 := a111.times a15
  let a113 := a112.times a31
  let a114 := a113.times (IntWord.const 0x470de4df820000)
  let a115 := a114.bump b 240
  let a116 := a115.bump b 60
  let a117 := a116.bump b 60
  let a118 := a117.bump b 12
  let a119 := a110.plus a118
  let a120 := a78.times a119
  let a121 := a74.times (IntWord.const 0x5d21dba000)
  let a122 := a121.bump b 12
  let a123 := a122.minus a120
  let a124 := IntWord.const gM
  let a125 := a124.times a3
  let a126 := IntWord.const 41
  let a127 := IntWord.aff b 4 (B 3).1 (B 3).2
  let a128 := a126.times (IntWord.const 0x1388)
  let a129 := a128.bump b 4
  let a130 := a129.plus a127
  let a131 := IntWord.const 19
  let a132 := a131.times a31
  let a133 := a130.times (IntWord.const 10)
  let a134 := a133.bump b 12
  let a135 := a132.bump b 4
  let a136 := a134.plus a135
  let a137 := a27.times a136
  let a138 := a125.times a137
  let a139 := a138.times a127
  let a140 := a123.bump b 4
  let a141 := a140.bump b 4
  let a142 := a139.times (IntWord.const 0x15af1d78b58c400000)
  let a143 := a142.bump b 60
  let a144 := a143.bump b 60
  let a145 := a144.bump b 12
  let a146 := a145.bump b 12
  let a147 := a141.minus a146
  let a148 := IntWord.const rX
  let a149 := a148.times a3
  let a150 := a39.times a149
  let a151 := a37.times a44
  let a152 := a151.bump b 1
  let a153 := a11.times (IntWord.const 0x2540be400)
  let a154 := a153.bump b 240
  let a155 := a154.bump b 60
  let a156 := a155.bump b 12
  let a157 := a152.minus a156
  let a158 := a1.times a157
  let a159 := a27.times a17
  let a160 := a37.times (IntWord.const 0x2540be400)
  let a161 := a160.bump b 60
  let a162 := a161.bump b 12
  let a163 := a162.plus a159
  let a164 := a163.times a149
  let a165 := a158.times (IntWord.const 0x186a0)
  let a166 := a164.bump b 1
  let a167 := a165.minus a166
  let a168 := a150.times a167
  let a169 := IntWord.const rY
  let a170 := a169.times a3
  let a171 := a47.times a170
  let a172 := a17.times a75
  let a173 := a37.times (IntWord.const 0x30d40)
  let a174 := a173.bump b 60
  let a175 := a174.bump b 12
  let a176 := a172.bump b 240
  let a177 := a175.minus a176
  let a178 := a177.bump b 1
  let a179 := a11.times (IntWord.const 0x30d40)
  let a180 := a179.bump b 240
  let a181 := a180.bump b 60
  let a182 := a181.bump b 12
  let a183 := a178.minus a182
  let a184 := a171.times a183
  let a185 := a184.times (IntWord.const 0x12a05f200)
  let a186 := a168.plus a185
  let a187 := a1.times a39
  let a188 := a187.times a149
  let a189 := a188.plus a171
  let a190 := a103.bump b 1
  let a191 := a11.times (IntWord.const 0x2e90edd000)
  let a192 := a191.bump b 240
  let a193 := a192.bump b 60
  let a194 := a193.bump b 12
  let a195 := a194.bump b 12
  let a196 := a190.minus a195
  let a197 := a84.times a196
  let a198 := a81.times (IntWord.const 0x2e90edd000)
  let a199 := a198.bump b 240
  let a200 := a199.bump b 60
  let a201 := a200.bump b 12
  let a202 := a201.bump b 1
  let a203 := a202.plus a197
  let a204 := a189.times a203
  let a205 := a186.times (IntWord.const 20)
  let a206 := a205.bump b 12
  let a207 := a206.plus a204
  let a208 := a17.times a207
  let a209 := IntWord.const rI
  let a210 := a209.times a3
  let a211 := a210.times a11
  let a212 := a90.minus a34
  let a213 := a1.times a98
  let a214 := a212.times (IntWord.const 0x1e8480)
  let a215 := a214.bump b 240
  let a216 := a215.bump b 12
  let a217 := a213.bump b 60
  let a218 := a216.plus a217
  let a219 := a218.bump b 1
  let a220 := a219.minus a195
  let a221 := a211.times a220
  let a222 := a208.bump b 1
  let a223 := a221.times (IntWord.const 0x38d7ea4c68000)
  let a224 := a223.bump b 60
  let a225 := a224.bump b 12
  let a226 := a222.plus a225
  let a227 := a147.bump b 1
  let a228 := a227.bump b 1
  let a229 := a226.times (IntWord.const 2)
  let a230 := a229.bump b 4
  let a231 := a230.bump b 4
  let a232 := a228.plus a231
  let a233 := a25.times a232
  let a234 := IntWord.const rP
  let a235 := a234.times a3
  let a236 := a6.minus a235
  let a237 := IntWord.const 0x124f9
  let a238 := IntWord.const rO
  let a239 := a238.times a3
  let a240 := a64.times a239
  let a241 := a237.times (IntWord.const 0x186a0)
  let a242 := a241.plus a240
  let a243 := a236.times a242
  let a244 := a243.times a25
  let a245 := a235.times a21
  let a246 := a245.times (IntWord.const 0x2540be400)
  let a247 := a244.plus a246
  let a248 := a17.times a247
  let a249 := a248.times (IntWord.const 0x8e1bc9bf040000)
  let a250 := a249.bump b 240
  let a251 := a250.bump b 60
  let a252 := a251.bump b 12
  let a253 := a252.bump b 12
  let a254 := a253.bump b 4
  let a255 := a254.bump b 4
  let a256 := a255.bump b 1
  let a257 := a256.bump b 1
  let a258 := a233.minus a257
  IntWord.pass b 480 a258

lemma lift0_ok (gY rJ rT capB gS gB gW gV gM rX rY rI rP rO : ℕ) : Proves 5 0x186a0 (lift0 gY rJ rT capB gS gB gW gV gM rX rY rI rP rO) (fun u => 0 ≤ ((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))*(0.31*u 0*u 2*(↑(capB)*u 2)+(u 2*u 1-u 2)*(1-(1-u 0)*(↑(gS)*0.00001*(1+u 2-u 2*u 1)+↑(gB)*0.00001))-(2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*(u 2-0.24999*(u 2*u 1))-(↑(gS)*0.00001+↑(gB)*0.00001*0.5)*((2*(↑(gW)*0.00001*u 2)*(↑(gV)*0.00001)+↑(gV)*0.00001*(↑(gV)*0.00001)*(1-u 2*u 1+u 0*u 2*(1.04+1.85*u 2)))*(1+u 2-u 2*u 1)+↑(gW)*0.00001*(↑(gW)*0.00001)*u 2*(↑(capB)*u 2))-↑(gM)*0.00001*(u 0*(2.05+u 3+1.9*(↑(capB)*u 2)))*u 3+(u 2*u 1*(↑(gS)*0.00001*(↑(rX)*0.00001)*(2*((1-u 0)*(1+u 2-u 2*u 1)-u 4)-(1-u 0+u 0*(u 2*u 1))*(↑(rX)*0.00001))+↑(gB)*0.00001*(↑(rY)*0.00001)*(1-u 0-u 2*u 1*0.5-u 4)+(2*(↑(gS)*0.00001)*(↑(rX)*0.00001)+↑(gB)*0.00001*(↑(rY)*0.00001))*(↑(gW)*0.00001*u 2+↑(gV)*0.00001*(1-u 2*u 1+u 0*u 2*(1.04+1.85*u 2)-u 4)))+↑(rI)*0.00001*u 4*(1-u 2*u 1-u 2+2*(u 0*u 2*(1.04+1.85*u 2))-u 4)))-u 2*u 1*((1-↑(rP)*0.00001)*(0.75001+0.24999*(↑(rO)*0.00001))*((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))+↑(rP)*0.00001*(↑(rT)*0.00001*(u 2*u 1)*(1-u 4)))) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![240,60,12,4,1]
  let b := 265
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := QR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p2 := QR.atom (x:=t) (s:=s) (b:=b) gY 1 (↑gY) (by simp)
  have p3 := QR.atom (x:=t) (s:=s) (b:=b) 1 0x186a0 0.00001 (by norm_num)
  have p4 := p2.mul p3
  have p5 := p1.mul p4
  have p6 := p0.scale 0x186a0
  have p7 := p6.add p5 (by decide +kernel)
  have p8 := QR.atom (x:=t) (s:=s) (b:=b) rJ 1 (↑rJ) (by simp)
  have p9 := p8.mul p3
  have p10 := p7.add p9 (by decide +kernel)
  have p11 := hr 4
  have p12 := p10.mul p11
  have p13 := QR.atom (x:=t) (s:=s) (b:=b) rT 1 (↑rT) (by simp)
  have p14 := p13.mul p3
  have p15 := hr 2
  have p16 := hr 1
  have p17 := p15.mul p16
  have p18 := p14.mul p17
  have p19 := p6.lift 4
  have p20 := p19.sub p11 (by decide +kernel)
  have p21 := p18.mul p20
  have p22 := p12.scale 0x2540be400
  have p23 := p22.lift 1
  have p24 := p23.lift 2
  have p25 := p24.add p21 (by decide +kernel)
  have p26 := QR.atom (x:=t) (s:=s) (b:=b) 31 100 0.31 (by norm_num)
  have p27 := hr 0
  have p28 := p26.mul p27
  have p29 := p28.mul p15
  have p30 := QR.atom (x:=t) (s:=s) (b:=b) capB 1 (↑capB) (by simp)
  have p31 := p30.mul p15
  have p32 := p29.mul p31
  have p33 := p15.scale 0x186a0
  have p34 := p33.lift 1
  have p35 := p17.sub p34 (by decide +kernel)
  have p36 := p6.lift 0
  have p37 := p36.sub p27 (by decide +kernel)
  have p38 := QR.atom (x:=t) (s:=s) (b:=b) gS 1 (↑gS) (by simp)
  have p39 := p38.mul p3
  have p40 := p6.lift 2
  have p41 := p40.add p15 (by decide +kernel)
  have p42 := p41.scale 0x186a0
  have p43 := p42.lift 1
  have p44 := p43.sub p17 (by decide +kernel)
  have p45 := p39.mul p44
  have p46 := QR.atom (x:=t) (s:=s) (b:=b) gB 1 (↑gB) (by simp)
  have p47 := p46.mul p3
  have p48 := p47.scale 0x2540be400
  have p49 := p48.lift 1
  have p50 := p49.lift 2
  have p51 := p45.add p50 (by decide +kernel)
  have p52 := p37.mul p51
  have p53 := p0.scale 0x56bc75e2d63100000
  have p54 := p53.lift 0
  have p55 := p54.lift 1
  have p56 := p55.lift 2
  have p57 := p56.sub p52 (by decide +kernel)
  have p58 := p35.mul p57
  have p59 := p32.scale 0x9184e72a000
  have p60 := p59.lift 1
  have p61 := p60.lift 1
  have p62 := p61.add p58 (by decide +kernel)
  have p63 := p5.add p9 (by decide +kernel)
  have p64 := QR.atom (x:=t) (s:=s) (b:=b) 0x61a7 0x186a0 0.24999 (by norm_num)
  have p65 := p64.mul p17
  have p66 := p15.scale 0x2540be400
  have p67 := p66.lift 1
  have p68 := p67.sub p65 (by decide +kernel)
  have p69 := p63.mul p68
  have p70 := p69.scale 0x2540be400
  have p71 := p70.lift 0
  have p72 := p71.lift 1
  have p73 := p72.lift 2
  have p74 := p62.sub p73 (by decide +kernel)
  have p75 := QR.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p76 := p47.mul p75
  have p77 := p39.scale 2
  have p78 := p77.add p76 (by decide +kernel)
  have p79 := QR.atom (x:=t) (s:=s) (b:=b) gW 1 (↑gW) (by simp)
  have p80 := p79.mul p3
  have p81 := p80.mul p15
  have p82 := p1.mul p81
  have p83 := QR.atom (x:=t) (s:=s) (b:=b) gV 1 (↑gV) (by simp)
  have p84 := p83.mul p3
  have p85 := p82.mul p84
  have p86 := p84.mul p84
  have p87 := p0.scale 0x2540be400
  have p88 := p87.lift 1
  have p89 := p88.lift 2
  have p90 := p89.sub p17 (by decide +kernel)
  have p91 := p27.mul p15
  have p92 := QR.atom (x:=t) (s:=s) (b:=b) 26 25 1.04 (by norm_num)
  have p93 := QR.atom (x:=t) (s:=s) (b:=b) 37 20 1.85 (by norm_num)
  have p94 := p93.mul p15
  have p95 := p92.scale 0x13880
  have p96 := p95.lift 2
  have p97 := p96.add p94 (by decide +kernel)
  have p98 := p91.mul p97
  have p99 := p90.scale 0x1e8480
  have p100 := p99.lift 0
  have p101 := p100.lift 2
  have p102 := p98.lift 1
  have p103 := p101.add p102 (by decide +kernel)
  have p104 := p86.mul p103
  have p105 := p85.scale 0x2e90edd000
  have p106 := p105.lift 0
  have p107 := p106.lift 1
  have p108 := p107.lift 2
  have p109 := p108.add p104 (by decide +kernel)
  have p110 := p109.mul p44
  have p111 := p80.mul p80
  have p112 := p111.mul p15
  have p113 := p112.mul p31
  have p114 := p113.scale 0x470de4df820000
  have p115 := p114.lift 0
  have p116 := p115.lift 1
  have p117 := p116.lift 1
  have p118 := p117.lift 2
  have p119 := p110.add p118 (by decide +kernel)
  have p120 := p78.mul p119
  have p121 := p74.scale 0x5d21dba000
  have p122 := p121.lift 2
  have p123 := p122.sub p120 (by decide +kernel)
  have p124 := QR.atom (x:=t) (s:=s) (b:=b) gM 1 (↑gM) (by simp)
  have p125 := p124.mul p3
  have p126 := QR.atom (x:=t) (s:=s) (b:=b) 41 20 2.05 (by norm_num)
  have p127 := hr 3
  have p128 := p126.scale 0x1388
  have p129 := p128.lift 3
  have p130 := p129.add p127 (by decide +kernel)
  have p131 := QR.atom (x:=t) (s:=s) (b:=b) 19 10 1.9 (by norm_num)
  have p132 := p131.mul p31
  have p133 := p130.scale 10
  have p134 := p133.lift 2
  have p135 := p132.lift 3
  have p136 := p134.add p135 (by decide +kernel)
  have p137 := p27.mul p136
  have p138 := p125.mul p137
  have p139 := p138.mul p127
  have p140 := p123.lift 3
  have p141 := p140.lift 3
  have p142 := p139.scale 0x15af1d78b58c400000
  have p143 := p142.lift 1
  have p144 := p143.lift 1
  have p145 := p144.lift 2
  have p146 := p145.lift 2
  have p147 := p141.sub p146 (by decide +kernel)
  have p148 := QR.atom (x:=t) (s:=s) (b:=b) rX 1 (↑rX) (by simp)
  have p149 := p148.mul p3
  have p150 := p39.mul p149
  have p151 := p37.mul p44
  have p152 := p151.lift 4
  have p153 := p11.scale 0x2540be400
  have p154 := p153.lift 0
  have p155 := p154.lift 1
  have p156 := p155.lift 2
  have p157 := p152.sub p156 (by decide +kernel)
  have p158 := p1.mul p157
  have p159 := p27.mul p17
  have p160 := p37.scale 0x2540be400
  have p161 := p160.lift 1
  have p162 := p161.lift 2
  have p163 := p162.add p159 (by decide +kernel)
  have p164 := p163.mul p149
  have p165 := p158.scale 0x186a0
  have p166 := p164.lift 4
  have p167 := p165.sub p166 (by decide +kernel)
  have p168 := p150.mul p167
  have p169 := QR.atom (x:=t) (s:=s) (b:=b) rY 1 (↑rY) (by simp)
  have p170 := p169.mul p3
  have p171 := p47.mul p170
  have p172 := p17.mul p75
  have p173 := p37.scale 0x30d40
  have p174 := p173.lift 1
  have p175 := p174.lift 2
  have p176 := p172.lift 0
  have p177 := p175.sub p176 (by decide +kernel)
  have p178 := p177.lift 4
  have p179 := p11.scale 0x30d40
  have p180 := p179.lift 0
  have p181 := p180.lift 1
  have p182 := p181.lift 2
  have p183 := p178.sub p182 (by decide +kernel)
  have p184 := p171.mul p183
  have p185 := p184.scale 0x12a05f200
  have p186 := p168.add p185 (by decide +kernel)
  have p187 := p1.mul p39
  have p188 := p187.mul p149
  have p189 := p188.add p171 (by decide +kernel)
  have p190 := p103.lift 4
  have p191 := p11.scale 0x2e90edd000
  have p192 := p191.lift 0
  have p193 := p192.lift 1
  have p194 := p193.lift 2
  have p195 := p194.lift 2
  have p196 := p190.sub p195 (by decide +kernel)
  have p197 := p84.mul p196
  have p198 := p81.scale 0x2e90edd000
  have p199 := p198.lift 0
  have p200 := p199.lift 1
  have p201 := p200.lift 2
  have p202 := p201.lift 4
  have p203 := p202.add p197 (by decide +kernel)
  have p204 := p189.mul p203
  have p205 := p186.scale 20
  have p206 := p205.lift 2
  have p207 := p206.add p204 (by decide +kernel)
  have p208 := p17.mul p207
  have p209 := QR.atom (x:=t) (s:=s) (b:=b) rI 1 (↑rI) (by simp)
  have p210 := p209.mul p3
  have p211 := p210.mul p11
  have p212 := p90.sub p34 (by decide +kernel)
  have p213 := p1.mul p98
  have p214 := p212.scale 0x1e8480
  have p215 := p214.lift 0
  have p216 := p215.lift 2
  have p217 := p213.lift 1
  have p218 := p216.add p217 (by decide +kernel)
  have p219 := p218.lift 4
  have p220 := p219.sub p195 (by decide +kernel)
  have p221 := p211.mul p220
  have p222 := p208.lift 4
  have p223 := p221.scale 0x38d7ea4c68000
  have p224 := p223.lift 1
  have p225 := p224.lift 2
  have p226 := p222.add p225 (by decide +kernel)
  have p227 := p147.lift 4
  have p228 := p227.lift 4
  have p229 := p226.scale 2
  have p230 := p229.lift 3
  have p231 := p230.lift 3
  have p232 := p228.add p231 (by decide +kernel)
  have p233 := p25.mul p232
  have p234 := QR.atom (x:=t) (s:=s) (b:=b) rP 1 (↑rP) (by simp)
  have p235 := p234.mul p3
  have p236 := p6.sub p235 (by decide +kernel)
  have p237 := QR.atom (x:=t) (s:=s) (b:=b) 0x124f9 0x186a0 0.75001 (by norm_num)
  have p238 := QR.atom (x:=t) (s:=s) (b:=b) rO 1 (↑rO) (by simp)
  have p239 := p238.mul p3
  have p240 := p64.mul p239
  have p241 := p237.scale 0x186a0
  have p242 := p241.add p240 (by decide +kernel)
  have p243 := p236.mul p242
  have p244 := p243.mul p25
  have p245 := p235.mul p21
  have p246 := p245.scale 0x2540be400
  have p247 := p244.add p246 (by decide +kernel)
  have p248 := p17.mul p247
  have p249 := p248.scale 0x8e1bc9bf040000
  have p250 := p249.lift 0
  have p251 := p250.lift 1
  have p252 := p251.lift 2
  have p253 := p252.lift 2
  have p254 := p253.lift 3
  have p255 := p254.lift 3
  have p256 := p255.lift 4
  have p257 := p256.lift 4
  have p258 := p233.sub p257 (by decide +kernel)
  refine p258.yes (m:=480) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=240) rfl ?_
  refine Grid.next (n:=60) rfl ?_
  refine Grid.next (n:=12) rfl ?_
  refine Grid.next (n:=4) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def lift1 (gY rJ rT capB gS gB gW gV gM rX rY rI rP rO : ℕ) (B : Block 5) : Bool :=
  let b := 266
  let a0 := IntWord.const 1
  let a1 := IntWord.const 2
  let a2 := IntWord.const gY
  let a3 := IntWord.const 1
  let a4 := a2.times a3
  let a5 := a1.times a4
  let a6 := a0.times (IntWord.const 0x186a0)
  let a7 := a6.plus a5
  let a8 := IntWord.const rJ
  let a9 := a8.times a3
  let a10 := a7.plus a9
  let a11 := IntWord.aff b 1 (B 4).1 (B 4).2
  let a12 := a10.times a11
  let a13 := IntWord.const rT
  let a14 := a13.times a3
  let a15 := IntWord.aff b 12 (B 2).1 (B 2).2
  let a16 := IntWord.aff b 60 (B 1).1 (B 1).2
  let a17 := a15.times a16
  let a18 := a14.times a17
  let a19 := a6.bump b 1
  let a20 := a19.minus a11
  let a21 := a18.times a20
  let a22 := a12.times (IntWord.const 0x2540be400)
  let a23 := a22.bump b 60
  let a24 := a23.bump b 12
  let a25 := a24.plus a21
  let a26 := IntWord.const 31
  let a27 := IntWord.aff b 240 (B 0).1 (B 0).2
  let a28 := a26.times a27
  let a29 := a28.times a15
  let a30 := IntWord.const capB
  let a31 := a30.times a15
  let a32 := a29.times a31
  let a33 := a15.times (IntWord.const 0x186a0)
  let a34 := a33.bump b 60
  let a35 := a17.minus a34
  let a36 := a6.bump b 240
  let a37 := a36.minus a27
  let a38 := IntWord.const gS
  let a39 := a38.times a3
  let a40 := a6.bump b 12
  let a41 := a40.plus a15
  let a42 := a41.times (IntWord.const 0x186a0)
  let a43 := a42.bump b 60
  let a44 := a43.minus a17
  let a45 := a39.times a44
  let a46 := IntWord.const gB
  let a47 := a46.times a3
  let a48 := a47.times (IntWord.const 0x2540be400)
  let a49 := a48.bump b 60
  let a50 := a49.bump b 12
  let a51 := a45.plus a50
  let a52 := a37.times a51
  let a53 := a0.times (IntWord.const 0x56bc75e2d63100000)
  let a54 := a53.bump b 240
  let a55 := a54.bump b 60
  let a56 := a55.bump b 12
  let a57 := a56.minus a52
  let a58 := a35.times a57
  let a59 := a32.times (IntWord.const 0x9184e72a000)
  let a60 := a59.bump b 60
  let a61 := a60.bump b 60
  let a62 := a61.plus a58
  let a63 := a5.plus a9
  let a64 := IntWord.const 0x61a7
  let a65 := a64.times a17
  let a66 := a15.times (IntWord.const 0x2540be400)
  let a67 := a66.bump b 60
  let a68 := a67.minus a65
  let a69 := a63.times a68
  let a70 := a69.times (IntWord.const 0x2540be400)
  let a71 := a70.bump b 240
  let a72 := a71.bump b 60
  let a73 := a72.bump b 12
  let a74 := a62.minus a73
  let a75 := IntWord.const 1
  let a76 := a47.times a75
  let a77 := a39.times (IntWord.const 2)
  let a78 := a77.plus a76
  let a79 := IntWord.const gW
  let a80 := a79.times a3
  let a81 := a80.times a15
  let a82 := a1.times a81
  let a83 := IntWord.const gV
  let a84 := a83.times a3
  let a85 := a82.times a84
  let a86 := a84.times a84
  let a87 := a0.times (IntWord.const 0x2540be400)
  let a88 := a87.bump b 60
  let a89 := a88.bump b 12
  let a90 := a89.minus a17
  let a91 := a27.times a15
  let a92 := IntWord.const 26
  let a93 := IntWord.const 37
  let a94 := a93.times a15
  let a95 := a92.times (IntWord.const 0x13880)
  let a96 := a95.bump b 12
  let a97 := a96.plus a94
  let a98 := a91.times a97
  let a99 := a90.times (IntWord.const 0x1e8480)
  let a100 := a99.bump b 240
  let a101 := a100.bump b 12
  let a102 := a98.bump b 60
  let a103 := a101.plus a102
  let a104 := a86.times a103
  let a105 := a85.times (IntWord.const 0x2e90edd000)
  let a106 := a105.bump b 240
  let a107 := a106.bump b 60
  let a108 := a107.bump b 12
  let a109 := a108.plus a104
  let a110 := a109.times a44
  let a111 := a80.times a80
  let a112 := a111.times a15
  let a113 := a112.times a31
  let a114 := a113.times (IntWord.const 0x470de4df820000)
  let a115 := a114.bump b 240
  let a116 := a115.bump b 60
  let a117 := a116.bump b 60
  let a118 := a117.bump b 12
  let a119 := a110.plus a118
  let a120 := a78.times a119
  let a121 := a74.times (IntWord.const 0x5d21dba000)
  let a122 := a121.bump b 12
  let a123 := a122.minus a120
  let a124 := IntWord.const gM
  let a125 := a124.times a3
  let a126 := IntWord.const 41
  let a127 := IntWord.aff b 4 (B 3).1 (B 3).2
  let a128 := a126.times (IntWord.const 0x1388)
  let a129 := a128.bump b 4
  let a130 := a129.plus a127
  let a131 := IntWord.const 19
  let a132 := a131.times a31
  let a133 := a130.times (IntWord.const 10)
  let a134 := a133.bump b 12
  let a135 := a132.bump b 4
  let a136 := a134.plus a135
  let a137 := a27.times a136
  let a138 := a125.times a137
  let a139 := a138.times a127
  let a140 := a123.bump b 4
  let a141 := a140.bump b 4
  let a142 := a139.times (IntWord.const 0x15af1d78b58c400000)
  let a143 := a142.bump b 60
  let a144 := a143.bump b 60
  let a145 := a144.bump b 12
  let a146 := a145.bump b 12
  let a147 := a141.minus a146
  let a148 := IntWord.const rX
  let a149 := a148.times a3
  let a150 := a39.times a149
  let a151 := a37.times a44
  let a152 := a151.bump b 1
  let a153 := a11.times (IntWord.const 0x2540be400)
  let a154 := a153.bump b 240
  let a155 := a154.bump b 60
  let a156 := a155.bump b 12
  let a157 := a152.minus a156
  let a158 := a1.times a157
  let a159 := a27.times a17
  let a160 := a37.times (IntWord.const 0x2540be400)
  let a161 := a160.bump b 60
  let a162 := a161.bump b 12
  let a163 := a162.plus a159
  let a164 := a163.times a149
  let a165 := a158.times (IntWord.const 0x186a0)
  let a166 := a164.bump b 1
  let a167 := a165.minus a166
  let a168 := a150.times a167
  let a169 := IntWord.const rY
  let a170 := a169.times a3
  let a171 := a47.times a170
  let a172 := a17.times a75
  let a173 := a37.times (IntWord.const 0x30d40)
  let a174 := a173.bump b 60
  let a175 := a174.bump b 12
  let a176 := a172.bump b 240
  let a177 := a175.minus a176
  let a178 := a177.bump b 1
  let a179 := a11.times (IntWord.const 0x30d40)
  let a180 := a179.bump b 240
  let a181 := a180.bump b 60
  let a182 := a181.bump b 12
  let a183 := a178.minus a182
  let a184 := a171.times a183
  let a185 := a184.times (IntWord.const 0x12a05f200)
  let a186 := a168.plus a185
  let a187 := a1.times a39
  let a188 := a187.times a149
  let a189 := a188.plus a171
  let a190 := a103.bump b 1
  let a191 := a11.times (IntWord.const 0x2e90edd000)
  let a192 := a191.bump b 240
  let a193 := a192.bump b 60
  let a194 := a193.bump b 12
  let a195 := a194.bump b 12
  let a196 := a190.minus a195
  let a197 := a84.times a196
  let a198 := a81.times (IntWord.const 0x2e90edd000)
  let a199 := a198.bump b 240
  let a200 := a199.bump b 60
  let a201 := a200.bump b 12
  let a202 := a201.bump b 1
  let a203 := a202.plus a197
  let a204 := a189.times a203
  let a205 := a186.times (IntWord.const 20)
  let a206 := a205.bump b 12
  let a207 := a206.plus a204
  let a208 := a17.times a207
  let a209 := IntWord.const rI
  let a210 := a209.times a3
  let a211 := a210.times a11
  let a212 := a90.minus a34
  let a213 := a1.times a98
  let a214 := a212.times (IntWord.const 0x1e8480)
  let a215 := a214.bump b 240
  let a216 := a215.bump b 12
  let a217 := a213.bump b 60
  let a218 := a216.plus a217
  let a219 := a218.bump b 1
  let a220 := a219.minus a195
  let a221 := a211.times a220
  let a222 := a208.bump b 1
  let a223 := a221.times (IntWord.const 0x38d7ea4c68000)
  let a224 := a223.bump b 60
  let a225 := a224.bump b 12
  let a226 := a222.plus a225
  let a227 := a147.bump b 1
  let a228 := a227.bump b 1
  let a229 := a226.times (IntWord.const 2)
  let a230 := a229.bump b 4
  let a231 := a230.bump b 4
  let a232 := a228.plus a231
  let a233 := a10.plus a125
  let a234 := a233.times a137
  let a235 := a39.times a27
  let a236 := a1.times a44
  let a237 := a236.bump b 4
  let a238 := a127.times (IntWord.const 0x186a0)
  let a239 := a238.bump b 60
  let a240 := a239.bump b 12
  let a241 := a237.plus a240
  let a242 := a1.times a17
  let a243 := a242.times a149
  let a244 := a241.times (IntWord.const 0x186a0)
  let a245 := a243.bump b 4
  let a246 := a244.plus a245
  let a247 := a235.times a246
  let a248 := a234.times (IntWord.const 0x3b9aca00)
  let a249 := a248.bump b 60
  let a250 := a249.minus a247
  let a251 := a44.bump b 240
  let a252 := a37.times (IntWord.const 0x186a0)
  let a253 := a252.bump b 60
  let a254 := a253.bump b 12
  let a255 := a251.minus a254
  let a256 := a127.times a75
  let a257 := a255.bump b 4
  let a258 := a256.times (IntWord.const 0xc350)
  let a259 := a258.bump b 240
  let a260 := a259.bump b 60
  let a261 := a260.bump b 12
  let a262 := a257.plus a261
  let a263 := a17.times a170
  let a264 := a262.times (IntWord.const 0x186a0)
  let a265 := a263.bump b 240
  let a266 := a265.bump b 4
  let a267 := a264.plus a266
  let a268 := a47.times a267
  let a269 := a268.times (IntWord.const 0x186a0)
  let a270 := a250.minus a269
  let a271 := a270.times a127
  let a272 := a271.times (IntWord.const 0x5d21dba000)
  let a273 := a272.bump b 60
  let a274 := a273.bump b 12
  let a275 := a274.bump b 12
  let a276 := a275.bump b 1
  let a277 := a276.bump b 1
  let a278 := a232.plus a277
  let a279 := a25.times a278
  let a280 := IntWord.const rP
  let a281 := a280.times a3
  let a282 := a6.minus a281
  let a283 := IntWord.const 0x124f9
  let a284 := IntWord.const rO
  let a285 := a284.times a3
  let a286 := a64.times a285
  let a287 := a283.times (IntWord.const 0x186a0)
  let a288 := a287.plus a286
  let a289 := a282.times a288
  let a290 := a289.times a25
  let a291 := a281.times a21
  let a292 := a291.times (IntWord.const 0x2540be400)
  let a293 := a290.plus a292
  let a294 := a17.times a293
  let a295 := a281.times a10
  let a296 := a295.times a17
  let a297 := a296.times a137
  let a298 := a297.times a127
  let a299 := a294.bump b 240
  let a300 := a299.bump b 4
  let a301 := a300.bump b 4
  let a302 := a298.times (IntWord.const 0x3b9aca00)
  let a303 := a302.bump b 60
  let a304 := a303.bump b 1
  let a305 := a301.plus a304
  let a306 := a305.times (IntWord.const 0x8e1bc9bf040000)
  let a307 := a306.bump b 60
  let a308 := a307.bump b 12
  let a309 := a308.bump b 12
  let a310 := a309.bump b 1
  let a311 := a310.bump b 1
  let a312 := a279.minus a311
  IntWord.pass b 480 a312

lemma lift1_ok (gY rJ rT capB gS gB gW gV gM rX rY rI rP rO : ℕ) : Proves 5 0x186a0 (lift1 gY rJ rT capB gS gB gW gV gM rX rY rI rP rO) (fun u => 0 ≤ ((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))*(0.31*u 0*u 2*(↑(capB)*u 2)+(u 2*u 1-u 2)*(1-(1-u 0)*(↑(gS)*0.00001*(1+u 2-u 2*u 1)+↑(gB)*0.00001))-(2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*(u 2-0.24999*(u 2*u 1))-(↑(gS)*0.00001+↑(gB)*0.00001*0.5)*((2*(↑(gW)*0.00001*u 2)*(↑(gV)*0.00001)+↑(gV)*0.00001*(↑(gV)*0.00001)*(1-u 2*u 1+u 0*u 2*(1.04+1.85*u 2)))*(1+u 2-u 2*u 1)+↑(gW)*0.00001*(↑(gW)*0.00001)*u 2*(↑(capB)*u 2))-↑(gM)*0.00001*(u 0*(2.05+u 3+1.9*(↑(capB)*u 2)))*u 3+(u 2*u 1*(↑(gS)*0.00001*(↑(rX)*0.00001)*(2*((1-u 0)*(1+u 2-u 2*u 1)-u 4)-(1-u 0+u 0*(u 2*u 1))*(↑(rX)*0.00001))+↑(gB)*0.00001*(↑(rY)*0.00001)*(1-u 0-u 2*u 1*0.5-u 4)+(2*(↑(gS)*0.00001)*(↑(rX)*0.00001)+↑(gB)*0.00001*(↑(rY)*0.00001))*(↑(gW)*0.00001*u 2+↑(gV)*0.00001*(1-u 2*u 1+u 0*u 2*(1.04+1.85*u 2)-u 4)))+↑(rI)*0.00001*u 4*(1-u 2*u 1-u 2+2*(u 0*u 2*(1.04+1.85*u 2))-u 4))+((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001+↑(gM)*0.00001)*(u 0*(2.05+u 3+1.9*(↑(capB)*u 2)))-↑(gS)*0.00001*u 0*(2*(1+u 2-u 2*u 1)+u 3+2*(u 2*u 1)*(↑(rX)*0.00001))-↑(gB)*0.00001*(1+u 2-u 2*u 1-(1-u 0)+u 3*0.5+u 2*u 1*(↑(rY)*0.00001)))*u 3)-(u 2*u 1*((1-↑(rP)*0.00001)*(0.75001+0.24999*(↑(rO)*0.00001))*((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))+↑(rP)*0.00001*(↑(rT)*0.00001*(u 2*u 1)*(1-u 4)))+↑(rP)*0.00001*(1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*(u 2*u 1)*(u 0*(2.05+u 3+1.9*(↑(capB)*u 2)))*u 3)) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![240,60,12,4,1]
  let b := 266
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := QR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p2 := QR.atom (x:=t) (s:=s) (b:=b) gY 1 (↑gY) (by simp)
  have p3 := QR.atom (x:=t) (s:=s) (b:=b) 1 0x186a0 0.00001 (by norm_num)
  have p4 := p2.mul p3
  have p5 := p1.mul p4
  have p6 := p0.scale 0x186a0
  have p7 := p6.add p5 (by decide +kernel)
  have p8 := QR.atom (x:=t) (s:=s) (b:=b) rJ 1 (↑rJ) (by simp)
  have p9 := p8.mul p3
  have p10 := p7.add p9 (by decide +kernel)
  have p11 := hr 4
  have p12 := p10.mul p11
  have p13 := QR.atom (x:=t) (s:=s) (b:=b) rT 1 (↑rT) (by simp)
  have p14 := p13.mul p3
  have p15 := hr 2
  have p16 := hr 1
  have p17 := p15.mul p16
  have p18 := p14.mul p17
  have p19 := p6.lift 4
  have p20 := p19.sub p11 (by decide +kernel)
  have p21 := p18.mul p20
  have p22 := p12.scale 0x2540be400
  have p23 := p22.lift 1
  have p24 := p23.lift 2
  have p25 := p24.add p21 (by decide +kernel)
  have p26 := QR.atom (x:=t) (s:=s) (b:=b) 31 100 0.31 (by norm_num)
  have p27 := hr 0
  have p28 := p26.mul p27
  have p29 := p28.mul p15
  have p30 := QR.atom (x:=t) (s:=s) (b:=b) capB 1 (↑capB) (by simp)
  have p31 := p30.mul p15
  have p32 := p29.mul p31
  have p33 := p15.scale 0x186a0
  have p34 := p33.lift 1
  have p35 := p17.sub p34 (by decide +kernel)
  have p36 := p6.lift 0
  have p37 := p36.sub p27 (by decide +kernel)
  have p38 := QR.atom (x:=t) (s:=s) (b:=b) gS 1 (↑gS) (by simp)
  have p39 := p38.mul p3
  have p40 := p6.lift 2
  have p41 := p40.add p15 (by decide +kernel)
  have p42 := p41.scale 0x186a0
  have p43 := p42.lift 1
  have p44 := p43.sub p17 (by decide +kernel)
  have p45 := p39.mul p44
  have p46 := QR.atom (x:=t) (s:=s) (b:=b) gB 1 (↑gB) (by simp)
  have p47 := p46.mul p3
  have p48 := p47.scale 0x2540be400
  have p49 := p48.lift 1
  have p50 := p49.lift 2
  have p51 := p45.add p50 (by decide +kernel)
  have p52 := p37.mul p51
  have p53 := p0.scale 0x56bc75e2d63100000
  have p54 := p53.lift 0
  have p55 := p54.lift 1
  have p56 := p55.lift 2
  have p57 := p56.sub p52 (by decide +kernel)
  have p58 := p35.mul p57
  have p59 := p32.scale 0x9184e72a000
  have p60 := p59.lift 1
  have p61 := p60.lift 1
  have p62 := p61.add p58 (by decide +kernel)
  have p63 := p5.add p9 (by decide +kernel)
  have p64 := QR.atom (x:=t) (s:=s) (b:=b) 0x61a7 0x186a0 0.24999 (by norm_num)
  have p65 := p64.mul p17
  have p66 := p15.scale 0x2540be400
  have p67 := p66.lift 1
  have p68 := p67.sub p65 (by decide +kernel)
  have p69 := p63.mul p68
  have p70 := p69.scale 0x2540be400
  have p71 := p70.lift 0
  have p72 := p71.lift 1
  have p73 := p72.lift 2
  have p74 := p62.sub p73 (by decide +kernel)
  have p75 := QR.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p76 := p47.mul p75
  have p77 := p39.scale 2
  have p78 := p77.add p76 (by decide +kernel)
  have p79 := QR.atom (x:=t) (s:=s) (b:=b) gW 1 (↑gW) (by simp)
  have p80 := p79.mul p3
  have p81 := p80.mul p15
  have p82 := p1.mul p81
  have p83 := QR.atom (x:=t) (s:=s) (b:=b) gV 1 (↑gV) (by simp)
  have p84 := p83.mul p3
  have p85 := p82.mul p84
  have p86 := p84.mul p84
  have p87 := p0.scale 0x2540be400
  have p88 := p87.lift 1
  have p89 := p88.lift 2
  have p90 := p89.sub p17 (by decide +kernel)
  have p91 := p27.mul p15
  have p92 := QR.atom (x:=t) (s:=s) (b:=b) 26 25 1.04 (by norm_num)
  have p93 := QR.atom (x:=t) (s:=s) (b:=b) 37 20 1.85 (by norm_num)
  have p94 := p93.mul p15
  have p95 := p92.scale 0x13880
  have p96 := p95.lift 2
  have p97 := p96.add p94 (by decide +kernel)
  have p98 := p91.mul p97
  have p99 := p90.scale 0x1e8480
  have p100 := p99.lift 0
  have p101 := p100.lift 2
  have p102 := p98.lift 1
  have p103 := p101.add p102 (by decide +kernel)
  have p104 := p86.mul p103
  have p105 := p85.scale 0x2e90edd000
  have p106 := p105.lift 0
  have p107 := p106.lift 1
  have p108 := p107.lift 2
  have p109 := p108.add p104 (by decide +kernel)
  have p110 := p109.mul p44
  have p111 := p80.mul p80
  have p112 := p111.mul p15
  have p113 := p112.mul p31
  have p114 := p113.scale 0x470de4df820000
  have p115 := p114.lift 0
  have p116 := p115.lift 1
  have p117 := p116.lift 1
  have p118 := p117.lift 2
  have p119 := p110.add p118 (by decide +kernel)
  have p120 := p78.mul p119
  have p121 := p74.scale 0x5d21dba000
  have p122 := p121.lift 2
  have p123 := p122.sub p120 (by decide +kernel)
  have p124 := QR.atom (x:=t) (s:=s) (b:=b) gM 1 (↑gM) (by simp)
  have p125 := p124.mul p3
  have p126 := QR.atom (x:=t) (s:=s) (b:=b) 41 20 2.05 (by norm_num)
  have p127 := hr 3
  have p128 := p126.scale 0x1388
  have p129 := p128.lift 3
  have p130 := p129.add p127 (by decide +kernel)
  have p131 := QR.atom (x:=t) (s:=s) (b:=b) 19 10 1.9 (by norm_num)
  have p132 := p131.mul p31
  have p133 := p130.scale 10
  have p134 := p133.lift 2
  have p135 := p132.lift 3
  have p136 := p134.add p135 (by decide +kernel)
  have p137 := p27.mul p136
  have p138 := p125.mul p137
  have p139 := p138.mul p127
  have p140 := p123.lift 3
  have p141 := p140.lift 3
  have p142 := p139.scale 0x15af1d78b58c400000
  have p143 := p142.lift 1
  have p144 := p143.lift 1
  have p145 := p144.lift 2
  have p146 := p145.lift 2
  have p147 := p141.sub p146 (by decide +kernel)
  have p148 := QR.atom (x:=t) (s:=s) (b:=b) rX 1 (↑rX) (by simp)
  have p149 := p148.mul p3
  have p150 := p39.mul p149
  have p151 := p37.mul p44
  have p152 := p151.lift 4
  have p153 := p11.scale 0x2540be400
  have p154 := p153.lift 0
  have p155 := p154.lift 1
  have p156 := p155.lift 2
  have p157 := p152.sub p156 (by decide +kernel)
  have p158 := p1.mul p157
  have p159 := p27.mul p17
  have p160 := p37.scale 0x2540be400
  have p161 := p160.lift 1
  have p162 := p161.lift 2
  have p163 := p162.add p159 (by decide +kernel)
  have p164 := p163.mul p149
  have p165 := p158.scale 0x186a0
  have p166 := p164.lift 4
  have p167 := p165.sub p166 (by decide +kernel)
  have p168 := p150.mul p167
  have p169 := QR.atom (x:=t) (s:=s) (b:=b) rY 1 (↑rY) (by simp)
  have p170 := p169.mul p3
  have p171 := p47.mul p170
  have p172 := p17.mul p75
  have p173 := p37.scale 0x30d40
  have p174 := p173.lift 1
  have p175 := p174.lift 2
  have p176 := p172.lift 0
  have p177 := p175.sub p176 (by decide +kernel)
  have p178 := p177.lift 4
  have p179 := p11.scale 0x30d40
  have p180 := p179.lift 0
  have p181 := p180.lift 1
  have p182 := p181.lift 2
  have p183 := p178.sub p182 (by decide +kernel)
  have p184 := p171.mul p183
  have p185 := p184.scale 0x12a05f200
  have p186 := p168.add p185 (by decide +kernel)
  have p187 := p1.mul p39
  have p188 := p187.mul p149
  have p189 := p188.add p171 (by decide +kernel)
  have p190 := p103.lift 4
  have p191 := p11.scale 0x2e90edd000
  have p192 := p191.lift 0
  have p193 := p192.lift 1
  have p194 := p193.lift 2
  have p195 := p194.lift 2
  have p196 := p190.sub p195 (by decide +kernel)
  have p197 := p84.mul p196
  have p198 := p81.scale 0x2e90edd000
  have p199 := p198.lift 0
  have p200 := p199.lift 1
  have p201 := p200.lift 2
  have p202 := p201.lift 4
  have p203 := p202.add p197 (by decide +kernel)
  have p204 := p189.mul p203
  have p205 := p186.scale 20
  have p206 := p205.lift 2
  have p207 := p206.add p204 (by decide +kernel)
  have p208 := p17.mul p207
  have p209 := QR.atom (x:=t) (s:=s) (b:=b) rI 1 (↑rI) (by simp)
  have p210 := p209.mul p3
  have p211 := p210.mul p11
  have p212 := p90.sub p34 (by decide +kernel)
  have p213 := p1.mul p98
  have p214 := p212.scale 0x1e8480
  have p215 := p214.lift 0
  have p216 := p215.lift 2
  have p217 := p213.lift 1
  have p218 := p216.add p217 (by decide +kernel)
  have p219 := p218.lift 4
  have p220 := p219.sub p195 (by decide +kernel)
  have p221 := p211.mul p220
  have p222 := p208.lift 4
  have p223 := p221.scale 0x38d7ea4c68000
  have p224 := p223.lift 1
  have p225 := p224.lift 2
  have p226 := p222.add p225 (by decide +kernel)
  have p227 := p147.lift 4
  have p228 := p227.lift 4
  have p229 := p226.scale 2
  have p230 := p229.lift 3
  have p231 := p230.lift 3
  have p232 := p228.add p231 (by decide +kernel)
  have p233 := p10.add p125 (by decide +kernel)
  have p234 := p233.mul p137
  have p235 := p39.mul p27
  have p236 := p1.mul p44
  have p237 := p236.lift 3
  have p238 := p127.scale 0x186a0
  have p239 := p238.lift 1
  have p240 := p239.lift 2
  have p241 := p237.add p240 (by decide +kernel)
  have p242 := p1.mul p17
  have p243 := p242.mul p149
  have p244 := p241.scale 0x186a0
  have p245 := p243.lift 3
  have p246 := p244.add p245 (by decide +kernel)
  have p247 := p235.mul p246
  have p248 := p234.scale 0x3b9aca00
  have p249 := p248.lift 1
  have p250 := p249.sub p247 (by decide +kernel)
  have p251 := p44.lift 0
  have p252 := p37.scale 0x186a0
  have p253 := p252.lift 1
  have p254 := p253.lift 2
  have p255 := p251.sub p254 (by decide +kernel)
  have p256 := p127.mul p75
  have p257 := p255.lift 3
  have p258 := p256.scale 0xc350
  have p259 := p258.lift 0
  have p260 := p259.lift 1
  have p261 := p260.lift 2
  have p262 := p257.add p261 (by decide +kernel)
  have p263 := p17.mul p170
  have p264 := p262.scale 0x186a0
  have p265 := p263.lift 0
  have p266 := p265.lift 3
  have p267 := p264.add p266 (by decide +kernel)
  have p268 := p47.mul p267
  have p269 := p268.scale 0x186a0
  have p270 := p250.sub p269 (by decide +kernel)
  have p271 := p270.mul p127
  have p272 := p271.scale 0x5d21dba000
  have p273 := p272.lift 1
  have p274 := p273.lift 2
  have p275 := p274.lift 2
  have p276 := p275.lift 4
  have p277 := p276.lift 4
  have p278 := p232.add p277 (by decide +kernel)
  have p279 := p25.mul p278
  have p280 := QR.atom (x:=t) (s:=s) (b:=b) rP 1 (↑rP) (by simp)
  have p281 := p280.mul p3
  have p282 := p6.sub p281 (by decide +kernel)
  have p283 := QR.atom (x:=t) (s:=s) (b:=b) 0x124f9 0x186a0 0.75001 (by norm_num)
  have p284 := QR.atom (x:=t) (s:=s) (b:=b) rO 1 (↑rO) (by simp)
  have p285 := p284.mul p3
  have p286 := p64.mul p285
  have p287 := p283.scale 0x186a0
  have p288 := p287.add p286 (by decide +kernel)
  have p289 := p282.mul p288
  have p290 := p289.mul p25
  have p291 := p281.mul p21
  have p292 := p291.scale 0x2540be400
  have p293 := p290.add p292 (by decide +kernel)
  have p294 := p17.mul p293
  have p295 := p281.mul p10
  have p296 := p295.mul p17
  have p297 := p296.mul p137
  have p298 := p297.mul p127
  have p299 := p294.lift 0
  have p300 := p299.lift 3
  have p301 := p300.lift 3
  have p302 := p298.scale 0x3b9aca00
  have p303 := p302.lift 1
  have p304 := p303.lift 4
  have p305 := p301.add p304 (by decide +kernel)
  have p306 := p305.scale 0x8e1bc9bf040000
  have p307 := p306.lift 1
  have p308 := p307.lift 2
  have p309 := p308.lift 2
  have p310 := p309.lift 4
  have p311 := p310.lift 4
  have p312 := p279.sub p311 (by decide +kernel)
  refine p312.yes (m:=480) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=240) rfl ?_
  refine Grid.next (n:=60) rfl ?_
  refine Grid.next (n:=12) rfl ?_
  refine Grid.next (n:=4) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def lift2 (gY rJ rT gM capB gS rX gB rY rP rO : ℕ) (B : Block 5) : Bool :=
  let b := 188
  let a0 := IntWord.const 1
  let a1 := IntWord.const 2
  let a2 := IntWord.const gY
  let a3 := IntWord.const 1
  let a4 := a2.times a3
  let a5 := a1.times a4
  let a6 := a0.times (IntWord.const 0x186a0)
  let a7 := a6.plus a5
  let a8 := IntWord.const rJ
  let a9 := a8.times a3
  let a10 := a7.plus a9
  let a11 := IntWord.aff b 1 (B 4).1 (B 4).2
  let a12 := a10.times a11
  let a13 := IntWord.const rT
  let a14 := a13.times a3
  let a15 := IntWord.aff b 4 (B 2).1 (B 2).2
  let a16 := IntWord.aff b 12 (B 1).1 (B 1).2
  let a17 := a15.times a16
  let a18 := a14.times a17
  let a19 := a6.bump b 1
  let a20 := a19.minus a11
  let a21 := a18.times a20
  let a22 := a12.times (IntWord.const 0x2540be400)
  let a23 := a22.bump b 12
  let a24 := a23.bump b 4
  let a25 := a24.plus a21
  let a26 := IntWord.const gM
  let a27 := a26.times a3
  let a28 := a27.plus a4
  let a29 := IntWord.aff b 24 (B 0).1 (B 0).2
  let a30 := IntWord.const 41
  let a31 := IntWord.aff b 2 (B 3).1 (B 3).2
  let a32 := a30.times (IntWord.const 0x1388)
  let a33 := a32.bump b 2
  let a34 := a33.plus a31
  let a35 := IntWord.const 19
  let a36 := IntWord.const capB
  let a37 := a36.times a15
  let a38 := a35.times a37
  let a39 := a34.times (IntWord.const 10)
  let a40 := a39.bump b 4
  let a41 := a38.bump b 2
  let a42 := a40.plus a41
  let a43 := a29.times a42
  let a44 := a28.times a43
  let a45 := IntWord.const gS
  let a46 := a45.times a3
  let a47 := IntWord.const rX
  let a48 := a47.times a3
  let a49 := a46.times a48
  let a50 := a49.times a29
  let a51 := a6.bump b 4
  let a52 := a51.plus a15
  let a53 := a1.times a52
  let a54 := a53.bump b 2
  let a55 := a31.bump b 4
  let a56 := a54.plus a55
  let a57 := a50.times a56
  let a58 := a44.times (IntWord.const 0x2710)
  let a59 := a58.minus a57
  let a60 := IntWord.const gB
  let a61 := a60.times a3
  let a62 := IntWord.const rY
  let a63 := a62.times a3
  let a64 := a61.times a63
  let a65 := a15.bump b 24
  let a66 := a29.bump b 4
  let a67 := a65.plus a66
  let a68 := IntWord.const 1
  let a69 := a31.times a68
  let a70 := a67.times (IntWord.const 2)
  let a71 := a70.bump b 2
  let a72 := a69.bump b 24
  let a73 := a72.bump b 4
  let a74 := a71.plus a73
  let a75 := a64.times a74
  let a76 := a75.times (IntWord.const 0xc350)
  let a77 := a59.minus a76
  let a78 := a25.times a77
  let a79 := IntWord.const rP
  let a80 := a79.times a3
  let a81 := a6.minus a80
  let a82 := IntWord.const rO
  let a83 := a82.times a3
  let a84 := a68.times a83
  let a85 := a68.times (IntWord.const 0x186a0)
  let a86 := a85.plus a84
  let a87 := a81.times a86
  let a88 := a87.times a25
  let a89 := a80.times a21
  let a90 := a89.times (IntWord.const 0x30d40)
  let a91 := a88.plus a90
  let a92 := a91.times a43
  let a93 := a78.times (IntWord.const 20)
  let a94 := a93.plus a92
  IntWord.pass b 48 a94

lemma lift2_ok (gY rJ rT gM capB gS rX gB rY rP rO : ℕ) : Proves 5 0x186a0 (lift2 gY rJ rT gM capB gS rX gB rY rP rO) (fun u => 0 ≤ ((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))*((↑(gM)*0.00001+↑(gY)*0.00001)*(u 0*(2.05+u 3+1.9*(↑(capB)*u 2)))-↑(gS)*0.00001*(↑(rX)*0.00001)*u 0*(2*(1+u 2)+u 3)-↑(gB)*0.00001*(↑(rY)*0.00001)*(u 2+u 0+u 3*0.5))+((1-↑(rP)*0.00001)*(0.5+0.5*(↑(rO)*0.00001))*((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))+↑(rP)*0.00001*(↑(rT)*0.00001*(u 2*u 1)*(1-u 4)))*(u 0*(2.05+u 3+1.9*(↑(capB)*u 2)))) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![24,12,4,2,1]
  let b := 188
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := QR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p2 := QR.atom (x:=t) (s:=s) (b:=b) gY 1 (↑gY) (by simp)
  have p3 := QR.atom (x:=t) (s:=s) (b:=b) 1 0x186a0 0.00001 (by norm_num)
  have p4 := p2.mul p3
  have p5 := p1.mul p4
  have p6 := p0.scale 0x186a0
  have p7 := p6.add p5 (by decide +kernel)
  have p8 := QR.atom (x:=t) (s:=s) (b:=b) rJ 1 (↑rJ) (by simp)
  have p9 := p8.mul p3
  have p10 := p7.add p9 (by decide +kernel)
  have p11 := hr 4
  have p12 := p10.mul p11
  have p13 := QR.atom (x:=t) (s:=s) (b:=b) rT 1 (↑rT) (by simp)
  have p14 := p13.mul p3
  have p15 := hr 2
  have p16 := hr 1
  have p17 := p15.mul p16
  have p18 := p14.mul p17
  have p19 := p6.lift 4
  have p20 := p19.sub p11 (by decide +kernel)
  have p21 := p18.mul p20
  have p22 := p12.scale 0x2540be400
  have p23 := p22.lift 1
  have p24 := p23.lift 2
  have p25 := p24.add p21 (by decide +kernel)
  have p26 := QR.atom (x:=t) (s:=s) (b:=b) gM 1 (↑gM) (by simp)
  have p27 := p26.mul p3
  have p28 := p27.add p4 (by decide +kernel)
  have p29 := hr 0
  have p30 := QR.atom (x:=t) (s:=s) (b:=b) 41 20 2.05 (by norm_num)
  have p31 := hr 3
  have p32 := p30.scale 0x1388
  have p33 := p32.lift 3
  have p34 := p33.add p31 (by decide +kernel)
  have p35 := QR.atom (x:=t) (s:=s) (b:=b) 19 10 1.9 (by norm_num)
  have p36 := QR.atom (x:=t) (s:=s) (b:=b) capB 1 (↑capB) (by simp)
  have p37 := p36.mul p15
  have p38 := p35.mul p37
  have p39 := p34.scale 10
  have p40 := p39.lift 2
  have p41 := p38.lift 3
  have p42 := p40.add p41 (by decide +kernel)
  have p43 := p29.mul p42
  have p44 := p28.mul p43
  have p45 := QR.atom (x:=t) (s:=s) (b:=b) gS 1 (↑gS) (by simp)
  have p46 := p45.mul p3
  have p47 := QR.atom (x:=t) (s:=s) (b:=b) rX 1 (↑rX) (by simp)
  have p48 := p47.mul p3
  have p49 := p46.mul p48
  have p50 := p49.mul p29
  have p51 := p6.lift 2
  have p52 := p51.add p15 (by decide +kernel)
  have p53 := p1.mul p52
  have p54 := p53.lift 3
  have p55 := p31.lift 2
  have p56 := p54.add p55 (by decide +kernel)
  have p57 := p50.mul p56
  have p58 := p44.scale 0x2710
  have p59 := p58.sub p57 (by decide +kernel)
  have p60 := QR.atom (x:=t) (s:=s) (b:=b) gB 1 (↑gB) (by simp)
  have p61 := p60.mul p3
  have p62 := QR.atom (x:=t) (s:=s) (b:=b) rY 1 (↑rY) (by simp)
  have p63 := p62.mul p3
  have p64 := p61.mul p63
  have p65 := p15.lift 0
  have p66 := p29.lift 2
  have p67 := p65.add p66 (by decide +kernel)
  have p68 := QR.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p69 := p31.mul p68
  have p70 := p67.scale 2
  have p71 := p70.lift 3
  have p72 := p69.lift 0
  have p73 := p72.lift 2
  have p74 := p71.add p73 (by decide +kernel)
  have p75 := p64.mul p74
  have p76 := p75.scale 0xc350
  have p77 := p59.sub p76 (by decide +kernel)
  have p78 := p25.mul p77
  have p79 := QR.atom (x:=t) (s:=s) (b:=b) rP 1 (↑rP) (by simp)
  have p80 := p79.mul p3
  have p81 := p6.sub p80 (by decide +kernel)
  have p82 := QR.atom (x:=t) (s:=s) (b:=b) rO 1 (↑rO) (by simp)
  have p83 := p82.mul p3
  have p84 := p68.mul p83
  have p85 := p68.scale 0x186a0
  have p86 := p85.add p84 (by decide +kernel)
  have p87 := p81.mul p86
  have p88 := p87.mul p25
  have p89 := p80.mul p21
  have p90 := p89.scale 0x30d40
  have p91 := p88.add p90 (by decide +kernel)
  have p92 := p91.mul p43
  have p93 := p78.scale 20
  have p94 := p93.add p92 (by decide +kernel)
  refine p94.yes (m:=48) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=24) rfl ?_
  refine Grid.next (n:=12) rfl ?_
  refine Grid.next (n:=4) rfl ?_
  refine Grid.next (n:=2) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def lift3 (gY rJ rT gH gS gB gW rX rY gV rI rP rO : ℕ) (B : Block 5) : Bool :=
  let b := 230
  let a0 := IntWord.const 1
  let a1 := IntWord.const 2
  let a2 := IntWord.const gY
  let a3 := IntWord.const 1
  let a4 := a2.times a3
  let a5 := a1.times a4
  let a6 := a0.times (IntWord.const 0x186a0)
  let a7 := a6.plus a5
  let a8 := IntWord.const rJ
  let a9 := a8.times a3
  let a10 := a7.plus a9
  let a11 := IntWord.aff b 1 (B 4).1 (B 4).2
  let a12 := a10.times a11
  let a13 := IntWord.const rT
  let a14 := a13.times a3
  let a15 := IntWord.aff b 6 (B 2).1 (B 2).2
  let a16 := IntWord.aff b 30 (B 1).1 (B 1).2
  let a17 := a15.times a16
  let a18 := a14.times a17
  let a19 := a6.bump b 1
  let a20 := a19.minus a11
  let a21 := a18.times a20
  let a22 := a12.times (IntWord.const 0x2540be400)
  let a23 := a22.bump b 30
  let a24 := a23.bump b 6
  let a25 := a24.plus a21
  let a26 := IntWord.const gH
  let a27 := a26.times a3
  let a28 := IntWord.const gS
  let a29 := a28.times a3
  let a30 := IntWord.const gB
  let a31 := a30.times a3
  let a32 := IntWord.const 1
  let a33 := a31.times a32
  let a34 := a29.times (IntWord.const 2)
  let a35 := a34.plus a33
  let a36 := IntWord.const gW
  let a37 := a36.times a3
  let a38 := a35.times a37
  let a39 := a38.times a37
  let a40 := a39.times a15
  let a41 := a27.times (IntWord.const 0x71afd498d0000)
  let a42 := a41.bump b 6
  let a43 := a42.plus a40
  let a44 := IntWord.const 52
  let a45 := IntWord.aff b 90 (B 0).1 (B 0).2
  let a46 := a44.times a45
  let a47 := IntWord.const 5
  let a48 := IntWord.const 9
  let a49 := IntWord.aff b 3 (B 3).1 (B 3).2
  let a50 := a48.times a49
  let a51 := a47.times (IntWord.const 0x3d090)
  let a52 := a51.bump b 3
  let a53 := a52.minus a50
  let a54 := a53.times a15
  let a55 := a54.times a15
  let a56 := a46.times (IntWord.const 0x77359400)
  let a57 := a56.bump b 6
  let a58 := a57.bump b 6
  let a59 := a58.bump b 3
  let a60 := a55.bump b 90
  let a61 := a59.plus a60
  let a62 := a61.times a4
  let a63 := a43.times (IntWord.const 5)
  let a64 := a63.bump b 90
  let a65 := a64.bump b 6
  let a66 := a65.bump b 3
  let a67 := a62.times (IntWord.const 2)
  let a68 := a66.plus a67
  let a69 := a1.times a29
  let a70 := IntWord.const rX
  let a71 := a70.times a3
  let a72 := a69.times a71
  let a73 := IntWord.const rY
  let a74 := a73.times a3
  let a75 := a31.times a74
  let a76 := a72.plus a75
  let a77 := IntWord.const gV
  let a78 := a77.times a3
  let a79 := a76.times a78
  let a80 := a79.times (IntWord.const 0xf4240)
  let a81 := a80.bump b 90
  let a82 := a81.bump b 6
  let a83 := a82.bump b 6
  let a84 := a83.bump b 3
  let a85 := a68.minus a84
  let a86 := a17.times a85
  let a87 := IntWord.const rI
  let a88 := a87.times a3
  let a89 := a88.times a11
  let a90 := a86.bump b 1
  let a91 := a89.times (IntWord.const 0x3635c9adc5dea00000)
  let a92 := a91.bump b 90
  let a93 := a92.bump b 30
  let a94 := a93.bump b 6
  let a95 := a94.bump b 6
  let a96 := a95.bump b 6
  let a97 := a96.bump b 3
  let a98 := a90.minus a97
  let a99 := a25.times a98
  let a100 := IntWord.const rP
  let a101 := a100.times a3
  let a102 := a6.minus a101
  let a103 := IntWord.const rO
  let a104 := a103.times a3
  let a105 := a32.times a104
  let a106 := a32.times (IntWord.const 0x186a0)
  let a107 := a106.plus a105
  let a108 := a102.times a107
  let a109 := a108.times a25
  let a110 := a101.times a21
  let a111 := a110.times (IntWord.const 0x30d40)
  let a112 := a109.plus a111
  let a113 := a112.times a61
  let a114 := a113.times a17
  let a115 := a99.times (IntWord.const 0x186a0)
  let a116 := a114.bump b 1
  let a117 := a115.plus a116
  IntWord.pass b 180 a117

lemma lift3_ok (gY rJ rT gH gS gB gW rX rY gV rI rP rO : ℕ) : Proves 5 0x186a0 (lift3 gY rJ rT gH gS gB gW rX rY gV rI rP rO) (fun u => 0 ≤ ((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))*(u 2*u 1*(↑(gH)*0.00001+(↑(gS)*0.00001+↑(gB)*0.00001*0.5)*(↑(gW)*0.00001)*(↑(gW)*0.00001)*u 2+(2.08*u 0+(2.5-1.8*u 3)*u 2*u 2)*(↑(gY)*0.00001)-(2*(↑(gS)*0.00001)*(↑(rX)*0.00001)+↑(gB)*0.00001*(↑(rY)*0.00001))*(↑(gV)*0.00001))-↑(rI)*0.00001*u 4)+((1-↑(rP)*0.00001)*(0.5+0.5*(↑(rO)*0.00001))*((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))+↑(rP)*0.00001*(↑(rT)*0.00001*(u 2*u 1)*(1-u 4)))*(2.08*u 0+(2.5-1.8*u 3)*u 2*u 2)*(u 2*u 1)) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![90,30,6,3,1]
  let b := 230
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := QR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p2 := QR.atom (x:=t) (s:=s) (b:=b) gY 1 (↑gY) (by simp)
  have p3 := QR.atom (x:=t) (s:=s) (b:=b) 1 0x186a0 0.00001 (by norm_num)
  have p4 := p2.mul p3
  have p5 := p1.mul p4
  have p6 := p0.scale 0x186a0
  have p7 := p6.add p5 (by decide +kernel)
  have p8 := QR.atom (x:=t) (s:=s) (b:=b) rJ 1 (↑rJ) (by simp)
  have p9 := p8.mul p3
  have p10 := p7.add p9 (by decide +kernel)
  have p11 := hr 4
  have p12 := p10.mul p11
  have p13 := QR.atom (x:=t) (s:=s) (b:=b) rT 1 (↑rT) (by simp)
  have p14 := p13.mul p3
  have p15 := hr 2
  have p16 := hr 1
  have p17 := p15.mul p16
  have p18 := p14.mul p17
  have p19 := p6.lift 4
  have p20 := p19.sub p11 (by decide +kernel)
  have p21 := p18.mul p20
  have p22 := p12.scale 0x2540be400
  have p23 := p22.lift 1
  have p24 := p23.lift 2
  have p25 := p24.add p21 (by decide +kernel)
  have p26 := QR.atom (x:=t) (s:=s) (b:=b) gH 1 (↑gH) (by simp)
  have p27 := p26.mul p3
  have p28 := QR.atom (x:=t) (s:=s) (b:=b) gS 1 (↑gS) (by simp)
  have p29 := p28.mul p3
  have p30 := QR.atom (x:=t) (s:=s) (b:=b) gB 1 (↑gB) (by simp)
  have p31 := p30.mul p3
  have p32 := QR.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p33 := p31.mul p32
  have p34 := p29.scale 2
  have p35 := p34.add p33 (by decide +kernel)
  have p36 := QR.atom (x:=t) (s:=s) (b:=b) gW 1 (↑gW) (by simp)
  have p37 := p36.mul p3
  have p38 := p35.mul p37
  have p39 := p38.mul p37
  have p40 := p39.mul p15
  have p41 := p27.scale 0x71afd498d0000
  have p42 := p41.lift 2
  have p43 := p42.add p40 (by decide +kernel)
  have p44 := QR.atom (x:=t) (s:=s) (b:=b) 52 25 2.08 (by norm_num)
  have p45 := hr 0
  have p46 := p44.mul p45
  have p47 := QR.atom (x:=t) (s:=s) (b:=b) 5 2 2.5 (by norm_num)
  have p48 := QR.atom (x:=t) (s:=s) (b:=b) 9 5 1.8 (by norm_num)
  have p49 := hr 3
  have p50 := p48.mul p49
  have p51 := p47.scale 0x3d090
  have p52 := p51.lift 3
  have p53 := p52.sub p50 (by decide +kernel)
  have p54 := p53.mul p15
  have p55 := p54.mul p15
  have p56 := p46.scale 0x77359400
  have p57 := p56.lift 2
  have p58 := p57.lift 2
  have p59 := p58.lift 3
  have p60 := p55.lift 0
  have p61 := p59.add p60 (by decide +kernel)
  have p62 := p61.mul p4
  have p63 := p43.scale 5
  have p64 := p63.lift 0
  have p65 := p64.lift 2
  have p66 := p65.lift 3
  have p67 := p62.scale 2
  have p68 := p66.add p67 (by decide +kernel)
  have p69 := p1.mul p29
  have p70 := QR.atom (x:=t) (s:=s) (b:=b) rX 1 (↑rX) (by simp)
  have p71 := p70.mul p3
  have p72 := p69.mul p71
  have p73 := QR.atom (x:=t) (s:=s) (b:=b) rY 1 (↑rY) (by simp)
  have p74 := p73.mul p3
  have p75 := p31.mul p74
  have p76 := p72.add p75 (by decide +kernel)
  have p77 := QR.atom (x:=t) (s:=s) (b:=b) gV 1 (↑gV) (by simp)
  have p78 := p77.mul p3
  have p79 := p76.mul p78
  have p80 := p79.scale 0xf4240
  have p81 := p80.lift 0
  have p82 := p81.lift 2
  have p83 := p82.lift 2
  have p84 := p83.lift 3
  have p85 := p68.sub p84 (by decide +kernel)
  have p86 := p17.mul p85
  have p87 := QR.atom (x:=t) (s:=s) (b:=b) rI 1 (↑rI) (by simp)
  have p88 := p87.mul p3
  have p89 := p88.mul p11
  have p90 := p86.lift 4
  have p91 := p89.scale 0x3635c9adc5dea00000
  have p92 := p91.lift 0
  have p93 := p92.lift 1
  have p94 := p93.lift 2
  have p95 := p94.lift 2
  have p96 := p95.lift 2
  have p97 := p96.lift 3
  have p98 := p90.sub p97 (by decide +kernel)
  have p99 := p25.mul p98
  have p100 := QR.atom (x:=t) (s:=s) (b:=b) rP 1 (↑rP) (by simp)
  have p101 := p100.mul p3
  have p102 := p6.sub p101 (by decide +kernel)
  have p103 := QR.atom (x:=t) (s:=s) (b:=b) rO 1 (↑rO) (by simp)
  have p104 := p103.mul p3
  have p105 := p32.mul p104
  have p106 := p32.scale 0x186a0
  have p107 := p106.add p105 (by decide +kernel)
  have p108 := p102.mul p107
  have p109 := p108.mul p25
  have p110 := p101.mul p21
  have p111 := p110.scale 0x30d40
  have p112 := p109.add p111 (by decide +kernel)
  have p113 := p112.mul p61
  have p114 := p113.mul p17
  have p115 := p99.scale 0x186a0
  have p116 := p114.lift 4
  have p117 := p115.add p116 (by decide +kernel)
  refine p117.yes (m:=180) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=90) rfl ?_
  refine Grid.next (n:=30) rfl ?_
  refine Grid.next (n:=6) rfl ?_
  refine Grid.next (n:=3) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def lift4 (gY rJ rT gH gS gB gW rI rP : ℕ) (B : Block 5) : Bool :=
  let b := 171
  let a0 := IntWord.const 1
  let a1 := IntWord.const 2
  let a2 := IntWord.const gY
  let a3 := IntWord.const 1
  let a4 := a2.times a3
  let a5 := a1.times a4
  let a6 := a0.times (IntWord.const 0x186a0)
  let a7 := a6.plus a5
  let a8 := IntWord.const rJ
  let a9 := a8.times a3
  let a10 := a7.plus a9
  let a11 := IntWord.aff b 1 (B 4).1 (B 4).2
  let a12 := a10.times a11
  let a13 := IntWord.const rT
  let a14 := a13.times a3
  let a15 := IntWord.aff b 4 (B 2).1 (B 2).2
  let a16 := IntWord.aff b 16 (B 1).1 (B 1).2
  let a17 := a15.times a16
  let a18 := a14.times a17
  let a19 := a6.bump b 1
  let a20 := a19.minus a11
  let a21 := a18.times a20
  let a22 := a12.times (IntWord.const 0x2540be400)
  let a23 := a22.bump b 16
  let a24 := a23.bump b 4
  let a25 := a24.plus a21
  let a26 := IntWord.const gH
  let a27 := a26.times a3
  let a28 := IntWord.const gS
  let a29 := a28.times a3
  let a30 := IntWord.const gB
  let a31 := a30.times a3
  let a32 := IntWord.const 1
  let a33 := a31.times a32
  let a34 := a29.times (IntWord.const 2)
  let a35 := a34.plus a33
  let a36 := IntWord.const gW
  let a37 := a36.times a3
  let a38 := a35.times a37
  let a39 := a38.times a37
  let a40 := a39.times a15
  let a41 := a27.times (IntWord.const 0x71afd498d0000)
  let a42 := a41.bump b 4
  let a43 := a42.plus a40
  let a44 := IntWord.const 52
  let a45 := IntWord.aff b 32 (B 0).1 (B 0).2
  let a46 := a44.times a45
  let a47 := IntWord.const 5
  let a48 := IntWord.const 9
  let a49 := IntWord.aff b 2 (B 3).1 (B 3).2
  let a50 := a48.times a49
  let a51 := a47.times (IntWord.const 0x3d090)
  let a52 := a51.bump b 2
  let a53 := a52.minus a50
  let a54 := a53.times a15
  let a55 := a54.times a15
  let a56 := a46.times (IntWord.const 0x77359400)
  let a57 := a56.bump b 4
  let a58 := a57.bump b 4
  let a59 := a58.bump b 2
  let a60 := a55.bump b 32
  let a61 := a59.plus a60
  let a62 := a61.times a10
  let a63 := a43.times (IntWord.const 5)
  let a64 := a63.bump b 32
  let a65 := a64.bump b 4
  let a66 := a65.bump b 2
  let a67 := a62.times (IntWord.const 2)
  let a68 := a66.plus a67
  let a69 := IntWord.const rI
  let a70 := a69.times a3
  let a71 := a70.times (IntWord.const 0x2386f26fc10000)
  let a72 := a71.bump b 32
  let a73 := a72.bump b 4
  let a74 := a73.bump b 4
  let a75 := a74.bump b 2
  let a76 := a68.minus a75
  let a77 := a25.times a76
  let a78 := IntWord.const rP
  let a79 := a78.times a3
  let a80 := a79.times a10
  let a81 := a80.times a17
  let a82 := a81.times a61
  let a83 := a82.times (IntWord.const 0x30d40)
  let a84 := a83.bump b 1
  let a85 := a77.minus a84
  IntWord.pass b 64 a85

lemma lift4_ok (gY rJ rT gH gS gB gW rI rP : ℕ) : Proves 5 0x186a0 (lift4 gY rJ rT gH gS gB gW rI rP) (fun u => 0 ≤ ((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))*(↑(gH)*0.00001+(↑(gS)*0.00001+↑(gB)*0.00001*0.5)*(↑(gW)*0.00001)*(↑(gW)*0.00001)*u 2+(2.08*u 0+(2.5-1.8*u 3)*u 2*u 2)*(1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)-↑(rI)*0.00001)-↑(rP)*0.00001*(1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*(u 2*u 1)*(2.08*u 0+(2.5-1.8*u 3)*u 2*u 2)) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![32,16,4,2,1]
  let b := 171
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := QR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p2 := QR.atom (x:=t) (s:=s) (b:=b) gY 1 (↑gY) (by simp)
  have p3 := QR.atom (x:=t) (s:=s) (b:=b) 1 0x186a0 0.00001 (by norm_num)
  have p4 := p2.mul p3
  have p5 := p1.mul p4
  have p6 := p0.scale 0x186a0
  have p7 := p6.add p5 (by decide +kernel)
  have p8 := QR.atom (x:=t) (s:=s) (b:=b) rJ 1 (↑rJ) (by simp)
  have p9 := p8.mul p3
  have p10 := p7.add p9 (by decide +kernel)
  have p11 := hr 4
  have p12 := p10.mul p11
  have p13 := QR.atom (x:=t) (s:=s) (b:=b) rT 1 (↑rT) (by simp)
  have p14 := p13.mul p3
  have p15 := hr 2
  have p16 := hr 1
  have p17 := p15.mul p16
  have p18 := p14.mul p17
  have p19 := p6.lift 4
  have p20 := p19.sub p11 (by decide +kernel)
  have p21 := p18.mul p20
  have p22 := p12.scale 0x2540be400
  have p23 := p22.lift 1
  have p24 := p23.lift 2
  have p25 := p24.add p21 (by decide +kernel)
  have p26 := QR.atom (x:=t) (s:=s) (b:=b) gH 1 (↑gH) (by simp)
  have p27 := p26.mul p3
  have p28 := QR.atom (x:=t) (s:=s) (b:=b) gS 1 (↑gS) (by simp)
  have p29 := p28.mul p3
  have p30 := QR.atom (x:=t) (s:=s) (b:=b) gB 1 (↑gB) (by simp)
  have p31 := p30.mul p3
  have p32 := QR.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p33 := p31.mul p32
  have p34 := p29.scale 2
  have p35 := p34.add p33 (by decide +kernel)
  have p36 := QR.atom (x:=t) (s:=s) (b:=b) gW 1 (↑gW) (by simp)
  have p37 := p36.mul p3
  have p38 := p35.mul p37
  have p39 := p38.mul p37
  have p40 := p39.mul p15
  have p41 := p27.scale 0x71afd498d0000
  have p42 := p41.lift 2
  have p43 := p42.add p40 (by decide +kernel)
  have p44 := QR.atom (x:=t) (s:=s) (b:=b) 52 25 2.08 (by norm_num)
  have p45 := hr 0
  have p46 := p44.mul p45
  have p47 := QR.atom (x:=t) (s:=s) (b:=b) 5 2 2.5 (by norm_num)
  have p48 := QR.atom (x:=t) (s:=s) (b:=b) 9 5 1.8 (by norm_num)
  have p49 := hr 3
  have p50 := p48.mul p49
  have p51 := p47.scale 0x3d090
  have p52 := p51.lift 3
  have p53 := p52.sub p50 (by decide +kernel)
  have p54 := p53.mul p15
  have p55 := p54.mul p15
  have p56 := p46.scale 0x77359400
  have p57 := p56.lift 2
  have p58 := p57.lift 2
  have p59 := p58.lift 3
  have p60 := p55.lift 0
  have p61 := p59.add p60 (by decide +kernel)
  have p62 := p61.mul p10
  have p63 := p43.scale 5
  have p64 := p63.lift 0
  have p65 := p64.lift 2
  have p66 := p65.lift 3
  have p67 := p62.scale 2
  have p68 := p66.add p67 (by decide +kernel)
  have p69 := QR.atom (x:=t) (s:=s) (b:=b) rI 1 (↑rI) (by simp)
  have p70 := p69.mul p3
  have p71 := p70.scale 0x2386f26fc10000
  have p72 := p71.lift 0
  have p73 := p72.lift 2
  have p74 := p73.lift 2
  have p75 := p74.lift 3
  have p76 := p68.sub p75 (by decide +kernel)
  have p77 := p25.mul p76
  have p78 := QR.atom (x:=t) (s:=s) (b:=b) rP 1 (↑rP) (by simp)
  have p79 := p78.mul p3
  have p80 := p79.mul p10
  have p81 := p80.mul p17
  have p82 := p81.mul p61
  have p83 := p82.scale 0x30d40
  have p84 := p83.lift 4
  have p85 := p77.sub p84 (by decide +kernel)
  refine p85.yes (m:=64) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=32) rfl ?_
  refine Grid.next (n:=16) rfl ?_
  refine Grid.next (n:=4) rfl ?_
  refine Grid.next (n:=2) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

end Bay.Jet
end
end Packet617
end Bounty
