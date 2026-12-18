import Mathlib
import Conjectures.Erdos.P617.Part039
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
namespace Bay.Wheel
open Bits
open Cascade (cv cv_m cv_n cv_u cv_pos)
def wave0RLRRLLPage0 : Page :=
  ⟨⟨0x13052,0,0x2b85,0x842,0,0x19ae,0xbe5⟩,Move.read,
  (Bits.readTree 6 0xd20861a800000061a8000000208c35002e428c311000000c311000000004180927c2e9c000001154a30d400000030d40000001408000002ff9c61a800000061a80000000021c0249f163c4000003ee24540c000000540c000000335000000462c0463940000046394000003ea800000495c838cdc0000038cdc000000022000f425404f00124f967b00000025630135e200000135e2000001b10000001312006c340000006c34000000008900249f5e160000009de601f218000001f2180000075080000050500071ac00000071ac00000208d0000014ad0022ba0000000e9d000000008a00061a5013f000c35501f400186a5035e0030d45057a0061a8506df00c3505)⟩

def wave0RLRRLLList : ℕ → Page := fun _ => wave0RLRRLLPage0

def wave0RLRRLLTree : Tree 4 :=
  (.leaf 0)

theorem wave0RLRRLL : Covers ![(0xb7d,0xde2),(0x1f7e8,0x21b10),(0x3b92,0x42e5),(0x399e,0x733c)] :=
  cover wave0RLRRLLList wave0RLRRLLTree _ (by decide +kernel)


def wave0RLRRLRLPage0 : Page :=
  ⟨⟨0x1364a,0,0x2780,906,0,0x275d,0x971⟩,Move.read,
  (Bits.readTree 7 0x1ad70c350000000c350000000740000002b330c350000000c350000000614000001b00861a800000061a80000000021403d091404d40493e16890000008a53186a000000186a000000093c000001587e30d400000030d400000019d400000339ec61a800000061a80000000021c01e849404e80249f16634000003b80861a800000061a80000002f6800000435c0609cc00000609cc00000002200155cd79f00000046ce45468c000005468c000003cf400000459303e0cc000003e0c80000000220010c8d630800000249481fdb0000001fdb00000013ea00000129b30ec6f000000ec6f000000a9480000095a786d748000006d7480000000448019f0a809f001b77280f9801e84a81ad80249f2da10000004b03431b100000031b100000030360000025a2c16b0c0000016b0c0000000112005b8cb9e90000012db50a380000000a380000000dfd00000096fa84854800000485480000000448013d62809f00155caf874000004b2f81a914000001a914000003dd800000261580accc000000accc0000000112003d08a027c00493ebeca00000134850423f000000423f000000f468000009c0e016ca80000016ca8000000044800927af7cc000004f044060fc00000060fc00000205700000143580223c0000000dfc000000008a00061a5013f000c35502a900186a506e70030d450bd60061a850dee00c3505)⟩


def wave0RLRRLRLPage1 : Page :=
  ⟨⟨0x130d9,0,0x2418,0x8a0,0,0x1fbf,0xcc6⟩,Move.read,
  (Bits.readTree 7 0x650030d400000030d400000016e0000005699186a000000186a0000000be4000001b42c61a800000061a80000000021803d091404dc0493e1625000000474e8c350000000c3500000006ea000000b373186a000000186a0000000913000000d66e186a000000186a00000000088007a125013b00927c5cb5000000fa5c186a000000186a0000000ee3000001129b161f100000161f1000000008800557358f30000008fb909a6a0000009a6a0000004e4400000491884400800000440080000000224010c8d6bbc00000252de1f946000001f94600000171d0000012beb0ef2a000000ef2a00000000890039fb5c4200000097370718c800000718c8000006858000004c29c35bdc0000035bdc000000022400cf85404f800dbb940aa000f425410480124f977b6000002652e1957c000001957c000001ddb000001342a0be12000000be120000000089002dc658054000004d2fc2ba38000002ba38000002268000001326e092910000009291000000008a0027ac50140002ab958fc4000004c4c01bb1c000001bb1c00000240900000134b80591c000000591c000000008a001e845014000249f58f50000004e2fc1134800000113480000023800000013c7e02fba0000002fba000000008a00124f5879c61a804f8ac08a540007008a540000024a00000013fbd0160d000000160d000000008a00092759090000005069802ecc0000002e640000026a80000014568012b400000007a8000000008a00030d5014000061a502ac000c355041800186a5085a0030d450e000061a85101a00c3505)⟩

def wave0RLRRLRLList : ℕ → Page :=
  Bits.lookupD (wave0RLRRLRLPage1)
    [wave0RLRRLRLPage0]

def wave0RLRRLRLTree : Tree 4 :=
  (Bits.readTree 1 0x200001003f3b3)

theorem wave0RLRRLRL : Covers ![(0xde2,0x1047),(0x1f7e8,0x21b10),(0x3b92,0x42e5),(0x399e,0x566d)] :=
  cover wave0RLRRLRLList wave0RLRRLRLTree _ (by decide +kernel)


def wave0RLRRLRRPage0 : Page :=
  ⟨⟨0x13540,0,0x1fd2,0x982,0,0x2349,0xa34⟩,Move.read,
  (Bits.readTree 7 0x35c830d400000030d40000001cb10c350000000c350000000003100aae62d020000009b7e30d400000030d40000001ad80000031470c350000000c3500000000043007a122809c00927c2cbf00000083cb186a000000186a0000000ee200000150d630d400000030d40000001374000001965830d400000030d40000000011000f424a02760124f8bb08000001da9c30d400000030d40000001fba000002046e2a726000002a726000000011000aae6b3250000010e8312a790000012a79000000a8c8000008aa98874b800000874b8000000044802191ade980000046dd84064c000004064c0000032100000023ce41ea96000001ea9600000001120073f6ba7e0000011ffd0e3c7000000e3c7000000e0f000000908a868c980000068c980000000448019f0a809f001b7728154001e84a820900249f2f7d40000048860300ac00000300ac00000200d00000122ea0af33000000af33000000008a002dc6588600000048508212d800000212d8000000022800aae564f1000001235f063b600000063b60000009264000004a0ac14c340000014c340000000228007a114050000927d64830000012d2703f8e0000003f8e0000009528000004bfb00c6d0000000c6d000000254500000131fd028110000002811000000008a000f425014000124f594e0000004d0100795c000000795c00000251e0000013614014870000001487000000008a00092759628000004e68804b18000000361c0000026600000013bd600f2400000005e9000000008a00030d5014000061a502ac000c35504ce00186a5085b0030d450e010061a85101b00c3505)⟩

def wave0RLRRLRRList : ℕ → Page := fun _ => wave0RLRRLRRPage0

def wave0RLRRLRRTree : Tree 4 :=
  (.leaf 0)

theorem wave0RLRRLRR : Covers ![(0xde2,0x1047),(0x1f7e8,0x21b10),(0x3b92,0x42e5),(0x566d,0x733c)] :=
  cover wave0RLRRLRRList wave0RLRRLRRTree _ (by decide +kernel)

theorem wave0RLRRLR : Covers ![(0xde2,0x1047),(0x1f7e8,0x21b10),(0x3b92,0x42e5),(0x399e,0x733c)] := by
  refine Covers.join 3 0x566d ?_ ?_
  · rw [show Tree.lower ![(0xde2,0x1047),(0x1f7e8,0x21b10),(0x3b92,0x42e5),(0x399e,0x733c)] 3 0x566d = ![(0xde2,0x1047),(0x1f7e8,0x21b10),(0x3b92,0x42e5),(0x399e,0x566d)] by
      funext i; fin_cases i <;> rfl]
    exact wave0RLRRLRL
  · rw [show Tree.upper ![(0xde2,0x1047),(0x1f7e8,0x21b10),(0x3b92,0x42e5),(0x399e,0x733c)] 3 0x566d = ![(0xde2,0x1047),(0x1f7e8,0x21b10),(0x3b92,0x42e5),(0x566d,0x733c)] by
      funext i; fin_cases i <;> rfl]
    exact wave0RLRRLRR

theorem wave0RLRRL : Covers ![(0xb7d,0x1047),(0x1f7e8,0x21b10),(0x3b92,0x42e5),(0x399e,0x733c)] := by
  refine Covers.join 0 0xde2 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x1f7e8,0x21b10),(0x3b92,0x42e5),(0x399e,0x733c)] 0 0xde2 = ![(0xb7d,0xde2),(0x1f7e8,0x21b10),(0x3b92,0x42e5),(0x399e,0x733c)] by
      funext i; fin_cases i <;> rfl]
    exact wave0RLRRLL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x1f7e8,0x21b10),(0x3b92,0x42e5),(0x399e,0x733c)] 0 0xde2 = ![(0xde2,0x1047),(0x1f7e8,0x21b10),(0x3b92,0x42e5),(0x399e,0x733c)] by
      funext i; fin_cases i <;> rfl]
    exact wave0RLRRLR


def wave0RLRRRPage0 : Page :=
  ⟨⟨0x1265c,1,0x42b4,0x52fc,0,0x1439,0x10ae⟩,Move.read,
  (Bits.readTree 4 0x689830d400000030d40000001f9461a8017b0c61a1c0000061a1c000000021c0493e16333000000aa8e186a000000186a000000083b2222e021d661dcf0000001dcea000001c700c35009ee883283800000328380000069ed186a016d3704048000000206b000000008b00186a501410030d4501f80061a8502ae00c3505)⟩

def wave0RLRRRList : ℕ → Page := fun _ => wave0RLRRRPage0

def wave0RLRRRTree : Tree 4 :=
  (.leaf 0)

theorem wave0RLRRR : Covers ![(0xb7d,0x1047),(0x1f7e8,0x21b10),(0x42e5,0x4a38),(0x399e,0x733c)] :=
  cover wave0RLRRRList wave0RLRRRTree _ (by decide +kernel)

theorem wave0RLRR : Covers ![(0xb7d,0x1047),(0x1f7e8,0x21b10),(0x3b92,0x4a38),(0x399e,0x733c)] := by
  refine Covers.join 2 0x42e5 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x1f7e8,0x21b10),(0x3b92,0x4a38),(0x399e,0x733c)] 2 0x42e5 = ![(0xb7d,0x1047),(0x1f7e8,0x21b10),(0x3b92,0x42e5),(0x399e,0x733c)] by
      funext i; fin_cases i <;> rfl]
    exact wave0RLRRL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x1f7e8,0x21b10),(0x3b92,0x4a38),(0x399e,0x733c)] 2 0x42e5 = ![(0xb7d,0x1047),(0x1f7e8,0x21b10),(0x42e5,0x4a38),(0x399e,0x733c)] by
      funext i; fin_cases i <;> rfl]
    exact wave0RLRRR

theorem wave0RLR : Covers ![(0xb7d,0x1047),(0x1f7e8,0x21b10),(0x3b92,0x4a38),(0,0x733c)] := by
  refine Covers.join 3 0x399e ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x1f7e8,0x21b10),(0x3b92,0x4a38),(0,0x733c)] 3 0x399e = ![(0xb7d,0x1047),(0x1f7e8,0x21b10),(0x3b92,0x4a38),(0,0x399e)] by
      funext i; fin_cases i <;> rfl]
    exact wave0RLRL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x1f7e8,0x21b10),(0x3b92,0x4a38),(0,0x733c)] 3 0x399e = ![(0xb7d,0x1047),(0x1f7e8,0x21b10),(0x3b92,0x4a38),(0x399e,0x733c)] by
      funext i; fin_cases i <;> rfl]
    exact wave0RLRR

theorem wave0RL : Covers ![(0xb7d,0x1047),(0x1f7e8,0x21b10),(0x2cec,0x4a38),(0,0x733c)] := by
  refine Covers.join 2 0x3b92 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x1f7e8,0x21b10),(0x2cec,0x4a38),(0,0x733c)] 2 0x3b92 = ![(0xb7d,0x1047),(0x1f7e8,0x21b10),(0x2cec,0x3b92),(0,0x733c)] by
      funext i; fin_cases i <;> rfl]
    exact wave0RLL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x1f7e8,0x21b10),(0x2cec,0x4a38),(0,0x733c)] 2 0x3b92 = ![(0xb7d,0x1047),(0x1f7e8,0x21b10),(0x3b92,0x4a38),(0,0x733c)] by
      funext i; fin_cases i <;> rfl]
    exact wave0RLR


def wave0RRLLLPage0 : Page :=
  ⟨⟨0x13731,0,0x220b,694,0,0x26d4,0xa16⟩,Move.read,
  (Bits.readTree 6 0x15d88c350000000c350000000580000004238186a000000186a0000000b97a2fbbc0000c2fbbc00000000c601e848a02240249f0b92000000d77630d400000030d400000017f000000aedb16be6186a016be6000000008500927c5aa8000003424056e440000056e440000020a800000777f88bc28000008bc2800000533000000fc800f00f000000f00f000000bbe00000206c8155d400000155d4000000010e006ddca0274007a12a03da00927cbb0400000428c425c600000025c60000003f1800000883b8416e800000416e800000004380155cacb28000008b1c8371a000000371a0000005c10000008dbf02c8e8000002c8e8000000044000f422809e00124faf56800000902e021cb80000021cb8000004fd000000494dc0b7d8000000b7d8000000022400493d6edc0000025dd80676a00000042de00000199000000135f7023230000000af2000000008900061a5013e000c35502a700186a505750030d4508400061a8509a100c3505)⟩


def wave0RRLLLPage1 : Page :=
  ⟨⟨0x1356a,0,0x1c1e,512,0,0x3d2d,0xa32⟩,Move.read,
  (Bits.readTree 8 0xdf58c350000000c350000000639630d400000030d4000000000c402ab98b98000000fb5061a800000061a80000003e80000023660c350000000c35000000000418086472ce00000027b40c350000000c350000000630000002c908c350000000c3500000000042006ddd2809a007a122814900927c2fc00000035c00c350000000c35000000071c00000212e861a800000061a8000000282000000aa2218052186a0180520000000086007a125013700927c5e940000030b8061a800000061a800000023e0000006f248bf48000000bf480000000043802ab9ad9e000000ee0914e690000014e69000000c46000001e3e81a676000001a676000001a84000003df504408c000004408c000000021c010059404e8010c8d77e0000007d47874de00000074de00000076a000000fdcf0c5ae000000c5ae00000000870039fb5fe000000200e817210000001721000000106c00000204541572a000001572a0000000110006aceb10200000207b814d600000014d600000011a00000020b061439c000001439c00000001100064b4a02780067c2a0546006ddca0812007a12a0c4400927cb2480000020e42139ce00000139ce0000012fc000002116a12ffc0000012ffc0000000110005e9ab3bc0000021480126280000012628000001488000002178211c580000011c58000000011000587ea0278005b8cb5640000021a701127e000001127e00000164e0000021d4c108a600000108a60000000110005264b74200000221b60f632000000f6320000000110004f58a03e0005572b97c000002270c0e252000000e252000001c1c0000022c1a0ce52000000ce520000000110004322bf4200000231080bab6000000bab600000118d0000011adf0537100000053710000000089001b775013d001e84502a500249f59f98000008e90024b400000024b40000005c240000047d1c0fd00000000fd00000000022400557175300000024954058c200000058c2000000011200249ebad000000127c9020740000002074000000d6180000096a6812410000000d910000000044800493ae9cc000004c24006520000000423c0000034aa000002633e0191c00000010a8000001fe000000133e800cf500000002fb00000000890001865013e00030d501f300061a5035d000c355057c00186a50d390030d4514ec0061a8516ff00c3505)⟩

def wave0RRLLLList : ℕ → Page :=
  Bits.lookupD (wave0RRLLLPage1)
    [wave0RRLLLPage0]

def wave0RRLLLTree : Tree 4 :=
  (Bits.readTree 1 0x200001000de21)

theorem wave0RRLLL : Covers ![(0xb7d,0x1047),(0x1f7e8,0x21b10),(0x2cec,0x343f),(0x733c,0xacda)] :=
  cover wave0RRLLLList wave0RRLLLTree _ (by decide +kernel)


def wave0RRLLRPage0 : Page :=
  ⟨⟨0x132d6,0,0x2333,0x7d3,0,0x1760,0xe38⟩,Move.read,
  (Bits.readTree 5 0x2bff186a000000186a0000000a000000027238c350000000c350000000004280927c2c46000000ebc830d400000030d400000017300000054a88c2898c3500c289800000004300493e2cc8000000e0eb156380000015638000000d58000001fd6223dfa0000023dfa000001fd0000004347c35bc40000035bc4000000021c00f425404e80124f968200000045d6023154000002315400000365c0000048498191800000019180000000022000927d692400000257b006fd40000006fd4000001da10000013e620389800000016540000000089000c355013e00186a502a60030d4504bf0061a85062300c3505)⟩


def wave0RRLLRPage1 : Page :=
  ⟨⟨0x13856,0,0x1fa6,683,0,0x3231,0x824⟩,Move.read,
  (Bits.readTree 7 0x652461a800000061a8000000368f186a000000186a000000000620155cc5bd000000482c186a000000186a0000000928000002dbf0c350000000c3500000000042807a122809a80927c2f80000001d62c61a800000061a800000035d00000092a2186a000000186a0000000966000001691030d400000030d40000000010e00f424a02720124f8bbe40000034d1461a800000061a800000022c4000003c07c61a800000061a8000000002200155cd6b6400000405b458f900000058f90000002f680000041ae44b140000004b1400000000220010c8d74480000042b703ce48000003ce48000003b740000043f40378340000037834000003f1800000444e030b1c0000030b1c000000022000cf85404f000dbb9407c000f42540d600124f9619a00000224a4149fe00000149fe00000120700000113bf088a300000088a30000000089002dc659bd8000008bc183d140000003d14000000004480155cadca00000046ee8199ec00000199ec0000038920000023ef40a4d0000000a4d00000000112003d08a027c00493ebc9300000124f203eb20000003eb2000000e3e000000952d8155480000015548000000044800927af320000004caf80a63400000073740000039e6000002695e03ae8000000233a000001eaf000001364c010f600000005d4000000008900030d5013e00061a501f3000c355035d00186a506e60030d450bd10061a850de700c3505)⟩


def wave0RRLLRPage2 : Page :=
  ⟨⟨0x136ae,0,0x1cef,0x757,0,0x249f,0xb32⟩,Move.read,
  (Bits.readTree 7 0x2ce430d400000030d400000019cc8c350000000c350000000003100aae62ee80000011a3461a800000061a80000002500000005b60186a000000186a0000000008600f424501370124f85d28000001e11c61a800000061a800000029c0000004c5d0c350000000c3500000006cf000000ba7c186a000000186a00000000087007a125013a00927c5982000000dac6186a000000186a0000000b51000000f688178a200000178a200000000880055735daa00000103541469b000001469b000000e99000001003b0e8bc000000e8ba00000000880043235836000000860d072df00000072df00000049d40000044ac4337580000033758000000022400dbb9404f800f42540a980124f96a540000022f68182d800000182d80000016a400000119480af28000000af280000000089002dc65c070000008c2d83ae90000003ae9000000004480155caf1c80000046ec818b000000018b000000021c30000011ede04f5f0000004f5f000000008a001e845013f00249f5865c0000048fac0f48c000000f48c000002144000001290a02a860000002a86000000008a00124f587d8000004c7d80ab24000000740c000002312000001368f01e720000000b55000000008a00061a50140000c35502ac00186a506360030d450a700061a850c8800c3505)⟩


def wave0RRLLRPage3 : Page :=
  ⟨⟨0x1337d,0,0x1745,0x53c0,0,0x1008,0x135c⟩,Move.read,
  (Bits.readTree 4 0x3e5a30d400000030d40000001d5600000077ac30d400000030d4000000001100249f0bbef0000009e4115886186a015886000000e06400000384dc2d5b407ca42d5b400000234f0000007f9a829df80000029df80000079620000012b25047d70000000563000000008b00186a501420030d4501f80061a8502ad00c3505)⟩

def wave0RRLLRList : ℕ → Page :=
  Bits.lookupD (wave0RRLLRPage3)
    [wave0RRLLRPage0,
     wave0RRLLRPage1,
     wave0RRLLRPage2]

def wave0RRLLRTree : Tree 4 :=
  (Bits.readTree 3 0x30820000a006fd06006e01201680001000de21)

theorem wave0RRLLR : Covers ![(0xb7d,0x1047),(0x1f7e8,0x21b10),(0x343f,0x3b92),(0x733c,0xacda)] :=
  cover wave0RRLLRList wave0RRLLRTree _ (by decide +kernel)

theorem wave0RRLL : Covers ![(0xb7d,0x1047),(0x1f7e8,0x21b10),(0x2cec,0x3b92),(0x733c,0xacda)] := by
  refine Covers.join 2 0x343f ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x1f7e8,0x21b10),(0x2cec,0x3b92),(0x733c,0xacda)] 2 0x343f = ![(0xb7d,0x1047),(0x1f7e8,0x21b10),(0x2cec,0x343f),(0x733c,0xacda)] by
      funext i; fin_cases i <;> rfl]
    exact wave0RRLLL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x1f7e8,0x21b10),(0x2cec,0x3b92),(0x733c,0xacda)] 2 0x343f = ![(0xb7d,0x1047),(0x1f7e8,0x21b10),(0x343f,0x3b92),(0x733c,0xacda)] by
      funext i; fin_cases i <;> rfl]
    exact wave0RRLLR


def wave0RRLRPage0 : Page :=
  ⟨⟨0x13e10,0,0xdd3,0xefa,0,0x18e9,0xfa4⟩,Move.read,
  (Bits.readTree 8 0x152630d400000030d40000001717185c400000185c40000008d5861a800000061a80000000018804f589403bc0557316bb0000002a7d186a000000186a0000000bec000000c6f061a800000061a8000000002180432397480000003985186a000000186a0000000ea0000001090861a800000061a800000000218036ee9404e003d09140a700493e1610000000263b0c350000000c3500000004ab0000005e4e18660186a018660000000008700aae65a9800000109e62ee2e30d402ee2e00000198000000247246013061a80601300000037c80000053168be728c3500be7280000000438036eea809d003d09280f680493e2fe0000000ada8186a000000186a0000000852000000b95d186a000000186a00000000088005b8d58d0000000c650186a000000186a000000097d000000cf3517fed0000017fed0000009d4000000d19415a380000015a380000000088004c4b5013c004f58501f00055735a34000000d3aa12f910000012f91000000a9f000000d652105b000000105b000000000880046305b1d000000d9431003c000001003c000000b5c000000daac0ed5d000000ed5d000000008800419c5b96000000de200b46c000000b46c0000000088004016501f00043235c29000000e1720a414000000a414000000cce000000e3f209d300000009d3000000000880039fb5d78000000e7e3092bf00000092bf00000000880036ee501f0003d095057400493e5f26000000edda083f600267083f60000008a18000007c398397a806c50397a800000004480155cacdec000003fd5817fcc03b1017fcc0000030200000020d1609b2a0242609b2a0000000112003d08a027c00493ebe0b0000010d5005b7a00b21042f600000090700000045c9411c8804cc00bf20000000022800493d642300000120cb0315c017c001c9200000090700000049944065500711803a480000029350000012a2902b93019fd00741000000008a00030d5014000061a501f6000c355036100186a506340030d450f570061a8512d600c3505)⟩

def wave0RRLRList : ℕ → Page := fun _ => wave0RRLRPage0

def wave0RRLRTree : Tree 4 :=
  (.leaf 0)

theorem wave0RRLR : Covers ![(0xb7d,0x1047),(0x1f7e8,0x21b10),(0x2cec,0x3b92),(0xacda,0xe678)] :=
  cover wave0RRLRList wave0RRLRTree _ (by decide +kernel)

theorem wave0RRL : Covers ![(0xb7d,0x1047),(0x1f7e8,0x21b10),(0x2cec,0x3b92),(0x733c,0xe678)] := by
  refine Covers.join 3 0xacda ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x1f7e8,0x21b10),(0x2cec,0x3b92),(0x733c,0xe678)] 3 0xacda = ![(0xb7d,0x1047),(0x1f7e8,0x21b10),(0x2cec,0x3b92),(0x733c,0xacda)] by
      funext i; fin_cases i <;> rfl]
    exact wave0RRLL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x1f7e8,0x21b10),(0x2cec,0x3b92),(0x733c,0xe678)] 3 0xacda = ![(0xb7d,0x1047),(0x1f7e8,0x21b10),(0x2cec,0x3b92),(0xacda,0xe678)] by
      funext i; fin_cases i <;> rfl]
    exact wave0RRLR


def wave0RRRPage0 : Page :=
  ⟨⟨0x12ad8,0,0x3078,0x4bb0,0,0x105c,0x14f7⟩,Move.read,
  (Bits.readTree 3 0x18586052c407246052c000002d20000005409183d200000183d200000000860124f85a86b1650e000001650e000000efb80000076dd063c7800000631b8000005f80000001416f06a5800000030b8000000008b0030d4501400061a8501d000c3505)⟩

def wave0RRRList : ℕ → Page := fun _ => wave0RRRPage0

def wave0RRRTree : Tree 4 :=
  (.leaf 0)

theorem wave0RRR : Covers ![(0xb7d,0x1047),(0x1f7e8,0x21b10),(0x3b92,0x4a38),(0x733c,0xe678)] :=
  cover wave0RRRList wave0RRRTree _ (by decide +kernel)

theorem wave0RR : Covers ![(0xb7d,0x1047),(0x1f7e8,0x21b10),(0x2cec,0x4a38),(0x733c,0xe678)] := by
  refine Covers.join 2 0x3b92 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x1f7e8,0x21b10),(0x2cec,0x4a38),(0x733c,0xe678)] 2 0x3b92 = ![(0xb7d,0x1047),(0x1f7e8,0x21b10),(0x2cec,0x3b92),(0x733c,0xe678)] by
      funext i; fin_cases i <;> rfl]
    exact wave0RRL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x1f7e8,0x21b10),(0x2cec,0x4a38),(0x733c,0xe678)] 2 0x3b92 = ![(0xb7d,0x1047),(0x1f7e8,0x21b10),(0x3b92,0x4a38),(0x733c,0xe678)] by
      funext i; fin_cases i <;> rfl]
    exact wave0RRR

theorem wave0R : Covers ![(0xb7d,0x1047),(0x1f7e8,0x21b10),(0x2cec,0x4a38),(0,0xe678)] := by
  refine Covers.join 3 0x733c ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x1f7e8,0x21b10),(0x2cec,0x4a38),(0,0xe678)] 3 0x733c = ![(0xb7d,0x1047),(0x1f7e8,0x21b10),(0x2cec,0x4a38),(0,0x733c)] by
      funext i; fin_cases i <;> rfl]
    exact wave0RL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x1f7e8,0x21b10),(0x2cec,0x4a38),(0,0xe678)] 3 0x733c = ![(0xb7d,0x1047),(0x1f7e8,0x21b10),(0x2cec,0x4a38),(0x733c,0xe678)] by
      funext i; fin_cases i <;> rfl]
    exact wave0RR

theorem wave0 : Covers ![(0xb7d,0x1047),(0x1f7e8,0x21b10),(0xfa0,0x4a38),(0,0xe678)] := by
  refine Covers.join 2 0x2cec ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x1f7e8,0x21b10),(0xfa0,0x4a38),(0,0xe678)] 2 0x2cec = ![(0xb7d,0x1047),(0x1f7e8,0x21b10),(0xfa0,0x2cec),(0,0xe678)] by
      funext i; fin_cases i <;> rfl]
    exact wave0L
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x1f7e8,0x21b10),(0xfa0,0x4a38),(0,0xe678)] 2 0x2cec = ![(0xb7d,0x1047),(0x1f7e8,0x21b10),(0x2cec,0x4a38),(0,0xe678)] by
      funext i; fin_cases i <;> rfl]
    exact wave0R



lemma reach {d a z T : ℝ} (ld : 0.02941 ≤ d) (ud : d ≤ 0.04167) (la : 1.29 ≤ a) (ua : a ≤ 1.38)
    (lz : 0.04 ≤ z) (uz : z ≤ 0.19) (nt : 0 ≤ T) (ut : T ≤ 0.59) : Ready d a z T := by
  apply wave0 ![d,a,z,T]
  intro i
  fin_cases i <;> norm_num <;> constructor <;> linarith

end Bay.Wheel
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

namespace Bay.Slate
open Strong Sample Infer Boost Coast Soft Track Arcs
open Fold (ask)

variable {γ ν z c k e T E P J F H Q u h f q m d : ℝ}

structure Span (δ : ℝ) : Prop where
  ld : 0.02941 ≤ δ
  ud : δ ≤ 0.04167

lemma Span.pd (s : Span δ) : 0 < δ := by linarith only [s.ld]
lemma Span.sd (s : Span δ) : δ < 1 := by linarith only [s.ud]

structure Board (δ H m T z Q : ℝ) (b : ℕ) extends Span δ where
  pz : 0 < z
  nt : 0 ≤ T
  ut : T ≤ 0.67
  two : 2 ≤ b
  bm : (b:ℝ) ≤ m
  mb : m ≤ b+0.09
  eq : H+m*z=Q
  nh : 0 ≤ H
  pal : Q ≤ δ*((m+T)^2-m)
  cap : Q ≤ 1.012-1.53*T

namespace Board
variable (s : Board δ H m T z Q b)
include s

lemma hm : 2 ≤ m := (show (2:ℝ) ≤ b by exact_mod_cast s.two).trans s.bm
lemma mz : m*z ≤ Q := by linarith only [s.eq,s.nh]
lemma base : 2*z ≤ Q := (mul_le_mul_of_nonneg_right s.hm s.pz.le).trans s.mz
lemma triple (ne : b ≠ 2) : 3 ≤ m :=
  (show (3:ℝ) ≤ b by exact_mod_cast show 3 ≤ b by have := s.two; omega).trans s.bm
lemma last (eq : b = 2) : Q ≤ δ*((2.09+T)*(2.09+T)-2.09) := by
  have mm := s.mb
  rw [eq] at mm
  norm_num at mm
  refine s.pal.trans (mul_le_mul_of_nonneg_left ?_ s.pd.le)
  linarith only [mul_nonneg (sub_nonneg.mpr mm)
    (by linarith only [s.hm,s.nt] : 0 ≤ 2.09+m+2*T-1)]

lemma slope : z ≤ δ*(m-1+2.34*T) := by
  apply le_of_mul_le_mul_left _ (by linarith only [s.hm] : 0 < m)
  linarith only [s.mz,s.pal,mul_nonneg (mul_nonneg s.pd.le s.nt)
    (show 0 ≤ 0.34*m-T by linarith only [s.hm,s.ut])]

lemma trend : z*z ≤ δ*(1.012-1.53*T-z*(1-2.34*T)) := by
  linarith only [mul_le_mul_of_nonneg_right s.slope s.pz.le,
    mul_le_mul_of_nonneg_left (s.mz.trans s.cap) s.pd.le]

lemma bound : z ≤ 0.19 := by
  by_contra! big
  have h : 1.012-1.53*T-z*(1-2.34*T) ≤ 0.822 := by
    linarith only [big,mul_nonneg s.nt (show 0 ≤ 1.53-2.34*z by
      linarith only [s.nt,s.base,s.cap])]
  linarith only [s.trend,(mul_le_mul_of_nonneg_left h s.pd.le).trans
    (mul_le_mul_of_nonneg_right s.ud (by norm_num)),mul_self_le_mul_self
      (by norm_num : (0:ℝ) ≤ 0.19) big.le]

lemma last_slope (eq : b = 2) : z ≤ δ*(1.09+2.34*T) := by
  have mm := s.mb
  rw [eq] at mm
  norm_num at mm
  exact s.slope.trans (mul_le_mul_of_nonneg_left (by linarith only [mm]) s.pd.le)
lemma tiny (eq : b = 2) : z ≤ 0.1 := by
  have p := s.nt
  linarith only [s.last_slope eq,mul_le_mul_of_nonneg_right s.ud
    (by positivity : 0 ≤ 1.09+2.34*T),s.base,s.cap]

lemma many (ne : b ≠ 2) : 3*z ≤ Q :=
  (mul_le_mul_of_nonneg_right (s.triple ne) s.pz.le).trans s.mz

lemma cone : T+2.65*z < 0.815 := by
  by_cases e : b = 2
  · linarith only [s.base,s.tiny e,s.cap]
  linarith only [s.bound,s.many e,s.cap]

lemma price_cap : ask δ z T < 3.06*δ := by
  have sd := sub_pos.mpr s.sd
  have p : 0 < 1-0.4*z := by linarith only [s.bound]
  rw [ask,div_lt_iff₀ (mul_pos sd p)]
  suffices h : (2+T)*(1+z) < 3.06*((1-δ)*(1-0.4*z)) by
    linarith only [mul_lt_mul_of_pos_left h s.pd]
  have y := mul_le_mul_of_nonneg_right (sub_le_sub_left s.ud 1) p.le
  have w : 0 ≤ 1+z := by linarith only [s.pz]
  by_cases e : b = 2
  · linarith only [y,mul_le_mul_of_nonneg_right (s.base.trans s.cap) w,
      s.tiny e,sq_nonneg z]
  by_cases f : b = 3
  · have mm := s.mb
    rw [f] at mm
    norm_num at mm
    have a : z ≤ 0.16 := s.slope.trans (le_trans
      (mul_le_mul s.ud (by linarith only [mm,s.ut] : m-1+2.34*T ≤ 3.66)
        (by linarith only [s.hm,s.nt]) (by norm_num)) (by norm_num))
    linarith only [y,mul_le_mul_of_nonneg_right ((s.many e).trans s.cap) w,
      a,sq_nonneg (z-0.15)]
  have u₀ : 4 ≤ b := by have := s.two; omega
  have hm : 4 ≤ m := (show (4:ℝ) ≤ b by exact_mod_cast u₀).trans s.bm
  have gz := (mul_le_mul_of_nonneg_right hm s.pz.le).trans (s.mz.trans s.cap)
  linarith only [y,mul_le_mul_of_nonneg_right gz w,s.bound,sq_nonneg z]

lemma room : ask δ z T*T+1.72*z*z < 2.09*δ := by
  have b : 3.06*T+1.72*(m-1+2.34*T)*z < 2.09 := by
    by_cases e : b = 2
    · linarith only [s.mz,s.cap,s.base,s.tiny e,mul_le_mul_of_nonneg_right s.ut s.pz.le]
    linarith only [s.mz,s.cap,s.many e,s.bound,mul_le_mul_of_nonneg_right s.ut s.pz.le]
  linarith only [mul_le_mul_of_nonneg_right s.price_cap.le s.nt,
    mul_le_mul_of_nonneg_right s.slope s.pz.le,mul_lt_mul_of_pos_left b s.pd]

lemma sprout (u : z ≤ 0.04) : ask δ z T*T+1.9*z*z < 1.96*δ := by
  have p := sub_pos.mpr s.sd
  have v : 0 < 1-0.4*z := by linarith only [u]
  have d := s.pd
  have a : ask δ z T ≤ 2.96*δ := by
    rw [ask,div_le_iff₀ (mul_pos p v)]
    have h : (2+T)*(1+z) ≤ 2.96*((1-δ)*(1-0.4*z)) := by
      linarith only [mul_le_mul_of_nonneg_right s.ut s.pz.le,s.ut,u,
        mul_le_mul_of_nonneg_right (sub_le_sub_left s.ud 1) v.le]
    linarith only [mul_le_mul_of_nonneg_left h s.pd.le]
  have h : 1.9*z*z ≤ δ*(2.59*z) := by
    linarith only [mul_le_mul_of_nonneg_right u s.pz.le,mul_le_mul_of_nonneg_right s.ld s.pz.le,s.pz]
  linarith only [h,mul_le_mul_of_nonneg_right a s.nt,
    mul_lt_mul_of_pos_left (show 2.96*T+2.59*z < 1.96 by linarith only [s.cap,s.base,u,s.pz]) d]

end Board

open Haven (reach fee rate Pair lerp)
def loss (δ z Q : ℝ) := 0.31*δ*z*Q

def Joint (δ a z T R₀ R₁ H₁ : ℝ) :=
    ∃ s b m M Y w v, 0 ≤ s ∧ 0 ≤ b ∧ 0 ≤ m ∧ 0 ≤ M ∧ 0 ≤ Y ∧ 0 ≤ w ∧ 0 ≤ v ∧
      ∀ f, 0 ≤ f → f ≤ 1 → ∃ j p o t x y i,
        Pair δ z (z*a) (reach δ z) T (fee δ T R₀) (fee δ T R₁) (rate δ z T)
          R₀ R₁ H₁ (loss δ z R₀) (loss δ z R₁) s b m M Y w v j p o t x y i f

lemma Joint.table {R₀ R₁ H₁ R : ℝ} (g : Joint δ a z T R₀ R₁ H₁)
    (nt : 0 ≤ u) (ut : u ≤ 1) (eq : R = lerp u R₀ R₁) :
    ∃ s b m M Y w v, Table δ z (z*a) (reach δ z) T (fee δ T R) (rate δ z T)
      R (u*H₁) (loss δ z R) s b m M Y w v := by
  obtain ⟨s,b,m,M,Y,w,v,ns,nb,nm,nM,nY,nw,nv,job⟩ := g
  refine ⟨s,b,m,M,Y,w,v,ns,nb,nm,nM,nY,nw,nv,?_⟩
  intro f nf uf
  obtain ⟨j,p,o,t,x,y,i,pass⟩ := job f nf uf
  have f₁ : fee δ T R = lerp u (fee δ T R₀) (fee δ T R₁) := by rw [eq]; unfold Haven.fee lerp; ring
  have l₁ : loss δ z R = lerp u (loss δ z R₀) (loss δ z R₁) := by rw [eq]; unfold loss lerp; ring
  rw [f₁,l₁,eq]
  exact ⟨j,p,o,t,x,y,i,pass.sound nt ut⟩

namespace Board
variable (s : Board δ H m T z Q b)
include s
lemma pos : 0 < ask δ z T := by
  have px : 0 < 1-δ := sub_pos.mpr s.sd
  have py : 0 < 1-0.4*z := by linarith only [s.bound]
  have t := s.nt
  have p := s.pz
  have d := s.pd
  unfold ask
  positivity

lemma below : Bog.fee δ z T ≤ ask δ z T := by
  have x := sub_pos.mpr s.sd
  have y : 0 < 1-0.4*z := by linarith only [s.bound]
  unfold Bog.fee ask
  rw [le_div_iff₀ (mul_pos x y)]
  have h₁ : (1+δ)*(1-δ) ≤ 1 := by linarith only [sq_nonneg δ]
  have h₂ : (1+1.4*z)*(1-0.4*z) ≤ 1+z := by linarith only [sq_nonneg z]
  have d := s.pd
  have n := s.nt
  have p := s.pz
  linarith only [mul_le_mul_of_nonneg_left
    (mul_le_mul h₁ h₂ (mul_nonneg (by positivity) y.le) zero_le_one)
    (mul_nonneg d.le (by linarith only [n] : 0 ≤ 2+T))]

lemma half_top (ne : b ≠ 2) (lz : 0.04 ≤ z) : T ≤ 0.59 := by
  linarith only [s.many ne,s.cap,lz]

lemma above (ne : b ≠ 2) (lz : 0.04 ≤ z) :
    ask δ z T ≤ Haven.fee δ T Q := by
  have u : 0 < 1-0.4*z := by linarith only [s.bound]
  have x := sub_pos.mpr s.sd
  have t := s.half_top ne lz
  have j : (1.044:ℝ)*(1-δ) ≥ 1 := by linarith only [s.ud]
  have p := s.pz
  have d := s.pd
  have g {a : ℝ} (k : 1+z ≤ (1+a*z)*(1-0.4*z)) :
      ask δ z T ≤ δ*((2+T)*1.044*(1+a*z)) := by
    rw [ask,div_le_iff₀ (mul_pos x u)]
    linarith only [mul_le_mul_of_nonneg_left
      (mul_le_mul j k (by linarith only [p] : 0 ≤ 1+z) (zero_le_one.trans j))
      (mul_nonneg d.le (by linarith only [s.nt] : 0 ≤ 2+T))]
  unfold Haven.fee
  rcases le_total z 0.08 with l|l
  · refine (g (a:=1.45) ?_).trans (mul_le_mul_of_nonneg_left ?_ d.le)
    · linarith only [mul_le_mul_of_nonneg_right l p.le,p]
    · linarith only [s.many ne,t,mul_le_mul_of_nonneg_right t p.le,lz]
  refine (g (a:=1.52) ?_).trans (mul_le_mul_of_nonneg_left ?_ d.le)
  · linarith only [mul_le_mul_of_nonneg_right s.bound p.le,p]
  · linarith only [s.many ne,t,mul_le_mul_of_nonneg_right t p.le,l]

end Board
def step (b : ℕ) (δ z : ℝ) := if b = 2 then 0 else Haven.reach δ z
def factor (b : ℕ) (δ z T : ℝ) := if b = 2 then 0 else Haven.rate δ z T
def ceiling (b : ℕ) (δ z T Q : ℝ) :=
  if b = 2 ∨ z ≤ 0.04 then ask δ z T else Haven.fee δ T Q
def levy (b : ℕ) (δ z Q : ℝ) :=
  if b = 2 ∨ z ≤ 0.04 then 0 else loss δ z Q
def dial (a : ℝ) := max 0 (min 1 (12*(a-1.29)))
def fare (b : ℕ) (δ z T Q a : ℝ) :=
  ask δ z T + dial a*(ceiling b δ z T Q-ask δ z T)

namespace Board
variable (s : Board δ H m T z Q b)
include s

lemma strong : δ*(2+T) ≤ (1-δ)*ask δ z T := by
  have x := sub_pos.mpr s.sd
  have y : 0 < 1-0.4*z := by linarith only [s.bound]
  unfold ask
  rw [← mul_div_assoc,le_div_iff₀ (mul_pos x y)]
  linarith only [mul_nonneg (mul_nonneg (mul_nonneg x.le s.pd.le)
    (show 0 ≤ 2+T by linarith only [s.nt])) s.pz.le]

lemma nv : 0 ≤ factor b δ z T := by
  unfold factor Haven.rate
  split
  · exact le_rfl
  linarith only [s.pd,mul_nonneg (show 0 ≤ 2.5-1.8*T by linarith only [s.ut]) (sq_nonneg z)]

lemma ne : 0 ≤ step b δ z := by
  unfold step Haven.reach
  have d := s.pd
  have e := s.pz
  split <;> positivity

lemma nl : 0 ≤ levy b δ z Q := by
  unfold levy loss
  have d := s.pd
  have e := s.pz
  have g : 0 ≤ Q := by linarith only [e,s.base]
  split <;> positivity

lemma prices (a : ℝ) :
    ask δ z T ≤ fare b δ z T Q a ∧ fare b δ z T Q a ≤ ceiling b δ z T Q ∧
    (a ≤ 1.29 ∨ b = 2 ∨ z ≤ 0.04 → fare b δ z T Q a = ask δ z T) ∧
    (1.38 ≤ a → b ≠ 2 → 0.04 < z → fare b δ z T Q a = Haven.fee δ T Q) := by
  have h : ask δ z T ≤ ceiling b δ z T Q := by
    unfold ceiling
    split
    · exact le_rfl
    next w =>
      push Not at w
      exact s.above w.1 w.2.le
  have n : 0 ≤ dial a := le_max_left ..
  have u : dial a ≤ 1 := max_le zero_le_one (min_le_left ..)
  unfold fare
  refine ⟨le_add_of_nonneg_right (mul_nonneg n (sub_nonneg.mpr h)),?_,?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_right u (sub_nonneg.mpr h)]
  · rintro (a₁|a₂)
    · have k : dial a = 0 :=
        max_eq_left ((min_le_right ..).trans (by linarith))
      rw [k,zero_mul,add_zero]
    rw [ceiling,ite_eq_left a₂,sub_self,mul_zero,add_zero]
  intro a₁ a₂ a₃
  rw [ceiling,ite_eq_right (by simp [a₂,not_le.mpr a₃]),dial,min_eq_left (by linarith : 1 ≤ 12*(a-1.29)),
    max_eq_right zero_le_one]
  ring


lemma mid (ne : b ≠ 2) :
    H ≤ 1.012-1.53*T-z*(23.99*z+1-2.23*T) := by
  have d : 23.99*δ ≤ 1 := by linarith only [s.ud]
  have a := s.triple ne
  have v : z ≤ δ*(m-1+2.23*T) := by
    apply le_of_mul_le_mul_left _ (by linarith only [a] : 0 < m)
    linarith only [s.mz,s.pal,mul_nonneg (mul_nonneg s.pd.le s.nt)
      (show 0 ≤ 0.23*m-T by linarith only [a,s.ut])]
  have y : 23.99*z+1-2.23*T ≤ m := by
    linarith only [v,mul_le_mul_of_nonneg_right d (by linarith only [a,s.nt] : 0 ≤ m-1+2.23*T)]
  linarith only [s.eq,s.cap,mul_le_mul_of_nonneg_left y s.pz.le]

lemma turn (ne : b ≠ 2) (lz : 0.04 ≤ z) :
    H ≤ 1.012-1.53*T-z*((52-676*δ)*z+1-2.22*T) := by
  have a := s.triple ne
  have u := s.half_top ne lz
  have v := Haven.slope_bound a s.nt (by linarith only [u])
    (by linarith only [s.ud] : 0 ≤ 52-676*δ)
    (by linarith only [sq_nonneg (26*δ-1)]) s.pal
  have y : (52-676*δ)*z+1-2.22*T ≤ m := by
    apply le_of_mul_le_mul_left _ (by linarith only [a] : 0 < m)
    linarith only [v,mul_le_mul_of_nonneg_left s.mz (by linarith only [s.ud] : 0 ≤ 52-676*δ)]
  linarith only [s.eq,s.cap,mul_le_mul_of_nonneg_left y s.pz.le]
end Board
end Bay.Slate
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

namespace Bay.Dusk
open Bits
open Cascade (cv cv_m cv_n cv_u cv_pos)




def dend0 (gY rJ rT gS gB gW gV gM gH rX rY rI rP rO : ℕ) (B : Block 5) : Bool :=
  let b := 251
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
  let a15 := IntWord.aff b 16 (B 2).1 (B 2).2
  let a16 := IntWord.aff b 80 (B 1).1 (B 1).2
  let a17 := a15.times a16
  let a18 := a14.times a17
  let a19 := a6.bump b 1
  let a20 := a19.minus a11
  let a21 := a18.times a20
  let a22 := a12.times (IntWord.const 0x2540be400)
  let a23 := a22.bump b 80
  let a24 := a23.bump b 16
  let a25 := a24.plus a21
  let a26 := IntWord.const 17
  let a27 := a26.times a15
  let a28 := a27.times a15
  let a29 := IntWord.const 23
  let a30 := IntWord.aff b 320 (B 0).1 (B 0).2
  let a31 := a29.times a30
  let a32 := a31.times a15
  let a33 := a28.times (IntWord.const 2)
  let a34 := a33.bump b 320
  let a35 := a32.times (IntWord.const 5)
  let a36 := a35.bump b 16
  let a37 := a34.plus a36
  let a38 := IntWord.const 11
  let a39 := a38.times a30
  let a40 := a39.times a30
  let a41 := a37.bump b 320
  let a42 := a40.times (IntWord.const 10)
  let a43 := a42.bump b 16
  let a44 := a43.bump b 16
  let a45 := a41.minus a44
  let a46 := IntWord.const 41
  let a47 := a46.times a30
  let a48 := IntWord.aff b 4 (B 3).1 (B 3).2
  let a49 := a47.times a48
  let a50 := a49.times a48
  let a51 := a45.times (IntWord.const 0x186a0)
  let a52 := a51.bump b 4
  let a53 := a52.bump b 4
  let a54 := a50.bump b 320
  let a55 := a54.bump b 16
  let a56 := a55.bump b 16
  let a57 := a53.plus a56
  let a58 := IntWord.const 19
  let a59 := a58.times a48
  let a60 := a46.times (IntWord.const 0x9c40)
  let a61 := a60.bump b 4
  let a62 := a61.minus a59
  let a63 := IntWord.const 8
  let a64 := a63.times a15
  let a65 := a62.times (IntWord.const 5)
  let a66 := a65.bump b 16
  let a67 := a64.times (IntWord.const 8)
  let a68 := a67.bump b 4
  let a69 := a66.minus a68
  let a70 := a1.times (IntWord.const 0x186a0)
  let a71 := a70.bump b 4
  let a72 := a71.plus a48
  let a73 := a6.bump b 320
  let a74 := a73.plus a30
  let a75 := a72.times a74
  let a76 := IntWord.const 7
  let a77 := a76.times a15
  let a78 := a0.times (IntWord.const 0x7a120)
  let a79 := a78.bump b 16
  let a80 := a79.plus a77
  let a81 := a75.times a80
  let a82 := a30.times a81
  let a83 := a69.times a82
  let a84 := a83.times a48
  let a85 := a57.times (IntWord.const 0x2386f26fc10000)
  let a86 := a85.bump b 4
  let a87 := a86.plus a84
  let a88 := a15.times a87
  let a89 := a15.times (IntWord.const 0x186a0)
  let a90 := a89.bump b 80
  let a91 := a17.minus a90
  let a92 := a73.minus a30
  let a93 := IntWord.const gS
  let a94 := a93.times a3
  let a95 := a6.bump b 16
  let a96 := a95.plus a15
  let a97 := a96.times (IntWord.const 0x186a0)
  let a98 := a97.bump b 80
  let a99 := a98.minus a17
  let a100 := a94.times a99
  let a101 := IntWord.const gB
  let a102 := a101.times a3
  let a103 := a102.times (IntWord.const 0x2540be400)
  let a104 := a103.bump b 80
  let a105 := a104.bump b 16
  let a106 := a100.plus a105
  let a107 := a92.times a106
  let a108 := a0.times (IntWord.const 0x56bc75e2d63100000)
  let a109 := a108.bump b 320
  let a110 := a109.bump b 80
  let a111 := a110.bump b 16
  let a112 := a111.minus a107
  let a113 := a91.times a112
  let a114 := a88.bump b 80
  let a115 := a114.bump b 80
  let a116 := a113.times (IntWord.const 0x5f5e100)
  let a117 := a116.bump b 320
  let a118 := a117.bump b 16
  let a119 := a118.bump b 4
  let a120 := a119.bump b 4
  let a121 := a120.bump b 4
  let a122 := a115.plus a121
  let a123 := a5.plus a9
  let a124 := IntWord.const 0x61a7
  let a125 := a124.times a17
  let a126 := a15.times (IntWord.const 0x2540be400)
  let a127 := a126.bump b 80
  let a128 := a127.minus a125
  let a129 := a123.times a128
  let a130 := a129.times (IntWord.const 0xde0b6b3a7640000)
  let a131 := a130.bump b 320
  let a132 := a131.bump b 320
  let a133 := a132.bump b 80
  let a134 := a133.bump b 16
  let a135 := a134.bump b 16
  let a136 := a135.bump b 4
  let a137 := a136.bump b 4
  let a138 := a137.bump b 4
  let a139 := a122.minus a138
  let a140 := IntWord.const 1
  let a141 := a102.times a140
  let a142 := a94.times (IntWord.const 2)
  let a143 := a142.plus a141
  let a144 := IntWord.const gW
  let a145 := a144.times a3
  let a146 := a145.times a15
  let a147 := a1.times a146
  let a148 := IntWord.const gV
  let a149 := a148.times a3
  let a150 := a147.times a149
  let a151 := a149.times a149
  let a152 := a0.times (IntWord.const 0x2540be400)
  let a153 := a152.bump b 80
  let a154 := a153.bump b 16
  let a155 := a154.minus a17
  let a156 := a151.times a155
  let a157 := a150.times (IntWord.const 0x186a0)
  let a158 := a157.bump b 80
  let a159 := a158.plus a156
  let a160 := a159.times a99
  let a161 := a145.times a145
  let a162 := a161.times a15
  let a163 := IntWord.const 209
  let a164 := a163.times (IntWord.const 1000)
  let a165 := a164.bump b 4
  let a166 := a165.plus a48
  let a167 := a166.times a166
  let a168 := a163.times (IntWord.const 0x5f5e100)
  let a169 := a168.bump b 4
  let a170 := a169.bump b 4
  let a171 := a167.minus a170
  let a172 := a30.times a171
  let a173 := a162.times a172
  let a174 := a160.bump b 320
  let a175 := a174.bump b 4
  let a176 := a175.bump b 4
  let a177 := a173.bump b 80
  let a178 := a177.bump b 80
  let a179 := a178.bump b 16
  let a180 := a176.plus a179
  let a181 := a143.times a180
  let a182 := a181.times (IntWord.const 500)
  let a183 := a182.bump b 320
  let a184 := a183.bump b 16
  let a185 := a184.bump b 4
  let a186 := a139.minus a185
  let a187 := IntWord.const gM
  let a188 := a187.times a3
  let a189 := a188.times a82
  let a190 := a189.times a48
  let a191 := a190.times (IntWord.const 0x1312d00)
  let a192 := a191.bump b 80
  let a193 := a192.bump b 80
  let a194 := a193.bump b 16
  let a195 := a194.bump b 16
  let a196 := a195.bump b 4
  let a197 := a186.minus a196
  let a198 := IntWord.const gH
  let a199 := a198.times a3
  let a200 := a1.times a15
  let a201 := a172.bump b 16
  let a202 := a200.times (IntWord.const 0x2540be400)
  let a203 := a202.bump b 320
  let a204 := a203.bump b 4
  let a205 := a204.bump b 4
  let a206 := a201.minus a205
  let a207 := a199.times a206
  let a208 := a207.times (IntWord.const 0xde0b6b3a7640000)
  let a209 := a208.bump b 320
  let a210 := a209.bump b 80
  let a211 := a210.bump b 80
  let a212 := a211.bump b 16
  let a213 := a212.bump b 16
  let a214 := a213.bump b 4
  let a215 := a197.minus a214
  let a216 := IntWord.const rX
  let a217 := a216.times a3
  let a218 := a94.times a217
  let a219 := a92.times a99
  let a220 := a219.bump b 1
  let a221 := a11.times (IntWord.const 0x2540be400)
  let a222 := a221.bump b 320
  let a223 := a222.bump b 80
  let a224 := a223.bump b 16
  let a225 := a220.minus a224
  let a226 := a1.times a225
  let a227 := a30.times a17
  let a228 := a92.times (IntWord.const 0x2540be400)
  let a229 := a228.bump b 80
  let a230 := a229.bump b 16
  let a231 := a230.plus a227
  let a232 := a231.times a217
  let a233 := a226.times (IntWord.const 0x186a0)
  let a234 := a232.bump b 1
  let a235 := a233.minus a234
  let a236 := a218.times a235
  let a237 := IntWord.const rY
  let a238 := a237.times a3
  let a239 := a102.times a238
  let a240 := a17.times a140
  let a241 := a92.times (IntWord.const 0x30d40)
  let a242 := a241.bump b 80
  let a243 := a242.bump b 16
  let a244 := a240.bump b 320
  let a245 := a243.minus a244
  let a246 := a245.bump b 1
  let a247 := a11.times (IntWord.const 0x30d40)
  let a248 := a247.bump b 320
  let a249 := a248.bump b 80
  let a250 := a249.bump b 16
  let a251 := a246.minus a250
  let a252 := a239.times a251
  let a253 := a252.times (IntWord.const 0x12a05f200)
  let a254 := a236.plus a253
  let a255 := a1.times a94
  let a256 := a255.times a217
  let a257 := a256.plus a239
  let a258 := a155.bump b 1
  let a259 := a11.times (IntWord.const 0x186a0)
  let a260 := a259.bump b 80
  let a261 := a260.bump b 16
  let a262 := a258.minus a261
  let a263 := a149.times a262
  let a264 := a146.times (IntWord.const 0x186a0)
  let a265 := a264.bump b 80
  let a266 := a265.bump b 1
  let a267 := a266.plus a263
  let a268 := a257.times a267
  let a269 := a268.times (IntWord.const 0x186a0)
  let a270 := a269.bump b 320
  let a271 := a254.plus a270
  let a272 := a17.times a271
  let a273 := IntWord.const rI
  let a274 := a273.times a3
  let a275 := a274.times a11
  let a276 := a155.minus a90
  let a277 := a276.bump b 1
  let a278 := a277.minus a261
  let a279 := a275.times a278
  let a280 := a272.bump b 1
  let a281 := a279.times (IntWord.const 0x56bc75e2d63100000)
  let a282 := a281.bump b 320
  let a283 := a282.bump b 80
  let a284 := a283.bump b 16
  let a285 := a280.plus a284
  let a286 := a215.times (IntWord.const 100)
  let a287 := a286.bump b 1
  let a288 := a287.bump b 1
  let a289 := a285.bump b 320
  let a290 := a289.bump b 16
  let a291 := a290.bump b 4
  let a292 := a291.bump b 4
  let a293 := a292.bump b 4
  let a294 := a288.plus a293
  let a295 := a25.times a294
  let a296 := IntWord.const rP
  let a297 := a296.times a3
  let a298 := a6.minus a297
  let a299 := IntWord.const 0x124f9
  let a300 := IntWord.const rO
  let a301 := a300.times a3
  let a302 := a124.times a301
  let a303 := a299.times (IntWord.const 0x186a0)
  let a304 := a303.plus a302
  let a305 := a298.times a304
  let a306 := a305.times a25
  let a307 := a297.times a21
  let a308 := a307.times (IntWord.const 0x2540be400)
  let a309 := a306.plus a308
  let a310 := a17.times a309
  let a311 := a310.times (IntWord.const 0x38d7ea4c68000)
  let a312 := a311.bump b 320
  let a313 := a312.bump b 320
  let a314 := a313.bump b 80
  let a315 := a314.bump b 16
  let a316 := a315.bump b 16
  let a317 := a316.bump b 4
  let a318 := a317.bump b 4
  let a319 := a318.bump b 4
  let a320 := a319.bump b 1
  let a321 := a320.bump b 1
  let a322 := a295.minus a321
  IntWord.pass b 960 a322

lemma dend0_ok (gY rJ rT gS gB gW gV gM gH rX rY rI rP rO : ℕ) : Proves 5 0x186a0 (dend0 gY rJ rT gS gB gW gV gM gH rX rY rI rP rO) (fun u => 0 ≤ ((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))*(u 2*(0.34*u 2*u 2+1.15*u 0*u 2-1.1*u 0*u 0+0.41*u 0*u 3*u 3+(0.41-0.475*u 3-0.32*u 2)*(u 0*((2+u 3)*(1+u 0)*(1+1.4*u 2)))*u 3)+(u 2*u 1-u 2)*(1-(1-u 0)*(↑(gS)*0.00001*(1+u 2-u 2*u 1)+↑(gB)*0.00001))-(2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*(u 2-0.24999*(u 2*u 1))-(↑(gS)*0.00001+↑(gB)*0.00001*0.5)*((2*(↑(gW)*0.00001*u 2)*(↑(gV)*0.00001)+↑(gV)*0.00001*(↑(gV)*0.00001)*(1-u 2*u 1))*(1+u 2-u 2*u 1)+↑(gW)*0.00001*(↑(gW)*0.00001)*u 2*(u 0*((2.09+u 3)*(2.09+u 3)-2.09)))-↑(gM)*0.00001*(u 0*((2+u 3)*(1+u 0)*(1+1.4*u 2)))*u 3-↑(gH)*0.00001*(u 0*((2.09+u 3)*(2.09+u 3)-2.09)-2*u 2)+(u 2*u 1*(↑(gS)*0.00001*(↑(rX)*0.00001)*(2*((1-u 0)*(1+u 2-u 2*u 1)-u 4)-(1-u 0+u 0*(u 2*u 1))*(↑(rX)*0.00001))+↑(gB)*0.00001*(↑(rY)*0.00001)*(1-u 0-u 2*u 1*0.5-u 4)+(2*(↑(gS)*0.00001)*(↑(rX)*0.00001)+↑(gB)*0.00001*(↑(rY)*0.00001))*(↑(gW)*0.00001*u 2+↑(gV)*0.00001*(1-u 2*u 1-u 4)))+↑(rI)*0.00001*u 4*(1-u 2*u 1-u 2-u 4)))-u 2*u 1*((1-↑(rP)*0.00001)*(0.75001+0.24999*(↑(rO)*0.00001))*((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))+↑(rP)*0.00001*(↑(rT)*0.00001*(u 2*u 1)*(1-u 4)))) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![320,80,16,4,1]
  let b := 251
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
  have p26 := QR.atom (x:=t) (s:=s) (b:=b) 17 50 0.34 (by norm_num)
  have p27 := p26.mul p15
  have p28 := p27.mul p15
  have p29 := QR.atom (x:=t) (s:=s) (b:=b) 23 20 1.15 (by norm_num)
  have p30 := hr 0
  have p31 := p29.mul p30
  have p32 := p31.mul p15
  have p33 := p28.scale 2
  have p34 := p33.lift 0
  have p35 := p32.scale 5
  have p36 := p35.lift 2
  have p37 := p34.add p36 (by decide +kernel)
  have p38 := QR.atom (x:=t) (s:=s) (b:=b) 11 10 1.1 (by norm_num)
  have p39 := p38.mul p30
  have p40 := p39.mul p30
  have p41 := p37.lift 0
  have p42 := p40.scale 10
  have p43 := p42.lift 2
  have p44 := p43.lift 2
  have p45 := p41.sub p44 (by decide +kernel)
  have p46 := QR.atom (x:=t) (s:=s) (b:=b) 41 100 0.41 (by norm_num)
  have p47 := p46.mul p30
  have p48 := hr 3
  have p49 := p47.mul p48
  have p50 := p49.mul p48
  have p51 := p45.scale 0x186a0
  have p52 := p51.lift 3
  have p53 := p52.lift 3
  have p54 := p50.lift 0
  have p55 := p54.lift 2
  have p56 := p55.lift 2
  have p57 := p53.add p56 (by decide +kernel)
  have p58 := QR.atom (x:=t) (s:=s) (b:=b) 19 40 0.475 (by norm_num)
  have p59 := p58.mul p48
  have p60 := p46.scale 0x9c40
  have p61 := p60.lift 3
  have p62 := p61.sub p59 (by decide +kernel)
  have p63 := QR.atom (x:=t) (s:=s) (b:=b) 8 25 0.32 (by norm_num)
  have p64 := p63.mul p15
  have p65 := p62.scale 5
  have p66 := p65.lift 2
  have p67 := p64.scale 8
  have p68 := p67.lift 3
  have p69 := p66.sub p68 (by decide +kernel)
  have p70 := p1.scale 0x186a0
  have p71 := p70.lift 3
  have p72 := p71.add p48 (by decide +kernel)
  have p73 := p6.lift 0
  have p74 := p73.add p30 (by decide +kernel)
  have p75 := p72.mul p74
  have p76 := QR.atom (x:=t) (s:=s) (b:=b) 7 5 1.4 (by norm_num)
  have p77 := p76.mul p15
  have p78 := p0.scale 0x7a120
  have p79 := p78.lift 2
  have p80 := p79.add p77 (by decide +kernel)
  have p81 := p75.mul p80
  have p82 := p30.mul p81
  have p83 := p69.mul p82
  have p84 := p83.mul p48
  have p85 := p57.scale 0x2386f26fc10000
  have p86 := p85.lift 3
  have p87 := p86.add p84 (by decide +kernel)
  have p88 := p15.mul p87
  have p89 := p15.scale 0x186a0
  have p90 := p89.lift 1
  have p91 := p17.sub p90 (by decide +kernel)
  have p92 := p73.sub p30 (by decide +kernel)
  have p93 := QR.atom (x:=t) (s:=s) (b:=b) gS 1 (↑gS) (by simp)
  have p94 := p93.mul p3
  have p95 := p6.lift 2
  have p96 := p95.add p15 (by decide +kernel)
  have p97 := p96.scale 0x186a0
  have p98 := p97.lift 1
  have p99 := p98.sub p17 (by decide +kernel)
  have p100 := p94.mul p99
  have p101 := QR.atom (x:=t) (s:=s) (b:=b) gB 1 (↑gB) (by simp)
  have p102 := p101.mul p3
  have p103 := p102.scale 0x2540be400
  have p104 := p103.lift 1
  have p105 := p104.lift 2
  have p106 := p100.add p105 (by decide +kernel)
  have p107 := p92.mul p106
  have p108 := p0.scale 0x56bc75e2d63100000
  have p109 := p108.lift 0
  have p110 := p109.lift 1
  have p111 := p110.lift 2
  have p112 := p111.sub p107 (by decide +kernel)
  have p113 := p91.mul p112
  have p114 := p88.lift 1
  have p115 := p114.lift 1
  have p116 := p113.scale 0x5f5e100
  have p117 := p116.lift 0
  have p118 := p117.lift 2
  have p119 := p118.lift 3
  have p120 := p119.lift 3
  have p121 := p120.lift 3
  have p122 := p115.add p121 (by decide +kernel)
  have p123 := p5.add p9 (by decide +kernel)
  have p124 := QR.atom (x:=t) (s:=s) (b:=b) 0x61a7 0x186a0 0.24999 (by norm_num)
  have p125 := p124.mul p17
  have p126 := p15.scale 0x2540be400
  have p127 := p126.lift 1
  have p128 := p127.sub p125 (by decide +kernel)
  have p129 := p123.mul p128
  have p130 := p129.scale 0xde0b6b3a7640000
  have p131 := p130.lift 0
  have p132 := p131.lift 0
  have p133 := p132.lift 1
  have p134 := p133.lift 2
  have p135 := p134.lift 2
  have p136 := p135.lift 3
  have p137 := p136.lift 3
  have p138 := p137.lift 3
  have p139 := p122.sub p138 (by decide +kernel)
  have p140 := QR.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p141 := p102.mul p140
  have p142 := p94.scale 2
  have p143 := p142.add p141 (by decide +kernel)
  have p144 := QR.atom (x:=t) (s:=s) (b:=b) gW 1 (↑gW) (by simp)
  have p145 := p144.mul p3
  have p146 := p145.mul p15
  have p147 := p1.mul p146
  have p148 := QR.atom (x:=t) (s:=s) (b:=b) gV 1 (↑gV) (by simp)
  have p149 := p148.mul p3
  have p150 := p147.mul p149
  have p151 := p149.mul p149
  have p152 := p0.scale 0x2540be400
  have p153 := p152.lift 1
  have p154 := p153.lift 2
  have p155 := p154.sub p17 (by decide +kernel)
  have p156 := p151.mul p155
  have p157 := p150.scale 0x186a0
  have p158 := p157.lift 1
  have p159 := p158.add p156 (by decide +kernel)
  have p160 := p159.mul p99
  have p161 := p145.mul p145
  have p162 := p161.mul p15
  have p163 := QR.atom (x:=t) (s:=s) (b:=b) 209 100 2.09 (by norm_num)
  have p164 := p163.scale 1000
  have p165 := p164.lift 3
  have p166 := p165.add p48 (by decide +kernel)
  have p167 := p166.mul p166
  have p168 := p163.scale 0x5f5e100
  have p169 := p168.lift 3
  have p170 := p169.lift 3
  have p171 := p167.sub p170 (by decide +kernel)
  have p172 := p30.mul p171
  have p173 := p162.mul p172
  have p174 := p160.lift 0
  have p175 := p174.lift 3
  have p176 := p175.lift 3
  have p177 := p173.lift 1
  have p178 := p177.lift 1
  have p179 := p178.lift 2
  have p180 := p176.add p179 (by decide +kernel)
  have p181 := p143.mul p180
  have p182 := p181.scale 500
  have p183 := p182.lift 0
  have p184 := p183.lift 2
  have p185 := p184.lift 3
  have p186 := p139.sub p185 (by decide +kernel)
  have p187 := QR.atom (x:=t) (s:=s) (b:=b) gM 1 (↑gM) (by simp)
  have p188 := p187.mul p3
  have p189 := p188.mul p82
  have p190 := p189.mul p48
  have p191 := p190.scale 0x1312d00
  have p192 := p191.lift 1
  have p193 := p192.lift 1
  have p194 := p193.lift 2
  have p195 := p194.lift 2
  have p196 := p195.lift 3
  have p197 := p186.sub p196 (by decide +kernel)
  have p198 := QR.atom (x:=t) (s:=s) (b:=b) gH 1 (↑gH) (by simp)
  have p199 := p198.mul p3
  have p200 := p1.mul p15
  have p201 := p172.lift 2
  have p202 := p200.scale 0x2540be400
  have p203 := p202.lift 0
  have p204 := p203.lift 3
  have p205 := p204.lift 3
  have p206 := p201.sub p205 (by decide +kernel)
  have p207 := p199.mul p206
  have p208 := p207.scale 0xde0b6b3a7640000
  have p209 := p208.lift 0
  have p210 := p209.lift 1
  have p211 := p210.lift 1
  have p212 := p211.lift 2
  have p213 := p212.lift 2
  have p214 := p213.lift 3
  have p215 := p197.sub p214 (by decide +kernel)
  have p216 := QR.atom (x:=t) (s:=s) (b:=b) rX 1 (↑rX) (by simp)
  have p217 := p216.mul p3
  have p218 := p94.mul p217
  have p219 := p92.mul p99
  have p220 := p219.lift 4
  have p221 := p11.scale 0x2540be400
  have p222 := p221.lift 0
  have p223 := p222.lift 1
  have p224 := p223.lift 2
  have p225 := p220.sub p224 (by decide +kernel)
  have p226 := p1.mul p225
  have p227 := p30.mul p17
  have p228 := p92.scale 0x2540be400
  have p229 := p228.lift 1
  have p230 := p229.lift 2
  have p231 := p230.add p227 (by decide +kernel)
  have p232 := p231.mul p217
  have p233 := p226.scale 0x186a0
  have p234 := p232.lift 4
  have p235 := p233.sub p234 (by decide +kernel)
  have p236 := p218.mul p235
  have p237 := QR.atom (x:=t) (s:=s) (b:=b) rY 1 (↑rY) (by simp)
  have p238 := p237.mul p3
  have p239 := p102.mul p238
  have p240 := p17.mul p140
  have p241 := p92.scale 0x30d40
  have p242 := p241.lift 1
  have p243 := p242.lift 2
  have p244 := p240.lift 0
  have p245 := p243.sub p244 (by decide +kernel)
  have p246 := p245.lift 4
  have p247 := p11.scale 0x30d40
  have p248 := p247.lift 0
  have p249 := p248.lift 1
  have p250 := p249.lift 2
  have p251 := p246.sub p250 (by decide +kernel)
  have p252 := p239.mul p251
  have p253 := p252.scale 0x12a05f200
  have p254 := p236.add p253 (by decide +kernel)
  have p255 := p1.mul p94
  have p256 := p255.mul p217
  have p257 := p256.add p239 (by decide +kernel)
  have p258 := p155.lift 4
  have p259 := p11.scale 0x186a0
  have p260 := p259.lift 1
  have p261 := p260.lift 2
  have p262 := p258.sub p261 (by decide +kernel)
  have p263 := p149.mul p262
  have p264 := p146.scale 0x186a0
  have p265 := p264.lift 1
  have p266 := p265.lift 4
  have p267 := p266.add p263 (by decide +kernel)
  have p268 := p257.mul p267
  have p269 := p268.scale 0x186a0
  have p270 := p269.lift 0
  have p271 := p254.add p270 (by decide +kernel)
  have p272 := p17.mul p271
  have p273 := QR.atom (x:=t) (s:=s) (b:=b) rI 1 (↑rI) (by simp)
  have p274 := p273.mul p3
  have p275 := p274.mul p11
  have p276 := p155.sub p90 (by decide +kernel)
  have p277 := p276.lift 4
  have p278 := p277.sub p261 (by decide +kernel)
  have p279 := p275.mul p278
  have p280 := p272.lift 4
  have p281 := p279.scale 0x56bc75e2d63100000
  have p282 := p281.lift 0
  have p283 := p282.lift 1
  have p284 := p283.lift 2
  have p285 := p280.add p284 (by decide +kernel)
  have p286 := p215.scale 100
  have p287 := p286.lift 4
  have p288 := p287.lift 4
  have p289 := p285.lift 0
  have p290 := p289.lift 2
  have p291 := p290.lift 3
  have p292 := p291.lift 3
  have p293 := p292.lift 3
  have p294 := p288.add p293 (by decide +kernel)
  have p295 := p25.mul p294
  have p296 := QR.atom (x:=t) (s:=s) (b:=b) rP 1 (↑rP) (by simp)
  have p297 := p296.mul p3
  have p298 := p6.sub p297 (by decide +kernel)
  have p299 := QR.atom (x:=t) (s:=s) (b:=b) 0x124f9 0x186a0 0.75001 (by norm_num)
  have p300 := QR.atom (x:=t) (s:=s) (b:=b) rO 1 (↑rO) (by simp)
  have p301 := p300.mul p3
  have p302 := p124.mul p301
  have p303 := p299.scale 0x186a0
  have p304 := p303.add p302 (by decide +kernel)
  have p305 := p298.mul p304
  have p306 := p305.mul p25
  have p307 := p297.mul p21
  have p308 := p307.scale 0x2540be400
  have p309 := p306.add p308 (by decide +kernel)
  have p310 := p17.mul p309
  have p311 := p310.scale 0x38d7ea4c68000
  have p312 := p311.lift 0
  have p313 := p312.lift 0
  have p314 := p313.lift 1
  have p315 := p314.lift 2
  have p316 := p315.lift 2
  have p317 := p316.lift 3
  have p318 := p317.lift 3
  have p319 := p318.lift 3
  have p320 := p319.lift 4
  have p321 := p320.lift 4
  have p322 := p295.sub p321 (by decide +kernel)
  refine p322.yes (m:=960) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=320) rfl ?_
  refine Grid.next (n:=80) rfl ?_
  refine Grid.next (n:=16) rfl ?_
  refine Grid.next (n:=4) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def dend1 (gY rJ rT gS gB gW gV gM gH rX rY rI rP rO : ℕ) (B : Block 5) : Bool :=
  let b := 251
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
  let a15 := IntWord.aff b 16 (B 2).1 (B 2).2
  let a16 := IntWord.aff b 80 (B 1).1 (B 1).2
  let a17 := a15.times a16
  let a18 := a14.times a17
  let a19 := a6.bump b 1
  let a20 := a19.minus a11
  let a21 := a18.times a20
  let a22 := a12.times (IntWord.const 0x2540be400)
  let a23 := a22.bump b 80
  let a24 := a23.bump b 16
  let a25 := a24.plus a21
  let a26 := IntWord.const 17
  let a27 := a26.times a15
  let a28 := a27.times a15
  let a29 := IntWord.const 23
  let a30 := IntWord.aff b 320 (B 0).1 (B 0).2
  let a31 := a29.times a30
  let a32 := a31.times a15
  let a33 := a28.times (IntWord.const 2)
  let a34 := a33.bump b 320
  let a35 := a32.times (IntWord.const 5)
  let a36 := a35.bump b 16
  let a37 := a34.plus a36
  let a38 := IntWord.const 11
  let a39 := a38.times a30
  let a40 := a39.times a30
  let a41 := a37.bump b 320
  let a42 := a40.times (IntWord.const 10)
  let a43 := a42.bump b 16
  let a44 := a43.bump b 16
  let a45 := a41.minus a44
  let a46 := IntWord.const 41
  let a47 := a46.times a30
  let a48 := IntWord.aff b 4 (B 3).1 (B 3).2
  let a49 := a47.times a48
  let a50 := a49.times a48
  let a51 := a45.times (IntWord.const 0x186a0)
  let a52 := a51.bump b 4
  let a53 := a52.bump b 4
  let a54 := a50.bump b 320
  let a55 := a54.bump b 16
  let a56 := a55.bump b 16
  let a57 := a53.plus a56
  let a58 := IntWord.const 19
  let a59 := a58.times a48
  let a60 := a46.times (IntWord.const 0x9c40)
  let a61 := a60.bump b 4
  let a62 := a61.minus a59
  let a63 := IntWord.const 8
  let a64 := a63.times a15
  let a65 := a62.times (IntWord.const 5)
  let a66 := a65.bump b 16
  let a67 := a64.times (IntWord.const 8)
  let a68 := a67.bump b 4
  let a69 := a66.minus a68
  let a70 := a1.times (IntWord.const 0x186a0)
  let a71 := a70.bump b 4
  let a72 := a71.plus a48
  let a73 := a6.bump b 320
  let a74 := a73.plus a30
  let a75 := a72.times a74
  let a76 := IntWord.const 7
  let a77 := a76.times a15
  let a78 := a0.times (IntWord.const 0x7a120)
  let a79 := a78.bump b 16
  let a80 := a79.plus a77
  let a81 := a75.times a80
  let a82 := a30.times a81
  let a83 := a69.times a82
  let a84 := a83.times a48
  let a85 := a57.times (IntWord.const 0x2386f26fc10000)
  let a86 := a85.bump b 4
  let a87 := a86.plus a84
  let a88 := a15.times a87
  let a89 := a15.times (IntWord.const 0x186a0)
  let a90 := a89.bump b 80
  let a91 := a17.minus a90
  let a92 := a73.minus a30
  let a93 := IntWord.const gS
  let a94 := a93.times a3
  let a95 := a6.bump b 16
  let a96 := a95.plus a15
  let a97 := a96.times (IntWord.const 0x186a0)
  let a98 := a97.bump b 80
  let a99 := a98.minus a17
  let a100 := a94.times a99
  let a101 := IntWord.const gB
  let a102 := a101.times a3
  let a103 := a102.times (IntWord.const 0x2540be400)
  let a104 := a103.bump b 80
  let a105 := a104.bump b 16
  let a106 := a100.plus a105
  let a107 := a92.times a106
  let a108 := a0.times (IntWord.const 0x56bc75e2d63100000)
  let a109 := a108.bump b 320
  let a110 := a109.bump b 80
  let a111 := a110.bump b 16
  let a112 := a111.minus a107
  let a113 := a91.times a112
  let a114 := a88.bump b 80
  let a115 := a114.bump b 80
  let a116 := a113.times (IntWord.const 0x5f5e100)
  let a117 := a116.bump b 320
  let a118 := a117.bump b 16
  let a119 := a118.bump b 4
  let a120 := a119.bump b 4
  let a121 := a120.bump b 4
  let a122 := a115.plus a121
  let a123 := a5.plus a9
  let a124 := IntWord.const 0x61a7
  let a125 := a124.times a17
  let a126 := a15.times (IntWord.const 0x2540be400)
  let a127 := a126.bump b 80
  let a128 := a127.minus a125
  let a129 := a123.times a128
  let a130 := a129.times (IntWord.const 0xde0b6b3a7640000)
  let a131 := a130.bump b 320
  let a132 := a131.bump b 320
  let a133 := a132.bump b 80
  let a134 := a133.bump b 16
  let a135 := a134.bump b 16
  let a136 := a135.bump b 4
  let a137 := a136.bump b 4
  let a138 := a137.bump b 4
  let a139 := a122.minus a138
  let a140 := IntWord.const 1
  let a141 := a102.times a140
  let a142 := a94.times (IntWord.const 2)
  let a143 := a142.plus a141
  let a144 := IntWord.const gW
  let a145 := a144.times a3
  let a146 := a145.times a15
  let a147 := a1.times a146
  let a148 := IntWord.const gV
  let a149 := a148.times a3
  let a150 := a147.times a149
  let a151 := a149.times a149
  let a152 := a0.times (IntWord.const 0x2540be400)
  let a153 := a152.bump b 80
  let a154 := a153.bump b 16
  let a155 := a154.minus a17
  let a156 := a151.times a155
  let a157 := a150.times (IntWord.const 0x186a0)
  let a158 := a157.bump b 80
  let a159 := a158.plus a156
  let a160 := a159.times a99
  let a161 := a145.times a145
  let a162 := a161.times a15
  let a163 := IntWord.const 209
  let a164 := a163.times (IntWord.const 1000)
  let a165 := a164.bump b 4
  let a166 := a165.plus a48
  let a167 := a166.times a166
  let a168 := a163.times (IntWord.const 0x5f5e100)
  let a169 := a168.bump b 4
  let a170 := a169.bump b 4
  let a171 := a167.minus a170
  let a172 := a30.times a171
  let a173 := a162.times a172
  let a174 := a160.bump b 320
  let a175 := a174.bump b 4
  let a176 := a175.bump b 4
  let a177 := a173.bump b 80
  let a178 := a177.bump b 80
  let a179 := a178.bump b 16
  let a180 := a176.plus a179
  let a181 := a143.times a180
  let a182 := a181.times (IntWord.const 500)
  let a183 := a182.bump b 320
  let a184 := a183.bump b 16
  let a185 := a184.bump b 4
  let a186 := a139.minus a185
  let a187 := IntWord.const gM
  let a188 := a187.times a3
  let a189 := a188.times a82
  let a190 := a189.times a48
  let a191 := a190.times (IntWord.const 0x1312d00)
  let a192 := a191.bump b 80
  let a193 := a192.bump b 80
  let a194 := a193.bump b 16
  let a195 := a194.bump b 16
  let a196 := a195.bump b 4
  let a197 := a186.minus a196
  let a198 := IntWord.const gH
  let a199 := a198.times a3
  let a200 := a1.times a15
  let a201 := a172.bump b 16
  let a202 := a200.times (IntWord.const 0x2540be400)
  let a203 := a202.bump b 320
  let a204 := a203.bump b 4
  let a205 := a204.bump b 4
  let a206 := a201.minus a205
  let a207 := a199.times a206
  let a208 := a207.times (IntWord.const 0xde0b6b3a7640000)
  let a209 := a208.bump b 320
  let a210 := a209.bump b 80
  let a211 := a210.bump b 80
  let a212 := a211.bump b 16
  let a213 := a212.bump b 16
  let a214 := a213.bump b 4
  let a215 := a197.minus a214
  let a216 := IntWord.const rX
  let a217 := a216.times a3
  let a218 := a94.times a217
  let a219 := a92.times a99
  let a220 := a219.bump b 1
  let a221 := a11.times (IntWord.const 0x2540be400)
  let a222 := a221.bump b 320
  let a223 := a222.bump b 80
  let a224 := a223.bump b 16
  let a225 := a220.minus a224
  let a226 := a1.times a225
  let a227 := a30.times a17
  let a228 := a92.times (IntWord.const 0x2540be400)
  let a229 := a228.bump b 80
  let a230 := a229.bump b 16
  let a231 := a230.plus a227
  let a232 := a231.times a217
  let a233 := a226.times (IntWord.const 0x186a0)
  let a234 := a232.bump b 1
  let a235 := a233.minus a234
  let a236 := a218.times a235
  let a237 := IntWord.const rY
  let a238 := a237.times a3
  let a239 := a102.times a238
  let a240 := a17.times a140
  let a241 := a92.times (IntWord.const 0x30d40)
  let a242 := a241.bump b 80
  let a243 := a242.bump b 16
  let a244 := a240.bump b 320
  let a245 := a243.minus a244
  let a246 := a245.bump b 1
  let a247 := a11.times (IntWord.const 0x30d40)
  let a248 := a247.bump b 320
  let a249 := a248.bump b 80
  let a250 := a249.bump b 16
  let a251 := a246.minus a250
  let a252 := a239.times a251
  let a253 := a252.times (IntWord.const 0x12a05f200)
  let a254 := a236.plus a253
  let a255 := a1.times a94
  let a256 := a255.times a217
  let a257 := a256.plus a239
  let a258 := a155.bump b 1
  let a259 := a11.times (IntWord.const 0x186a0)
  let a260 := a259.bump b 80
  let a261 := a260.bump b 16
  let a262 := a258.minus a261
  let a263 := a149.times a262
  let a264 := a146.times (IntWord.const 0x186a0)
  let a265 := a264.bump b 80
  let a266 := a265.bump b 1
  let a267 := a266.plus a263
  let a268 := a257.times a267
  let a269 := a268.times (IntWord.const 0x186a0)
  let a270 := a269.bump b 320
  let a271 := a254.plus a270
  let a272 := a17.times a271
  let a273 := IntWord.const rI
  let a274 := a273.times a3
  let a275 := a274.times a11
  let a276 := a155.minus a90
  let a277 := a276.bump b 1
  let a278 := a277.minus a261
  let a279 := a275.times a278
  let a280 := a272.bump b 1
  let a281 := a279.times (IntWord.const 0x56bc75e2d63100000)
  let a282 := a281.bump b 320
  let a283 := a282.bump b 80
  let a284 := a283.bump b 16
  let a285 := a280.plus a284
  let a286 := a215.times (IntWord.const 100)
  let a287 := a286.bump b 1
  let a288 := a287.bump b 1
  let a289 := a285.bump b 320
  let a290 := a289.bump b 16
  let a291 := a290.bump b 4
  let a292 := a291.bump b 4
  let a293 := a292.bump b 4
  let a294 := a288.plus a293
  let a295 := a10.plus a188
  let a296 := a295.times a82
  let a297 := a94.times a30
  let a298 := a1.times a99
  let a299 := a298.bump b 4
  let a300 := a48.times (IntWord.const 0x186a0)
  let a301 := a300.bump b 80
  let a302 := a301.bump b 16
  let a303 := a299.plus a302
  let a304 := a1.times a17
  let a305 := a304.times a217
  let a306 := a303.times (IntWord.const 0x186a0)
  let a307 := a305.bump b 4
  let a308 := a306.plus a307
  let a309 := a297.times a308
  let a310 := a296.bump b 80
  let a311 := a309.times (IntWord.const 5)
  let a312 := a311.bump b 320
  let a313 := a310.minus a312
  let a314 := a99.bump b 320
  let a315 := a92.times (IntWord.const 0x186a0)
  let a316 := a315.bump b 80
  let a317 := a316.bump b 16
  let a318 := a314.minus a317
  let a319 := a48.times a140
  let a320 := a318.bump b 4
  let a321 := a319.times (IntWord.const 0xc350)
  let a322 := a321.bump b 320
  let a323 := a322.bump b 80
  let a324 := a323.bump b 16
  let a325 := a320.plus a324
  let a326 := a17.times a238
  let a327 := a325.times (IntWord.const 0x186a0)
  let a328 := a326.bump b 320
  let a329 := a328.bump b 4
  let a330 := a327.plus a329
  let a331 := a102.times a330
  let a332 := a331.times (IntWord.const 0x7a120)
  let a333 := a332.bump b 320
  let a334 := a313.minus a333
  let a335 := a334.times a48
  let a336 := a335.times (IntWord.const 0x77359400)
  let a337 := a336.bump b 80
  let a338 := a337.bump b 16
  let a339 := a338.bump b 16
  let a340 := a339.bump b 4
  let a341 := a340.bump b 1
  let a342 := a341.bump b 1
  let a343 := a294.plus a342
  let a344 := a25.times a343
  let a345 := IntWord.const rP
  let a346 := a345.times a3
  let a347 := a6.minus a346
  let a348 := IntWord.const 0x124f9
  let a349 := IntWord.const rO
  let a350 := a349.times a3
  let a351 := a124.times a350
  let a352 := a348.times (IntWord.const 0x186a0)
  let a353 := a352.plus a351
  let a354 := a347.times a353
  let a355 := a354.times a25
  let a356 := a346.times a21
  let a357 := a356.times (IntWord.const 0x2540be400)
  let a358 := a355.plus a357
  let a359 := a17.times a358
  let a360 := a346.times a10
  let a361 := a360.times a17
  let a362 := a361.times a82
  let a363 := a362.times a48
  let a364 := a359.times (IntWord.const 5)
  let a365 := a364.bump b 320
  let a366 := a365.bump b 320
  let a367 := a366.bump b 4
  let a368 := a367.bump b 4
  let a369 := a363.bump b 80
  let a370 := a369.bump b 1
  let a371 := a368.plus a370
  let a372 := a371.times (IntWord.const 0xb5e620f48000)
  let a373 := a372.bump b 80
  let a374 := a373.bump b 16
  let a375 := a374.bump b 16
  let a376 := a375.bump b 4
  let a377 := a376.bump b 1
  let a378 := a377.bump b 1
  let a379 := a344.minus a378
  IntWord.pass b 960 a379

lemma dend1_ok (gY rJ rT gS gB gW gV gM gH rX rY rI rP rO : ℕ) : Proves 5 0x186a0 (dend1 gY rJ rT gS gB gW gV gM gH rX rY rI rP rO) (fun u => 0 ≤ ((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))*(u 2*(0.34*u 2*u 2+1.15*u 0*u 2-1.1*u 0*u 0+0.41*u 0*u 3*u 3+(0.41-0.475*u 3-0.32*u 2)*(u 0*((2+u 3)*(1+u 0)*(1+1.4*u 2)))*u 3)+(u 2*u 1-u 2)*(1-(1-u 0)*(↑(gS)*0.00001*(1+u 2-u 2*u 1)+↑(gB)*0.00001))-(2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*(u 2-0.24999*(u 2*u 1))-(↑(gS)*0.00001+↑(gB)*0.00001*0.5)*((2*(↑(gW)*0.00001*u 2)*(↑(gV)*0.00001)+↑(gV)*0.00001*(↑(gV)*0.00001)*(1-u 2*u 1))*(1+u 2-u 2*u 1)+↑(gW)*0.00001*(↑(gW)*0.00001)*u 2*(u 0*((2.09+u 3)*(2.09+u 3)-2.09)))-↑(gM)*0.00001*(u 0*((2+u 3)*(1+u 0)*(1+1.4*u 2)))*u 3-↑(gH)*0.00001*(u 0*((2.09+u 3)*(2.09+u 3)-2.09)-2*u 2)+(u 2*u 1*(↑(gS)*0.00001*(↑(rX)*0.00001)*(2*((1-u 0)*(1+u 2-u 2*u 1)-u 4)-(1-u 0+u 0*(u 2*u 1))*(↑(rX)*0.00001))+↑(gB)*0.00001*(↑(rY)*0.00001)*(1-u 0-u 2*u 1*0.5-u 4)+(2*(↑(gS)*0.00001)*(↑(rX)*0.00001)+↑(gB)*0.00001*(↑(rY)*0.00001))*(↑(gW)*0.00001*u 2+↑(gV)*0.00001*(1-u 2*u 1-u 4)))+↑(rI)*0.00001*u 4*(1-u 2*u 1-u 2-u 4))+((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001+↑(gM)*0.00001)*(u 0*((2+u 3)*(1+u 0)*(1+1.4*u 2)))-↑(gS)*0.00001*u 0*(2*(1+u 2-u 2*u 1)+u 3+2*(u 2*u 1)*(↑(rX)*0.00001))-↑(gB)*0.00001*(1+u 2-u 2*u 1-(1-u 0)+u 3*0.5+u 2*u 1*(↑(rY)*0.00001)))*u 3)-(u 2*u 1*((1-↑(rP)*0.00001)*(0.75001+0.24999*(↑(rO)*0.00001))*((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))+↑(rP)*0.00001*(↑(rT)*0.00001*(u 2*u 1)*(1-u 4)))+↑(rP)*0.00001*(1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*(u 2*u 1)*(u 0*((2+u 3)*(1+u 0)*(1+1.4*u 2)))*u 3)) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![320,80,16,4,1]
  let b := 251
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
  have p26 := QR.atom (x:=t) (s:=s) (b:=b) 17 50 0.34 (by norm_num)
  have p27 := p26.mul p15
  have p28 := p27.mul p15
  have p29 := QR.atom (x:=t) (s:=s) (b:=b) 23 20 1.15 (by norm_num)
  have p30 := hr 0
  have p31 := p29.mul p30
  have p32 := p31.mul p15
  have p33 := p28.scale 2
  have p34 := p33.lift 0
  have p35 := p32.scale 5
  have p36 := p35.lift 2
  have p37 := p34.add p36 (by decide +kernel)
  have p38 := QR.atom (x:=t) (s:=s) (b:=b) 11 10 1.1 (by norm_num)
  have p39 := p38.mul p30
  have p40 := p39.mul p30
  have p41 := p37.lift 0
  have p42 := p40.scale 10
  have p43 := p42.lift 2
  have p44 := p43.lift 2
  have p45 := p41.sub p44 (by decide +kernel)
  have p46 := QR.atom (x:=t) (s:=s) (b:=b) 41 100 0.41 (by norm_num)
  have p47 := p46.mul p30
  have p48 := hr 3
  have p49 := p47.mul p48
  have p50 := p49.mul p48
  have p51 := p45.scale 0x186a0
  have p52 := p51.lift 3
  have p53 := p52.lift 3
  have p54 := p50.lift 0
  have p55 := p54.lift 2
  have p56 := p55.lift 2
  have p57 := p53.add p56 (by decide +kernel)
  have p58 := QR.atom (x:=t) (s:=s) (b:=b) 19 40 0.475 (by norm_num)
  have p59 := p58.mul p48
  have p60 := p46.scale 0x9c40
  have p61 := p60.lift 3
  have p62 := p61.sub p59 (by decide +kernel)
  have p63 := QR.atom (x:=t) (s:=s) (b:=b) 8 25 0.32 (by norm_num)
  have p64 := p63.mul p15
  have p65 := p62.scale 5
  have p66 := p65.lift 2
  have p67 := p64.scale 8
  have p68 := p67.lift 3
  have p69 := p66.sub p68 (by decide +kernel)
  have p70 := p1.scale 0x186a0
  have p71 := p70.lift 3
  have p72 := p71.add p48 (by decide +kernel)
  have p73 := p6.lift 0
  have p74 := p73.add p30 (by decide +kernel)
  have p75 := p72.mul p74
  have p76 := QR.atom (x:=t) (s:=s) (b:=b) 7 5 1.4 (by norm_num)
  have p77 := p76.mul p15
  have p78 := p0.scale 0x7a120
  have p79 := p78.lift 2
  have p80 := p79.add p77 (by decide +kernel)
  have p81 := p75.mul p80
  have p82 := p30.mul p81
  have p83 := p69.mul p82
  have p84 := p83.mul p48
  have p85 := p57.scale 0x2386f26fc10000
  have p86 := p85.lift 3
  have p87 := p86.add p84 (by decide +kernel)
  have p88 := p15.mul p87
  have p89 := p15.scale 0x186a0
  have p90 := p89.lift 1
  have p91 := p17.sub p90 (by decide +kernel)
  have p92 := p73.sub p30 (by decide +kernel)
  have p93 := QR.atom (x:=t) (s:=s) (b:=b) gS 1 (↑gS) (by simp)
  have p94 := p93.mul p3
  have p95 := p6.lift 2
  have p96 := p95.add p15 (by decide +kernel)
  have p97 := p96.scale 0x186a0
  have p98 := p97.lift 1
  have p99 := p98.sub p17 (by decide +kernel)
  have p100 := p94.mul p99
  have p101 := QR.atom (x:=t) (s:=s) (b:=b) gB 1 (↑gB) (by simp)
  have p102 := p101.mul p3
  have p103 := p102.scale 0x2540be400
  have p104 := p103.lift 1
  have p105 := p104.lift 2
  have p106 := p100.add p105 (by decide +kernel)
  have p107 := p92.mul p106
  have p108 := p0.scale 0x56bc75e2d63100000
  have p109 := p108.lift 0
  have p110 := p109.lift 1
  have p111 := p110.lift 2
  have p112 := p111.sub p107 (by decide +kernel)
  have p113 := p91.mul p112
  have p114 := p88.lift 1
  have p115 := p114.lift 1
  have p116 := p113.scale 0x5f5e100
  have p117 := p116.lift 0
  have p118 := p117.lift 2
  have p119 := p118.lift 3
  have p120 := p119.lift 3
  have p121 := p120.lift 3
  have p122 := p115.add p121 (by decide +kernel)
  have p123 := p5.add p9 (by decide +kernel)
  have p124 := QR.atom (x:=t) (s:=s) (b:=b) 0x61a7 0x186a0 0.24999 (by norm_num)
  have p125 := p124.mul p17
  have p126 := p15.scale 0x2540be400
  have p127 := p126.lift 1
  have p128 := p127.sub p125 (by decide +kernel)
  have p129 := p123.mul p128
  have p130 := p129.scale 0xde0b6b3a7640000
  have p131 := p130.lift 0
  have p132 := p131.lift 0
  have p133 := p132.lift 1
  have p134 := p133.lift 2
  have p135 := p134.lift 2
  have p136 := p135.lift 3
  have p137 := p136.lift 3
  have p138 := p137.lift 3
  have p139 := p122.sub p138 (by decide +kernel)
  have p140 := QR.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p141 := p102.mul p140
  have p142 := p94.scale 2
  have p143 := p142.add p141 (by decide +kernel)
  have p144 := QR.atom (x:=t) (s:=s) (b:=b) gW 1 (↑gW) (by simp)
  have p145 := p144.mul p3
  have p146 := p145.mul p15
  have p147 := p1.mul p146
  have p148 := QR.atom (x:=t) (s:=s) (b:=b) gV 1 (↑gV) (by simp)
  have p149 := p148.mul p3
  have p150 := p147.mul p149
  have p151 := p149.mul p149
  have p152 := p0.scale 0x2540be400
  have p153 := p152.lift 1
  have p154 := p153.lift 2
  have p155 := p154.sub p17 (by decide +kernel)
  have p156 := p151.mul p155
  have p157 := p150.scale 0x186a0
  have p158 := p157.lift 1
  have p159 := p158.add p156 (by decide +kernel)
  have p160 := p159.mul p99
  have p161 := p145.mul p145
  have p162 := p161.mul p15
  have p163 := QR.atom (x:=t) (s:=s) (b:=b) 209 100 2.09 (by norm_num)
  have p164 := p163.scale 1000
  have p165 := p164.lift 3
  have p166 := p165.add p48 (by decide +kernel)
  have p167 := p166.mul p166
  have p168 := p163.scale 0x5f5e100
  have p169 := p168.lift 3
  have p170 := p169.lift 3
  have p171 := p167.sub p170 (by decide +kernel)
  have p172 := p30.mul p171
  have p173 := p162.mul p172
  have p174 := p160.lift 0
  have p175 := p174.lift 3
  have p176 := p175.lift 3
  have p177 := p173.lift 1
  have p178 := p177.lift 1
  have p179 := p178.lift 2
  have p180 := p176.add p179 (by decide +kernel)
  have p181 := p143.mul p180
  have p182 := p181.scale 500
  have p183 := p182.lift 0
  have p184 := p183.lift 2
  have p185 := p184.lift 3
  have p186 := p139.sub p185 (by decide +kernel)
  have p187 := QR.atom (x:=t) (s:=s) (b:=b) gM 1 (↑gM) (by simp)
  have p188 := p187.mul p3
  have p189 := p188.mul p82
  have p190 := p189.mul p48
  have p191 := p190.scale 0x1312d00
  have p192 := p191.lift 1
  have p193 := p192.lift 1
  have p194 := p193.lift 2
  have p195 := p194.lift 2
  have p196 := p195.lift 3
  have p197 := p186.sub p196 (by decide +kernel)
  have p198 := QR.atom (x:=t) (s:=s) (b:=b) gH 1 (↑gH) (by simp)
  have p199 := p198.mul p3
  have p200 := p1.mul p15
  have p201 := p172.lift 2
  have p202 := p200.scale 0x2540be400
  have p203 := p202.lift 0
  have p204 := p203.lift 3
  have p205 := p204.lift 3
  have p206 := p201.sub p205 (by decide +kernel)
  have p207 := p199.mul p206
  have p208 := p207.scale 0xde0b6b3a7640000
  have p209 := p208.lift 0
  have p210 := p209.lift 1
  have p211 := p210.lift 1
  have p212 := p211.lift 2
  have p213 := p212.lift 2
  have p214 := p213.lift 3
  have p215 := p197.sub p214 (by decide +kernel)
  have p216 := QR.atom (x:=t) (s:=s) (b:=b) rX 1 (↑rX) (by simp)
  have p217 := p216.mul p3
  have p218 := p94.mul p217
  have p219 := p92.mul p99
  have p220 := p219.lift 4
  have p221 := p11.scale 0x2540be400
  have p222 := p221.lift 0
  have p223 := p222.lift 1
  have p224 := p223.lift 2
  have p225 := p220.sub p224 (by decide +kernel)
  have p226 := p1.mul p225
  have p227 := p30.mul p17
  have p228 := p92.scale 0x2540be400
  have p229 := p228.lift 1
  have p230 := p229.lift 2
  have p231 := p230.add p227 (by decide +kernel)
  have p232 := p231.mul p217
  have p233 := p226.scale 0x186a0
  have p234 := p232.lift 4
  have p235 := p233.sub p234 (by decide +kernel)
  have p236 := p218.mul p235
  have p237 := QR.atom (x:=t) (s:=s) (b:=b) rY 1 (↑rY) (by simp)
  have p238 := p237.mul p3
  have p239 := p102.mul p238
  have p240 := p17.mul p140
  have p241 := p92.scale 0x30d40
  have p242 := p241.lift 1
  have p243 := p242.lift 2
  have p244 := p240.lift 0
  have p245 := p243.sub p244 (by decide +kernel)
  have p246 := p245.lift 4
  have p247 := p11.scale 0x30d40
  have p248 := p247.lift 0
  have p249 := p248.lift 1
  have p250 := p249.lift 2
  have p251 := p246.sub p250 (by decide +kernel)
  have p252 := p239.mul p251
  have p253 := p252.scale 0x12a05f200
  have p254 := p236.add p253 (by decide +kernel)
  have p255 := p1.mul p94
  have p256 := p255.mul p217
  have p257 := p256.add p239 (by decide +kernel)
  have p258 := p155.lift 4
  have p259 := p11.scale 0x186a0
  have p260 := p259.lift 1
  have p261 := p260.lift 2
  have p262 := p258.sub p261 (by decide +kernel)
  have p263 := p149.mul p262
  have p264 := p146.scale 0x186a0
  have p265 := p264.lift 1
  have p266 := p265.lift 4
  have p267 := p266.add p263 (by decide +kernel)
  have p268 := p257.mul p267
  have p269 := p268.scale 0x186a0
  have p270 := p269.lift 0
  have p271 := p254.add p270 (by decide +kernel)
  have p272 := p17.mul p271
  have p273 := QR.atom (x:=t) (s:=s) (b:=b) rI 1 (↑rI) (by simp)
  have p274 := p273.mul p3
  have p275 := p274.mul p11
  have p276 := p155.sub p90 (by decide +kernel)
  have p277 := p276.lift 4
  have p278 := p277.sub p261 (by decide +kernel)
  have p279 := p275.mul p278
  have p280 := p272.lift 4
  have p281 := p279.scale 0x56bc75e2d63100000
  have p282 := p281.lift 0
  have p283 := p282.lift 1
  have p284 := p283.lift 2
  have p285 := p280.add p284 (by decide +kernel)
  have p286 := p215.scale 100
  have p287 := p286.lift 4
  have p288 := p287.lift 4
  have p289 := p285.lift 0
  have p290 := p289.lift 2
  have p291 := p290.lift 3
  have p292 := p291.lift 3
  have p293 := p292.lift 3
  have p294 := p288.add p293 (by decide +kernel)
  have p295 := p10.add p188 (by decide +kernel)
  have p296 := p295.mul p82
  have p297 := p94.mul p30
  have p298 := p1.mul p99
  have p299 := p298.lift 3
  have p300 := p48.scale 0x186a0
  have p301 := p300.lift 1
  have p302 := p301.lift 2
  have p303 := p299.add p302 (by decide +kernel)
  have p304 := p1.mul p17
  have p305 := p304.mul p217
  have p306 := p303.scale 0x186a0
  have p307 := p305.lift 3
  have p308 := p306.add p307 (by decide +kernel)
  have p309 := p297.mul p308
  have p310 := p296.lift 1
  have p311 := p309.scale 5
  have p312 := p311.lift 0
  have p313 := p310.sub p312 (by decide +kernel)
  have p314 := p99.lift 0
  have p315 := p92.scale 0x186a0
  have p316 := p315.lift 1
  have p317 := p316.lift 2
  have p318 := p314.sub p317 (by decide +kernel)
  have p319 := p48.mul p140
  have p320 := p318.lift 3
  have p321 := p319.scale 0xc350
  have p322 := p321.lift 0
  have p323 := p322.lift 1
  have p324 := p323.lift 2
  have p325 := p320.add p324 (by decide +kernel)
  have p326 := p17.mul p238
  have p327 := p325.scale 0x186a0
  have p328 := p326.lift 0
  have p329 := p328.lift 3
  have p330 := p327.add p329 (by decide +kernel)
  have p331 := p102.mul p330
  have p332 := p331.scale 0x7a120
  have p333 := p332.lift 0
  have p334 := p313.sub p333 (by decide +kernel)
  have p335 := p334.mul p48
  have p336 := p335.scale 0x77359400
  have p337 := p336.lift 1
  have p338 := p337.lift 2
  have p339 := p338.lift 2
  have p340 := p339.lift 3
  have p341 := p340.lift 4
  have p342 := p341.lift 4
  have p343 := p294.add p342 (by decide +kernel)
  have p344 := p25.mul p343
  have p345 := QR.atom (x:=t) (s:=s) (b:=b) rP 1 (↑rP) (by simp)
  have p346 := p345.mul p3
  have p347 := p6.sub p346 (by decide +kernel)
  have p348 := QR.atom (x:=t) (s:=s) (b:=b) 0x124f9 0x186a0 0.75001 (by norm_num)
  have p349 := QR.atom (x:=t) (s:=s) (b:=b) rO 1 (↑rO) (by simp)
  have p350 := p349.mul p3
  have p351 := p124.mul p350
  have p352 := p348.scale 0x186a0
  have p353 := p352.add p351 (by decide +kernel)
  have p354 := p347.mul p353
  have p355 := p354.mul p25
  have p356 := p346.mul p21
  have p357 := p356.scale 0x2540be400
  have p358 := p355.add p357 (by decide +kernel)
  have p359 := p17.mul p358
  have p360 := p346.mul p10
  have p361 := p360.mul p17
  have p362 := p361.mul p82
  have p363 := p362.mul p48
  have p364 := p359.scale 5
  have p365 := p364.lift 0
  have p366 := p365.lift 0
  have p367 := p366.lift 3
  have p368 := p367.lift 3
  have p369 := p363.lift 1
  have p370 := p369.lift 4
  have p371 := p368.add p370 (by decide +kernel)
  have p372 := p371.scale 0xb5e620f48000
  have p373 := p372.lift 1
  have p374 := p373.lift 2
  have p375 := p374.lift 2
  have p376 := p375.lift 3
  have p377 := p376.lift 4
  have p378 := p377.lift 4
  have p379 := p344.sub p378 (by decide +kernel)
  refine p379.yes (m:=960) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=320) rfl ?_
  refine Grid.next (n:=80) rfl ?_
  refine Grid.next (n:=16) rfl ?_
  refine Grid.next (n:=4) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def dend2 (gY rJ rT gM gS rX gB rY rP rO : ℕ) (B : Block 5) : Bool :=
  let b := 208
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
  let a30 := IntWord.aff b 2 (B 3).1 (B 3).2
  let a31 := a1.times (IntWord.const 0x186a0)
  let a32 := a31.bump b 2
  let a33 := a32.plus a30
  let a34 := a6.bump b 24
  let a35 := a34.plus a29
  let a36 := a33.times a35
  let a37 := IntWord.const 7
  let a38 := a37.times a15
  let a39 := a0.times (IntWord.const 0x7a120)
  let a40 := a39.bump b 4
  let a41 := a40.plus a38
  let a42 := a36.times a41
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
  let a55 := a30.bump b 4
  let a56 := a54.plus a55
  let a57 := a50.times a56
  let a58 := a57.times (IntWord.const 0x7a120)
  let a59 := a58.bump b 24
  let a60 := a44.minus a59
  let a61 := IntWord.const gB
  let a62 := a61.times a3
  let a63 := IntWord.const rY
  let a64 := a63.times a3
  let a65 := a62.times a64
  let a66 := a15.bump b 24
  let a67 := a29.bump b 4
  let a68 := a66.plus a67
  let a69 := IntWord.const 1
  let a70 := a30.times a69
  let a71 := a68.times (IntWord.const 2)
  let a72 := a71.bump b 2
  let a73 := a70.bump b 24
  let a74 := a73.bump b 4
  let a75 := a72.plus a74
  let a76 := a65.times a75
  let a77 := a76.times (IntWord.const 0x5d21dba00)
  let a78 := a77.bump b 24
  let a79 := a60.minus a78
  let a80 := a25.times a79
  let a81 := IntWord.const rP
  let a82 := a81.times a3
  let a83 := a6.minus a82
  let a84 := IntWord.const rO
  let a85 := a84.times a3
  let a86 := a69.times a85
  let a87 := a69.times (IntWord.const 0x186a0)
  let a88 := a87.plus a86
  let a89 := a83.times a88
  let a90 := a89.times a25
  let a91 := a82.times a21
  let a92 := a91.times (IntWord.const 0x30d40)
  let a93 := a90.plus a92
  let a94 := a93.times a43
  let a95 := a80.times (IntWord.const 0x30d40)
  let a96 := a95.plus a94
  IntWord.pass b 72 a96

lemma dend2_ok (gY rJ rT gM gS rX gB rY rP rO : ℕ) : Proves 5 0x186a0 (dend2 gY rJ rT gM gS rX gB rY rP rO) (fun u => 0 ≤ ((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))*((↑(gM)*0.00001+↑(gY)*0.00001)*(u 0*((2+u 3)*(1+u 0)*(1+1.4*u 2)))-↑(gS)*0.00001*(↑(rX)*0.00001)*u 0*(2*(1+u 2)+u 3)-↑(gB)*0.00001*(↑(rY)*0.00001)*(u 2+u 0+u 3*0.5))+((1-↑(rP)*0.00001)*(0.5+0.5*(↑(rO)*0.00001))*((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))+↑(rP)*0.00001*(↑(rT)*0.00001*(u 2*u 1)*(1-u 4)))*(u 0*((2+u 3)*(1+u 0)*(1+1.4*u 2)))) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![24,12,4,2,1]
  let b := 208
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
  have p30 := hr 3
  have p31 := p1.scale 0x186a0
  have p32 := p31.lift 3
  have p33 := p32.add p30 (by decide +kernel)
  have p34 := p6.lift 0
  have p35 := p34.add p29 (by decide +kernel)
  have p36 := p33.mul p35
  have p37 := QR.atom (x:=t) (s:=s) (b:=b) 7 5 1.4 (by norm_num)
  have p38 := p37.mul p15
  have p39 := p0.scale 0x7a120
  have p40 := p39.lift 2
  have p41 := p40.add p38 (by decide +kernel)
  have p42 := p36.mul p41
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
  have p55 := p30.lift 2
  have p56 := p54.add p55 (by decide +kernel)
  have p57 := p50.mul p56
  have p58 := p57.scale 0x7a120
  have p59 := p58.lift 0
  have p60 := p44.sub p59 (by decide +kernel)
  have p61 := QR.atom (x:=t) (s:=s) (b:=b) gB 1 (↑gB) (by simp)
  have p62 := p61.mul p3
  have p63 := QR.atom (x:=t) (s:=s) (b:=b) rY 1 (↑rY) (by simp)
  have p64 := p63.mul p3
  have p65 := p62.mul p64
  have p66 := p15.lift 0
  have p67 := p29.lift 2
  have p68 := p66.add p67 (by decide +kernel)
  have p69 := QR.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p70 := p30.mul p69
  have p71 := p68.scale 2
  have p72 := p71.lift 3
  have p73 := p70.lift 0
  have p74 := p73.lift 2
  have p75 := p72.add p74 (by decide +kernel)
  have p76 := p65.mul p75
  have p77 := p76.scale 0x5d21dba00
  have p78 := p77.lift 0
  have p79 := p60.sub p78 (by decide +kernel)
  have p80 := p25.mul p79
  have p81 := QR.atom (x:=t) (s:=s) (b:=b) rP 1 (↑rP) (by simp)
  have p82 := p81.mul p3
  have p83 := p6.sub p82 (by decide +kernel)
  have p84 := QR.atom (x:=t) (s:=s) (b:=b) rO 1 (↑rO) (by simp)
  have p85 := p84.mul p3
  have p86 := p69.mul p85
  have p87 := p69.scale 0x186a0
  have p88 := p87.add p86 (by decide +kernel)
  have p89 := p83.mul p88
  have p90 := p89.mul p25
  have p91 := p82.mul p21
  have p92 := p91.scale 0x30d40
  have p93 := p90.add p92 (by decide +kernel)
  have p94 := p93.mul p43
  have p95 := p80.scale 0x30d40
  have p96 := p95.add p94 (by decide +kernel)
  refine p96.yes (m:=72) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=24) rfl ?_
  refine Grid.next (n:=12) rfl ?_
  refine Grid.next (n:=4) rfl ?_
  refine Grid.next (n:=2) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def dend3 (gY rJ rT gH gS gB gW rX rY gV rI : ℕ) (B : Block 5) : Bool :=
  let b := 205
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
  let a15 := IntWord.aff b 3 (B 2).1 (B 2).2
  let a16 := IntWord.aff b 12 (B 1).1 (B 1).2
  let a17 := a15.times a16
  let a18 := a14.times a17
  let a19 := a6.bump b 1
  let a20 := a19.minus a11
  let a21 := a18.times a20
  let a22 := a12.times (IntWord.const 0x2540be400)
  let a23 := a22.bump b 12
  let a24 := a23.bump b 3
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
  let a42 := a41.bump b 3
  let a43 := a42.plus a40
  let a44 := a1.times a29
  let a45 := IntWord.const rX
  let a46 := a45.times a3
  let a47 := a44.times a46
  let a48 := IntWord.const rY
  let a49 := a48.times a3
  let a50 := a31.times a49
  let a51 := a47.plus a50
  let a52 := IntWord.const gV
  let a53 := a52.times a3
  let a54 := a51.times a53
  let a55 := a54.times (IntWord.const 0x30d40)
  let a56 := a55.bump b 3
  let a57 := a43.minus a56
  let a58 := a17.times a57
  let a59 := IntWord.const rI
  let a60 := a59.times a3
  let a61 := a60.times a11
  let a62 := a58.bump b 1
  let a63 := a61.times (IntWord.const 0xad78ebc5ac6200000)
  let a64 := a63.bump b 12
  let a65 := a64.bump b 3
  let a66 := a65.bump b 3
  let a67 := a62.minus a66
  let a68 := a25.times a67
  IntWord.pass b 36 a68

lemma dend3_ok (gY rJ rT gH gS gB gW rX rY gV rI : ℕ) : Proves 5 0x186a0 (dend3 gY rJ rT gH gS gB gW rX rY gV rI) (fun u => 0 ≤ ((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))*(u 2*u 1*(↑(gH)*0.00001+(↑(gS)*0.00001+↑(gB)*0.00001*0.5)*(↑(gW)*0.00001)*(↑(gW)*0.00001)*u 2-(2*(↑(gS)*0.00001)*(↑(rX)*0.00001)+↑(gB)*0.00001*(↑(rY)*0.00001))*(↑(gV)*0.00001))-↑(rI)*0.00001*u 4)) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![36,12,3,3,1]
  let b := 205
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
  have p44 := p1.mul p29
  have p45 := QR.atom (x:=t) (s:=s) (b:=b) rX 1 (↑rX) (by simp)
  have p46 := p45.mul p3
  have p47 := p44.mul p46
  have p48 := QR.atom (x:=t) (s:=s) (b:=b) rY 1 (↑rY) (by simp)
  have p49 := p48.mul p3
  have p50 := p31.mul p49
  have p51 := p47.add p50 (by decide +kernel)
  have p52 := QR.atom (x:=t) (s:=s) (b:=b) gV 1 (↑gV) (by simp)
  have p53 := p52.mul p3
  have p54 := p51.mul p53
  have p55 := p54.scale 0x30d40
  have p56 := p55.lift 2
  have p57 := p43.sub p56 (by decide +kernel)
  have p58 := p17.mul p57
  have p59 := QR.atom (x:=t) (s:=s) (b:=b) rI 1 (↑rI) (by simp)
  have p60 := p59.mul p3
  have p61 := p60.mul p11
  have p62 := p58.lift 4
  have p63 := p61.scale 0xad78ebc5ac6200000
  have p64 := p63.lift 1
  have p65 := p64.lift 2
  have p66 := p65.lift 2
  have p67 := p62.sub p66 (by decide +kernel)
  have p68 := p25.mul p67
  refine p68.yes (m:=36) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=36) rfl ?_
  refine Grid.next (n:=12) rfl ?_
  refine Grid.next (n:=3) rfl ?_
  refine Grid.next (n:=3) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def dend4 (gY rJ rT gH gS gB gW rI : ℕ) (B : Block 5) : Bool :=
  let b := 163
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
  let a15 := IntWord.aff b 2 (B 2).1 (B 2).2
  let a16 := IntWord.aff b 6 (B 1).1 (B 1).2
  let a17 := a15.times a16
  let a18 := a14.times a17
  let a19 := a6.bump b 1
  let a20 := a19.minus a11
  let a21 := a18.times a20
  let a22 := a12.times (IntWord.const 0x2540be400)
  let a23 := a22.bump b 6
  let a24 := a23.bump b 2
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
  let a42 := a41.bump b 2
  let a43 := a42.plus a40
  let a44 := IntWord.const rI
  let a45 := a44.times a3
  let a46 := a45.times (IntWord.const 0x71afd498d0000)
  let a47 := a46.bump b 2
  let a48 := a43.minus a47
  let a49 := a25.times a48
  IntWord.pass b 12 a49

lemma dend4_ok (gY rJ rT gH gS gB gW rI : ℕ) : Proves 5 0x186a0 (dend4 gY rJ rT gH gS gB gW rI) (fun u => 0 ≤ ((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))*(↑(gH)*0.00001+(↑(gS)*0.00001+↑(gB)*0.00001*0.5)*(↑(gW)*0.00001)*(↑(gW)*0.00001)*u 2-↑(rI)*0.00001)) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![12,6,2,2,1]
  let b := 163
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
  have p44 := QR.atom (x:=t) (s:=s) (b:=b) rI 1 (↑rI) (by simp)
  have p45 := p44.mul p3
  have p46 := p45.scale 0x71afd498d0000
  have p47 := p46.lift 2
  have p48 := p43.sub p47 (by decide +kernel)
  have p49 := p25.mul p48
  refine p49.yes (m:=12) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=12) rfl ?_
  refine Grid.next (n:=6) rfl ?_
  refine Grid.next (n:=2) rfl ?_
  refine Grid.next (n:=2) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

structure Fare where
  gS : ℕ
  gB : ℕ
  gM : ℕ
  gH : ℕ
  gY : ℕ
  gW : ℕ
  gV : ℕ

structure Move where
  rJ : ℕ
  rP : ℕ
  rO : ℕ
  rT : ℕ
  rX : ℕ
  rY : ℕ
  rI : ℕ

def Move.read (i : ℕ) : Move :=
  ⟨Bits.field20 i 0, Bits.field20 i 1, Bits.field20 i 2, Bits.field20 i 3,
   Bits.field20 i 4, Bits.field20 i 5, Bits.field20 i 6⟩

def Fare.accept (p : Fare) (pick : ℕ → Move) (B : Block 5) (i : ℕ) :=
  let m := pick i
  decide (m.rP ≤ m.rT ∧ 0 < m.rT ∧ m.rT ≤ 0x186a0 ∧ m.rO ≤ 0x186a0 ∧
    m.rX ≤ 0x186a0 ∧ m.rY ≤ 0x186a0) &&
    dend0 p.gY m.rJ m.rT p.gS p.gB p.gW p.gV p.gM p.gH m.rX m.rY m.rI m.rP m.rO B &&
    dend1 p.gY m.rJ m.rT p.gS p.gB p.gW p.gV p.gM p.gH m.rX m.rY m.rI m.rP m.rO B &&
    dend2 p.gY m.rJ m.rT p.gM p.gS m.rX p.gB m.rY m.rP m.rO B &&
    dend3 p.gY m.rJ m.rT p.gH p.gS p.gB p.gW m.rX m.rY p.gV m.rI B &&
    dend4 p.gY m.rJ m.rT p.gH p.gS p.gB p.gW m.rI B

def height (δ T : ℝ) := δ*((2.09+T)*(2.09+T)-2.09)
def short (δ z T : ℝ) := height δ T-2*z
def fee (δ z T : ℝ) := δ*((2+T)*(1+δ)*(1+1.4*z))
def factor (_δ _z : ℝ) := (0:ℝ)
def expense (δ z T : ℝ) := z*(0.34*z*z+1.15*δ*z-1.1*δ*δ+0.41*δ*T*T+(0.41-0.475*T-0.32*z)*fee δ z T*T)
def Fare.goal (p : Fare) (δ a z T f : ℝ) :=
  ∃ j v o t x y i, Pass δ z (z*a) 0 T (fee δ z T) (factor δ z) (height δ T) (short δ z T) (expense δ z T)
    (cv p.gS) (cv p.gB) (cv p.gM) (cv p.gH) (cv p.gY) (cv p.gW) (cv p.gV) j v o t x y i f

lemma half (a : ℝ) : a/2 = a*0.5 := by ring

lemma Fare.sound (p : Fare) (pick : ℕ → Move) (y : Fin 5 → ℝ) (B : Block 5) (i : ℕ)
    (h : Inside 0x186a0 B y) (t : p.accept pick B i = true) :
    p.goal (y 0) (y 1) (y 2) (y 3) (y 4) := by
  let m := pick i
  simp only [accept, Bool.and_eq_true,decide_eq_true_eq] at t
  obtain ⟨⟨⟨⟨⟨⟨hpt,hnt,hut,huo,hux,huy⟩,b0⟩,b1⟩,b2⟩,b3⟩,b4⟩ := t
  refine ⟨cv m.rJ,cv m.rP,cv m.rO,cv m.rT,cv m.rX,cv m.rY,cv m.rI,
    cv_n _,cv_n _,cv_m hpt,cv_pos hnt,cv_u hut,cv_n _,cv_u huo,cv_n _,cv_u hux,cv_n _,cv_u huy,
    cv_n _,?_,?_,?_,?_,?_⟩
  all_goals simp only [primary,secondary,third,fourth,den,quote,test,mark,slope,al,total,
    amount,share,base,off,hit,overall,extraPay,charge,pow_two,zero_mul,mul_zero,add_zero,zero_add,
    sub_zero,half,factor]
  · exact dend0_ok p.gY m.rJ m.rT p.gS p.gB p.gW p.gV p.gM p.gH m.rX m.rY m.rI m.rP m.rO y B h b0
  · exact dend1_ok p.gY m.rJ m.rT p.gS p.gB p.gW p.gV p.gM p.gH m.rX m.rY m.rI m.rP m.rO y B h b1
  · exact dend2_ok p.gY m.rJ m.rT p.gM p.gS m.rX p.gB m.rY m.rP m.rO y B h b2
  · rw [← mul_assoc _ (cv p.gW) (cv p.gW)]
    exact dend3_ok p.gY m.rJ m.rT p.gH p.gS p.gB p.gW m.rX m.rY p.gV m.rI y B h b3
  · rw [← mul_assoc _ (cv p.gW) (cv p.gW)]
    exact dend4_ok p.gY m.rJ m.rT p.gH p.gS p.gB p.gW m.rI y B h b4
structure Page where
  fare : Fare
  pick : ℕ → Move
  tree : Tree 5

def extend (B : Block 4) : Block 5 := ![B 0,B 1,B 2,B 3,(0,0x186a0)]

def Page.run (p : Page) (B : Block 4) :=
  p.tree.run (p.fare.accept p.pick) (extend B)

def Ready (δ a z T : ℝ) :=
  ∃ s b m M Y w v, Table δ z (z*a) 0 T (fee δ z T) (factor δ z) (height δ T) (short δ z T) (expense δ z T) s b m M Y w v

lemma Page.good (p : Page) (y : Fin 4 → ℝ) (B : Block 4)
    (h : Inside 0x186a0 B y) (t : p.run B = true) :
    Ready (y 0) (y 1) (y 2) (y 3) := by
  let r := p.fare
  refine ⟨cv r.gS,cv r.gB,cv r.gM,cv r.gH,cv r.gY,cv r.gW,cv r.gV,
    cv_n _,cv_n _,cv_n _,cv_n _,cv_n _,cv_n _,cv_n _,?_⟩
  intro f nf uf
  have d : Inside 0x186a0 (extend B) ![y 0,y 1,y 2,y 3,f] := by
    intro i
    fin_cases i
    · exact h 0
    · exact h 1
    · exact h 2
    · exact h 3
    norm_num [extend]
    constructor <;> linarith
  exact Tree.good (P:=fun x => r.goal (x 0) (x 1) (x 2) (x 3) (x 4)) (r.sound p.pick) p.tree d t

def run (ps : ℕ → Page) (t : Tree 4) (B : Block 4) :=
  t.run (fun B i => (ps i).run B) B

def Covers (B : Block 4) :=
  ∀ y, Inside 0x186a0 B y → Ready (y 0) (y 1) (y 2) (y 3)

lemma cover (ps : ℕ → Page) (t : Tree 4) (B : Block 4)
    (z : run ps t B = true) : Covers B :=
  fun _ h => Tree.good (P:=fun x => Ready (x 0) (x 1) (x 2) (x 3))
    (fun x b i h => (ps i).good x b h) t h z

lemma Covers.join {B : Block 4} (i : Fin 4) (m : ℕ)
    (l : Covers (Tree.lower B i m)) (r : Covers (Tree.upper B i m)) : Covers B := by
  intro y hy
  rcases le_total ((0x186a0 : ℕ) * y i) m with e|e
  · refine l y (fun j => ?_)
    by_cases k : j = i
    · subst j
      simpa [Tree.lower] using And.intro (hy i).1 e
    simpa [Tree.lower,k] using hy j
  refine r y (fun j => ?_)
  by_cases k : j = i
  · subst j
    simpa [Tree.upper] using And.intro e (hy i).2
  simpa [Tree.upper,k] using hy j




def wave0LLLPage0 : Page :=
  ⟨⟨0x161ce,0,0xb31,13,0,0x1bd6,0⟩,Move.read,
  (Bits.readTree 7 0x61a8002ccc61a800000061a800000030d40025d830d3e0000030d3e00000186a001731185f41853f185f4000000c35000f7e8c1420b9408c142000000003c806ddd2808f007a12280e180927c2e1a800c7b05d50860a1c5d508000003c0f16d4e186a016d4e000000006200aae65c15229d4e30d4029d4e00000000c60124f8b7e3e1f63e2fc081f63e0000010000010231091760f83609176000000a000000875e0218084272821808000006c0000045b300a4a819d9807e700000020000002397c060c40c54c026a20000019000001225c034f705ea100732000000008100030d5012e00061a501db000c355028800186a503310030d4503c10061a85058300c3505)⟩


def wave0LLLPage1 : Page :=
  ⟨⟨0x15cd7,0,0xe1b,294,0,0x1a60,208⟩,Move.read,
  (Bits.readTree 6 0x1cac30d400000030d40000001800000019b0186820000018682000000e80000010620c350000000c3500000000040807a122809700927c2f40000010dec5bf6c61a805bf6c000003a000000e6182956630d402956600000001020124f8ba000000ce361003d186a01003d0000008000001e3e01e9a230d401e9a2000001180000080ff0366a045830366a000000004100124fac000000206040a2c20cdfe0a2c2000001a80000088070195b82fd60195b8000000041000927adc00000115c60364f04f0b01fd6000000a1000001212d0428704df400d63000000008400061a50133000c355028f00186a503e80030d4504950061a8505ef00c3505)⟩

def wave0LLLList : ℕ → Page :=
  Bits.lookupD (wave0LLLPage1)
    [wave0LLLPage0]

def wave0LLLTree : Tree 4 :=
  (Bits.readTree 1 0x2000010016a83)

theorem wave0LLL : Covers ![(0xb7d,0x1047),(0x1adb0,0x1f7e8),(0xfa0,0x1db0),(0,0x416e)] :=
  cover wave0LLLList wave0LLLTree _ (by decide +kernel)


def wave0LLRLPage0 : Page :=
  ⟨⟨0x15f06,0,0x8aa,6,0,0x1869,0⟩,Move.read,
  (Bits.readTree 8 0x138630ce00000030ce000000180430cce0000030cce00000000c002ab98b0000000f79186a000000186a0000000800000091e8c350000000c350000000003e8086472d524619b061a80619b0000002000000317630d400000030d4000000000fa01b774a021401e848a04b80249f0b000000214d1826f186a01826f000000f5c45acc461a805acc4000000018802ab99712a0a6410c3500a641000000003180493e2e1cb07c730c34387c730000007977046fb862f0046fb80000060000010163069360a1e906936000000007f00249f5800000214b609014108da090140000011000001106003156070fb03156000000008100124f5893d011cd0337c8119880000058000008c4601a4e831e980e388000000040000493ad0000008fd9025090327780b9b0000006000001236602605065c100c08000000d000001241f016de0602f0036300000000800001865012b00030d501d700061a50314000c355046c00186a505a70030d4506370061a8507fd00c3505)⟩


def wave0LLRLPage1 : Page :=
  ⟨⟨0x160ec,0,0x977,6,0,0x1ac0,0⟩,Move.read,
  (Bits.readTree 7 0x200000015a430d400000030d40000001e8830c6a0000030c6a00000120f186a000000186a00000000061010c8e5b090c31e8c3500c31e800000773060c4061a8060c400000000184036ee9403b803d0914081c0493e160000003f50308c830d40308c8000001ec90b5cb0c3500b5cb00000000310055732e21f14d55186a014d55000000006300927c5bc7a0f9d5165d60f9d5000000f03408ecd0be0b08ecd000000801f834e30505b834e3000000003280124fac2ab41293021e1c12930000003000000441900ccf01cac00ccf0000000020000493d63424045a20e736045a200000140000023266064b20c95e03954000000010000124eb60000023ccc07f540c39c02b34000001500000123540280505d4f00672000000008100030d5012d00061a5026a000c35503a700186a504c80030d4505580061a85071e00c3505)⟩


def wave0LLRLPage2 : Page :=
  ⟨⟨0x1619a,0,0x433,18,0,0x14e0,0⟩,Move.read,
  (Bits.readTree 7 0x80000002038c350000000c3500000005b38c350000000c35000000077e8c350000000c3500000005cac60c2061a8060c200000000184036ee9403b403d091405e40493e16000000304316fd7186a016fd7000000c098290f630d40290f600000000c60124f8b83121e842307ae1e842000001e17c11682197a611682000001fe000cf021552e0cf0200000000c800493eb0b45049d6096ef049d6000000900000087c70192683e1a819268000000040800927ac67d408bdc2018c08bdc000003800000463c01d7501b04809b44000000020000249d600000023ece09ec80dba402ec2000001700000123140372b0681600757000000008100030d5012e00061a5026b000c35503a900186a504c90030d4505590061a85069200c3505)⟩


def wave0LLRLPage3 : Page :=
  ⟨⟨0x15f2d,0,0x5c5,11,0,0x1975,0⟩,Move.read,
  (Bits.readTree 7 0x76b183c500001183c500000080000004438c350000000c350000000003e80aae62c00000033e061a800000061a80000003d8461a800000061a800000000180043239693830bb630ce630bb6000001c38182350a09c18235000000006100dbba500ee00f424502230124f85c000000df505ba0061a805ba000000033f00a42f0c3500a42f000000003180493e2e00000195e21ea3630d401ea36000001e7ce11c281899411c28000001f31e0d3a6121140d3a600000140000040b4c16c60237e816c6000000001fc007a114043c00927d62000002146008b1e0fb0608b1e00000140000021c8a06d820e9b206d820000011000001125602c1e06f9202c1e0000000081000f425012d00124f5a0000008b3981b05034b2012660000005000000467481c8fc17e4409974000000020400249d660000023e900989e0c43c02e8c00000180000012471039730611500838000000008100030d5012e00061a50288000c355048e00186a506590030d4507030061a85083c00c3505)⟩

def wave0LLRLList : ℕ → Page :=
  Bits.lookupD (wave0LLRLPage3)
    [wave0LLRLPage0,
     wave0LLRLPage1,
     wave0LLRLPage2]

def wave0LLRLTree : Tree 4 :=
  (Bits.readTree 3 0x30800018004c90e0000a00c44a80001000de21)

theorem wave0LLRL : Covers ![(0xb7d,0x1047),(0x1adb0,0x1f7e8),(0xfa0,0x16a8),(0x416e,0x82dc)] :=
  cover wave0LLRLList wave0LLRLTree _ (by decide +kernel)


def wave0LLRRPage0 : Page :=
  ⟨⟨0x15833,0,0x7ae,890,0,0x1eb6,484⟩,Move.read,
  (Bits.readTree 7 0x11b030b520000030b5200000100000000309461a800000061a80000000020c0557316480000007ab8c350000000c3500000005100000013c6186a000000186a00000000083010c8e5ae000000327a30d400000030d4000000180000000785461a800000061a80000000020c036ee9404c803d09140a400493e17500000012110c3210c3500c3210000006f0000003f6a1716f186a01716f000000008300aae65dc000000ecf22886630d402886600000001060124f8bd8000002d20c445cc61a80445cc0000022800000396bc3bf7c6195c3bf7c00000002100124f9708000003d9202224c286702224c000003d8000003f07c198141e948198140000023600000206cc0a6600e1280a660000000010a003d08a026a00493eb550000010ac90406f0682e0406f000000d4000000874c8196d0311d8196d0000007b40000044df01234c175ec0b8300000000214003d09404d800493d66d000001185c079d2050ec028e2000000e2000000488000ebe4171580546400000391000001250503116056a40076a000000008600030d5013800061a501ea000c35503fd00186a5060e0030d45076d0061a85097a00c3505)⟩


def wave0LLRRPage1 : Page :=
  ⟨⟨0x1597e,0,0xb4d,0,0,0x2e30,38⟩,Move.read,
  (Bits.readTree 8 0x100000002f5861a800000061a8000000200000008978c350000000c350000000003f80aae62d0000001688186a000000186a0000000c000000345c30d400000030d4000000000fe02191cb400000081d4613fc61a80613fc000003800000115f8c350000000c350000000003f806ddd28095007a122814000927c2f0000002830186a000000186a0000000a0000007cf02eddc30d402eddc00000000fe0155ccb8000001d14852a3c61a8052a3c00000001fc0249f1676004c92461a804c924000002a3644e8fc61a804e8fc000002000000e70b0fd2e186a00fd2e000000007e003d095010e00493e5a000001df9212ea01402412ea0000001a000001eab00fbaa0fe880fbaa0000000100005572b3000000fb5806aa406fc606aa4000000f000001002505b890675305b890000008800000820b828f0831c9828f08000000040800dbba8096800f42280ed00124facc0000041fd01208417fa812084000002a000002158007cac0b4e607cac0000000102002ab8b90000010f43034880588803488000000f0000008a0101e4702a8c016d980000000408007a128097000927ac80000022d680848609e3204db600000138000008d61826a9825fb0109f8000000041000493aec00000243220806a09fc002dec000001d000000920e00fe702856005d180000040000001260b0136904f3c003a600000000830001865013100030d501df00061a5033b000c35505ef00186a5094c0030d450b160061a850d1700c3505)⟩

def wave0LLRRList : ℕ → Page :=
  Bits.lookupD (wave0LLRRPage1)
    [wave0LLRRPage0]

def wave0LLRRTree : Tree 4 :=
  (Bits.readTree 1 0x200001000de21)

theorem wave0LLRR : Covers ![(0xb7d,0x1047),(0x1adb0,0x1f7e8),(0x16a8,0x1db0),(0x416e,0x82dc)] :=
  cover wave0LLRRList wave0LLRRTree _ (by decide +kernel)

theorem wave0LLR : Covers ![(0xb7d,0x1047),(0x1adb0,0x1f7e8),(0xfa0,0x1db0),(0x416e,0x82dc)] := by
  refine Covers.join 2 0x16a8 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x1adb0,0x1f7e8),(0xfa0,0x1db0),(0x416e,0x82dc)] 2 0x16a8 = ![(0xb7d,0x1047),(0x1adb0,0x1f7e8),(0xfa0,0x16a8),(0x416e,0x82dc)] by
      funext i; fin_cases i <;> rfl]
    exact wave0LLRL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x1adb0,0x1f7e8),(0xfa0,0x1db0),(0x416e,0x82dc)] 2 0x16a8 = ![(0xb7d,0x1047),(0x1adb0,0x1f7e8),(0x16a8,0x1db0),(0x416e,0x82dc)] by
      funext i; fin_cases i <;> rfl]
    exact wave0LLRR

theorem wave0LL : Covers ![(0xb7d,0x1047),(0x1adb0,0x1f7e8),(0xfa0,0x1db0),(0,0x82dc)] := by
  refine Covers.join 3 0x416e ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x1adb0,0x1f7e8),(0xfa0,0x1db0),(0,0x82dc)] 3 0x416e = ![(0xb7d,0x1047),(0x1adb0,0x1f7e8),(0xfa0,0x1db0),(0,0x416e)] by
      funext i; fin_cases i <;> rfl]
    exact wave0LLL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x1adb0,0x1f7e8),(0xfa0,0x1db0),(0,0x82dc)] 3 0x416e = ![(0xb7d,0x1047),(0x1adb0,0x1f7e8),(0xfa0,0x1db0),(0x416e,0x82dc)] by
      funext i; fin_cases i <;> rfl]
    exact wave0LLR


def wave0LRPage0 : Page :=
  ⟨⟨0x1605d,0,29,0x1dd5,0,0x71d,737⟩,Move.read,
  (Bits.readTree 6 0x22c60fc406bac60fc4000002d700000003ea186a000000186a000000000860155cc5d380000002ca061a800000061a80000003f200000013dd186a000000186a0000000008600f424501380124f859ba0000005b502f00a30d402f00a0000015f400000143b057ef061a8057ef0000000021c02ab99708800000343b0a6660bce70a6660000006e00000006ea414dc9186a014dc900000000870086475e800000011c54260da2f150260da00000108200000128f6262e430d40262e4000000011000dbbaa027600f424a05420124f8b26600000150f02454230d40245420000014d80000017a0c2288430d4022884000000011000aae6b73800000183161e57a1f3d41e56a000001a38000001a3202160230d40216020000000110008646bcba000001b9261cc4a250ce1cc4a000001fdc000001c336147f21608e147f20000000110006ddca0278007a12a054800927cb1d3000000eb69061390726206139000000bc10000007d2b822248399682224800000004480124faf704000004290c08cbc1a78408b34000003b7600000227dc0886a0cbc20301e000001dc80000011f0601b6c069d6004fa000000008900061a5013e000c35501f300186a5035d0030d4507950061a850bc800c3505)⟩

def wave0LRList : ℕ → Page := fun _ => wave0LRPage0

def wave0LRTree : Tree 4 :=
  (.leaf 0)

theorem wave0LR : Covers ![(0xb7d,0x1047),(0x1adb0,0x1f7e8),(0x1db0,0x2bc0),(0,0x82dc)] :=
  cover wave0LRList wave0LRTree _ (by decide +kernel)

theorem wave0L : Covers ![(0xb7d,0x1047),(0x1adb0,0x1f7e8),(0xfa0,0x2bc0),(0,0x82dc)] := by
  refine Covers.join 2 0x1db0 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x1adb0,0x1f7e8),(0xfa0,0x2bc0),(0,0x82dc)] 2 0x1db0 = ![(0xb7d,0x1047),(0x1adb0,0x1f7e8),(0xfa0,0x1db0),(0,0x82dc)] by
      funext i; fin_cases i <;> rfl]
    exact wave0LL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x1adb0,0x1f7e8),(0xfa0,0x2bc0),(0,0x82dc)] 2 0x1db0 = ![(0xb7d,0x1047),(0x1adb0,0x1f7e8),(0x1db0,0x2bc0),(0,0x82dc)] by
      funext i; fin_cases i <;> rfl]
    exact wave0LR


def wave0RLLLLPage0 : Page :=
  ⟨⟨0x15e3d,0,0x3f0,8,0,0x1c68,0⟩,Move.read,
  (Bits.readTree 7 0x80000001f08c350000000c350000000400000024f461a800000061a80000002cf861a800000061a8000000001800432397b6061a800000061a80000002ef43054c30d403054c00000000c201b774a01da01e848a04440249f0b000000184e8b7b18c3500b7b1800000635c145d9186a0145d9000000006300927c5be0e0f1cd166490f1cd000000f47e089ce0d06f089ce00000081f90333c059160333c000000003280124fac31fc123402577012340000003c000004420c0c9f41f3580c9f4000000020000493d633c00456a0fb960456a000001600000234320e3d40dada04d82000000010000124ebc0000023e44097c20d81002e540000016000001241502977068660067f000000008100030d5012d00061a5026a000c35503a700186a504c80030d4505580061a85069100c3505)⟩


def wave0RLLLLPage1 : Page :=
  ⟨⟨0x15b28,0,873,6,0,0x1c15,0⟩,Move.read,
  (Bits.readTree 7 0x80000001d98c350000000c3500000004000000295c61a800000061a800000020000001bc030d400000030d4000000000fa02191cb13c186a000000186a0000000bd80c21d000000c21d0000000030806ddd28077007a122812000927c2c000000450e2fdbc30d402fdbc000001d440b5fa0c3500b5fa00000000310055732e75314709186a014709000000006300927c580000019cec1e2b030d401e2b0000001e5a011a46185a011a46000001d4c60d8c40e4de0d8c4000001c0000040a5c167442341c1674400000001fc007a114043c00927d680000021374088f80f8a2088f8000001a0000021e2606c2a0ed8206c2a0000012000001120d02b9606f6702b960000000081000f425012d00124f5a8000008b9d02fa403436015ab0000005400000469e01c4e4186b809810000000020400249d6a0000023f8a097f40c74602e12000001800000123d102fd9061820076d000000008100030d5012e00061a50288000c355048e00186a506590030d4507040061a8508cb00c3505)⟩


def wave0RLLLLPage2 : Page :=
  ⟨⟨0x15c91,0,486,13,0,0x17d4,0⟩,Move.read,
  (Bits.readTree 7 0x4000000036861a800000061a80000002000000116030d400000030d4000000191a30d400000030d400000013ac18416186a018416000000006100dbba500ed00f424501960124f858000000c1c85b71461a805b71400000313e8a2838c3500a283800000003180493e2e045878ce0baea878ce00000079ae844e4067db044e400000040b0819adc2c6d419adc000000019400927d700000108fd0481508e2e04815000000b000000886b0336483cd901c540000000040800927ac5f9408cfc1efe808cfc00000380000046c2c1ce301bd2809a80000000020000249d600000023d44098f20d6b002e00000001600000123fc02cdc06910006a9000000008100030d5012e00061a5026b000c35503c200186a504e30030d4505730061a8506ac00c3505)⟩


def wave0RLLLLPage3 : Page :=
  ⟨⟨0x15a56,0,557,7,0,0x1af5,0⟩,Move.read,
  (Bits.readTree 7 0x4000000081461a800000061a8000000200000011ae30d400000030d400000010000000c89186a000000186a0000000007d010c8e5ff5186a000000186a0000000ccf8c14d8c3500c14d8000000030806ddd28076807a122811f80927c2c00000040e62ffbe30d402ffbe000001cfa8b5c18c3500b5c180000000310055732e6c4146a0186a0146a0000000006300927c5c69a0f535182370f535000000dd720c4ed115520c4ed000000006400493e58000001e2de11426170e811426000001fce00d18013ad00d180000001800000206460aecc114a80aecc0000000100003d08a022000493eb80000041d6c12538204a812538000002c00000432280fc2c1f6800fc2c0000000200005571620000021e10069ae0ea82069ae0000015000001125102a8306ec802a830000000081000f425012e00124f5a8000008ba204a95031e4019fb000000540000046b141ca7c18970097d0000000020400249d6a0000023e98098da0c62c02de60000017000001234d028700619c006e0000000008100030d5012e00061a50288000c355053900186a507200030d4508400061a850a0700c3505)⟩

def wave0RLLLLList : ℕ → Page :=
  Bits.lookupD (wave0RLLLLPage3)
    [wave0RLLLLPage0,
     wave0RLLLLPage1,
     wave0RLLLLPage2]

def wave0RLLLLTree : Tree 4 :=
  (Bits.readTree 2 0x30800018004c90e000010013243003200a3934)

theorem wave0RLLLL : Covers ![(0xb7d,0xde2),(0x1adb0,0x1f7e8),(0xfa0,0x16a8),(0x82dc,0xc44a)] :=
  cover wave0RLLLLList wave0RLLLLTree _ (by decide +kernel)


def wave0RLLLRPage0 : Page :=
  ⟨⟨0x15f70,0,744,12,0,0x1a7f,0⟩,Move.read,
  (Bits.readTree 7 0x2000000044a30d400000030d400000014be30c6c22b3e30c6c000001b2c30d400000030d400000014581842313b4818423000000006100dbba500ed00f424501790124f858000000c13c5bb5061a805bb50000002ff40a4070c3500a407000000003180493e2dfe3879dd0bd4b079dd000000797c045ad868a3845ad8000007000001003c067d90aa8d067d9000000007f00249f58000002147e09120121be091200000018000001104e05c79078db03770000000008100124f58ce4811aa03fac811aa000000400000046aa41d1dc1b8b809b68000000020400249d640000023efa09b660d91e02e7c000001a000001242804129067dc007e7000000008100030d5012e00061a5026c000c35503c400186a504ff0030d45058f0061a8506c800c3505)⟩


def wave0RLLLRPage1 : Page :=
  ⟨⟨0x15d68,0,863,0,0,0x1f4a,0⟩,Move.read,
  (Bits.readTree 7 0x80000001be8c350000000c350000000400000028c861a800000061a800000020000001b8430d400000030d4000000000fa02191cb124186a000000186a0000000bc98c220800000c2208000000030806ddd28077007a122812000927c2c000000421e3006630d4030066000001c718b6c30c3500b6c300000000310055732e65a147ee186a0147ee000000006300927c5bb900f5ec150d60f5ec000000d5410c5d50fa540c5d5000000006400493e5c000003cfd022ce43033822ce4000003e3741a644244c81a644000002c0000040b3015fb02288c15fb00000000200007a114044000927d7000000214c0085b40f658085b4000001e0000021ce206a280e8d806a280000013000001134602aa9070e802aa90000000081000f425012d00124f5a0000008b1e8470d03154019690000004c00000464881cbc817e400984c000000020400249d6600000242ca09daa0ce1402ebe000001600000123c102f620621f00771000000008100030d5012e00061a50288000c355048e00186a506740030d4507940061a85095b00c3505)⟩


def wave0RLLLRPage2 : Page :=
  ⟨⟨0x15d78,0,0,21,0,0x134c,0⟩,Move.read,
  (Bits.readTree 7 0x40000000000614b861a80614b80000020706143c61a806143c0000027e061a800000061a80000003a14619d061a80619d00000000180036ee9403b003d091405e00493e1654e1761d186a01761d000000d4a45a40861a805a408000000018802ab996f368a3568c3500a356800000003180493e2e00000181041eab230d401eab200a661e7b2115a81af68115a8000001a000001ff440c7661477c0c766000000010000493eb4000002107408c841175208c840000010000010f3103851088bc0385100000090000011376035740814402e830000000080000f425012900124f580000008b3d8366e83b0a8170300000048000004649c1d5381b59409990000000020400249d680000023d3009d3a0da4802e100000018000001232b02a1506aaa006ff000000008100030d5012e00061a50288000c355048900186a505c50030d45066f0061a85081a00c3505)⟩


def wave0RLLLRPage3 : Page :=
  ⟨⟨0x15bca,0,481,0,0,0x1fa2,0⟩,Move.read,
  (Bits.readTree 7 0x2000000026430d400000030d400000010000000827186a000000186a000000080000005f88c350000000c350000000003e8086472fb50c350000000c350000000620c60c9061a8060c900000000184036ee9403b403d091408fc0493e160000001e3618198186a018198000000ebe05a92061a805a920000000018802ab9972d60a3b40c3500a3b4000000003180493e2e11087ae08b87e87ae08000007286868d38ab23868d3803470003200249f2c0000007930843fb85a81043fb80000040afc1a4682a0181a468000003c0000040bb41599421f04159940000000200007a114044400927d600000041bc8123481fd741234800000340000042e200fa6c1eb340fa6c0000000200005571660000021bcc068de0e4ae068de000001500000112f50651e06bb00340f0000000081000f425012e00124f5a8000008ba584850032338199f000000540000046d981cfc818e14098c4000000020400249d680000023f7809ace0c7d002e34000001700000124410285d06361006ec000000008100030d5012e00061a50288000c355053a00186a507230030d4508430061a850a0a00c3505)⟩

def wave0RLLLRList : ℕ → Page :=
  Bits.lookupD (wave0RLLLRPage3)
    [wave0RLLLRPage0,
     wave0RLLLRPage1,
     wave0RLLLRPage2]

def wave0RLLLRTree : Tree 4 :=
  (Bits.readTree 2 0x30800018004c90e000010013243003200a3934)

theorem wave0RLLLR : Covers ![(0xde2,0x1047),(0x1adb0,0x1f7e8),(0xfa0,0x16a8),(0x82dc,0xc44a)] :=
  cover wave0RLLLRList wave0RLLLRTree _ (by decide +kernel)

theorem wave0RLLL : Covers ![(0xb7d,0x1047),(0x1adb0,0x1f7e8),(0xfa0,0x16a8),(0x82dc,0xc44a)] := by
  refine Covers.join 0 0xde2 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x1adb0,0x1f7e8),(0xfa0,0x16a8),(0x82dc,0xc44a)] 0 0xde2 = ![(0xb7d,0xde2),(0x1adb0,0x1f7e8),(0xfa0,0x16a8),(0x82dc,0xc44a)] by
      funext i; fin_cases i <;> rfl]
    exact wave0RLLLL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x1adb0,0x1f7e8),(0xfa0,0x16a8),(0x82dc,0xc44a)] 0 0xde2 = ![(0xde2,0x1047),(0x1adb0,0x1f7e8),(0xfa0,0x16a8),(0x82dc,0xc44a)] by
      funext i; fin_cases i <;> rfl]
    exact wave0RLLLR


def wave0RLLRLLPage0 : Page :=
  ⟨⟨0x155cb,0,0x778,612,0,0x2525,462⟩,Move.read,
  (Bits.readTree 8 0x500000000e0830d400000030d40000001400000006530c34f800000c34f800000600000001d2a30d400000030d400000000104027ac4a026002ab98ba00000009040c350000000c3500000007000000029ec30d3e0094e30d3e000001d0000000b780c350000000c350000000004100802ca80980086472fa00000034be30d400000030d400000010c0000007cd461a800000061a80000000020c036ee9404c403d09140cec0493e16500000012a28c3210c3500c3210000004900000043cc16ea51869716ea5000000008300aae658a000000ebfa28c7c30d4028c7c00000001060124f8bb8000005e4d0862b8c3500862b800000740000019f6020b9e30d4020b9e00000110000003a19c358e045e8c358e0000000020c00f425404c40124f967800000777704c0804fd904c0800000055000000f5cf07a1d080fb07a1d0000000083002ab95b4000001f3500d6940e91c0d69400000170000003f8f0187dc1c6d0187dc000000020c00864570000000808e82c5d835d302c5d80000065000001049a04f5a0672b04f5a0000000083001b7750132001e845029000249f5d200000211e408c160c96e08c16000001d00000042ca40f440179700f440000000020c0055717e80000087ae8284d02c2501c0b0000004300000089f382b5402acb818c000000000420007a128099800927aca8000008b8b0305e8284e815f38000004e8000008e9883301028ea012d18000000042000493ae7000000912d81f9a02a5100b438000004b0000004988c07c5015d9402d700000028c00000126f700e57054320030400000000860001865013700030d501e700061a50347000c355060400186a50a1e0030d450c290061a850e3600c3505)⟩

def wave0RLLRLLList : ℕ → Page := fun _ => wave0RLLRLLPage0

def wave0RLLRLLTree : Tree 4 :=
  (.leaf 0)

theorem wave0RLLRLL : Covers ![(0xb7d,0xde2),(0x1adb0,0x1f7e8),(0x16a8,0x1db0),(0x82dc,0xa393)] :=
  cover wave0RLLRLLList wave0RLLRLLTree _ (by decide +kernel)


def wave0RLLRLRPage0 : Page :=
  ⟨⟨0x15638,0,521,244,0,0x27cc,190⟩,Move.read,
  (Bits.readTree 7 0x15a460400000006040000000280000000a1c30d400000030d40000000010202ab98b70000000ac0186a000000186a0000000d000000077f0c350000000c35000000000408086472f00000004d9461a800000061a80000003e000000307c30d400000030d40000000010201b774a025c01e848a05100249f0b080000010820c1ca0c3500c1ca0000004000000077a22de3030d402de3000000001040155ccbe0000006b5f1480d186a01480d000000008100927c588000005a03885830c350085830014606800000638a880c40c350080c400a4a0680000038be03c2a861a803c2a8088f40020400f425404b40124f962000000ef4b091a30b08f091a3000000b0000003d72c1e97024e6c1e970000000020800aae575000000fdbd067120861d06712000000d400000405e0164681ef2c16468000003a000001054c04f88076cb04f880000000082001b7750130001e84501de00249f580000002124408bc80e45008bc80000012000000433680f0c01b6980f0c0000000020c00557169000000884b81935034ba8193500000060000001135f041a1061c502d170000000083000f425013200124f5d80000023018120440b01e0671a0000010000000238a60d9ee0b43604ae6000000010800124eb44000002445c092200bd9002db200000125000001256f02f7e05c38007be000000008500030d5013500061a50294000c355055000186a508b60030d450abc0061a850cc500c3505)⟩


def wave0RLLRLRPage1 : Page :=
  ⟨⟨0x151e3,0,263,0x55f,0,0x27b2,749⟩,Move.read,
  (Bits.readTree 7 0x30a0e30d4030a0e000001dc000000173861a800000061a80000000020c0557316200000002ea061a800000061a800000024c0000003be861a800000061a8000000264000000459861a800000061a800000000210040165404d00432396800000004f8461a800000061a800000029c00000059cc61a800000061a800000000210039fbd6c00000006b6461a800000061a800000000210036ee94079003d09140fd00493e17040000008dfc6116c61a806116c00000328000000fe805bd5c61a805bd5c000000021002ab9971c000001e84c5019861a805019800000002100249f177c000002f66042d2861a8042d2801e6421e000001a00a2095e30d402095e038b4138000000e8e10a29f0ae1c0a29f0000000085003d095013600493e5ba000000782084321046478432100000067c000003da341d1441f85c1d144000000021400aae57a4000001f50e0cd3a0e96e0cd3a000001f3000000fe4405da3070b705da30000000085002191586c0000040604152c81b04c152c80000024a000001057604bd90692f04bd90000000086001b7750138001e845029a00249f5a0c00000427a410b6c19d7c10b6c000002d10000010cd60601a05dc104019000000008600155c5cc0000004452419a6c16c4c0e7a4000003b400000115650768005720035a40000000086000f425013800124f58ec00000233920f4220ab6605e7a0000016380000048218161981715408698000000021c00249d6c9000000911a81be382c5a809f880000059800000129450327605b2f007d3000000008700030d5013a00061a502a0000c355056800186a509900030d450ba20061a850db200c3505)⟩

def wave0RLLRLRList : ℕ → Page :=
  Bits.lookupD (wave0RLLRLRPage1)
    [wave0RLLRLRPage0]

def wave0RLLRLRTree : Tree 4 :=
  (Bits.readTree 1 0x200001001a2c3)

theorem wave0RLLRLR : Covers ![(0xb7d,0xde2),(0x1adb0,0x1f7e8),(0x16a8,0x1db0),(0xa393,0xc44a)] :=
  cover wave0RLLRLRList wave0RLLRLRTree _ (by decide +kernel)

theorem wave0RLLRL : Covers ![(0xb7d,0xde2),(0x1adb0,0x1f7e8),(0x16a8,0x1db0),(0x82dc,0xc44a)] := by
  refine Covers.join 3 0xa393 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0xde2),(0x1adb0,0x1f7e8),(0x16a8,0x1db0),(0x82dc,0xc44a)] 3 0xa393 = ![(0xb7d,0xde2),(0x1adb0,0x1f7e8),(0x16a8,0x1db0),(0x82dc,0xa393)] by
      funext i; fin_cases i <;> rfl]
    exact wave0RLLRLL
  · rw [show Tree.upper ![(0xb7d,0xde2),(0x1adb0,0x1f7e8),(0x16a8,0x1db0),(0x82dc,0xc44a)] 3 0xa393 = ![(0xb7d,0xde2),(0x1adb0,0x1f7e8),(0x16a8,0x1db0),(0xa393,0xc44a)] by
      funext i; fin_cases i <;> rfl]
    exact wave0RLLRLR


end Bay.Dusk
end
end Packet617
end Bounty
