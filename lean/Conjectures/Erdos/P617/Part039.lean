import Mathlib
import Conjectures.Erdos.P617.Part038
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
namespace Bay.Meadow
open Bits
open Cascade (cv cv_m cv_n cv_u cv_pos)
def wave0RLRLLLPage0 : Page :=
  ⟨⟨0x1465d,0,0xdf6,157,0,0x2627,0x430⟩,Move.read,
  (Bits.readTree 8 0x413c61a800000061a800000033ec30d400000030d4000000158000000f490c350000000c3500000006200000042da30d400000030d40000000010402625aa0260027ac4a037a02ab98bc00000012390c350000000c350000000400000002775186a000000186a000000000830118c3592000000550030d400000030d400000014c000000b67c61a800000061a80000000020c040165404c80432396f800000192e8c350000000c3500000007d00000039b2186a000000186a0000000008300dbba5013200f424503ed0124f85a60000004241186a000000186a0000000e20000004ca5186a000000186a0000000008400aae65cd0000003b7a0b4748c3500b474800000520000001460e2a10830cf62a108000000010c00f424a026e0124f8bd20000005be20a7d30c3500a7d300000046f000000c8330ed3005b4e0ed300000009ec000001988e2a74e30d402a74e000000010e009eb0a027400aae6b6740000035f804ca90395484ca900000031f0000006dc3083d804092883d800000069e000000dee80d82c050350d82c00000000870040165013a0043235e06000001c24e157a805f52157a8000001de00000038ce0299c40b714299c4000003da00000072210510c015768510c0000000043801c3a2809d001cfdac01800000737584ec28163104ec2800000427000000745204c8a015c684c8a0000000044001ab3ac5380000076018489b815a40489b80000000440019f0a80f8001b7728204801e84a831100249f2caf80000078360441c016288441c00000050e000000797803fab814a503fab80000000440016e32d810000007b4b03b2c8149403b2c8000006030000007ce4036ae01425036ae00000000440013d62809e00155cae9c8000007ea5032278142983227800000755800000808f02d9c0149a82d9c00000000440010c8ac174000004171012e4c094a812e4c0000000224007a11407c400927d6a2c00000219f60717604c920717600000169900000110720492f0190302f86000000008900124f5b4b8000008feb01e0d012f800f6c80000059b000000496ec0790c0a8cc03f44000002ca80000024fc401e36055c800ffa000001c1f00000129fa0325b0275e005d700000000890001865013e00030d501f300061a502a8000c355041200186a508ff0030d4511650061a85142800c3505)⟩

def wave0RLRLLLList : ℕ → Page := fun _ => wave0RLRLLLPage0

def wave0RLRLLLTree : Tree 4 :=
  (.leaf 0)

theorem wave0RLRLLL : Covers ![(0xb7d,0x1047),(0x1adb0,0x1f7e8),(0x2904,0x2d2a),(0x82dc,0xc44a)] :=
  cover wave0RLRLLLList wave0RLRLLLTree _ (by decide +kernel)


def wave0RLRLLRPage0 : Page :=
  ⟨⟨0x14396,0,0x10c9,200,0,0x2cc4,708⟩,Move.read,
  (Bits.readTree 8 0x1454186a000000186a0000000f778c350000000c350000000481230d400000030d4000000138d8c350000000c3500000000031009896a8078009eb1280be80aae62d900000029861869f000001869f000000cc0000005b1230d400000030d400000000106023186bcc000000c32861a800000061a8000000208000000d08461a800000061a800000000210040165404cc043239650000000e47861a800000061a8000000300000001041061a800000061a800000000210036ee9404d003d09140fc40493e17f000000128f861a800000061a80000002a6000000abca30d400000030d40000000010a0155ccb2f80000042de8b2cc8c3500b2cc8000006e00000014cae2ba2c30d402ba2c000000010c00f424a02700124f8b368000002e8bc5844061a8058440000002e580000060a00b5e78c3500b5e7800000694000000cdf416bda186a016bda0000000087004f585013a0055735eae000001a6d22e59030d402e590000001f040000035d70564502612456450000000021c0118c160c00000036a68416100e1c4416100000022b400000372b03fbd80c1143fbd80000023f00000037d5435a9c090ec35a9c000000022000fa3d404f0010059407c0010c8d64e40000037edc2c61c04ad82c61c0000025fc00000382482acf803cf42acf8000000022000ee0967840000038e7029a840499429a840000028d8000003943c288f8045dc288f8000000022000e1d1404f000e7ed6a540000039bcc27720046f827720000002c10000003a6a4264e405080264e4000000022000d59d6d64000003a720253e8040d0253e8000002f4c000003b17c241b804978241b8000000022000c969404f000cf8540a9000dbb9415d000f425423d80124f97148000003bcf021eec0489021eec000003590000003cdd01fb18051801fb18000000022000b7197a44000003dbdc1d75c054a41d75c000003fb8000003e9d41b380058681b3800000000220009eb1404f000aae562fe000001fb280c7c602cce0c7c6000001354000001005f05ae30164505ae300000000890021915ad7800000832c0258180b40825818000000044800f42280f980124fadc8c0000041aa40e2e002b700e2e0000002e8a0000021cde07e5200f0005abc000000011200249eb7840000011bc003cb50160202530000000ba90000009093816af80d3d80d780000000044800493adc94000004977807710074ec04028000002e24000002548e01e56044160105a00000194100000129d201c2201c860047d00000000890001865013e00030d501f300061a5035d000c35504c700186a509b60030d4514f10061a8517b600c3505)⟩

def wave0RLRLLRList : ℕ → Page := fun _ => wave0RLRLLRPage0

def wave0RLRLLRTree : Tree 4 :=
  (.leaf 0)

theorem wave0RLRLLR : Covers ![(0xb7d,0x1047),(0x1adb0,0x1f7e8),(0x2d2a,0x3151),(0x82dc,0xc44a)] :=
  cover wave0RLRLLRList wave0RLRLLRTree _ (by decide +kernel)

theorem wave0RLRLL : Covers ![(0xb7d,0x1047),(0x1adb0,0x1f7e8),(0x2904,0x3151),(0x82dc,0xc44a)] := by
  refine Covers.join 2 0x2d2a ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x1adb0,0x1f7e8),(0x2904,0x3151),(0x82dc,0xc44a)] 2 0x2d2a = ![(0xb7d,0x1047),(0x1adb0,0x1f7e8),(0x2904,0x2d2a),(0x82dc,0xc44a)] by
      funext i; fin_cases i <;> rfl]
    exact wave0RLRLLL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x1adb0,0x1f7e8),(0x2904,0x3151),(0x82dc,0xc44a)] 2 0x2d2a = ![(0xb7d,0x1047),(0x1adb0,0x1f7e8),(0x2d2a,0x3151),(0x82dc,0xc44a)] by
      funext i; fin_cases i <;> rfl]
    exact wave0RLRLLR


def wave0RLRLRPage0 : Page :=
  ⟨⟨0x15394,0,0x791,0x7e2a,0,0x4a4,0x69a⟩,Move.read,
  (Bits.readTree 3 0x1bc000000000006193461a8061934000002c5c000000afb85cd8852e1c5cd8800000002200493e17bf4000000ea22264b428508264b4000001ec6000000691e047b68550d047b680000070630000012edd0439b06f4e00000000000008b0030d4501410061a8501f600c3505)⟩

def wave0RLRLRList : ℕ → Page := fun _ => wave0RLRLRPage0

def wave0RLRLRTree : Tree 4 :=
  (.leaf 0)

theorem wave0RLRLR : Covers ![(0xb7d,0x1047),(0x1adb0,0x1f7e8),(0x2904,0x3151),(0xc44a,0x105b8)] :=
  cover wave0RLRLRList wave0RLRLRTree _ (by decide +kernel)

theorem wave0RLRL : Covers ![(0xb7d,0x1047),(0x1adb0,0x1f7e8),(0x2904,0x3151),(0x82dc,0x105b8)] := by
  refine Covers.join 3 0xc44a ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x1adb0,0x1f7e8),(0x2904,0x3151),(0x82dc,0x105b8)] 3 0xc44a = ![(0xb7d,0x1047),(0x1adb0,0x1f7e8),(0x2904,0x3151),(0x82dc,0xc44a)] by
      funext i; fin_cases i <;> rfl]
    exact wave0RLRLL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x1adb0,0x1f7e8),(0x2904,0x3151),(0x82dc,0x105b8)] 3 0xc44a = ![(0xb7d,0x1047),(0x1adb0,0x1f7e8),(0x2904,0x3151),(0xc44a,0x105b8)] by
      funext i; fin_cases i <;> rfl]
    exact wave0RLRLR


def wave0RLRRPage0 : Page :=
  ⟨⟨0x13dfb,0,0x142b,328,0,0x2793,0x40b⟩,Move.read,
  (Bits.readTree 7 0x316030d400000030d400000012450c350000000c350000000564830d400000030d4000000000c4027ac4a01e002ab98bbc000000c74c61a800000061a8000000230000000e3c461a800000061a8000000002100432396c8000001026461a800000061a800000039000000124c861a800000061a800000000210036ee9404d003d09140a4c0493e1660000000b47c30d400000030d400000013480000041298bb3c8c3500bb3c80000075a0000015a942ce2630d402ce26000000010c00f424a02700124f8b428000002f1245d86061a805d8600000030380000061d70c2770c3500c2770000006d0000000d06a177100107b177100000000087004f585013a0055735f6c000001b1e62d73a000002d73a000001016000001b44c25bca0000025bca0000000110008c60b100000001bade1d7d0000001d7d0000001242000001c6a016fde0000016fde000000011000802ca0278008646b376000001cd9015de80000015de80000014c8000001d44214bf40000014bf400000001100073f6b63e000001dab2139fc00000139fc0000017e0000001e0e6127fc00000127fc00000001100067c2a0278006ddca0548007a12a0ae600927cb9b2000001e6dc115ee00000115ee000001bc2000001ec98103e800000103e80000000110005b8cbe1c000001f2180f1d0000000f1d0000001068000000fbb006fd20000006fd200000000890027ac5013d002ab95906000000805202ffa8000002ffa800000589400000416441345c000001345c0000000224007a11404f800927d6f8200000216e60749600000074960000017df000001145303ac10000002d5a000000008900124f5c068000008e6c01c9100300012e58000005f7400000484d00aa48024a806d0c000000022400249d6f620000024cc60383e01a4802090000001e250000012a2703c71009090099b000000008900030d5013e00061a502a8000c355041200186a5084d0030d4510050061a85121a00c3505)⟩


def wave0RLRRPage1 : Page :=
  ⟨⟨0x13f2b,0,0x1408,0x4dc,0,0x1746,0x4e7⟩,Move.read,
  (Bits.readTree 7 0xa9a8c350000000c350000000463c30d400000030d400000015890c350000000c3500000000031009eb12807800aae62e15830d400000030d40000001e3c8c26f000000c26f00000000310086472e4400000115ac61a800000061a80000000021403d091406840493e16520000005e8b186a000000186a0000000f0c000001ee0c61a800000061a80000002c580000056bf8b7048c3500b7048000000043803d092809c80493e2f65000000bbae181e1186a0181e10000008ff000000caa6186a000000186a00000009e6000000d3ac1512000000151200000000088004f585013c0055735ae9000000da710f341000000f341000000c33000000e2a10de14000000de1400000000880043235db8000000e7e60d334000000d334000000e9a000000eb980c892000000c89200000000880039fb5f94000000ef250bde9000000bde900000085580000079468599b000000599b00000000448019f0a809e801b7728152801e84a820680249f2c78c000003d7442a1dc000002a1dc000002688000001f1e013b600000013b600000000112005b8cb4e0000000fd4b06da10000006da10000000089002ab95c6280000080d802ddd8000002ddd8000006f8400000419c01274800000127480000000224007a11404f800927d778a000002185c0713a000000713a000001b8d000001120a027220000002722000000008900124f5e278000008e5201db2000000100500000070a00000049028071c402be403f5000000221800000128db02d8e00b1400843000000008a00030d5013f00061a501f4000c355035e00186a506e70030d450d3b0061a850f5200c3505)⟩


def wave0RLRRPage2 : Page :=
  ⟨⟨0x148d8,0,0x4a86,0x5208,0,0x34dd,776⟩,Move.read,
  (Bits.readTree 2 0x6000000007a68c32e000000c32e0000005fc0000002068c5249c61a805249c0000032c100000105b50c2e70000005c64000000008a0061a85013f00c3505)⟩

def wave0RLRRList : ℕ → Page :=
  Bits.lookupD (wave0RLRRPage2)
    [wave0RLRRPage0,
     wave0RLRRPage1]

def wave0RLRRTree : Tree 4 :=
  (Bits.readTree 2 0x82000010035773003200c44a4)

theorem wave0RLRR : Covers ![(0xb7d,0x1047),(0x1adb0,0x1f7e8),(0x3151,0x399e),(0x82dc,0x105b8)] :=
  cover wave0RLRRList wave0RLRRTree _ (by decide +kernel)

theorem wave0RLR : Covers ![(0xb7d,0x1047),(0x1adb0,0x1f7e8),(0x2904,0x399e),(0x82dc,0x105b8)] := by
  refine Covers.join 2 0x3151 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x1adb0,0x1f7e8),(0x2904,0x399e),(0x82dc,0x105b8)] 2 0x3151 = ![(0xb7d,0x1047),(0x1adb0,0x1f7e8),(0x2904,0x3151),(0x82dc,0x105b8)] by
      funext i; fin_cases i <;> rfl]
    exact wave0RLRL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x1adb0,0x1f7e8),(0x2904,0x399e),(0x82dc,0x105b8)] 2 0x3151 = ![(0xb7d,0x1047),(0x1adb0,0x1f7e8),(0x3151,0x399e),(0x82dc,0x105b8)] by
      funext i; fin_cases i <;> rfl]
    exact wave0RLRR

theorem wave0RL : Covers ![(0xb7d,0x1047),(0x1adb0,0x1f7e8),(0x2904,0x399e),(0,0x105b8)] := by
  refine Covers.join 3 0x82dc ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x1adb0,0x1f7e8),(0x2904,0x399e),(0,0x105b8)] 3 0x82dc = ![(0xb7d,0x1047),(0x1adb0,0x1f7e8),(0x2904,0x399e),(0,0x82dc)] by
      funext i; fin_cases i <;> rfl]
    exact wave0RLL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x1adb0,0x1f7e8),(0x2904,0x399e),(0,0x105b8)] 3 0x82dc = ![(0xb7d,0x1047),(0x1adb0,0x1f7e8),(0x2904,0x399e),(0x82dc,0x105b8)] by
      funext i; fin_cases i <;> rfl]
    exact wave0RLR


def wave0RRLLPage0 : Page :=
  ⟨⟨0x13927,0,0x246a,57,0,0x161c,0x58b⟩,Move.read,
  (Bits.readTree 7 0x163e30d400000030d40000001c748c350000000c350000000003100aae62cc141869d000001869d000000810000005ce6186a000000186a0000000008400f424501130124f85920000003cb48c350000000c3500000004f00000012f1e30d400000030d40000001e28000005ad50c350000000c3500000000043003d092809c00493e2df8000000d1ae186a000000186a0000000f78000001d54830d400000030d40000000010e00aae6b39600000200542a51a000002a51a0000019660000021bf82585e000002585e000001c9400000224e61fb6c000001fb6c0000000110006ddca0278007a12a03e000927cb04900000116410d100000000d10000000099d0000008dbf0615b800000615b800000534000000472e82b640000002b6400000000224009eb1404f800aae56ca200000237f80ee9e000000ee9e00000194a0000011faf056c900000056c90000000089001e845013e00249f5c8e800000922e8216900000021690000006348000004a33c0b90c000000b90c000000022400493d70460000025b14031dc00000031dc000001a22000001355a0255f0000000eb9000000008900061a5013e000c35502a800186a506310030d4509b30061a850bc800c3505)⟩


def wave0RRLLPage1 : Page :=
  ⟨⟨0x13920,0,0x1c65,369,0,0x2145,848⟩,Move.read,
  (Bits.readTree 7 0x10800c350000000c350000000648a30d400000030d4000000000c402ab98bf9e0c301000000c3010000004c2e183b400000183b40000000063010c8e5890000002a070c350000000c3500000000042807a12280d100927c2f84000001ba3461a800000061a800000037d0000008c9e186a000000186a0000000a2a0000015a7a30d400000030d40000000010e00f424a02720124f8beb400000329d861a800000061a80000002730000003966c61a800000061a8000000002200155cd71bc000003ddc85af6c000005af6c0000036d0000003f2b44c670000004c6700000000220010c8d7e1c0000040b9c472b400000472b40000020da0000020a0620420000002042000000001120073f6b16000000106490e2f7000000e2f700000093f0000008406863e380000063e380000000448019f0a809f001b7728153801e84a820780249f2cf0400000426402a790000002a790000002a7800000216ae1161600000116160000000112005b8cb6fd0000010d8107a0a0000007a0a000000c8100000087c903874800000387480000000448013d62809f00155cae8640000044e98189c800000189c80000034ee0000022eb80ab0a000000ab0a000001a7900000119f204c520000004c520000000089001b775013e001e84501f300249f5d3c8000008e3802187000000218700000069e40000047b540e6f0000000e6f0000000022400557174f0000002424a060b800000060b8000001a740000012363026eb00000026eb0000000089000f425013e00124f5d3600000092cc00eb30000000eb30000006a10000004a5b40749c0000005c74000000022400249d74f20000025a040390400000021d0000001fa6000001300301a27000000069a000000008900030d5013e00061a502a8000c355057c00186a50a6f0030d4510110061a85122700c3505)⟩


def wave0RRLLPage2 : Page :=
  ⟨⟨0x137ab,0,0x1ee3,909,0,0x174a,0x4bd⟩,Move.read,
  (Bits.readTree 7 0x3e6030d400000030d40000001b398c350000000c350000000003100aae62c50000001196c61a800000061a8000000348000000b2b230d400000030d40000000010a01e848a026c0249f0b538000003b810c350000000c3500000004a20000009686186a000000186a0000000d0a000001712e30d400000030d40000000010e00f424a02740124f8b332000001b03e30d400000030d400000017b8000001e28e2d9da000002d9da000000011000aae6bd52000001fe662854c000002854c000001027000001042f10eed0000010eed0000000089004323591b00000084e387e370000007e370000004d0c0000042ec4393480000039348000000022400e7ed68e00000021af819c040000019c040000015ba0000010eb00b310000000b31000000000890033e15013e0036ee502a8003d095041100493e5b9900000088988486380000048638000006c0000000455d81f3f8000001f3f8000000022400aae57820000002351a0d1a0000000d1a0000001c330000011f7a053bd00000053bd0000000089001e845013e00249f5e0c00000092170200f000000200f0000006f9c000004a3880b00c000000b00c000000022400493d77b60000025f780444800000036be000001df5000001360b023210000000d64000000008900061a5013e000c35502a800186a5057c0030d450b210061a850d3900c3505)⟩

def wave0RRLLList : ℕ → Page :=
  Bits.lookupD (wave0RRLLPage2)
    [wave0RRLLPage0,
     wave0RRLLPage1]

def wave0RRLLTree : Tree 4 :=
  (Bits.readTree 2 0x820000a007b886000100416e4)

theorem wave0RRLL : Covers ![(0xb7d,0x1047),(0x1adb0,0x1f7e8),(0x399e,0x41eb),(0,0x82dc)] :=
  cover wave0RRLLList wave0RRLLTree _ (by decide +kernel)


def wave0RRLRPage0 : Page :=
  ⟨⟨0x13d85,0,0x2b61,561,0,0x1409,0x47a⟩,Move.read,
  (Bits.readTree 7 0x1baf8c350000000c35000000053cc186a000000186a0000000c100000035600c350000000c3500000000042807a122808a00927c2d6800000116a630d400000030d40000001460000002b7c861a800000061a80000003af80000067368c350000000c3500000000043803d092809d00493e2d90800000771c8c350000000c3500000006e680000082718b4da800000b4da8000000044002ab9ac48400000448285064000000506400000025f80000022e6e238dc00000238dc0000000112008646b5720000011c69109e800000109e8000000b5c0000008f0f87bf48000007bf48000000044801cfdae0800000047e5c398940000039894000003356000002413e1a6e4000001a6e400000001120067c2a027c006ddca0550007a12a082400927cbb0b0000011f850a9c9000000a9c9000000e3c80000090f58420f000000420f000000004480155caecfc0000049b4418e880000018e88000000022400927d73dc0000025c3a0719c000000719c000001cdf0000013c8a037e0000000191e0000000089000c355013e00186a5035d0030d4509030061a850b1b00c3505)⟩


def wave0RRLRPage1 : Page :=
  ⟨⟨0x13f31,157,0x376b,0x4130,0,0xc9a,0x573⟩,Move.read,
  (Bits.readTree 3 0x3804302d60113c302d60000015d830d400a3f0307e800000307e800000001100249f0ba3c000000ac0a164ca186a0164ca000000dc80c3500760b8683b800000671b8000005ac1186a01399108a280000003b5e000000008b0030d4501400061a8501f500c3505)⟩

def wave0RRLRList : ℕ → Page :=
  Bits.lookupD (wave0RRLRPage1)
    [wave0RRLRPage0]

def wave0RRLRTree : Tree 4 :=
  (Bits.readTree 1 0x20000100416e4)

theorem wave0RRLR : Covers ![(0xb7d,0x1047),(0x1adb0,0x1f7e8),(0x41eb,0x4a38),(0,0x82dc)] :=
  cover wave0RRLRList wave0RRLRTree _ (by decide +kernel)

theorem wave0RRL : Covers ![(0xb7d,0x1047),(0x1adb0,0x1f7e8),(0x399e,0x4a38),(0,0x82dc)] := by
  refine Covers.join 2 0x41eb ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x1adb0,0x1f7e8),(0x399e,0x4a38),(0,0x82dc)] 2 0x41eb = ![(0xb7d,0x1047),(0x1adb0,0x1f7e8),(0x399e,0x41eb),(0,0x82dc)] by
      funext i; fin_cases i <;> rfl]
    exact wave0RRLL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x1adb0,0x1f7e8),(0x399e,0x4a38),(0,0x82dc)] 2 0x41eb = ![(0xb7d,0x1047),(0x1adb0,0x1f7e8),(0x41eb,0x4a38),(0,0x82dc)] by
      funext i; fin_cases i <;> rfl]
    exact wave0RRLR


def wave0RRRPage0 : Page :=
  ⟨⟨0x136dd,0,0x2cde,0x36b0,0,0x1500,0x86a⟩,Move.read,
  (Bits.readTree 3 0x150c1840d064b41840d000000a9ba30472000003047200000000c60249f0b25c0000009e291590f186a01590f000000c420000006e2506b6c000000698c0000004c320000012fa308fbc000000327b000000008b0030d4501400061a8501f500c3505)⟩

def wave0RRRList : ℕ → Page := fun _ => wave0RRRPage0

def wave0RRRTree : Tree 4 :=
  (.leaf 0)

theorem wave0RRR : Covers ![(0xb7d,0x1047),(0x1adb0,0x1f7e8),(0x399e,0x4a38),(0x82dc,0x105b8)] :=
  cover wave0RRRList wave0RRRTree _ (by decide +kernel)

theorem wave0RR : Covers ![(0xb7d,0x1047),(0x1adb0,0x1f7e8),(0x399e,0x4a38),(0,0x105b8)] := by
  refine Covers.join 3 0x82dc ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x1adb0,0x1f7e8),(0x399e,0x4a38),(0,0x105b8)] 3 0x82dc = ![(0xb7d,0x1047),(0x1adb0,0x1f7e8),(0x399e,0x4a38),(0,0x82dc)] by
      funext i; fin_cases i <;> rfl]
    exact wave0RRL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x1adb0,0x1f7e8),(0x399e,0x4a38),(0,0x105b8)] 3 0x82dc = ![(0xb7d,0x1047),(0x1adb0,0x1f7e8),(0x399e,0x4a38),(0x82dc,0x105b8)] by
      funext i; fin_cases i <;> rfl]
    exact wave0RRR

theorem wave0R : Covers ![(0xb7d,0x1047),(0x1adb0,0x1f7e8),(0x2904,0x4a38),(0,0x105b8)] := by
  refine Covers.join 2 0x399e ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x1adb0,0x1f7e8),(0x2904,0x4a38),(0,0x105b8)] 2 0x399e = ![(0xb7d,0x1047),(0x1adb0,0x1f7e8),(0x2904,0x399e),(0,0x105b8)] by
      funext i; fin_cases i <;> rfl]
    exact wave0RL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x1adb0,0x1f7e8),(0x2904,0x4a38),(0,0x105b8)] 2 0x399e = ![(0xb7d,0x1047),(0x1adb0,0x1f7e8),(0x399e,0x4a38),(0,0x105b8)] by
      funext i; fin_cases i <;> rfl]
    exact wave0RR

theorem wave0 : Covers ![(0xb7d,0x1047),(0x1adb0,0x1f7e8),(0x7d0,0x4a38),(0,0x105b8)] := by
  refine Covers.join 2 0x2904 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x1adb0,0x1f7e8),(0x7d0,0x4a38),(0,0x105b8)] 2 0x2904 = ![(0xb7d,0x1047),(0x1adb0,0x1f7e8),(0x7d0,0x2904),(0,0x105b8)] by
      funext i; fin_cases i <;> rfl]
    exact wave0L
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x1adb0,0x1f7e8),(0x7d0,0x4a38),(0,0x105b8)] 2 0x2904 = ![(0xb7d,0x1047),(0x1adb0,0x1f7e8),(0x2904,0x4a38),(0,0x105b8)] by
      funext i; fin_cases i <;> rfl]
    exact wave0R



lemma reach {d a z T : ℝ} (ld : 0.02941 ≤ d) (ud : d ≤ 0.04167) (la : 1.1 ≤ a) (ua : a ≤ 1.29)
    (lz : 0.02 ≤ z) (uz : z ≤ 0.19) (nt : 0 ≤ T) (ut : T ≤ 0.67) : Ready d a z T := by
  apply wave0 ![d,a,z,T]
  intro i
  fin_cases i <;> norm_num <;> constructor <;> linarith

end Bay.Meadow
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

namespace Bay.Wheel
open Bits
open Cascade (cv cv_m cv_n cv_u cv_pos)





def turn0 (gY rJ rT gS gB gW gV gM gH rX rY rI rP rO : ℕ) (B : Block 5) : Bool :=
  let b := 258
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
  let a26 := a15.times (IntWord.const 0x186a0)
  let a27 := a26.bump b 60
  let a28 := a17.minus a27
  let a29 := IntWord.aff b 240 (B 0).1 (B 0).2
  let a30 := a6.bump b 240
  let a31 := a30.minus a29
  let a32 := IntWord.const gS
  let a33 := a32.times a3
  let a34 := a6.bump b 12
  let a35 := a34.plus a15
  let a36 := a35.times (IntWord.const 0x186a0)
  let a37 := a36.bump b 60
  let a38 := a37.minus a17
  let a39 := a33.times a38
  let a40 := IntWord.const gB
  let a41 := a40.times a3
  let a42 := a41.times (IntWord.const 0x2540be400)
  let a43 := a42.bump b 60
  let a44 := a43.bump b 12
  let a45 := a39.plus a44
  let a46 := a31.times a45
  let a47 := a0.times (IntWord.const 0x56bc75e2d63100000)
  let a48 := a47.bump b 240
  let a49 := a48.bump b 60
  let a50 := a49.bump b 12
  let a51 := a50.minus a46
  let a52 := a28.times a51
  let a53 := a5.plus a9
  let a54 := IntWord.const 0x61a7
  let a55 := a54.times a17
  let a56 := a15.times (IntWord.const 0x2540be400)
  let a57 := a56.bump b 60
  let a58 := a57.minus a55
  let a59 := a53.times a58
  let a60 := a59.times (IntWord.const 0x2540be400)
  let a61 := a60.bump b 240
  let a62 := a61.bump b 60
  let a63 := a62.bump b 12
  let a64 := a52.minus a63
  let a65 := IntWord.const 1
  let a66 := a41.times a65
  let a67 := a33.times (IntWord.const 2)
  let a68 := a67.plus a66
  let a69 := IntWord.const gW
  let a70 := a69.times a3
  let a71 := a70.times a15
  let a72 := a1.times a71
  let a73 := IntWord.const gV
  let a74 := a73.times a3
  let a75 := a72.times a74
  let a76 := a74.times a74
  let a77 := a0.times (IntWord.const 0x2540be400)
  let a78 := a77.bump b 60
  let a79 := a78.bump b 12
  let a80 := a79.minus a17
  let a81 := a29.times a15
  let a82 := IntWord.const 26
  let a83 := IntWord.const 37
  let a84 := a83.times a15
  let a85 := a82.times (IntWord.const 0x13880)
  let a86 := a85.bump b 12
  let a87 := a86.plus a84
  let a88 := a81.times a87
  let a89 := a80.times (IntWord.const 0x1e8480)
  let a90 := a89.bump b 240
  let a91 := a90.bump b 12
  let a92 := a88.bump b 60
  let a93 := a91.plus a92
  let a94 := a76.times a93
  let a95 := a75.times (IntWord.const 0x2e90edd000)
  let a96 := a95.bump b 240
  let a97 := a96.bump b 60
  let a98 := a97.bump b 12
  let a99 := a98.plus a94
  let a100 := a99.times a38
  let a101 := a70.times a70
  let a102 := a101.times a15
  let a103 := IntWord.const 253
  let a104 := IntWord.const 153
  let a105 := IntWord.aff b 4 (B 3).1 (B 3).2
  let a106 := a104.times a105
  let a107 := a103.times (IntWord.const 0x9c40)
  let a108 := a107.bump b 4
  let a109 := a108.minus a106
  let a110 := a102.times a109
  let a111 := a100.bump b 4
  let a112 := a110.times (IntWord.const 0xb5e620f48000)
  let a113 := a112.bump b 240
  let a114 := a113.bump b 60
  let a115 := a114.bump b 60
  let a116 := a115.bump b 12
  let a117 := a116.bump b 12
  let a118 := a111.plus a117
  let a119 := a68.times a118
  let a120 := a64.times (IntWord.const 0x5d21dba000)
  let a121 := a120.bump b 12
  let a122 := a121.bump b 4
  let a123 := a122.minus a119
  let a124 := IntWord.const gM
  let a125 := a124.times a3
  let a126 := a1.times (IntWord.const 0x186a0)
  let a127 := a126.bump b 4
  let a128 := a127.plus a105
  let a129 := a30.plus a29
  let a130 := a128.times a129
  let a131 := IntWord.const 7
  let a132 := a131.times a15
  let a133 := a0.times (IntWord.const 0x7a120)
  let a134 := a133.bump b 12
  let a135 := a134.plus a132
  let a136 := a130.times a135
  let a137 := a29.times a136
  let a138 := a125.times a137
  let a139 := a138.times a105
  let a140 := a123.bump b 240
  let a141 := a140.bump b 4
  let a142 := a139.times (IntWord.const 0x12a05f2000)
  let a143 := a142.bump b 60
  let a144 := a143.bump b 60
  let a145 := a144.bump b 12
  let a146 := a145.bump b 12
  let a147 := a141.minus a146
  let a148 := IntWord.const gH
  let a149 := a148.times a3
  let a150 := IntWord.const 52
  let a151 := IntWord.const 676
  let a152 := a151.times a29
  let a153 := a150.times (IntWord.const 0x186a0)
  let a154 := a153.bump b 240
  let a155 := a154.minus a152
  let a156 := a155.times a15
  let a157 := a77.bump b 240
  let a158 := a157.bump b 12
  let a159 := a156.plus a158
  let a160 := IntWord.const 111
  let a161 := a160.times a105
  let a162 := a159.bump b 4
  let a163 := a161.times (IntWord.const 0x7d0)
  let a164 := a163.bump b 240
  let a165 := a164.bump b 12
  let a166 := a162.minus a165
  let a167 := a15.times a166
  let a168 := a109.times (IntWord.const 0x5f5e100)
  let a169 := a168.bump b 240
  let a170 := a169.bump b 12
  let a171 := a170.bump b 12
  let a172 := a171.minus a167
  let a173 := a149.times a172
  let a174 := a173.times (IntWord.const 0xd8d726b7177a800000)
  let a175 := a174.bump b 240
  let a176 := a175.bump b 60
  let a177 := a176.bump b 60
  let a178 := a177.bump b 12
  let a179 := a178.bump b 4
  let a180 := a147.minus a179
  let a181 := IntWord.const rX
  let a182 := a181.times a3
  let a183 := a33.times a182
  let a184 := a31.times a38
  let a185 := a184.bump b 1
  let a186 := a11.times (IntWord.const 0x2540be400)
  let a187 := a186.bump b 240
  let a188 := a187.bump b 60
  let a189 := a188.bump b 12
  let a190 := a185.minus a189
  let a191 := a1.times a190
  let a192 := a29.times a17
  let a193 := a31.times (IntWord.const 0x2540be400)
  let a194 := a193.bump b 60
  let a195 := a194.bump b 12
  let a196 := a195.plus a192
  let a197 := a196.times a182
  let a198 := a191.times (IntWord.const 0x186a0)
  let a199 := a197.bump b 1
  let a200 := a198.minus a199
  let a201 := a183.times a200
  let a202 := IntWord.const rY
  let a203 := a202.times a3
  let a204 := a41.times a203
  let a205 := a17.times a65
  let a206 := a31.times (IntWord.const 0x30d40)
  let a207 := a206.bump b 60
  let a208 := a207.bump b 12
  let a209 := a205.bump b 240
  let a210 := a208.minus a209
  let a211 := a210.bump b 1
  let a212 := a11.times (IntWord.const 0x30d40)
  let a213 := a212.bump b 240
  let a214 := a213.bump b 60
  let a215 := a214.bump b 12
  let a216 := a211.minus a215
  let a217 := a204.times a216
  let a218 := a217.times (IntWord.const 0x12a05f200)
  let a219 := a201.plus a218
  let a220 := a1.times a33
  let a221 := a220.times a182
  let a222 := a221.plus a204
  let a223 := a93.bump b 1
  let a224 := a11.times (IntWord.const 0x2e90edd000)
  let a225 := a224.bump b 240
  let a226 := a225.bump b 60
  let a227 := a226.bump b 12
  let a228 := a227.bump b 12
  let a229 := a223.minus a228
  let a230 := a74.times a229
  let a231 := a71.times (IntWord.const 0x2e90edd000)
  let a232 := a231.bump b 240
  let a233 := a232.bump b 60
  let a234 := a233.bump b 12
  let a235 := a234.bump b 1
  let a236 := a235.plus a230
  let a237 := a222.times a236
  let a238 := a219.times (IntWord.const 20)
  let a239 := a238.bump b 12
  let a240 := a239.plus a237
  let a241 := a17.times a240
  let a242 := IntWord.const rI
  let a243 := a242.times a3
  let a244 := a243.times a11
  let a245 := a80.minus a27
  let a246 := a1.times a88
  let a247 := a245.times (IntWord.const 0x1e8480)
  let a248 := a247.bump b 240
  let a249 := a248.bump b 12
  let a250 := a246.bump b 60
  let a251 := a249.plus a250
  let a252 := a251.bump b 1
  let a253 := a252.minus a228
  let a254 := a244.times a253
  let a255 := a241.bump b 1
  let a256 := a254.times (IntWord.const 0x38d7ea4c68000)
  let a257 := a256.bump b 60
  let a258 := a257.bump b 12
  let a259 := a255.plus a258
  let a260 := a180.bump b 1
  let a261 := a260.bump b 1
  let a262 := a259.times (IntWord.const 2)
  let a263 := a262.bump b 240
  let a264 := a263.bump b 4
  let a265 := a264.bump b 4
  let a266 := a261.plus a265
  let a267 := a25.times a266
  let a268 := IntWord.const rP
  let a269 := a268.times a3
  let a270 := a6.minus a269
  let a271 := IntWord.const 0x124f9
  let a272 := IntWord.const rO
  let a273 := a272.times a3
  let a274 := a54.times a273
  let a275 := a271.times (IntWord.const 0x186a0)
  let a276 := a275.plus a274
  let a277 := a270.times a276
  let a278 := a277.times a25
  let a279 := a269.times a21
  let a280 := a279.times (IntWord.const 0x2540be400)
  let a281 := a278.plus a280
  let a282 := a17.times a281
  let a283 := a282.times (IntWord.const 0x8e1bc9bf040000)
  let a284 := a283.bump b 240
  let a285 := a284.bump b 240
  let a286 := a285.bump b 60
  let a287 := a286.bump b 12
  let a288 := a287.bump b 12
  let a289 := a288.bump b 4
  let a290 := a289.bump b 4
  let a291 := a290.bump b 1
  let a292 := a291.bump b 1
  let a293 := a267.minus a292
  IntWord.pass b 720 a293

lemma turn0_ok (gY rJ rT gS gB gW gV gM gH rX rY rI rP rO : ℕ) : Proves 5 0x186a0 (turn0 gY rJ rT gS gB gW gV gM gH rX rY rI rP rO) (fun u => 0 ≤ ((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))*((u 2*u 1-u 2)*(1-(1-u 0)*(↑(gS)*0.00001*(1+u 2-u 2*u 1)+↑(gB)*0.00001))-(2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*(u 2-0.24999*(u 2*u 1))-(↑(gS)*0.00001+↑(gB)*0.00001*0.5)*((2*(↑(gW)*0.00001*u 2)*(↑(gV)*0.00001)+↑(gV)*0.00001*(↑(gV)*0.00001)*(1-u 2*u 1+u 0*u 2*(1.04+1.85*u 2)))*(1+u 2-u 2*u 1)+↑(gW)*0.00001*(↑(gW)*0.00001)*u 2*(1.012-1.53*u 3))-↑(gM)*0.00001*(u 0*((2+u 3)*(1+u 0)*(1+1.4*u 2)))*u 3-↑(gH)*0.00001*(1.012-1.53*u 3-u 2*((52-676*u 0)*u 2+1-2.22*u 3))+(u 2*u 1*(↑(gS)*0.00001*(↑(rX)*0.00001)*(2*((1-u 0)*(1+u 2-u 2*u 1)-u 4)-(1-u 0+u 0*(u 2*u 1))*(↑(rX)*0.00001))+↑(gB)*0.00001*(↑(rY)*0.00001)*(1-u 0-u 2*u 1*0.5-u 4)+(2*(↑(gS)*0.00001)*(↑(rX)*0.00001)+↑(gB)*0.00001*(↑(rY)*0.00001))*(↑(gW)*0.00001*u 2+↑(gV)*0.00001*(1-u 2*u 1+u 0*u 2*(1.04+1.85*u 2)-u 4)))+↑(rI)*0.00001*u 4*(1-u 2*u 1-u 2+2*(u 0*u 2*(1.04+1.85*u 2))-u 4)))-u 2*u 1*((1-↑(rP)*0.00001)*(0.75001+0.24999*(↑(rO)*0.00001))*((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))+↑(rP)*0.00001*(↑(rT)*0.00001*(u 2*u 1)*(1-u 4)))) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![240,60,12,4,1]
  let b := 258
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
  have p26 := p15.scale 0x186a0
  have p27 := p26.lift 1
  have p28 := p17.sub p27 (by decide +kernel)
  have p29 := hr 0
  have p30 := p6.lift 0
  have p31 := p30.sub p29 (by decide +kernel)
  have p32 := QR.atom (x:=t) (s:=s) (b:=b) gS 1 (↑gS) (by simp)
  have p33 := p32.mul p3
  have p34 := p6.lift 2
  have p35 := p34.add p15 (by decide +kernel)
  have p36 := p35.scale 0x186a0
  have p37 := p36.lift 1
  have p38 := p37.sub p17 (by decide +kernel)
  have p39 := p33.mul p38
  have p40 := QR.atom (x:=t) (s:=s) (b:=b) gB 1 (↑gB) (by simp)
  have p41 := p40.mul p3
  have p42 := p41.scale 0x2540be400
  have p43 := p42.lift 1
  have p44 := p43.lift 2
  have p45 := p39.add p44 (by decide +kernel)
  have p46 := p31.mul p45
  have p47 := p0.scale 0x56bc75e2d63100000
  have p48 := p47.lift 0
  have p49 := p48.lift 1
  have p50 := p49.lift 2
  have p51 := p50.sub p46 (by decide +kernel)
  have p52 := p28.mul p51
  have p53 := p5.add p9 (by decide +kernel)
  have p54 := QR.atom (x:=t) (s:=s) (b:=b) 0x61a7 0x186a0 0.24999 (by norm_num)
  have p55 := p54.mul p17
  have p56 := p15.scale 0x2540be400
  have p57 := p56.lift 1
  have p58 := p57.sub p55 (by decide +kernel)
  have p59 := p53.mul p58
  have p60 := p59.scale 0x2540be400
  have p61 := p60.lift 0
  have p62 := p61.lift 1
  have p63 := p62.lift 2
  have p64 := p52.sub p63 (by decide +kernel)
  have p65 := QR.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p66 := p41.mul p65
  have p67 := p33.scale 2
  have p68 := p67.add p66 (by decide +kernel)
  have p69 := QR.atom (x:=t) (s:=s) (b:=b) gW 1 (↑gW) (by simp)
  have p70 := p69.mul p3
  have p71 := p70.mul p15
  have p72 := p1.mul p71
  have p73 := QR.atom (x:=t) (s:=s) (b:=b) gV 1 (↑gV) (by simp)
  have p74 := p73.mul p3
  have p75 := p72.mul p74
  have p76 := p74.mul p74
  have p77 := p0.scale 0x2540be400
  have p78 := p77.lift 1
  have p79 := p78.lift 2
  have p80 := p79.sub p17 (by decide +kernel)
  have p81 := p29.mul p15
  have p82 := QR.atom (x:=t) (s:=s) (b:=b) 26 25 1.04 (by norm_num)
  have p83 := QR.atom (x:=t) (s:=s) (b:=b) 37 20 1.85 (by norm_num)
  have p84 := p83.mul p15
  have p85 := p82.scale 0x13880
  have p86 := p85.lift 2
  have p87 := p86.add p84 (by decide +kernel)
  have p88 := p81.mul p87
  have p89 := p80.scale 0x1e8480
  have p90 := p89.lift 0
  have p91 := p90.lift 2
  have p92 := p88.lift 1
  have p93 := p91.add p92 (by decide +kernel)
  have p94 := p76.mul p93
  have p95 := p75.scale 0x2e90edd000
  have p96 := p95.lift 0
  have p97 := p96.lift 1
  have p98 := p97.lift 2
  have p99 := p98.add p94 (by decide +kernel)
  have p100 := p99.mul p38
  have p101 := p70.mul p70
  have p102 := p101.mul p15
  have p103 := QR.atom (x:=t) (s:=s) (b:=b) 253 250 1.012 (by norm_num)
  have p104 := QR.atom (x:=t) (s:=s) (b:=b) 153 100 1.53 (by norm_num)
  have p105 := hr 3
  have p106 := p104.mul p105
  have p107 := p103.scale 0x9c40
  have p108 := p107.lift 3
  have p109 := p108.sub p106 (by decide +kernel)
  have p110 := p102.mul p109
  have p111 := p100.lift 3
  have p112 := p110.scale 0xb5e620f48000
  have p113 := p112.lift 0
  have p114 := p113.lift 1
  have p115 := p114.lift 1
  have p116 := p115.lift 2
  have p117 := p116.lift 2
  have p118 := p111.add p117 (by decide +kernel)
  have p119 := p68.mul p118
  have p120 := p64.scale 0x5d21dba000
  have p121 := p120.lift 2
  have p122 := p121.lift 3
  have p123 := p122.sub p119 (by decide +kernel)
  have p124 := QR.atom (x:=t) (s:=s) (b:=b) gM 1 (↑gM) (by simp)
  have p125 := p124.mul p3
  have p126 := p1.scale 0x186a0
  have p127 := p126.lift 3
  have p128 := p127.add p105 (by decide +kernel)
  have p129 := p30.add p29 (by decide +kernel)
  have p130 := p128.mul p129
  have p131 := QR.atom (x:=t) (s:=s) (b:=b) 7 5 1.4 (by norm_num)
  have p132 := p131.mul p15
  have p133 := p0.scale 0x7a120
  have p134 := p133.lift 2
  have p135 := p134.add p132 (by decide +kernel)
  have p136 := p130.mul p135
  have p137 := p29.mul p136
  have p138 := p125.mul p137
  have p139 := p138.mul p105
  have p140 := p123.lift 0
  have p141 := p140.lift 3
  have p142 := p139.scale 0x12a05f2000
  have p143 := p142.lift 1
  have p144 := p143.lift 1
  have p145 := p144.lift 2
  have p146 := p145.lift 2
  have p147 := p141.sub p146 (by decide +kernel)
  have p148 := QR.atom (x:=t) (s:=s) (b:=b) gH 1 (↑gH) (by simp)
  have p149 := p148.mul p3
  have p150 := QR.atom (x:=t) (s:=s) (b:=b) 52 1 52 (by norm_num)
  have p151 := QR.atom (x:=t) (s:=s) (b:=b) 676 1 676 (by norm_num)
  have p152 := p151.mul p29
  have p153 := p150.scale 0x186a0
  have p154 := p153.lift 0
  have p155 := p154.sub p152 (by decide +kernel)
  have p156 := p155.mul p15
  have p157 := p77.lift 0
  have p158 := p157.lift 2
  have p159 := p156.add p158 (by decide +kernel)
  have p160 := QR.atom (x:=t) (s:=s) (b:=b) 111 50 2.22 (by norm_num)
  have p161 := p160.mul p105
  have p162 := p159.lift 3
  have p163 := p161.scale 0x7d0
  have p164 := p163.lift 0
  have p165 := p164.lift 2
  have p166 := p162.sub p165 (by decide +kernel)
  have p167 := p15.mul p166
  have p168 := p109.scale 0x5f5e100
  have p169 := p168.lift 0
  have p170 := p169.lift 2
  have p171 := p170.lift 2
  have p172 := p171.sub p167 (by decide +kernel)
  have p173 := p149.mul p172
  have p174 := p173.scale 0xd8d726b7177a800000
  have p175 := p174.lift 0
  have p176 := p175.lift 1
  have p177 := p176.lift 1
  have p178 := p177.lift 2
  have p179 := p178.lift 3
  have p180 := p147.sub p179 (by decide +kernel)
  have p181 := QR.atom (x:=t) (s:=s) (b:=b) rX 1 (↑rX) (by simp)
  have p182 := p181.mul p3
  have p183 := p33.mul p182
  have p184 := p31.mul p38
  have p185 := p184.lift 4
  have p186 := p11.scale 0x2540be400
  have p187 := p186.lift 0
  have p188 := p187.lift 1
  have p189 := p188.lift 2
  have p190 := p185.sub p189 (by decide +kernel)
  have p191 := p1.mul p190
  have p192 := p29.mul p17
  have p193 := p31.scale 0x2540be400
  have p194 := p193.lift 1
  have p195 := p194.lift 2
  have p196 := p195.add p192 (by decide +kernel)
  have p197 := p196.mul p182
  have p198 := p191.scale 0x186a0
  have p199 := p197.lift 4
  have p200 := p198.sub p199 (by decide +kernel)
  have p201 := p183.mul p200
  have p202 := QR.atom (x:=t) (s:=s) (b:=b) rY 1 (↑rY) (by simp)
  have p203 := p202.mul p3
  have p204 := p41.mul p203
  have p205 := p17.mul p65
  have p206 := p31.scale 0x30d40
  have p207 := p206.lift 1
  have p208 := p207.lift 2
  have p209 := p205.lift 0
  have p210 := p208.sub p209 (by decide +kernel)
  have p211 := p210.lift 4
  have p212 := p11.scale 0x30d40
  have p213 := p212.lift 0
  have p214 := p213.lift 1
  have p215 := p214.lift 2
  have p216 := p211.sub p215 (by decide +kernel)
  have p217 := p204.mul p216
  have p218 := p217.scale 0x12a05f200
  have p219 := p201.add p218 (by decide +kernel)
  have p220 := p1.mul p33
  have p221 := p220.mul p182
  have p222 := p221.add p204 (by decide +kernel)
  have p223 := p93.lift 4
  have p224 := p11.scale 0x2e90edd000
  have p225 := p224.lift 0
  have p226 := p225.lift 1
  have p227 := p226.lift 2
  have p228 := p227.lift 2
  have p229 := p223.sub p228 (by decide +kernel)
  have p230 := p74.mul p229
  have p231 := p71.scale 0x2e90edd000
  have p232 := p231.lift 0
  have p233 := p232.lift 1
  have p234 := p233.lift 2
  have p235 := p234.lift 4
  have p236 := p235.add p230 (by decide +kernel)
  have p237 := p222.mul p236
  have p238 := p219.scale 20
  have p239 := p238.lift 2
  have p240 := p239.add p237 (by decide +kernel)
  have p241 := p17.mul p240
  have p242 := QR.atom (x:=t) (s:=s) (b:=b) rI 1 (↑rI) (by simp)
  have p243 := p242.mul p3
  have p244 := p243.mul p11
  have p245 := p80.sub p27 (by decide +kernel)
  have p246 := p1.mul p88
  have p247 := p245.scale 0x1e8480
  have p248 := p247.lift 0
  have p249 := p248.lift 2
  have p250 := p246.lift 1
  have p251 := p249.add p250 (by decide +kernel)
  have p252 := p251.lift 4
  have p253 := p252.sub p228 (by decide +kernel)
  have p254 := p244.mul p253
  have p255 := p241.lift 4
  have p256 := p254.scale 0x38d7ea4c68000
  have p257 := p256.lift 1
  have p258 := p257.lift 2
  have p259 := p255.add p258 (by decide +kernel)
  have p260 := p180.lift 4
  have p261 := p260.lift 4
  have p262 := p259.scale 2
  have p263 := p262.lift 0
  have p264 := p263.lift 3
  have p265 := p264.lift 3
  have p266 := p261.add p265 (by decide +kernel)
  have p267 := p25.mul p266
  have p268 := QR.atom (x:=t) (s:=s) (b:=b) rP 1 (↑rP) (by simp)
  have p269 := p268.mul p3
  have p270 := p6.sub p269 (by decide +kernel)
  have p271 := QR.atom (x:=t) (s:=s) (b:=b) 0x124f9 0x186a0 0.75001 (by norm_num)
  have p272 := QR.atom (x:=t) (s:=s) (b:=b) rO 1 (↑rO) (by simp)
  have p273 := p272.mul p3
  have p274 := p54.mul p273
  have p275 := p271.scale 0x186a0
  have p276 := p275.add p274 (by decide +kernel)
  have p277 := p270.mul p276
  have p278 := p277.mul p25
  have p279 := p269.mul p21
  have p280 := p279.scale 0x2540be400
  have p281 := p278.add p280 (by decide +kernel)
  have p282 := p17.mul p281
  have p283 := p282.scale 0x8e1bc9bf040000
  have p284 := p283.lift 0
  have p285 := p284.lift 0
  have p286 := p285.lift 1
  have p287 := p286.lift 2
  have p288 := p287.lift 2
  have p289 := p288.lift 3
  have p290 := p289.lift 3
  have p291 := p290.lift 4
  have p292 := p291.lift 4
  have p293 := p267.sub p292 (by decide +kernel)
  refine p293.yes (m:=720) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=240) rfl ?_
  refine Grid.next (n:=60) rfl ?_
  refine Grid.next (n:=12) rfl ?_
  refine Grid.next (n:=4) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def turn1 (gY rJ rT gS gB gW gV gM gH rX rY rI rP rO : ℕ) (B : Block 5) : Bool :=
  let b := 258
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
  let a26 := a15.times (IntWord.const 0x186a0)
  let a27 := a26.bump b 60
  let a28 := a17.minus a27
  let a29 := IntWord.aff b 240 (B 0).1 (B 0).2
  let a30 := a6.bump b 240
  let a31 := a30.minus a29
  let a32 := IntWord.const gS
  let a33 := a32.times a3
  let a34 := a6.bump b 12
  let a35 := a34.plus a15
  let a36 := a35.times (IntWord.const 0x186a0)
  let a37 := a36.bump b 60
  let a38 := a37.minus a17
  let a39 := a33.times a38
  let a40 := IntWord.const gB
  let a41 := a40.times a3
  let a42 := a41.times (IntWord.const 0x2540be400)
  let a43 := a42.bump b 60
  let a44 := a43.bump b 12
  let a45 := a39.plus a44
  let a46 := a31.times a45
  let a47 := a0.times (IntWord.const 0x56bc75e2d63100000)
  let a48 := a47.bump b 240
  let a49 := a48.bump b 60
  let a50 := a49.bump b 12
  let a51 := a50.minus a46
  let a52 := a28.times a51
  let a53 := a5.plus a9
  let a54 := IntWord.const 0x61a7
  let a55 := a54.times a17
  let a56 := a15.times (IntWord.const 0x2540be400)
  let a57 := a56.bump b 60
  let a58 := a57.minus a55
  let a59 := a53.times a58
  let a60 := a59.times (IntWord.const 0x2540be400)
  let a61 := a60.bump b 240
  let a62 := a61.bump b 60
  let a63 := a62.bump b 12
  let a64 := a52.minus a63
  let a65 := IntWord.const 1
  let a66 := a41.times a65
  let a67 := a33.times (IntWord.const 2)
  let a68 := a67.plus a66
  let a69 := IntWord.const gW
  let a70 := a69.times a3
  let a71 := a70.times a15
  let a72 := a1.times a71
  let a73 := IntWord.const gV
  let a74 := a73.times a3
  let a75 := a72.times a74
  let a76 := a74.times a74
  let a77 := a0.times (IntWord.const 0x2540be400)
  let a78 := a77.bump b 60
  let a79 := a78.bump b 12
  let a80 := a79.minus a17
  let a81 := a29.times a15
  let a82 := IntWord.const 26
  let a83 := IntWord.const 37
  let a84 := a83.times a15
  let a85 := a82.times (IntWord.const 0x13880)
  let a86 := a85.bump b 12
  let a87 := a86.plus a84
  let a88 := a81.times a87
  let a89 := a80.times (IntWord.const 0x1e8480)
  let a90 := a89.bump b 240
  let a91 := a90.bump b 12
  let a92 := a88.bump b 60
  let a93 := a91.plus a92
  let a94 := a76.times a93
  let a95 := a75.times (IntWord.const 0x2e90edd000)
  let a96 := a95.bump b 240
  let a97 := a96.bump b 60
  let a98 := a97.bump b 12
  let a99 := a98.plus a94
  let a100 := a99.times a38
  let a101 := a70.times a70
  let a102 := a101.times a15
  let a103 := IntWord.const 253
  let a104 := IntWord.const 153
  let a105 := IntWord.aff b 4 (B 3).1 (B 3).2
  let a106 := a104.times a105
  let a107 := a103.times (IntWord.const 0x9c40)
  let a108 := a107.bump b 4
  let a109 := a108.minus a106
  let a110 := a102.times a109
  let a111 := a100.bump b 4
  let a112 := a110.times (IntWord.const 0xb5e620f48000)
  let a113 := a112.bump b 240
  let a114 := a113.bump b 60
  let a115 := a114.bump b 60
  let a116 := a115.bump b 12
  let a117 := a116.bump b 12
  let a118 := a111.plus a117
  let a119 := a68.times a118
  let a120 := a64.times (IntWord.const 0x5d21dba000)
  let a121 := a120.bump b 12
  let a122 := a121.bump b 4
  let a123 := a122.minus a119
  let a124 := IntWord.const gM
  let a125 := a124.times a3
  let a126 := a1.times (IntWord.const 0x186a0)
  let a127 := a126.bump b 4
  let a128 := a127.plus a105
  let a129 := a30.plus a29
  let a130 := a128.times a129
  let a131 := IntWord.const 7
  let a132 := a131.times a15
  let a133 := a0.times (IntWord.const 0x7a120)
  let a134 := a133.bump b 12
  let a135 := a134.plus a132
  let a136 := a130.times a135
  let a137 := a29.times a136
  let a138 := a125.times a137
  let a139 := a138.times a105
  let a140 := a123.bump b 240
  let a141 := a140.bump b 4
  let a142 := a139.times (IntWord.const 0x12a05f2000)
  let a143 := a142.bump b 60
  let a144 := a143.bump b 60
  let a145 := a144.bump b 12
  let a146 := a145.bump b 12
  let a147 := a141.minus a146
  let a148 := IntWord.const gH
  let a149 := a148.times a3
  let a150 := IntWord.const 52
  let a151 := IntWord.const 676
  let a152 := a151.times a29
  let a153 := a150.times (IntWord.const 0x186a0)
  let a154 := a153.bump b 240
  let a155 := a154.minus a152
  let a156 := a155.times a15
  let a157 := a77.bump b 240
  let a158 := a157.bump b 12
  let a159 := a156.plus a158
  let a160 := IntWord.const 111
  let a161 := a160.times a105
  let a162 := a159.bump b 4
  let a163 := a161.times (IntWord.const 0x7d0)
  let a164 := a163.bump b 240
  let a165 := a164.bump b 12
  let a166 := a162.minus a165
  let a167 := a15.times a166
  let a168 := a109.times (IntWord.const 0x5f5e100)
  let a169 := a168.bump b 240
  let a170 := a169.bump b 12
  let a171 := a170.bump b 12
  let a172 := a171.minus a167
  let a173 := a149.times a172
  let a174 := a173.times (IntWord.const 0xd8d726b7177a800000)
  let a175 := a174.bump b 240
  let a176 := a175.bump b 60
  let a177 := a176.bump b 60
  let a178 := a177.bump b 12
  let a179 := a178.bump b 4
  let a180 := a147.minus a179
  let a181 := IntWord.const rX
  let a182 := a181.times a3
  let a183 := a33.times a182
  let a184 := a31.times a38
  let a185 := a184.bump b 1
  let a186 := a11.times (IntWord.const 0x2540be400)
  let a187 := a186.bump b 240
  let a188 := a187.bump b 60
  let a189 := a188.bump b 12
  let a190 := a185.minus a189
  let a191 := a1.times a190
  let a192 := a29.times a17
  let a193 := a31.times (IntWord.const 0x2540be400)
  let a194 := a193.bump b 60
  let a195 := a194.bump b 12
  let a196 := a195.plus a192
  let a197 := a196.times a182
  let a198 := a191.times (IntWord.const 0x186a0)
  let a199 := a197.bump b 1
  let a200 := a198.minus a199
  let a201 := a183.times a200
  let a202 := IntWord.const rY
  let a203 := a202.times a3
  let a204 := a41.times a203
  let a205 := a17.times a65
  let a206 := a31.times (IntWord.const 0x30d40)
  let a207 := a206.bump b 60
  let a208 := a207.bump b 12
  let a209 := a205.bump b 240
  let a210 := a208.minus a209
  let a211 := a210.bump b 1
  let a212 := a11.times (IntWord.const 0x30d40)
  let a213 := a212.bump b 240
  let a214 := a213.bump b 60
  let a215 := a214.bump b 12
  let a216 := a211.minus a215
  let a217 := a204.times a216
  let a218 := a217.times (IntWord.const 0x12a05f200)
  let a219 := a201.plus a218
  let a220 := a1.times a33
  let a221 := a220.times a182
  let a222 := a221.plus a204
  let a223 := a93.bump b 1
  let a224 := a11.times (IntWord.const 0x2e90edd000)
  let a225 := a224.bump b 240
  let a226 := a225.bump b 60
  let a227 := a226.bump b 12
  let a228 := a227.bump b 12
  let a229 := a223.minus a228
  let a230 := a74.times a229
  let a231 := a71.times (IntWord.const 0x2e90edd000)
  let a232 := a231.bump b 240
  let a233 := a232.bump b 60
  let a234 := a233.bump b 12
  let a235 := a234.bump b 1
  let a236 := a235.plus a230
  let a237 := a222.times a236
  let a238 := a219.times (IntWord.const 20)
  let a239 := a238.bump b 12
  let a240 := a239.plus a237
  let a241 := a17.times a240
  let a242 := IntWord.const rI
  let a243 := a242.times a3
  let a244 := a243.times a11
  let a245 := a80.minus a27
  let a246 := a1.times a88
  let a247 := a245.times (IntWord.const 0x1e8480)
  let a248 := a247.bump b 240
  let a249 := a248.bump b 12
  let a250 := a246.bump b 60
  let a251 := a249.plus a250
  let a252 := a251.bump b 1
  let a253 := a252.minus a228
  let a254 := a244.times a253
  let a255 := a241.bump b 1
  let a256 := a254.times (IntWord.const 0x38d7ea4c68000)
  let a257 := a256.bump b 60
  let a258 := a257.bump b 12
  let a259 := a255.plus a258
  let a260 := a180.bump b 1
  let a261 := a260.bump b 1
  let a262 := a259.times (IntWord.const 2)
  let a263 := a262.bump b 240
  let a264 := a263.bump b 4
  let a265 := a264.bump b 4
  let a266 := a261.plus a265
  let a267 := a10.plus a125
  let a268 := a267.times a137
  let a269 := a33.times a29
  let a270 := a1.times a38
  let a271 := a270.bump b 4
  let a272 := a105.times (IntWord.const 0x186a0)
  let a273 := a272.bump b 60
  let a274 := a273.bump b 12
  let a275 := a271.plus a274
  let a276 := a1.times a17
  let a277 := a276.times a182
  let a278 := a275.times (IntWord.const 0x186a0)
  let a279 := a277.bump b 4
  let a280 := a278.plus a279
  let a281 := a269.times a280
  let a282 := a268.bump b 60
  let a283 := a281.times (IntWord.const 5)
  let a284 := a283.bump b 240
  let a285 := a282.minus a284
  let a286 := a38.bump b 240
  let a287 := a31.times (IntWord.const 0x186a0)
  let a288 := a287.bump b 60
  let a289 := a288.bump b 12
  let a290 := a286.minus a289
  let a291 := a105.times a65
  let a292 := a290.bump b 4
  let a293 := a291.times (IntWord.const 0xc350)
  let a294 := a293.bump b 240
  let a295 := a294.bump b 60
  let a296 := a295.bump b 12
  let a297 := a292.plus a296
  let a298 := a17.times a203
  let a299 := a297.times (IntWord.const 0x186a0)
  let a300 := a298.bump b 240
  let a301 := a300.bump b 4
  let a302 := a299.plus a301
  let a303 := a41.times a302
  let a304 := a303.times (IntWord.const 0x7a120)
  let a305 := a304.bump b 240
  let a306 := a285.minus a305
  let a307 := a306.times a105
  let a308 := a307.times (IntWord.const 0x12a05f2000)
  let a309 := a308.bump b 60
  let a310 := a309.bump b 12
  let a311 := a310.bump b 12
  let a312 := a311.bump b 1
  let a313 := a312.bump b 1
  let a314 := a266.plus a313
  let a315 := a25.times a314
  let a316 := IntWord.const rP
  let a317 := a316.times a3
  let a318 := a6.minus a317
  let a319 := IntWord.const 0x124f9
  let a320 := IntWord.const rO
  let a321 := a320.times a3
  let a322 := a54.times a321
  let a323 := a319.times (IntWord.const 0x186a0)
  let a324 := a323.plus a322
  let a325 := a318.times a324
  let a326 := a325.times a25
  let a327 := a317.times a21
  let a328 := a327.times (IntWord.const 0x2540be400)
  let a329 := a326.plus a328
  let a330 := a17.times a329
  let a331 := a317.times a10
  let a332 := a331.times a17
  let a333 := a332.times a137
  let a334 := a333.times a105
  let a335 := a330.times (IntWord.const 5)
  let a336 := a335.bump b 240
  let a337 := a336.bump b 240
  let a338 := a337.bump b 4
  let a339 := a338.bump b 4
  let a340 := a334.bump b 60
  let a341 := a340.bump b 1
  let a342 := a339.plus a341
  let a343 := a342.times (IntWord.const 0x1c6bf526340000)
  let a344 := a343.bump b 60
  let a345 := a344.bump b 12
  let a346 := a345.bump b 12
  let a347 := a346.bump b 1
  let a348 := a347.bump b 1
  let a349 := a315.minus a348
  IntWord.pass b 720 a349

lemma turn1_ok (gY rJ rT gS gB gW gV gM gH rX rY rI rP rO : ℕ) : Proves 5 0x186a0 (turn1 gY rJ rT gS gB gW gV gM gH rX rY rI rP rO) (fun u => 0 ≤ ((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))*((u 2*u 1-u 2)*(1-(1-u 0)*(↑(gS)*0.00001*(1+u 2-u 2*u 1)+↑(gB)*0.00001))-(2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*(u 2-0.24999*(u 2*u 1))-(↑(gS)*0.00001+↑(gB)*0.00001*0.5)*((2*(↑(gW)*0.00001*u 2)*(↑(gV)*0.00001)+↑(gV)*0.00001*(↑(gV)*0.00001)*(1-u 2*u 1+u 0*u 2*(1.04+1.85*u 2)))*(1+u 2-u 2*u 1)+↑(gW)*0.00001*(↑(gW)*0.00001)*u 2*(1.012-1.53*u 3))-↑(gM)*0.00001*(u 0*((2+u 3)*(1+u 0)*(1+1.4*u 2)))*u 3-↑(gH)*0.00001*(1.012-1.53*u 3-u 2*((52-676*u 0)*u 2+1-2.22*u 3))+(u 2*u 1*(↑(gS)*0.00001*(↑(rX)*0.00001)*(2*((1-u 0)*(1+u 2-u 2*u 1)-u 4)-(1-u 0+u 0*(u 2*u 1))*(↑(rX)*0.00001))+↑(gB)*0.00001*(↑(rY)*0.00001)*(1-u 0-u 2*u 1*0.5-u 4)+(2*(↑(gS)*0.00001)*(↑(rX)*0.00001)+↑(gB)*0.00001*(↑(rY)*0.00001))*(↑(gW)*0.00001*u 2+↑(gV)*0.00001*(1-u 2*u 1+u 0*u 2*(1.04+1.85*u 2)-u 4)))+↑(rI)*0.00001*u 4*(1-u 2*u 1-u 2+2*(u 0*u 2*(1.04+1.85*u 2))-u 4))+((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001+↑(gM)*0.00001)*(u 0*((2+u 3)*(1+u 0)*(1+1.4*u 2)))-↑(gS)*0.00001*u 0*(2*(1+u 2-u 2*u 1)+u 3+2*(u 2*u 1)*(↑(rX)*0.00001))-↑(gB)*0.00001*(1+u 2-u 2*u 1-(1-u 0)+u 3*0.5+u 2*u 1*(↑(rY)*0.00001)))*u 3)-(u 2*u 1*((1-↑(rP)*0.00001)*(0.75001+0.24999*(↑(rO)*0.00001))*((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))+↑(rP)*0.00001*(↑(rT)*0.00001*(u 2*u 1)*(1-u 4)))+↑(rP)*0.00001*(1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*(u 2*u 1)*(u 0*((2+u 3)*(1+u 0)*(1+1.4*u 2)))*u 3)) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![240,60,12,4,1]
  let b := 258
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
  have p26 := p15.scale 0x186a0
  have p27 := p26.lift 1
  have p28 := p17.sub p27 (by decide +kernel)
  have p29 := hr 0
  have p30 := p6.lift 0
  have p31 := p30.sub p29 (by decide +kernel)
  have p32 := QR.atom (x:=t) (s:=s) (b:=b) gS 1 (↑gS) (by simp)
  have p33 := p32.mul p3
  have p34 := p6.lift 2
  have p35 := p34.add p15 (by decide +kernel)
  have p36 := p35.scale 0x186a0
  have p37 := p36.lift 1
  have p38 := p37.sub p17 (by decide +kernel)
  have p39 := p33.mul p38
  have p40 := QR.atom (x:=t) (s:=s) (b:=b) gB 1 (↑gB) (by simp)
  have p41 := p40.mul p3
  have p42 := p41.scale 0x2540be400
  have p43 := p42.lift 1
  have p44 := p43.lift 2
  have p45 := p39.add p44 (by decide +kernel)
  have p46 := p31.mul p45
  have p47 := p0.scale 0x56bc75e2d63100000
  have p48 := p47.lift 0
  have p49 := p48.lift 1
  have p50 := p49.lift 2
  have p51 := p50.sub p46 (by decide +kernel)
  have p52 := p28.mul p51
  have p53 := p5.add p9 (by decide +kernel)
  have p54 := QR.atom (x:=t) (s:=s) (b:=b) 0x61a7 0x186a0 0.24999 (by norm_num)
  have p55 := p54.mul p17
  have p56 := p15.scale 0x2540be400
  have p57 := p56.lift 1
  have p58 := p57.sub p55 (by decide +kernel)
  have p59 := p53.mul p58
  have p60 := p59.scale 0x2540be400
  have p61 := p60.lift 0
  have p62 := p61.lift 1
  have p63 := p62.lift 2
  have p64 := p52.sub p63 (by decide +kernel)
  have p65 := QR.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p66 := p41.mul p65
  have p67 := p33.scale 2
  have p68 := p67.add p66 (by decide +kernel)
  have p69 := QR.atom (x:=t) (s:=s) (b:=b) gW 1 (↑gW) (by simp)
  have p70 := p69.mul p3
  have p71 := p70.mul p15
  have p72 := p1.mul p71
  have p73 := QR.atom (x:=t) (s:=s) (b:=b) gV 1 (↑gV) (by simp)
  have p74 := p73.mul p3
  have p75 := p72.mul p74
  have p76 := p74.mul p74
  have p77 := p0.scale 0x2540be400
  have p78 := p77.lift 1
  have p79 := p78.lift 2
  have p80 := p79.sub p17 (by decide +kernel)
  have p81 := p29.mul p15
  have p82 := QR.atom (x:=t) (s:=s) (b:=b) 26 25 1.04 (by norm_num)
  have p83 := QR.atom (x:=t) (s:=s) (b:=b) 37 20 1.85 (by norm_num)
  have p84 := p83.mul p15
  have p85 := p82.scale 0x13880
  have p86 := p85.lift 2
  have p87 := p86.add p84 (by decide +kernel)
  have p88 := p81.mul p87
  have p89 := p80.scale 0x1e8480
  have p90 := p89.lift 0
  have p91 := p90.lift 2
  have p92 := p88.lift 1
  have p93 := p91.add p92 (by decide +kernel)
  have p94 := p76.mul p93
  have p95 := p75.scale 0x2e90edd000
  have p96 := p95.lift 0
  have p97 := p96.lift 1
  have p98 := p97.lift 2
  have p99 := p98.add p94 (by decide +kernel)
  have p100 := p99.mul p38
  have p101 := p70.mul p70
  have p102 := p101.mul p15
  have p103 := QR.atom (x:=t) (s:=s) (b:=b) 253 250 1.012 (by norm_num)
  have p104 := QR.atom (x:=t) (s:=s) (b:=b) 153 100 1.53 (by norm_num)
  have p105 := hr 3
  have p106 := p104.mul p105
  have p107 := p103.scale 0x9c40
  have p108 := p107.lift 3
  have p109 := p108.sub p106 (by decide +kernel)
  have p110 := p102.mul p109
  have p111 := p100.lift 3
  have p112 := p110.scale 0xb5e620f48000
  have p113 := p112.lift 0
  have p114 := p113.lift 1
  have p115 := p114.lift 1
  have p116 := p115.lift 2
  have p117 := p116.lift 2
  have p118 := p111.add p117 (by decide +kernel)
  have p119 := p68.mul p118
  have p120 := p64.scale 0x5d21dba000
  have p121 := p120.lift 2
  have p122 := p121.lift 3
  have p123 := p122.sub p119 (by decide +kernel)
  have p124 := QR.atom (x:=t) (s:=s) (b:=b) gM 1 (↑gM) (by simp)
  have p125 := p124.mul p3
  have p126 := p1.scale 0x186a0
  have p127 := p126.lift 3
  have p128 := p127.add p105 (by decide +kernel)
  have p129 := p30.add p29 (by decide +kernel)
  have p130 := p128.mul p129
  have p131 := QR.atom (x:=t) (s:=s) (b:=b) 7 5 1.4 (by norm_num)
  have p132 := p131.mul p15
  have p133 := p0.scale 0x7a120
  have p134 := p133.lift 2
  have p135 := p134.add p132 (by decide +kernel)
  have p136 := p130.mul p135
  have p137 := p29.mul p136
  have p138 := p125.mul p137
  have p139 := p138.mul p105
  have p140 := p123.lift 0
  have p141 := p140.lift 3
  have p142 := p139.scale 0x12a05f2000
  have p143 := p142.lift 1
  have p144 := p143.lift 1
  have p145 := p144.lift 2
  have p146 := p145.lift 2
  have p147 := p141.sub p146 (by decide +kernel)
  have p148 := QR.atom (x:=t) (s:=s) (b:=b) gH 1 (↑gH) (by simp)
  have p149 := p148.mul p3
  have p150 := QR.atom (x:=t) (s:=s) (b:=b) 52 1 52 (by norm_num)
  have p151 := QR.atom (x:=t) (s:=s) (b:=b) 676 1 676 (by norm_num)
  have p152 := p151.mul p29
  have p153 := p150.scale 0x186a0
  have p154 := p153.lift 0
  have p155 := p154.sub p152 (by decide +kernel)
  have p156 := p155.mul p15
  have p157 := p77.lift 0
  have p158 := p157.lift 2
  have p159 := p156.add p158 (by decide +kernel)
  have p160 := QR.atom (x:=t) (s:=s) (b:=b) 111 50 2.22 (by norm_num)
  have p161 := p160.mul p105
  have p162 := p159.lift 3
  have p163 := p161.scale 0x7d0
  have p164 := p163.lift 0
  have p165 := p164.lift 2
  have p166 := p162.sub p165 (by decide +kernel)
  have p167 := p15.mul p166
  have p168 := p109.scale 0x5f5e100
  have p169 := p168.lift 0
  have p170 := p169.lift 2
  have p171 := p170.lift 2
  have p172 := p171.sub p167 (by decide +kernel)
  have p173 := p149.mul p172
  have p174 := p173.scale 0xd8d726b7177a800000
  have p175 := p174.lift 0
  have p176 := p175.lift 1
  have p177 := p176.lift 1
  have p178 := p177.lift 2
  have p179 := p178.lift 3
  have p180 := p147.sub p179 (by decide +kernel)
  have p181 := QR.atom (x:=t) (s:=s) (b:=b) rX 1 (↑rX) (by simp)
  have p182 := p181.mul p3
  have p183 := p33.mul p182
  have p184 := p31.mul p38
  have p185 := p184.lift 4
  have p186 := p11.scale 0x2540be400
  have p187 := p186.lift 0
  have p188 := p187.lift 1
  have p189 := p188.lift 2
  have p190 := p185.sub p189 (by decide +kernel)
  have p191 := p1.mul p190
  have p192 := p29.mul p17
  have p193 := p31.scale 0x2540be400
  have p194 := p193.lift 1
  have p195 := p194.lift 2
  have p196 := p195.add p192 (by decide +kernel)
  have p197 := p196.mul p182
  have p198 := p191.scale 0x186a0
  have p199 := p197.lift 4
  have p200 := p198.sub p199 (by decide +kernel)
  have p201 := p183.mul p200
  have p202 := QR.atom (x:=t) (s:=s) (b:=b) rY 1 (↑rY) (by simp)
  have p203 := p202.mul p3
  have p204 := p41.mul p203
  have p205 := p17.mul p65
  have p206 := p31.scale 0x30d40
  have p207 := p206.lift 1
  have p208 := p207.lift 2
  have p209 := p205.lift 0
  have p210 := p208.sub p209 (by decide +kernel)
  have p211 := p210.lift 4
  have p212 := p11.scale 0x30d40
  have p213 := p212.lift 0
  have p214 := p213.lift 1
  have p215 := p214.lift 2
  have p216 := p211.sub p215 (by decide +kernel)
  have p217 := p204.mul p216
  have p218 := p217.scale 0x12a05f200
  have p219 := p201.add p218 (by decide +kernel)
  have p220 := p1.mul p33
  have p221 := p220.mul p182
  have p222 := p221.add p204 (by decide +kernel)
  have p223 := p93.lift 4
  have p224 := p11.scale 0x2e90edd000
  have p225 := p224.lift 0
  have p226 := p225.lift 1
  have p227 := p226.lift 2
  have p228 := p227.lift 2
  have p229 := p223.sub p228 (by decide +kernel)
  have p230 := p74.mul p229
  have p231 := p71.scale 0x2e90edd000
  have p232 := p231.lift 0
  have p233 := p232.lift 1
  have p234 := p233.lift 2
  have p235 := p234.lift 4
  have p236 := p235.add p230 (by decide +kernel)
  have p237 := p222.mul p236
  have p238 := p219.scale 20
  have p239 := p238.lift 2
  have p240 := p239.add p237 (by decide +kernel)
  have p241 := p17.mul p240
  have p242 := QR.atom (x:=t) (s:=s) (b:=b) rI 1 (↑rI) (by simp)
  have p243 := p242.mul p3
  have p244 := p243.mul p11
  have p245 := p80.sub p27 (by decide +kernel)
  have p246 := p1.mul p88
  have p247 := p245.scale 0x1e8480
  have p248 := p247.lift 0
  have p249 := p248.lift 2
  have p250 := p246.lift 1
  have p251 := p249.add p250 (by decide +kernel)
  have p252 := p251.lift 4
  have p253 := p252.sub p228 (by decide +kernel)
  have p254 := p244.mul p253
  have p255 := p241.lift 4
  have p256 := p254.scale 0x38d7ea4c68000
  have p257 := p256.lift 1
  have p258 := p257.lift 2
  have p259 := p255.add p258 (by decide +kernel)
  have p260 := p180.lift 4
  have p261 := p260.lift 4
  have p262 := p259.scale 2
  have p263 := p262.lift 0
  have p264 := p263.lift 3
  have p265 := p264.lift 3
  have p266 := p261.add p265 (by decide +kernel)
  have p267 := p10.add p125 (by decide +kernel)
  have p268 := p267.mul p137
  have p269 := p33.mul p29
  have p270 := p1.mul p38
  have p271 := p270.lift 3
  have p272 := p105.scale 0x186a0
  have p273 := p272.lift 1
  have p274 := p273.lift 2
  have p275 := p271.add p274 (by decide +kernel)
  have p276 := p1.mul p17
  have p277 := p276.mul p182
  have p278 := p275.scale 0x186a0
  have p279 := p277.lift 3
  have p280 := p278.add p279 (by decide +kernel)
  have p281 := p269.mul p280
  have p282 := p268.lift 1
  have p283 := p281.scale 5
  have p284 := p283.lift 0
  have p285 := p282.sub p284 (by decide +kernel)
  have p286 := p38.lift 0
  have p287 := p31.scale 0x186a0
  have p288 := p287.lift 1
  have p289 := p288.lift 2
  have p290 := p286.sub p289 (by decide +kernel)
  have p291 := p105.mul p65
  have p292 := p290.lift 3
  have p293 := p291.scale 0xc350
  have p294 := p293.lift 0
  have p295 := p294.lift 1
  have p296 := p295.lift 2
  have p297 := p292.add p296 (by decide +kernel)
  have p298 := p17.mul p203
  have p299 := p297.scale 0x186a0
  have p300 := p298.lift 0
  have p301 := p300.lift 3
  have p302 := p299.add p301 (by decide +kernel)
  have p303 := p41.mul p302
  have p304 := p303.scale 0x7a120
  have p305 := p304.lift 0
  have p306 := p285.sub p305 (by decide +kernel)
  have p307 := p306.mul p105
  have p308 := p307.scale 0x12a05f2000
  have p309 := p308.lift 1
  have p310 := p309.lift 2
  have p311 := p310.lift 2
  have p312 := p311.lift 4
  have p313 := p312.lift 4
  have p314 := p266.add p313 (by decide +kernel)
  have p315 := p25.mul p314
  have p316 := QR.atom (x:=t) (s:=s) (b:=b) rP 1 (↑rP) (by simp)
  have p317 := p316.mul p3
  have p318 := p6.sub p317 (by decide +kernel)
  have p319 := QR.atom (x:=t) (s:=s) (b:=b) 0x124f9 0x186a0 0.75001 (by norm_num)
  have p320 := QR.atom (x:=t) (s:=s) (b:=b) rO 1 (↑rO) (by simp)
  have p321 := p320.mul p3
  have p322 := p54.mul p321
  have p323 := p319.scale 0x186a0
  have p324 := p323.add p322 (by decide +kernel)
  have p325 := p318.mul p324
  have p326 := p325.mul p25
  have p327 := p317.mul p21
  have p328 := p327.scale 0x2540be400
  have p329 := p326.add p328 (by decide +kernel)
  have p330 := p17.mul p329
  have p331 := p317.mul p10
  have p332 := p331.mul p17
  have p333 := p332.mul p137
  have p334 := p333.mul p105
  have p335 := p330.scale 5
  have p336 := p335.lift 0
  have p337 := p336.lift 0
  have p338 := p337.lift 3
  have p339 := p338.lift 3
  have p340 := p334.lift 1
  have p341 := p340.lift 4
  have p342 := p339.add p341 (by decide +kernel)
  have p343 := p342.scale 0x1c6bf526340000
  have p344 := p343.lift 1
  have p345 := p344.lift 2
  have p346 := p345.lift 2
  have p347 := p346.lift 4
  have p348 := p347.lift 4
  have p349 := p315.sub p348 (by decide +kernel)
  refine p349.yes (m:=720) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=240) rfl ?_
  refine Grid.next (n:=60) rfl ?_
  refine Grid.next (n:=12) rfl ?_
  refine Grid.next (n:=4) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def turn2 (gY rJ rT gM gS rX gB rY rP rO : ℕ) (B : Block 5) : Bool :=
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

lemma turn2_ok (gY rJ rT gM gS rX gB rY rP rO : ℕ) : Proves 5 0x186a0 (turn2 gY rJ rT gM gS rX gB rY rP rO) (fun u => 0 ≤ ((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))*((↑(gM)*0.00001+↑(gY)*0.00001)*(u 0*((2+u 3)*(1+u 0)*(1+1.4*u 2)))-↑(gS)*0.00001*(↑(rX)*0.00001)*u 0*(2*(1+u 2)+u 3)-↑(gB)*0.00001*(↑(rY)*0.00001)*(u 2+u 0+u 3*0.5))+((1-↑(rP)*0.00001)*(0.5+0.5*(↑(rO)*0.00001))*((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))+↑(rP)*0.00001*(↑(rT)*0.00001*(u 2*u 1)*(1-u 4)))*(u 0*((2+u 3)*(1+u 0)*(1+1.4*u 2)))) := by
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

def turn3 (gY rJ rT gH gS gB gW rX rY gV rI rP rO : ℕ) (B : Block 5) : Bool :=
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

lemma turn3_ok (gY rJ rT gH gS gB gW rX rY gV rI rP rO : ℕ) : Proves 5 0x186a0 (turn3 gY rJ rT gH gS gB gW rX rY gV rI rP rO) (fun u => 0 ≤ ((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))*(u 2*u 1*(↑(gH)*0.00001+(↑(gS)*0.00001+↑(gB)*0.00001*0.5)*(↑(gW)*0.00001)*(↑(gW)*0.00001)*u 2+(2.08*u 0+(2.5-1.8*u 3)*u 2*u 2)*(↑(gY)*0.00001)-(2*(↑(gS)*0.00001)*(↑(rX)*0.00001)+↑(gB)*0.00001*(↑(rY)*0.00001))*(↑(gV)*0.00001))-↑(rI)*0.00001*u 4)+((1-↑(rP)*0.00001)*(0.5+0.5*(↑(rO)*0.00001))*((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))+↑(rP)*0.00001*(↑(rT)*0.00001*(u 2*u 1)*(1-u 4)))*(2.08*u 0+(2.5-1.8*u 3)*u 2*u 2)*(u 2*u 1)) := by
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

def turn4 (gY rJ rT gH gS gB gW rI rP : ℕ) (B : Block 5) : Bool :=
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

lemma turn4_ok (gY rJ rT gH gS gB gW rI rP : ℕ) : Proves 5 0x186a0 (turn4 gY rJ rT gH gS gB gW rI rP) (fun u => 0 ≤ ((1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*u 4+↑(rT)*0.00001*(u 2*u 1)*(1-u 4))*(↑(gH)*0.00001+(↑(gS)*0.00001+↑(gB)*0.00001*0.5)*(↑(gW)*0.00001)*(↑(gW)*0.00001)*u 2+(2.08*u 0+(2.5-1.8*u 3)*u 2*u 2)*(1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)-↑(rI)*0.00001)-↑(rP)*0.00001*(1+2*(↑(gY)*0.00001)+↑(rJ)*0.00001)*(u 2*u 1)*(2.08*u 0+(2.5-1.8*u 3)*u 2*u 2)) := by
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
    turn0 p.gY m.rJ m.rT p.gS p.gB p.gW p.gV p.gM p.gH m.rX m.rY m.rI m.rP m.rO B &&
    turn1 p.gY m.rJ m.rT p.gS p.gB p.gW p.gV p.gM p.gH m.rX m.rY m.rI m.rP m.rO B &&
    turn2 p.gY m.rJ m.rT p.gM p.gS m.rX p.gB m.rY m.rP m.rO B &&
    turn3 p.gY m.rJ m.rT p.gH p.gS p.gB p.gW m.rX m.rY p.gV m.rI m.rP m.rO B &&
    turn4 p.gY m.rJ m.rT p.gH p.gS p.gB p.gW m.rI m.rP B

def height (T : ℝ) := 1.012-1.53*T
def short (δ z T : ℝ) := height T-z*((52-676*δ)*z+1-2.22*T)
def fee (δ z T : ℝ) := δ*((2+T)*(1+δ)*(1+1.4*z))
def Fare.goal (p : Fare) (δ a z T f : ℝ) :=
  ∃ j v o t x y i, Pass δ z (z*a) (Haven.reach δ z) T (fee δ z T) (Haven.rate δ z T) (height T) (short δ z T) 0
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
    amount,share,base,off,hit,overall,extraPay,charge,pow_two,mul_zero,add_zero,zero_add,
    half]
  · exact turn0_ok p.gY m.rJ m.rT p.gS p.gB p.gW p.gV p.gM p.gH m.rX m.rY m.rI m.rP m.rO y B h b0
  · exact turn1_ok p.gY m.rJ m.rT p.gS p.gB p.gW p.gV p.gM p.gH m.rX m.rY m.rI m.rP m.rO y B h b1
  · exact turn2_ok p.gY m.rJ m.rT p.gM p.gS m.rX p.gB m.rY m.rP m.rO y B h b2
  · rw [← mul_assoc _ (cv p.gW) (cv p.gW)]
    exact turn3_ok p.gY m.rJ m.rT p.gH p.gS p.gB p.gW m.rX m.rY p.gV m.rI m.rP m.rO y B h b3
  · rw [← mul_assoc _ (cv p.gW) (cv p.gW)]
    exact turn4_ok p.gY m.rJ m.rT p.gH p.gS p.gB p.gW m.rI m.rP y B h b4
structure Page where
  fare : Fare
  pick : ℕ → Move
  tree : Tree 5

def extend (B : Block 4) : Block 5 := ![B 0,B 1,B 2,B 3,(0,0x186a0)]

def Page.run (p : Page) (B : Block 4) :=
  p.tree.run (p.fare.accept p.pick) (extend B)

def Ready (δ a z T : ℝ) :=
  ∃ s b m M Y w v, Table δ z (z*a) (Haven.reach δ z) T (fee δ z T) (Haven.rate δ z T) (height T) (short δ z T) 0 s b m M Y w v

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





def wave0LLPage0 : Page :=
  ⟨⟨0x15577,0,0x187b,0,0,0x1dbc,787⟩,Move.read,
  (Bits.readTree 6 0x4d2460cf061a8060cf00000024ce1862e186a01862e00000000620124f859c00000122805c76861a805c768000002b8000003cfc0a51c8b0c48a51c800000004180493e2de0000003538c411c461a80411c400000398000000f89c0caf910b250caf90000009f2000002049a0e2300f08e0e230000000010e00493ebf2400000434940fa381321c0fa380000020e6000002311a03630084a4036300000012f300000119950209202b7a00825000000008900061a5013e000c35501f100186a503560030d4504070061a85056400c3505)⟩


def wave0LLPage1 : Page :=
  ⟨⟨0x1594d,0,0x9c0,0,0,0xc6e,0x621⟩,Move.read,
  (Bits.readTree 6 0x165183a800000183a80000008c030b0e0000030b0e00000000be02ab98b60a1832a186a01832a0000008000000c7e8c350000000c350000000003e807a122808500927c2f0000000fe505ad3861a805ad38000002500000031610a8118c3500a811800000004180493e2ff00000064c807cfe8c35007cfe80000051c000001f35213e501e4d213e50000001c100000082028345b84ee70345b800000004300124fad7e0000010d0b0478f083a40478f000000ef8000002274c060800e46606080000000010e00249eb6d400000231d2060600c0300396a0000015d90000011f3a036b50534300704000000008900061a5013d000c35502a300186a504070030d4504b70061a85061300c3505)⟩


def wave0LLPage2 : Page :=
  ⟨⟨0x159b2,0,0xfd7,0,0,0x14f9,0x4ef⟩,Move.read,
  (Bits.readTree 6 0x11fc61374000006137400000386861a800000061a80000000018005573178f230d400000030d4000000140000004cf830d400000030d40000000010001e848a021a0249f0bc00000023458ba058c3500ba05800000598000003f7a0a4948c3500a494800000004200493e2edc000002eab04694461a8046944000002d1000000e5d90f4ed1543a0f4ed000000008600493e5942000001f1e01104a118041104a00000199000000407cc1756418cec17564000000021c00927d68440000042bcc0fb3c161fc0fb3c000003768000004498c0a8a014b280a8a0000000022000493d69a20000022d62087ec08b7e03cea0000015870000012023033b7044b8009c5000000008900061a5013e000c35502a600186a5040c0030d45056f0061a8506cd00c3505)⟩


def wave0LLPage3 : Page :=
  ⟨⟨0x145ed,0,0x25bc,0,0,0x223f,0x45d⟩,Move.read,
  (Bits.readTree 7 0x122a30d400000030d40000001cbf186a000000186a0000000a76c61a800000061a80000000018804f589403bc0557317f80184a7186a0184a7000000e0000004852186a000000186a0000000008000f4245010e0124f85d00000016a0c61a800000061a8000000218000001b80c6190861a8061908000002760000013f022c74a301062c74a000000010a00f424a026a0124f8bcc000000ade81696f186a01696f0000009840000030be8594ec61a80594ec00000002180155cd72a000000d9b3136aa09346136aa000000fec0000037ff049c840fbfc49c8400000247000000730d06c380052b06c380000000043801b772809c801e84a80f580249f2d45000000e9ff0cd29001600cd29000000b9c000001dfa414ffa0000014ffa000000010e005b8cb9a4000003d51423d040000023d04000003868000007c870424e800000424e80000000438013d62809d00155cafcb000000fcbc079e600000079e60000008ab000001004d06f1e0000006f1e000000008800219159c9000001066205ce40000005ce40000000088001e84501ef00249f5caf0000010d53046ef00000046ef0000008c20000008a1b8181e800000181e8000000044800927acf9c000004730c0652400000065240000027c2000002420802d380000001f62000001929000001273402bb60000000567000000008900030d5013e00061a501f3000c355035c00186a508430030d450bbd0061a850dcc00c3505)⟩

def wave0LLList : ℕ → Page :=
  Bits.lookupD (wave0LLPage3)
    [wave0LLPage0,
     wave0LLPage1,
     wave0LLPage2]

def wave0LLTree : Tree 4 :=
  (Bits.readTree 3 0x30820000a002de66000100399e40064001e463)

theorem wave0LL : Covers ![(0xb7d,0x1047),(0x1f7e8,0x21b10),(0xfa0,0x2cec),(0,0x733c)] :=
  cover wave0LLList wave0LLTree _ (by decide +kernel)


def wave0LRLLPage0 : Page :=
  ⟨⟨0x14e5b,0,706,0,0,0x502,0xa18⟩,Move.read,
  (Bits.readTree 7 0x30aac30d4030aac0000012a230d400000030d40000001fda30d400000030d4000000152e186a000000186a0000000006100dbba500ed00f424501790124f858000000639c61a800000061a800000030000001dc818450184f918450000000007e00b71b5a0000003de516b261869f16b26000000008000aae65b800000319a0a6b58c3500a6b5800000004080493e2c50000009afe11dc5186a011dc5000000f2000001bb521d2be30ca61d2be017e00010600927cb86000001ecde12cb419a5812cb40000010f000000ff7906f55098f406f54000000a500000083670301504810030150000000042800f422809b00124fae8400000437a4123901f028123900000023200000114880313c069b80313c000000008600124f5dc800000467ec08d4c19ce408d4c000002530000008f3500ccd0310c80c070000000043800493af1600000122e302fd905e4601397000000e56000001267a0131e059c000411000000008800030d5013b00061a502a0000c355040300186a506150030d4507730061a850a2000c3505)⟩


def wave0LRLLPage1 : Page :=
  ⟨⟨0x14f09,0,0xaba,0,0,0x2610,0x895⟩,Move.read,
  (Bits.readTree 7 0x29a30d400000030d400000013c830d400000030d40000001f8630d400000030d4000000000c0027ac4a01d802ab98b5ce186a000000186a0000000dea8c350000000c35000000000308086472c000000869c61a800000061a8000000280000013bd0c350000000c350000000003f806ddd28094007a122812100927c2d000000171f0c350000000c350000000700000010b405e8dc61a805e8dc000000020402ab99680000003e180a61f8c3500a61f800000004180493e2e98000005deb08e038c2e208e0380484050c0000034ef44439861a80443980766833a000001bff821c6230d4021c62051861d8000000eb1f0b88c0ae010b88c00a04000850036ee50136003d09501e700493e587c000003c57024d041f8fc24d040000027f000000f8dc07f420709d07f420000000086002ab95bf8000003f3c41c40019df01c40000000353000001015a066f306444066f300000000860021915ed800000412e0173b417d28173b40000021800000084340296a02db28296a0000000043800dbba809c800f422814e80124facc30000010f210483c05f100483c000000b1e0000021fca07ce20a9cc07ce2000000010e002ab8ba640000044fc80d0a014aa00d0a000000204800000461dc0a734145f80a7340000000220003d09404ec00493d68b0000004691407dd412ec407dd40000037d000000483c40ef0012f8c07888000000022000249d68ba000002473e041a2094ea01fda000001659000001264901bda0449d0043e000000008900030d5013e00061a502a6000c355057300186a509a00030d450c630061a850e6b00c3505)⟩

def wave0LRLLList : ℕ → Page :=
  Bits.lookupD (wave0LRLLPage1)
    [wave0LRLLPage0]

def wave0LRLLTree : Tree 4 :=
  (Bits.readTree 1 0x2000010016f33)

theorem wave0LRLL : Covers ![(0xb7d,0x1047),(0x1f7e8,0x21b10),(0xfa0,0x1e46),(0x733c,0xacda)] :=
  cover wave0LRLLList wave0LRLLTree _ (by decide +kernel)


def wave0LRLRPage0 : Page :=
  ⟨⟨0x14f8f,0,71,0,0,0xc1c,0x7e7⟩,Move.read,
  (Bits.readTree 7 0x10000000000183f0186a0183f0000000c0000001bc461a800000061a8000000280000006920c350000000c35000000070000001265186a000000186a0000000007f00dbba5012a00f424501d40124f85b0000001621186a000000186a0000000f0000001ac21846b186a01846b000000008000b71b584000000fe4859ad861a8059ad8000000020802ab997d000000626a14b00186a014b00000000008200927c59f000000a3481139f186a01139f000830fd000000ccbf0f90b186a00f90b01bf60008400493e5df0000007ad405188873ac051888073c84dc000001fd3a0de76140220de760000017d80000082e302cbe8460002cbe8000000043000f422809c00124faf9c0000021a0a087060f61a087060000014b40000044e6c0b5441ac9c0b544000000021c00493d603400000469080831c1b4c40831c000002b9c0000047ba8097201a64c06470000000022000249d610a000002434c042cc0c7ac01f380000015b3000001243501c9605b0a00387000000008900030d5013e00061a502a6000c355040b00186a506200030d4507800061a850a3400c3505)⟩


def wave0LRLRPage1 : Page :=
  ⟨⟨0x149a7,0,0x4d8,1,0,0x3559,0x8dd⟩,Move.read,
  (Bits.readTree 7 0x30000000541186a000000186a000000080000000ffe186a000000186a0000000a00000015cd186a000000186a00000000080010c8e5e00000019e0186a000000186a000000080000000e778c350000000c35000000000408073f7ac8000000807c61a800000061a80000002a00000046f830d400000030d400000000102019f0aa025c01b774a050e01e848a07be0249f0b90000002713186a000000186a0000000e800000157a0c350000000c3500000000040805b8dadc0000008a662e77030d402e77000000001040155ccb3400000181545815861a8058158000002100000021b0c5045861a8050458000000021001e849404cc0249f1748000002d500482c461a80482c403b5c2840000019f602254830d402254803f441a5000000e2fc107fc186a0107fc0272f0ec800000763287231889af07231811a700042801b772809b001e84a80f380249f2c3e000001e09212c2810e6e12c28000001258000007a24846280402f8462800000000430016e32cfa000001efc21051c0f2a61051c0000015b0000007dc383c608398a83c6080000000430013d62809c00155cadfa00000200a80dda40dfc00dda4000001a680000081d28327c035090327c00000000430010c8af5a0000020e1a0b6260c9e80b626000001080000004275c144b017c5c144b0000000021c006ddd404e4007a1140a7400927d65b80000087070239102e3682391000000574000001111c03d1e057f803d1e000000008700155c5cee0000022b10066020ac9a06602000001f9400000468680a3641546c0a364000000021c003d09404e800493d67f0000004749c07ac4145d007ac40000035f800000480b80f04c12ee407814000000022000249d68b2000002450403fa6093a201f1c0000015da00000127d701b8a048890049e000000008900030d5013e00061a502a6000c355057200186a50b030030d450dc60061a85112d00c3505)⟩

def wave0LRLRList : ℕ → Page :=
  Bits.lookupD (wave0LRLRPage1)
    [wave0LRLRPage0]

def wave0LRLRTree : Tree 4 :=
  (Bits.readTree 1 0x2000010016f33)

theorem wave0LRLR : Covers ![(0xb7d,0x1047),(0x1f7e8,0x21b10),(0xfa0,0x1e46),(0xacda,0xe678)] :=
  cover wave0LRLRList wave0LRLRTree _ (by decide +kernel)

theorem wave0LRL : Covers ![(0xb7d,0x1047),(0x1f7e8,0x21b10),(0xfa0,0x1e46),(0x733c,0xe678)] := by
  refine Covers.join 3 0xacda ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x1f7e8,0x21b10),(0xfa0,0x1e46),(0x733c,0xe678)] 3 0xacda = ![(0xb7d,0x1047),(0x1f7e8,0x21b10),(0xfa0,0x1e46),(0x733c,0xacda)] by
      funext i; fin_cases i <;> rfl]
    exact wave0LRLL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x1f7e8,0x21b10),(0xfa0,0x1e46),(0x733c,0xe678)] 3 0xacda = ![(0xb7d,0x1047),(0x1f7e8,0x21b10),(0xfa0,0x1e46),(0xacda,0xe678)] by
      funext i; fin_cases i <;> rfl]
    exact wave0LRLR


def wave0LRRLLPage0 : Page :=
  ⟨⟨0x14850,0,0x127c,0,0,0x396c,0x7f6⟩,Move.read,
  (Bits.readTree 7 0x78d8c350000000c3500000006a7861a800000061a800000021d7186a000000186a00000000062013d62500ef0155cc5c0000009d0061a800000061a800000020000000b2cc61a800000061a8000000002000432397c000000ca9061a800000061a80000003000000072d030d400000030d40000000010201b774a025a01e848a05060249f0b300000020b40c350000000c35000000076000000967030d400000030d4000000001040155ccba800000187605ed2461a805ed24000003d40000028c2c514f461a80514f4000000021001e849404cc0249f16b6000001638428d9830d4028d98000001a9000000c8850f7900843c0f78f000000008500557358780000033ea851ae061a8051ae000000274000000e0bd0cd5406ddb0cd5400000000860043235ae000000391b035b8c1b52835b8c00000316000000e7c70ba7a04f290ba7a000000d4c000003aeb4286681000428668000000021800cf85404e000dbb9407a800f42540d380124f9796000000ef2d097fe03c00097fe000000f9c000003ce80238e00eb24238e0000000021800b71961e8000007b4b8424801b36842480000004aa000000fb3f07aaa0365e07aaa00000000870027ac5013a002ab95a3c000001fc6a0e1be0659e0e1be0000016c4000004096819b9c0c8c019b9c000000021c00864572e00000082eb82e778183b82e7780000072c000001091a052e802e89052e80000000087001b775013a001e84502a000249f58380000010d17048c002e3c048c000000098d00000110c503e8c02d9603e8c000000008800155c5b5500000114760344602d1403446000000de10000011903029e502e31029e50000000088000f425013c00124f58d18000008e598127d016878107e00000052ec00000477740b9a4095c0070e0000000022400249d693e00000242a803ed204976021540000018e7000001285902ff00268000610000000008900030d5013e00061a502a8000c355057800186a50b0e0030d450fea0061a8512a500c3505)⟩

def wave0LRRLLList : ℕ → Page := fun _ => wave0LRRLLPage0

def wave0LRRLLTree : Tree 4 :=
  (.leaf 0)

theorem wave0LRRLL : Covers ![(0xb7d,0x1047),(0x1f7e8,0x21b10),(0x1e46,0x2599),(0x733c,0xacda)] :=
  cover wave0LRRLLList wave0LRRLLTree _ (by decide +kernel)


def wave0LRRLRPage0 : Page :=
  ⟨⟨0x13fbe,0,0x1917,1,0,0x3e0b,0x7c5⟩,Move.read,
  (Bits.readTree 8 0x16ef186a000000186a00000009e2061a800000061a80000002f54186a000000186a00000000062013d62500f00155cc5a000000355f186a000000186a000000098000001ddb0c350000000c35000000000408086472c0000000856830d400000030d400000019000000255b0c350000000c3500000000041006ddd28098007a122814480927c2cc0000005437186a000000186a0000000e4000000bfc230d400000030d4000000001060155ccb56000000de2030d400000030d4000000146000000a0e21698d186a01698d0000000085007a125013500927c5f10000005a008b7578c3500b7578000004ce00000197222da1230d402da12000000010c00aae6b800000006a8e0b7ec065130b7ec0000006b6000001bcea25242055a025242000000010c008646be380000070c50994f0009c8994f0000007fe000001c8401cce4004341cce4000000010c0073f6b14c000003a5f42b48c000002b48c00000254800000760d8536700000053670000004d8000000edf70a201000000a201000000008700325a5013a0033e1501ed0036ee50351003d09504b500493e5a14000001df9813a620000013a620000014fc000003c66c261740000026174000000021c00bd356bc00000079b1049c380000049c38000005b5000000f52208eb00000008eb00000000087002c3f5013a002dc65bea000001edb6113aa00000113aa0000018ec000003e234213e000000213e0000000021c00a4c97430000007d1c0400b800000400b8000006d7000000fbdc07b340000007b3400000000870026255013a0027ac502a0002ab95e5c000001faf40ec96000000ec96000001e34000003fc441c578000001c578000000021c008c617fb0000008066036340002c836340000004348000008131833b98003a033b980000000440010052809d8010c8ac76000000824483134000df031340000004bf800000836f82eaa801b382eaa8000000044000e7ead0c000000841e02c2b8019502c2b800000567000000853e0299f002580299f0000000044000cf82809e000dbba8152000f42282b880124fadc70000008684825208021c825208000006bc000000889301fee0033d01fee0000000044000aae2c00400000453d00d598020cc0d59800000270c00000230ae055bc0126c055bc0000000112001e84a027c00249eb51a00000118dc031880006d025e7000000a848000008e938156e0009e80e5a8000000044800493ad3c800000485f40758400f24044980000029e40000024cf601b82014f80108a000001b3000000127d3040a6003be007d800000000890001865013e00030d501f300061a5035d000c355062f00186a511640030d4517a80061a851a6700c3505)⟩

def wave0LRRLRList : ℕ → Page := fun _ => wave0LRRLRPage0

def wave0LRRLRTree : Tree 4 :=
  (.leaf 0)

theorem wave0LRRLR : Covers ![(0xb7d,0x1047),(0x1f7e8,0x21b10),(0x2599,0x2cec),(0x733c,0xacda)] :=
  cover wave0LRRLRList wave0LRRLRTree _ (by decide +kernel)

theorem wave0LRRL : Covers ![(0xb7d,0x1047),(0x1f7e8,0x21b10),(0x1e46,0x2cec),(0x733c,0xacda)] := by
  refine Covers.join 2 0x2599 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x1f7e8,0x21b10),(0x1e46,0x2cec),(0x733c,0xacda)] 2 0x2599 = ![(0xb7d,0x1047),(0x1f7e8,0x21b10),(0x1e46,0x2599),(0x733c,0xacda)] by
      funext i; fin_cases i <;> rfl]
    exact wave0LRRLL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x1f7e8,0x21b10),(0x1e46,0x2cec),(0x733c,0xacda)] 2 0x2599 = ![(0xb7d,0x1047),(0x1f7e8,0x21b10),(0x2599,0x2cec),(0x733c,0xacda)] by
      funext i; fin_cases i <;> rfl]
    exact wave0LRRLR


def wave0LRRRLPage0 : Page :=
  ⟨⟨0x14494,0,0x1017,202,0,0x3c5c,0x931⟩,Move.read,
  (Bits.readTree 7 0x102f185c500000185c5000000a0000000d8f8c350000000c350000000004080aae62f00000008e4c61a800000061a800000021000000287c186a000000186a00000000082010c8e5a8000000bec861a800000061a80000003400000036be186a000000186a0000000008200dbba5013000f4245028b0124f85840000007df630d400000030d400000016000000129e8614ac61a80614ac000000020c02ab996b40000025cdc5282461a805282400000002100249f16ae00000197a225b7e30d4025b7e0323a1f0000000df6e0d159077020d1590000009b00000039ea02dd90170302dd90000002bb000000eccc0a48304ad00a48300000000860036ee50138003d09501e900493e5c9c000003d1a02449810bc424498000003af000000fb3807d8b03b2007d8b0000000086002ab958e2000002027a0e078076dc0e07800000139c00000411d4199840e1e419984000000021c0086456b9800000839702e4001a7682e400000006230000010af705279033c2052790000000087001b775013a001e84502a000249f5b5c00000223d8090c407212090c400000104c00000226e607c58067b407c580000000110002ab8b31400000231560a46404e9e06b8a000000011000249ebdaa00000243a8092a4053500480a0000018e5000001268704c9c022ac00a86000000008900061a5013d000c355035800186a507880030d450a4e0061a850c5c00c3505)⟩


def wave0LRRRLPage1 : Page :=
  ⟨⟨0x142e6,0,0xb53,34,0,0x45e5,0x9c5⟩,Move.read,
  (Bits.readTree 8 0x126a30d400000030d40000001e000000249230d400000030d40000001300000018f0186a000000186a00000000081013d625012d0155cc5c0000000ed80c350000000c3500000006c000000839461a800000061a80000000020404630d7c000000483430d400000030d40000001180000013ac8c350000000c350000000004100802ca80978086472d0000000556230d400000030d40000001680000017158c350000000c35000000000410073f7ae800000063aa30d400000030d40000001e0000001add8c350000000c35000000000410067c2a8098006ddd28146007a12282a080927c2c50000003c71186a000000186a0000000cc00000098ba3022030d403022000000001060155ccb40000000c6422eaf830d402eaf800000131000000a11f14369186a014369003fe00085007a125013500927c5d90000005a5989e940c35009e94008210436000001979e2630c30d402630c03b560010c00aae6b4a8000006ac5099760c350099760145305c2000001c122211f81d0cc211f8043e80010c008646b9f00000072c186a3d840d586a3d8072286e6000001d130160620afe016062000000010c0073f6bd9800000767f8535982a3e853598000007e2000001dde013af20970613af2000000010c0067c2a0270006ddca0538007a12a080000927cb108000003cce424fa01241c24fa00000024f0000007af9046c8823eb846c88000004cd000000f732088e4044f7088e40000000087002c3f5013a002dc65a18000001f616107c208fe8107c2000001518000003f3b81fc7011a9c1fc70000000021c00a4c96be0000007ea783d400211b03d400000005c1000000ff69075b00419b075b000000000870026255013a0027ac502a0002ab95c1e00000204560e194084dc0e19400000198000000410c41afdc107241afdc000000021c008c61758000000827d833a001f5c033a000000071000000106e60626c03e150626c000000008700200a5013a0021915eec00000214600b3e6078240b3e60000010ce0000021afa0a056074040a05600000001100036eea0276003d08a080e00493eb32e00000221d208c9e070d208c9e0000016560000022aea078b007246078b00000000110002ab8ba680000023142064ce06f06064ce00000101f0000011cd90285d037dc0285d0000000089000f425013d00124f5a53000000918901bee81c1c812a500000061d8000004844c0acd00bb3c06af0000000022400249d70b80000024b9c03b3205e8e01f84000001de10000012bcc039c802dd3005e5000000008900030d5013e00061a502a8000c355057900186a50e910030d4514200061a8516df00c3505)⟩

def wave0LRRRLList : ℕ → Page :=
  Bits.lookupD (wave0LRRRLPage1)
    [wave0LRRRLPage0]

def wave0LRRRLTree : Tree 4 :=
  (Bits.readTree 1 0x200001000de21)

theorem wave0LRRRL : Covers ![(0xb7d,0x1047),(0x1f7e8,0x21b10),(0x1e46,0x2599),(0xacda,0xe678)] :=
  cover wave0LRRRLList wave0LRRRLTree _ (by decide +kernel)


def wave0LRRRRPage0 : Page :=
  ⟨⟨0x13ecc,0,0x1807,446,0,0x316f,0x945⟩,Move.read,
  (Bits.readTree 6 0x61a0c2ac000000c2ac000000501c30d400000030d4000000000c402ab98bd00000019a38c350000000c35000000053000000428a186a000000186a0000000008300f424501310124f85800000005715186a000000186a0000000e20000006bef186a000000186a0000000b9000000553e0aded0c3500aded0000000042803d092809a80493e2fd8000002e5ec59a6461a8059a6400000254000000cc660fa8e0302e0fa8e00000000860055735b680000035c74431cc0c91c431cc0000032f000000dd3a0d0b1015760d0b100000000860043235e3c000003919c2dc2c01fcc2dc2c000002048000007552851f3801a0051f38000000043801b772809c801e84a814e80249f2caa000000f2b80909d004930909d000000aee000001f3960fa74008aa0fa74000000010e005572ba2800000403281a5e4012bc1a5e400000202c0000041e201555801488155580000000220007a11404ec00927d69480000043ad01030401b14103040000038ac00000459d015cbc000000e30c000000022000493d6ba000000239540728800a1a04268000001ab700000126ed05bf8003d400e7f000000008900061a5013e000c35502a600186a505730030d45099f0061a850bb000c3505)⟩


def wave0LRRRRPage1 : Page :=
  ⟨⟨0x13c83,0,0x13ae,291,0,0x44cc,0xa33⟩,Move.read,
  (Bits.readTree 8 0x1872186a000000186a00000008b3061a800000061a800000028e6186a000000186a00000000062013d62500f00155cc58000000b7f46199c000006199c000002180000018f28c350000000c3500000000041808c61acb000000355e186a000000186a0000000a600000071dc30d400000030d4000000001060200b2a026402191cb6c000000f90c61a800000061a80000003980000023580c350000000c3500000000041806ddd28099007a12281f480927c2ca00000028440c350000000c350000000618000002e3d8c350000000c35000000000420055732c28000001b2bc6162061a80616200000039a00000162d42a5a230d402a5a2010c20010a00f424a026c0124f8b340000005e680addb8c3500addb80db905b40000019a9a1f444067481f4440000019700000068a08af000c13a8af000186d000430027ac2809c002ab9af04000001b2ac1b808037781b808000001fe80000070fa067b0011a2867b0000000425000000e05b0c8a600ffb0c8a600000000870040165013900432358ce000001c7dc17dcc01af217dcc0000012c00000039d842d49402cd82d494000000021c00e7ed68300000075ba054b48054d054b480000055d000000ec8c0a34e006930a34e000000b2c000001de8a13ce20114e13ce2000000010e0064b4a02740067c2a03da006ddca06a6007a12a0ad400927cb734000003c484266dc02280266dc00000302800000795204a84003e984a8400000000438017a6ae44000000f48109045007f409045000000d0e000001ecc8117020105e11702000000010e00587ea0274005b8cbb54000003e44421a64028f421a640000038f8000007d36040f1804af840f180000000438014992f75000000fc9407d0900a5807d09000000f98000001fbba0f09a012ee0f09a000000010e004c4aa0274004f58a0540005572bf780000040a181c830039ec1c8300000022840000040a001b9f4030ec1b9f40000000220008c616454000004176019850033d819850000000022000864568c00000042b54170300418017030000002dc800000436001489403d5c148940000000220006ddd404f0007a1140d5c00927d742400000441f01208403c9012084000003cc800000456180f7ac04b240f7ac000000022000557163e000000230700678e024980678e0000015e50000011c800297c0149b0297c0000000089000f425013e00124f5c950000008f7581b01003e900ffa80000064700000049c98065040446c03e1800000320e00000255220197e026f200fbe000001f7c0000012b8701bde00f9d003ce00000000890001865013e00030d501f300061a502a8000c355057a00186a50e950030d4516410061a85190300c3505)⟩

def wave0LRRRRList : ℕ → Page :=
  Bits.lookupD (wave0LRRRRPage1)
    [wave0LRRRRPage0]

def wave0LRRRRTree : Tree 4 :=
  (Bits.readTree 1 0x200001000de21)

theorem wave0LRRRR : Covers ![(0xb7d,0x1047),(0x1f7e8,0x21b10),(0x2599,0x2cec),(0xacda,0xe678)] :=
  cover wave0LRRRRList wave0LRRRRTree _ (by decide +kernel)

theorem wave0LRRR : Covers ![(0xb7d,0x1047),(0x1f7e8,0x21b10),(0x1e46,0x2cec),(0xacda,0xe678)] := by
  refine Covers.join 2 0x2599 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x1f7e8,0x21b10),(0x1e46,0x2cec),(0xacda,0xe678)] 2 0x2599 = ![(0xb7d,0x1047),(0x1f7e8,0x21b10),(0x1e46,0x2599),(0xacda,0xe678)] by
      funext i; fin_cases i <;> rfl]
    exact wave0LRRRL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x1f7e8,0x21b10),(0x1e46,0x2cec),(0xacda,0xe678)] 2 0x2599 = ![(0xb7d,0x1047),(0x1f7e8,0x21b10),(0x2599,0x2cec),(0xacda,0xe678)] by
      funext i; fin_cases i <;> rfl]
    exact wave0LRRRR

theorem wave0LRR : Covers ![(0xb7d,0x1047),(0x1f7e8,0x21b10),(0x1e46,0x2cec),(0x733c,0xe678)] := by
  refine Covers.join 3 0xacda ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x1f7e8,0x21b10),(0x1e46,0x2cec),(0x733c,0xe678)] 3 0xacda = ![(0xb7d,0x1047),(0x1f7e8,0x21b10),(0x1e46,0x2cec),(0x733c,0xacda)] by
      funext i; fin_cases i <;> rfl]
    exact wave0LRRL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x1f7e8,0x21b10),(0x1e46,0x2cec),(0x733c,0xe678)] 3 0xacda = ![(0xb7d,0x1047),(0x1f7e8,0x21b10),(0x1e46,0x2cec),(0xacda,0xe678)] by
      funext i; fin_cases i <;> rfl]
    exact wave0LRRR

theorem wave0LR : Covers ![(0xb7d,0x1047),(0x1f7e8,0x21b10),(0xfa0,0x2cec),(0x733c,0xe678)] := by
  refine Covers.join 2 0x1e46 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x1f7e8,0x21b10),(0xfa0,0x2cec),(0x733c,0xe678)] 2 0x1e46 = ![(0xb7d,0x1047),(0x1f7e8,0x21b10),(0xfa0,0x1e46),(0x733c,0xe678)] by
      funext i; fin_cases i <;> rfl]
    exact wave0LRL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x1f7e8,0x21b10),(0xfa0,0x2cec),(0x733c,0xe678)] 2 0x1e46 = ![(0xb7d,0x1047),(0x1f7e8,0x21b10),(0x1e46,0x2cec),(0x733c,0xe678)] by
      funext i; fin_cases i <;> rfl]
    exact wave0LRR

theorem wave0L : Covers ![(0xb7d,0x1047),(0x1f7e8,0x21b10),(0xfa0,0x2cec),(0,0xe678)] := by
  refine Covers.join 3 0x733c ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x1f7e8,0x21b10),(0xfa0,0x2cec),(0,0xe678)] 3 0x733c = ![(0xb7d,0x1047),(0x1f7e8,0x21b10),(0xfa0,0x2cec),(0,0x733c)] by
      funext i; fin_cases i <;> rfl]
    exact wave0LL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x1f7e8,0x21b10),(0xfa0,0x2cec),(0,0xe678)] 3 0x733c = ![(0xb7d,0x1047),(0x1f7e8,0x21b10),(0xfa0,0x2cec),(0x733c,0xe678)] by
      funext i; fin_cases i <;> rfl]
    exact wave0LR


def wave0RLLLPage0 : Page :=
  ⟨⟨0x13a3f,1,0x3a71,3,0,0x262a,0x468⟩,Move.read,
  (Bits.readTree 6 0x27d45fa48000485fa480000030d4006b4030d400000030d4000000000f202ab98b86a0062c3186a000000186a000000000790124f85a600000086bd186a000000186a0000000cd80000058fa8c350000000c350000000004280493e2c16000000e811186a000000186a0000000daa30d40215dc29a440000029a4400000117e30d402352e1dfce000001dfce0000000110007a12a027600927cb78430d4024e1819c660000019c66000001b8030d402581814af80000014af80000000110005572b06f186a0132e80736c000000736c000000008900249f5a7e8c35009cfe8279d800000279d80000052c061a804fc9c0dd0c000000dd0c000000022400493d680030d402891603c700000003c7000000132c186a014d7801c670000000d46000000008900061a5013e000c35502a800186a504c50030d4506df0061a85084000c3505)⟩

def wave0RLLLList : ℕ → Page := fun _ => wave0RLLLPage0

def wave0RLLLTree : Tree 4 :=
  (.leaf 0)

theorem wave0RLLL : Covers ![(0xb7d,0x1047),(0x1f7e8,0x21b10),(0x2cec,0x3b92),(0,0x399e)] :=
  cover wave0RLLLList wave0RLLLTree _ (by decide +kernel)


def wave0RLLRPage0 : Page :=
  ⟨⟨0x13ae4,0,0x278b,3,0,0x2c80,0x676⟩,Move.read,
  (Bits.readTree 7 0x146a30d400000030d4000000186a002802186620000018662000000e4bc61a800000061a80000000018804f5894041c05573164d28c350000000c35000000056000000b3f430d400000030d40000000010401e848a02220249f0bf8000001c3c461a800000061a80000002f000000157422e5b630d402e5b6000000010a0124f8b8f000000685b8c350000000c350000000551000000f552163aa00000163aa000000dee000002095e26c7c0000026c7c000001f3800000426a03df10000003df10000000021c00dbb9404e800f425407b40124f9639c00000439d42e55c000002e55c0000029c4000004506c21d340000021d34000000022000aae5722400000467a81c7f4000001c7f4000003dd40000047ce0170a400000170a40000000220007a11404f000927d67a2000002483608ba20000008ba200000154d0000012a2302fc70000002fc7000000008900124f5acf80000096a98113680000011368000005608000004c19005db40000005db4000000022400249d6af00000026aca03466000000229400000153a00000137a10104d0000000659000000008900030d5013e00061a502a8000c355041200186a506e20030d4509ad0061a850b0d00c3505)⟩


def wave0RLLRPage1 : Page :=
  ⟨⟨0x1350d,0,0x2e49,905,0,0x2587,0x77a⟩,Move.read,
  (Bits.readTree 6 0xd2c861a800000061a80000002e80000016e8c61a800000061a8000000002100493e179200000104d630d400000030d400000018f80000059598c350000000c350000000004300493e2e6c000000ef75186a000000186a00000009ad0000010e1d131a000000131a0000000be700000119f00d089000000d0890000000088003d095013c00493e5f70000001250c092db00000092db000000aac0000009765033410000003341000000004480124fadfd8000004e7f80e210000000e2100000032480000027fb80418c00000038a6000001a0200000147d801d3f0000000c08000000008900061a5013e000c35501f300186a5035c0030d4505770061a8506da00c3505)⟩


def wave0RLLRPage2 : Page :=
  ⟨⟨0x13911,0,0x260b,679,0,0x34ac,0x531⟩,Move.read,
  (Bits.readTree 8 0x19c0186a000000186a0000000e96c61a800000061a8000000001880557317b0000001423c61a800000061a80000002e4000000c7cc30d400000030d40000000010a01e848a026a0249f0b308000003f908c350000000c35000000043b0000009d24186a000000186a0000000bfe0000017cca30d400000030d40000000010e00f424a02740124f8b1cc000001ba6c30d400000030d40000001666000001f34430d400000030d40000000011000aae6bbd000000212522b6ee000002b6ee000001ea80000021e3e254a600000254a60000000110008646b1500000011558115fa00000115fa0000009268000008bc207f570000007f570000000044801cfdacd9400000465a039d980000039d9800000299200000237f21bd40000001bd400000015a40000011daa0e089000000e089000000008900325a5013e0033e1501f30036ee5035d003d09504c500493e5b128000008e978634c800000634c8000005bb800000478842f598000002f598000000022400bd356f780000023d52163be00000163be0000018990000011f200a632000000a6320000000089002c3f5013e002dc65cc60000008fe984e5e0000004e5e0000006a100000047f94238c400000238c4000000022400a4c9771000000240780ecb0000000ecb00000000112004f58a03e6005572bd8a000001222606cc30000006cc3000000ec6800000926d031a400000031a400000000448010c8af63c0000049db8166f800000166f8000003b2000000253c80a046000000a04600000001120036eea027c003d08a055000493ebd8f0000012c3c046750000004675000000ec7000000973c81e5b0000001e5b0000000044800aae2f628000004c2700cb94000000cb94000003b0800000265540520000000052000000000112001e84a027c00249ebd7800000134ad01f030000001f03000000ebc8000009c1380dde0000000bb78000000044800493af554000004f218076bc00000048100000039fc000002782201cb60000001202000001cbb0000013e0800083000000003500000000890001865013e00030d501f300061a5035d000c355063100186a50df80030d4514510061a85166900c3505)⟩

def wave0RLLRList : ℕ → Page :=
  Bits.lookupD (wave0RLLRPage2)
    [wave0RLLRPage0,
     wave0RLLRPage1]

def wave0RLLRTree : Tree 4 :=
  (Bits.readTree 2 0x820000a001bc42000100343f3)

theorem wave0RLLR : Covers ![(0xb7d,0x1047),(0x1f7e8,0x21b10),(0x2cec,0x3b92),(0x399e,0x733c)] :=
  cover wave0RLLRList wave0RLLRTree _ (by decide +kernel)

theorem wave0RLL : Covers ![(0xb7d,0x1047),(0x1f7e8,0x21b10),(0x2cec,0x3b92),(0,0x733c)] := by
  refine Covers.join 3 0x399e ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x1f7e8,0x21b10),(0x2cec,0x3b92),(0,0x733c)] 3 0x399e = ![(0xb7d,0x1047),(0x1f7e8,0x21b10),(0x2cec,0x3b92),(0,0x399e)] by
      funext i; fin_cases i <;> rfl]
    exact wave0RLLL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x1f7e8,0x21b10),(0x2cec,0x3b92),(0,0x733c)] 3 0x399e = ![(0xb7d,0x1047),(0x1f7e8,0x21b10),(0x2cec,0x3b92),(0x399e,0x733c)] by
      funext i; fin_cases i <;> rfl]
    exact wave0RLLR


def wave0RLRLLPage0 : Page :=
  ⟨⟨0x13cbf,0,0x2e53,811,0,0x2536,0x75a⟩,Move.read,
  (Bits.readTree 9 0x57c861a800000061a800000020588c350000000c350000000003180aae62d310186a000000186a0000000b0d030d400000030d4000000000c6023186b862061a800000061a80000000018c0432396f6000000e66630d400000030d40000000010a01e848a04640249f0b4080000049300c350000000c350000000492000000b4f1186a000000186a0000000cec000001aa9e30d400000030d40000000010e00f424a02740124f8b33c000001ec4230d400000030d400000017d200000220ae2f3e2000002f3e2000000011000aae6bd3c0000023b782986c000002986c0000010570000012401136f400000136f40000008978000009310091e400000091e4000000004480200b2809f002191ac880000004a0c44478400000447840000026a000000255c82118400000211840000013df0000012b9c0ffe0000000ffe000000000890038745013e0039fb5a3c800000963987bb70000007bb7000000545c000004b4003b8ec000003b8ec000000022400d59d6bb00000025c6e1d470000001d4700000016350000012eaf0e6ce000000e6ce000000008900331d5b40800000975206faf8000006faf800000004480192d280f98019f0a81ae801b77282be001e84a83cd00249f2dcf0000004bb903581000000358100000030220000025f6e19ee00000019ee00000000112005e9ab8eb00000130130c717000000c717000000cd5800000976105bab0000005bab000000004480161fa809f0016e32e9d4000004b5d829920000002992000000357e0000025bb0139ba00000139ba0000000112005264baf30000012e71094d100000094d1000000d9300000097828467780000046778000000044801312a809f0013d62815400155caeedc000004b9e41f004000001f0040000037ca0000025fce0df40000000df400000000112004322bb93000001310d05cfa0000005cfa0000000089001e84501f300249f5dd580000099b5022f100000022f10000006d4c000004d7840c22c000000c22c000000022400493d7502000002712c034d200000034d200000142b0000013f2801bc30000000c6a000000008900061a5013e000c35502a800186a50a6f0030d45139d0061a8515b500c3505)⟩

def wave0RLRLLList : ℕ → Page := fun _ => wave0RLRLLPage0

def wave0RLRLLTree : Tree 4 :=
  (.leaf 0)

theorem wave0RLRLL : Covers ![(0xb7d,0x1047),(0x1f7e8,0x21b10),(0x3b92,0x42e5),(0,0x399e)] :=
  cover wave0RLRLLList wave0RLRLLTree _ (by decide +kernel)


def wave0RLRLRPage0 : Page :=
  ⟨⟨0x101fb,0x2e94,0xcda5,0x11a1,0,0xdc7,0x100e⟩,Move.read,
  (Bits.readTree 5 0x30d400555630d400000030d400000014a8c35002b870c350000000c350000000004300927c2d6512e260e04c186a000000186a0000000f43186a0130dd113c500000113c5000000e0c8c3500a3cc052b400000052b40000007b3461a5056d8c15cd00000015cd00000024bf186a016f40029590000001948000000008a000c355013f00186a501f40030d4502a80061a85035b00c3505)⟩


def wave0RLRLRPage1 : Page :=
  ⟨⟨0x110e1,0x23d1,0x7092,0x79a,0,0x21c3,0xb88⟩,Move.read,
  (Bits.readTree 8 0xa050c34a000000c34a00000058a000ed1c61a800000061a8000000001e40557316d4f20a2f030d400000030d400000017d0a0a483d4b8c350000000c3500000000043007a122809580927c2c3e1035d0b85e186a000000186a0000000fca2a0a6194dc30d400000030d400000015fe2ec841cbb230d400000030d40000000011000f424a02760124f8bfc430d40214b830d400000030d4000000129d186a0120c115384000001538400000000890055735b6c8c3500950c09780800000978080000066c061a804b27847d180000047d180000035cc30d4025f9621cee0000021cee000000011200802ca027c008646bc9f186a01316d107120000010712000000eab8c3500998287f7e0000007f7e0000000044801dc12f85861a804d1203daec000003daec000003dae30d4026c9a1dcb6000001dcb600000001120070e8a027c0073f6bf41186a0139330de09000000de0900000083e861a804f230336a800000336a8000000022800cf85404fc00dbb94104c00f425418c80124f962c1186a013ac20b011000000b0110000008ba461a804f90425ecc0000025ecc000000022800aae562e9186a01407d0805700000080570000008bd861a805066019f580000019f580000000228007a114050000927d62f2186a01420804f140000004f1400000088e061a805124c0e184000000e184000000022800493d60c0186a01470901fdb0000001fdb000000886461a8051f7803a440000003a4400000258a186a014c1200ede0000000701000000008a00030d5014000061a501f6000c355036200186a5063a0030d450e010061a85101b00c3505)⟩


def wave0RLRLRPage2 : Page :=
  ⟨⟨0x12c40,0x4ca,0x33c7,0xac4,0,0x20e0,0xb4e⟩,Move.read,
  (Bits.readTree 9 0x2f9441017461a800000061a800000030d400ace230d400000030d4000000186780680b1868e000001868e0000000079010c8e58862fc1e0ea4630d400000030d40000000010e01e848a03a20249f0b778000002a6cc61a800000061a8000000261c18ca033f9061a800000061a800000033c861a8039e3461a800000061a80000000022001e849404f00249f1641230d40220b430d400000030d40000001488186a01184a130c000000130c0000000bb58c350090e089fd60000009fd600000000448027ac2809f002ab9ae7f461a80494184bde8000004bde80000036f630d4024cfc2507a000002507a000001c14186a0127d011f200000011f2000000000890044a95013e0046305e620c350094c609033000000903300000075d461a804ad1444744000004474400000002240106717c6a30d4025a1a217d000000217d0000001f20186a012e0a108ea00000108ea000000fc68c35009749882fa00000082fa0000000044801ee62809f001f47a80f980200b281ae802191affdc61a804be2440c240000040c24000002060186a0130aa0fffd000000fffd000000008a003c455827061a804cab03e714000003e714000000022800ee09618c186a01341d0f3fe000000f3fe00000089e861a804d7a83b7c4000003b7c4000000022800e1d14050000e7ed62ea186a0139650dd31000000dd31000000939861a804e800327480000032748000000022800cf854050000dbb94133400f425429d40124f9651d186a01397e0b0f4000000b0f4000000942461a804f46c26b4c0000026b4c000000022800aae56582186a013f7a07ef30000007ef300000098e461a8050cb41b638000001b638000002658186a014485061510000006151000000008a001b7750140001e84501f600249f59a0461a805167c1534c000001534c0000026b9186a014682048210000004821000000008a00155c59c1061a8051cc40ed18000000ed1800000272b186a0147f402f3a0000002f3a000000008a000f425014000124f5861461a505280809e3c0000009e3c000002695186a0149e1018f800000018f8000000008a0009275965c61a8052c94036180000003618000002959186a014ee300fa600000006f6000000008a00030d5014000061a502ac000c355058400186a509120030d4515d20061a8517ed00c3505)⟩

def wave0RLRLRList : ℕ → Page :=
  Bits.lookupD (wave0RLRLRPage2)
    [wave0RLRLRPage0,
     wave0RLRLRPage1]

def wave0RLRLRTree : Tree 4 :=
  (Bits.readTree 2 0x820000a00399e80001000de21)

theorem wave0RLRLR : Covers ![(0xb7d,0x1047),(0x1f7e8,0x21b10),(0x42e5,0x4a38),(0,0x399e)] :=
  cover wave0RLRLRList wave0RLRLRTree _ (by decide +kernel)

theorem wave0RLRL : Covers ![(0xb7d,0x1047),(0x1f7e8,0x21b10),(0x3b92,0x4a38),(0,0x399e)] := by
  refine Covers.join 2 0x42e5 ?_ ?_
  · rw [show Tree.lower ![(0xb7d,0x1047),(0x1f7e8,0x21b10),(0x3b92,0x4a38),(0,0x399e)] 2 0x42e5 = ![(0xb7d,0x1047),(0x1f7e8,0x21b10),(0x3b92,0x42e5),(0,0x399e)] by
      funext i; fin_cases i <;> rfl]
    exact wave0RLRLL
  · rw [show Tree.upper ![(0xb7d,0x1047),(0x1f7e8,0x21b10),(0x3b92,0x4a38),(0,0x399e)] 2 0x42e5 = ![(0xb7d,0x1047),(0x1f7e8,0x21b10),(0x42e5,0x4a38),(0,0x399e)] by
      funext i; fin_cases i <;> rfl]
    exact wave0RLRLR


end Bay.Wheel
end
end Packet617
end Bounty
