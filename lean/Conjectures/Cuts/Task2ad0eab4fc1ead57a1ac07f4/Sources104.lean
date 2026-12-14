import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources1
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources100
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources105
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources116
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources119
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources121
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources122
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources16

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic27

def evaluateWord : ℕ → ℕ
  | 0 => 0x2003001800c006003001800c006003001800c006003001800c006003001
  | 1 => 0x1fff0017ffc005fff0017ffc005fff0017ffc005fff0017ffc005fff001
  | 2 => 0x2002fff8004001fff001800bffe0010007ffc006002fff8004001fff001
  | 3 => 0x20030007ffbffe001001800c001ffefff80040060030007ffbffe001001
  | 4 => 0x20030017ff3ffa003001800c005ffcffe800c0060030017ff3ffa003001
  | 5 => 0x1fff0018013ff9fff0017ffc006004ffe7ffc005fff0018013ff9fff001
  | 6 => 0x1fff000800bffe0010017ffc002002fff8004005fff000800bffe001001
  | 7 => 0x1ffefff80040020030017ffbffe001000800c005ffefff8004002003001
  | 8 => 0x2002ffb80c8f2db28f8383e49c7839c1c938c1f1f06d941e5c065ff7001
  | 9 => 0x2002ffc8083001e08fc081fc4027e13f088040fdf80f046004041ff9001
  | 10 => 0x2002ffd804bc35f64fe580d41461d50ea828c069fcafb2786c025ffb001
  | 11 => 0x2002ffe8023f81fe4ff8803c04203901c808401dff0ff27f04011ffd001
  | 12 => 0x2002fff800bffe000fff8004006001000800c001fff0007ffc005fff001
  | 13 => 0x200300080040020010007ffc0020010008003ffe0010008004002001001
  | 14 => 0x2003001800c005ffd0017ff4005ffcffe800bffa002ffe800c006003001
  | 15 => 0x20030028024081fdd0087fbc041fb8fdc8083fde010fee8104012005001
  | 16 => 0x2003003804c3cdf5901b7f24145e08f04828bf92036fac879c026007001
  | 17 => 0x20030048085001df90407dfc4017e0bf08803efe080efca004042009001
  | 18 => 0x200300580cf0d5b1507d7c149c47643b2938be0a0fad8ae1ac06600b001
  | 19 => 0x1fff0057f3f0d64ed07d83f49c789c3b26c7be09f06d8a1e5c065ff7001
  | 20 => 0x1fff0047f85002209040820c402820bf07803efdf80efc6004041ff9001
  | 21 => 0x1fff0037fbc3ce0a901b80e41461f8f047d7bf91fcafac786c025ffb001
  | 22 => 0x1fff0027fe4082025008804c042048fdc7f83fddff0fee7f04011ffd001
  | 23 => 0x1fff0017ffc0060050018014006004ffe7ffbff9ffeffe7ffc005fff001
  | 24 => 0x1fff0008004002001000800c0020010008003ffe0010008004002001001
  | 25 => 0x1ffefff7ffbffe000fff80040060010007ffc002003000800c006003001
  | 26 => 0x1ffeffe7fe3f8201cff87fcc041fc901c7f8401e010ff28104012005001
  | 27 => 0x1ffeffd7fbbc3609cfe57f34145e2d0ea7d7c06a036fb2879c026007001
  | 28 => 0x1ffeffc7f830021f8fc07e0c4018213f078040fe080f04a004042009001
  | 29 => 0x1ffeffb7f38f2e4d8f837c249c47c9c1c6c7c1f20fad94e1ac06600b001
  | _ => 0

def evaluate (i j : ℕ) : ℤ :=
  (PrimePowerAP.Packing.lane 13 j (evaluateWord i) : ℤ) - 4096

def recoverWord : ℕ → ℕ
  | 0 => 0x1ffd25c046fa7cbf271757a1bea836639ac8c321ceca8220ac87bfc36a8009ff0013fdfe1b541590f76541118643b31cd637d5068babd0f97e4e0237d3ffa4b80000149d401cec8039d900a4ea0100000231380462700
  | 1 => 0x2003503fb0aa837758e74422bd7e049cd2c3418712e13a1ea34040703a7fee79002311fc7e342b98068f63197cf21b196a2850408c5df0f91152027ab3ff960927501000001e7640431380800000db1601cec80462700
  | 2 => 0x2001a8bfd34682527eea4c62fed5d09e6d4bb919cf24be202992bffcd67fff86ffff0dffe6b4053257925f17723384f36a5fdaba75263104a4fdfe9a3400351927500b62c02189c04313805b160124ea0231380462700
  | 3 => 0x2002223fcb3a826250ef56628b254250e7c9a81a0ff5561fc27a401e5a7ffa51000b61ff0d3407b0c805550cafcc2d78c22e9b588854d0fb3b6201a633ffbbc6d8b0149d401e76404313805b160124ea01cec80462700
  | 4 => 0x20029abfbca8835052e34282b501d3633d06f4455076981faaa8c022887ff9dafff3b6011443f555183b4c0de88a9b19e856a03a71a14106a0a5fde544005356d8b01000002189c0431380800000db160231380462700
  | 5 => 0x1ffad6407e367a557528abe1962e05125549e9858d3546218e523f7766801614ffd3da0444d3ce35c9655d0c2cf5176d564d3a406baa110b5519fc0e5400a54800000b62c023138039d900a4ea01000001cec80462700
  | 6 => 0x1ffdb0c0373c7d964f115441d785d2aeba892663ce6ac420e1cabfb3fc800c1700182dfd9fe41c39573562124cc79575d43af0ba88aa20fb2c9e01b9e3ffb6180000149d401cec8039d900a4ea0100000231380462700
  | 7 => 0x1fff4ac00bfe7fd8fafbfe61f783d2c66a4bb2be4d955e210768bfb24e800b62ffe93e026d93df12f93551089a83a9ccae410f868200d1004e0dffa0140016b927501000001e7640431380800000db1601cec80462700
  | 8 => 0x200079bff7f4800fd3050a018c4f75b27a85ef0050d0981f98e7c021847ffacafff596010c23f31cf8684c0bde00ad93d43189ee828501001fa5ffbfa4000f3927500b62c02189c04313805b160124ea0231380462700
  | 9 => 0x1fff86c0080c7ff02efaf60273b0924d858a10ffcf2f68206718bfde7c800536fff596010c23f31cf8684c0bde00ad93d43189ee828501001fa5ffbfa4000f36d8b0149d401e76404313805b160124ea01cec80462700
  | 10 => 0x2000b5bff4028027070401a2087c353995c44d41d26aa21ef897c04db27ff49effe93e026d93df12f93551089a83a9ccae410f868200d1004e0dffa0140016b6d8b01000002189c0431380800000db160231380462700
  | 11 => 0x20024fbfc8c48269b2eeabc2287a35514586d99c51953c1f1e35c04c047ff3eb00182dfd9fe41c39573562124cc79575d43af0ba88aa20fb2c9e01b9e3ffb61800000b62c023138039d900a4ea01000001cec80462700
  | 12 => 0x20052a3f81ca85aa8cd7542269d202edaac6167a92caba1e71ae40889a7fe9ecffd3da0444d3ce35c9655d0c2cf5176d564d3a406baa110b5519fc0e5400a5480000149d401cec8039d900a4ea0100000231380462700
  | 13 => 0x1ffd65c043587cafaf1cbd814afe349cc3090bbacf8968205557bfdd78800626fff3b6011443f555183b4c0de88a9b19e856a03a71a14106a0a5fde54400535927501000001e7640431380800000db1601cec80462700
  | 14 => 0x1ffdde4034c67d9db110a9a174dac5af184657e6100aaa203d863fe1a68005b1000b61ff0d3407b0c805550cafcc2d78c22e9b588854d0fb3b6201a633ffbbc927500b62c02189c04313805b160124ea0231380462700
  | 15 => 0x1ffe57c02cba7dad8315b3a1012a376192c446e650db421fd66dc0032a80007affff0dffe6b4053257925f17723384f36a5fdaba75263104a4fdfe9a34003516d8b0149d401e76404313805b160124ea01cec80462700
  | 16 => 0x1ffcb0404f567c88a918bbe1428203632d4cbe790d1ec6215cc03f8fc6801189002311fc7e342b98068f63197cf21b196a2850408c5df0f91152027ab3ff9606d8b01000002189c0431380800000db160231380462700
  | 17 => 0x2002dabfb9068340dae8a8624157d19c65473cde51357e1f5378c03c967ff6030013fdfe1b541590f76541118643b31cd637d5068babd0f97e4e0237d3ffa4b800000b62c023138039d900a4ea01000001cec80462700
  | _ => 0

def recover (i j : ℕ) : ℤ :=
  (PrimePowerAP.Packing.lane 23 j (recoverWord i) : ℤ) - 4194304

def expression (c i j : ℕ) : ℤ :=
  ∑ t ∈ Finset.range 30, recover c t * (evaluate t i * evaluate t j)

def coefficient (c i j : ℕ) : ℤ :=
  if j = residueMap27.difference c i then 7257600 else 0

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic27
end

section
namespace Goldbach.SmallCompositeAP

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def edgeGroup1048576P0S2G20 : TargetPiece 96 (edgeSequence bandLayout1048576 0 2) 327680 13785 :=
  (compactConsecutiveSlice bandLayout1048576 0 2 327680 13785 12 2 (by decide) (by decide) (fun
    | 0 => savedPage _ _ _ fourValue1048576D12J1765
    | 1 => savedPage _ _ _ fourValue1048576D12J1766
    | 2 => savedPage _ _ _ fourValue1048576D12J1767
    | 3 => savedPage _ _ _ fourValue1048576D12J1768
    | a+4 => ⟨_,rfl⟩)).withValue (by
    refine ⟨?v,?eq⟩
    case eq => conv => rhs; whnf)

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def edgeGroup1048576P2S2G10 : TargetPiece 96 (edgeSequence bandLayout1048576 2 2) 163840 16384 :=
  (compactConsecutiveSlice bandLayout1048576 2 2 163840 16384 12 3 (by decide) (by decide) (fun
    | 0 => savedPage _ _ _ fourValue1048576D12J1725
    | 1 => savedPage _ _ _ fourValue1048576D12J1726
    | 2 => savedPage _ _ _ fourValue1048576D12J1727
    | 3 => savedPage _ _ _ fourValue1048576D12J1728
    | 4 => savedPage _ _ _ fourValue1048576D12J1729
    | a+5 => ⟨_,rfl⟩)).withValue (by
    refine ⟨?v,?eq⟩
    case eq => conv => rhs; whnf)

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def edgeGroup1048576P3S2G17 : TargetPiece 96 (edgeSequence bandLayout1048576 3 2) 278528 16384 :=
  (compactConsecutiveSlice bandLayout1048576 3 2 278528 16384 12 3 (by decide) (by decide) (fun
    | 0 => savedPage _ _ _ fourValue1048576D12J1753
    | 1 => savedPage _ _ _ fourValue1048576D12J1754
    | 2 => savedPage _ _ _ fourValue1048576D12J1755
    | 3 => savedPage _ _ _ fourValue1048576D12J1756
    | 4 => savedPage _ _ _ fourValue1048576D12J1757
    | a+5 => ⟨_,rfl⟩)).withValue (by
    refine ⟨?v,?eq⟩
    case eq => conv => rhs; whnf)

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def edgeGroup1048576P3S2G6 : TargetPiece 96 (edgeSequence bandLayout1048576 3 2) 98304 16384 :=
  (compactConsecutiveSlice bandLayout1048576 3 2 98304 16384 12 3 (by decide) (by decide) (fun
    | 0 => savedPage _ _ _ fourValue1048576D12J1709
    | 1 => savedPage _ _ _ fourValue1048576D12J1710
    | 2 => savedPage _ _ _ fourValue1048576D12J1711
    | 3 => savedPage _ _ _ fourValue1048576D12J1712
    | 4 => savedPage _ _ _ fourValue1048576D12J1713
    | a+5 => ⟨_,rfl⟩)).withValue (by
    refine ⟨?v,?eq⟩
    case eq => conv => rhs; whnf)

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def edgeGroup524288P3S0G4 : TargetPiece 96 (edgeSequence bandLayout524288 3 0) 65536 16384 :=
  (compactConsecutiveSlice bandLayout524288 3 0 65536 16384 12 3 (by decide) (by decide) (fun
    | 0 => savedPage _ _ _ fourValue524288D12J826
    | 1 => savedPage _ _ _ fourValue524288D12J827
    | 2 => savedPage _ _ _ fourValue524288D12J828
    | 3 => savedPage _ _ _ fourValue524288D12J829
    | 4 => savedPage _ _ _ fourValue524288D12J830
    | a+5 => ⟨_,rfl⟩)).withValue (by
    refine ⟨?v,?eq⟩
    case eq => conv => rhs; whnf)

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP.SharedBand

namespace SourceFineAtomPages100Details
end SourceFineAtomPages100Details
open SourceFineAtomPages100Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages100Details.edges0 := savedNatural (fineEdgePacket micro1048576 6 10497504)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages100Details.flags0 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 10497504)) edges0.val (fineLast 6 10497504))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages100Details.band0 := storeFineBlock 6 10497504 edges0 flags0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages100Details.words9K0 := storedFineWords 9 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages100Details.words15K0 := storedFineWords 15 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages100Details.edges1 := savedNatural (fineEdgePacket micro1048576 6 10513888)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages100Details.flags1 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 10513888)) edges1.val (fineLast 6 10513888))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages100Details.band1 := storeFineBlock 6 10513888 edges1 flags1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages100Details.words9K1 := storedFineWords 9 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages100Details.words15K1 := storedFineWords 15 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages100Details.edges2 := savedNatural (fineEdgePacket micro1048576 6 10530272)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages100Details.flags2 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 10530272)) edges2.val (fineLast 6 10530272))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages100Details.band2 := storeFineBlock 6 10530272 edges2 flags2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages100Details.words9K2 := storedFineWords 9 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages100Details.words15K2 := storedFineWords 15 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages100Details.edges3 := savedNatural (fineEdgePacket micro1048576 6 10546656)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages100Details.flags3 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 10546656)) edges3.val (fineLast 6 10546656))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages100Details.band3 := storeFineBlock 6 10546656 edges3 flags3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages100Details.words9K3 := storedFineWords 9 band3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages100Details.words15K3 := storedFineWords 15 band3

noncomputable def fineVerified9P100 : AtomPage9 100 := finePage9 100 (joinFineWords (joinFineWords words9K0 words9K1) (joinFineWords words9K2 words9K3))

noncomputable def fineVerified15P100 : GridPage atomGrid15 100 := finePage15 100 (joinFineWords (joinFineWords words15K0 words15K1) (joinFineWords words15K2 words15K3))

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP.SharedBand

namespace SourceFineAtomPages131Details
end SourceFineAtomPages131Details
open SourceFineAtomPages131Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages131Details.edges0 := savedNatural (fineEdgePacket micro1048576 6 12529120)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages131Details.flags0 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 12529120)) edges0.val (fineLast 6 12529120))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages131Details.band0 := storeFineBlock 6 12529120 edges0 flags0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages131Details.words9K0 := storedFineWords 9 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages131Details.words15K0 := storedFineWords 15 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages131Details.edges1 := savedNatural (fineEdgePacket micro1048576 6 12545504)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages131Details.flags1 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 12545504)) edges1.val (fineLast 6 12545504))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages131Details.band1 := storeFineBlock 6 12545504 edges1 flags1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages131Details.words9K1 := storedFineWords 9 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages131Details.words15K1 := storedFineWords 15 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages131Details.edges2 := savedNatural (fineEdgePacket micro1048576 6 12561888)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages131Details.flags2 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 12561888)) edges2.val (fineLast 6 12561888))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages131Details.band2 := storeFineBlock 6 12561888 edges2 flags2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages131Details.words9K2 := storedFineWords 9 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages131Details.words15K2 := storedFineWords 15 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages131Details.edges3 := savedNatural (fineEdgePacket micro1048576 6 12578272)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages131Details.flags3 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 12578272)) edges3.val (fineLast 6 12578272))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages131Details.band3 := storeFineBlock 6 12578272 edges3 flags3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages131Details.words9K3 := storedFineWords 9 band3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages131Details.words15K3 := storedFineWords 15 band3

noncomputable def fineVerified9P131 : AtomPage9 131 := finePage9 131 (joinFineWords (joinFineWords words9K0 words9K1) (joinFineWords words9K2 words9K3))

noncomputable def fineVerified15P131 : GridPage atomGrid15 131 := finePage15 131 (joinFineWords (joinFineWords words15K0 words15K1) (joinFineWords words15K2 words15K3))

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP.SharedBand

namespace SourceFineAtomPages175Details
end SourceFineAtomPages175Details
open SourceFineAtomPages175Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages175Details.edges0 := savedNatural (fineEdgePacket micro1048576 6 15412704)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages175Details.flags0 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 15412704)) edges0.val (fineLast 6 15412704))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages175Details.band0 := storeFineBlock 6 15412704 edges0 flags0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages175Details.words9K0 := storedFineWords 9 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages175Details.words15K0 := storedFineWords 15 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages175Details.edges1 := savedNatural (fineEdgePacket micro1048576 6 15429088)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages175Details.flags1 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 15429088)) edges1.val (fineLast 6 15429088))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages175Details.band1 := storeFineBlock 6 15429088 edges1 flags1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages175Details.words9K1 := storedFineWords 9 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages175Details.words15K1 := storedFineWords 15 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages175Details.edges2 := savedNatural (fineEdgePacket micro1048576 6 15445472)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages175Details.flags2 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 15445472)) edges2.val (fineLast 6 15445472))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages175Details.band2 := storeFineBlock 6 15445472 edges2 flags2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages175Details.words9K2 := storedFineWords 9 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages175Details.words15K2 := storedFineWords 15 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages175Details.edges3 := savedNatural (fineEdgePacket micro1048576 6 15461856)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages175Details.flags3 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 15461856)) edges3.val (fineLast 6 15461856))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages175Details.band3 := storeFineBlock 6 15461856 edges3 flags3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages175Details.words9K3 := storedFineWords 9 band3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages175Details.words15K3 := storedFineWords 15 band3

noncomputable def fineVerified9P175 : AtomPage9 175 := finePage9 175 (joinFineWords (joinFineWords words9K0 words9K1) (joinFineWords words9K2 words9K3))

noncomputable def fineVerified15P175 : GridPage atomGrid15 175 := finePage15 175 (joinFineWords (joinFineWords words15K0 words15K1) (joinFineWords words15K2 words15K3))

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP.SharedBand

namespace SourceFineAtomPages182Details
end SourceFineAtomPages182Details
open SourceFineAtomPages182Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages182Details.edges0 := savedNatural (fineEdgePacket micro1048576 6 15871456)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages182Details.flags0 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 15871456)) edges0.val (fineLast 6 15871456))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages182Details.band0 := storeFineBlock 6 15871456 edges0 flags0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages182Details.words9K0 := storedFineWords 9 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages182Details.words15K0 := storedFineWords 15 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages182Details.edges1 := savedNatural (fineEdgePacket micro1048576 6 15887840)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages182Details.flags1 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 15887840)) edges1.val (fineLast 6 15887840))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages182Details.band1 := storeFineBlock 6 15887840 edges1 flags1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages182Details.words9K1 := storedFineWords 9 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages182Details.words15K1 := storedFineWords 15 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages182Details.edges2 := savedNatural (fineEdgePacket micro1048576 6 15904224)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages182Details.flags2 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 15904224)) edges2.val (fineLast 6 15904224))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages182Details.band2 := storeFineBlock 6 15904224 edges2 flags2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages182Details.words9K2 := storedFineWords 9 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages182Details.words15K2 := storedFineWords 15 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages182Details.edges3 := savedNatural (fineEdgePacket micro1048576 6 15920608)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages182Details.flags3 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 15920608)) edges3.val (fineLast 6 15920608))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages182Details.band3 := storeFineBlock 6 15920608 edges3 flags3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages182Details.words9K3 := storedFineWords 9 band3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages182Details.words15K3 := storedFineWords 15 band3

noncomputable def fineVerified9P182 : AtomPage9 182 := finePage9 182 (joinFineWords (joinFineWords words9K0 words9K1) (joinFineWords words9K2 words9K3))

noncomputable def fineVerified15P182 : GridPage atomGrid15 182 := finePage15 182 (joinFineWords (joinFineWords words15K0 words15K1) (joinFineWords words15K2 words15K3))

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP.SharedBand

namespace SourceFineAtomPages190Details
end SourceFineAtomPages190Details
open SourceFineAtomPages190Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages190Details.edges0 := savedNatural (fineEdgePacket micro1048576 6 16395744)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages190Details.flags0 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 16395744)) edges0.val (fineLast 6 16395744))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages190Details.band0 := storeFineBlock 6 16395744 edges0 flags0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages190Details.words9K0 := storedFineWords 9 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages190Details.words15K0 := storedFineWords 15 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages190Details.edges1 := savedNatural (fineEdgePacket micro1048576 6 16412128)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages190Details.flags1 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 16412128)) edges1.val (fineLast 6 16412128))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages190Details.band1 := storeFineBlock 6 16412128 edges1 flags1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages190Details.words9K1 := storedFineWords 9 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages190Details.words15K1 := storedFineWords 15 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages190Details.edges2 := savedNatural (fineEdgePacket micro1048576 6 16428512)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages190Details.flags2 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 16428512)) edges2.val (fineLast 6 16428512))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages190Details.band2 := storeFineBlock 6 16428512 edges2 flags2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages190Details.words9K2 := storedFineWords 9 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages190Details.words15K2 := storedFineWords 15 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages190Details.edges3 := savedNatural (fineEdgePacket micro1048576 6 16444896)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages190Details.flags3 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 16444896)) edges3.val (fineLast 6 16444896))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages190Details.band3 := storeFineBlock 6 16444896 edges3 flags3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages190Details.words9K3 := storedFineWords 9 band3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages190Details.words15K3 := storedFineWords 15 band3

noncomputable def fineVerified9P190 : AtomPage9 190 := finePage9 190 (joinFineWords (joinFineWords words9K0 words9K1) (joinFineWords words9K2 words9K3))

noncomputable def fineVerified15P190 : GridPage atomGrid15 190 := finePage15 190 (joinFineWords (joinFineWords words15K0 words15K1) (joinFineWords words15K2 words15K3))

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP.SharedBand

namespace SourceFineAtomPages197Details
end SourceFineAtomPages197Details
open SourceFineAtomPages197Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages197Details.edges0 := savedNatural (fineEdgePacket micro1048576 6 16854496)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages197Details.flags0 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 16854496)) edges0.val (fineLast 6 16854496))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages197Details.band0 := storeFineBlock 6 16854496 edges0 flags0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages197Details.words9K0 := storedFineWords 9 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages197Details.words15K0 := storedFineWords 15 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages197Details.edges1 := savedNatural (fineEdgePacket micro1048576 6 16870880)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages197Details.flags1 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 16870880)) edges1.val (fineLast 6 16870880))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages197Details.band1 := storeFineBlock 6 16870880 edges1 flags1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages197Details.words9K1 := storedFineWords 9 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages197Details.words15K1 := storedFineWords 15 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages197Details.edges2 := savedNatural (fineEdgePacket micro1048576 6 16887264)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages197Details.flags2 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 16887264)) edges2.val (fineLast 6 16887264))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages197Details.band2 := storeFineBlock 6 16887264 edges2 flags2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages197Details.words9K2 := storedFineWords 9 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages197Details.words15K2 := storedFineWords 15 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages197Details.edges3 := savedNatural (fineEdgePacket micro1048576 6 16903648)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages197Details.flags3 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 16903648)) edges3.val (fineLast 6 16903648))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages197Details.band3 := storeFineBlock 6 16903648 edges3 flags3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages197Details.words9K3 := storedFineWords 9 band3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages197Details.words15K3 := storedFineWords 15 band3

noncomputable def fineVerified9P197 : AtomPage9 197 := finePage9 197 (joinFineWords (joinFineWords words9K0 words9K1) (joinFineWords words9K2 words9K3))

noncomputable def fineVerified15P197 : GridPage atomGrid15 197 := finePage15 197 (joinFineWords (joinFineWords words15K0 words15K1) (joinFineWords words15K2 words15K3))

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP.SharedBand

namespace SourceFineAtomPages2Details
end SourceFineAtomPages2Details
open SourceFineAtomPages2Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages2Details.edges0 := savedNatural (fineEdgePacket micro1048576 6 4074976)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages2Details.flags0 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 4074976)) edges0.val (fineLast 6 4074976))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages2Details.band0 := storeFineBlock 6 4074976 edges0 flags0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages2Details.words9K0 := storedFineWords 9 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages2Details.words15K0 := storedFineWords 15 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages2Details.edges1 := savedNatural (fineEdgePacket micro1048576 6 4091360)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages2Details.flags1 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 4091360)) edges1.val (fineLast 6 4091360))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages2Details.band1 := storeFineBlock 6 4091360 edges1 flags1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages2Details.words9K1 := storedFineWords 9 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages2Details.words15K1 := storedFineWords 15 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages2Details.edges2 := savedNatural (fineEdgePacket micro1048576 6 4107744)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages2Details.flags2 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 4107744)) edges2.val (fineLast 6 4107744))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages2Details.band2 := storeFineBlock 6 4107744 edges2 flags2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages2Details.words9K2 := storedFineWords 9 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages2Details.words15K2 := storedFineWords 15 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages2Details.edges3 := savedNatural (fineEdgePacket micro1048576 6 4124128)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages2Details.flags3 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 4124128)) edges3.val (fineLast 6 4124128))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages2Details.band3 := storeFineBlock 6 4124128 edges3 flags3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages2Details.words9K3 := storedFineWords 9 band3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages2Details.words15K3 := storedFineWords 15 band3

noncomputable def fineVerified9P2 : AtomPage9 2 := finePage9 2 (joinFineWords (joinFineWords words9K0 words9K1) (joinFineWords words9K2 words9K3))

noncomputable def fineVerified15P2 : GridPage atomGrid15 2 := finePage15 2 (joinFineWords (joinFineWords words15K0 words15K1) (joinFineWords words15K2 words15K3))

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP.SharedBand

namespace SourceFineAtomPages216Details
end SourceFineAtomPages216Details
open SourceFineAtomPages216Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages216Details.edges0 := savedNatural (fineEdgePacket micro1048576 6 18099680)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages216Details.flags0 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 18099680)) edges0.val (fineLast 6 18099680))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages216Details.band0 := storeFineBlock 6 18099680 edges0 flags0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages216Details.words9K0 := storedFineWords 9 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages216Details.words15K0 := storedFineWords 15 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages216Details.edges1 := savedNatural (fineEdgePacket micro1048576 6 18116064)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages216Details.flags1 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 18116064)) edges1.val (fineLast 6 18116064))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages216Details.band1 := storeFineBlock 6 18116064 edges1 flags1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages216Details.words9K1 := storedFineWords 9 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages216Details.words15K1 := storedFineWords 15 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages216Details.edges2 := savedNatural (fineEdgePacket micro1048576 6 18132448)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages216Details.flags2 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 18132448)) edges2.val (fineLast 6 18132448))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages216Details.band2 := storeFineBlock 6 18132448 edges2 flags2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages216Details.words9K2 := storedFineWords 9 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages216Details.words15K2 := storedFineWords 15 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages216Details.edges3 := savedNatural (fineEdgePacket micro1048576 6 18148832)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages216Details.flags3 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 18148832)) edges3.val (fineLast 6 18148832))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages216Details.band3 := storeFineBlock 6 18148832 edges3 flags3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages216Details.words9K3 := storedFineWords 9 band3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages216Details.words15K3 := storedFineWords 15 band3

noncomputable def fineVerified9P216 : AtomPage9 216 := finePage9 216 (joinFineWords (joinFineWords words9K0 words9K1) (joinFineWords words9K2 words9K3))

noncomputable def fineVerified15P216 : GridPage atomGrid15 216 := finePage15 216 (joinFineWords (joinFineWords words15K0 words15K1) (joinFineWords words15K2 words15K3))

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP.SharedBand

namespace SourceFineAtomPages219Details
end SourceFineAtomPages219Details
open SourceFineAtomPages219Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages219Details.edges0 := savedNatural (fineEdgePacket micro1048576 6 18296288)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages219Details.flags0 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 18296288)) edges0.val (fineLast 6 18296288))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages219Details.band0 := storeFineBlock 6 18296288 edges0 flags0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages219Details.words9K0 := storedFineWords 9 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages219Details.words15K0 := storedFineWords 15 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages219Details.edges1 := savedNatural (fineEdgePacket micro1048576 6 18312672)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages219Details.flags1 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 18312672)) edges1.val (fineLast 6 18312672))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages219Details.band1 := storeFineBlock 6 18312672 edges1 flags1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages219Details.words9K1 := storedFineWords 9 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages219Details.words15K1 := storedFineWords 15 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages219Details.edges2 := savedNatural (fineEdgePacket micro1048576 6 18329056)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages219Details.flags2 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 18329056)) edges2.val (fineLast 6 18329056))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages219Details.band2 := storeFineBlock 6 18329056 edges2 flags2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages219Details.words9K2 := storedFineWords 9 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages219Details.words15K2 := storedFineWords 15 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages219Details.edges3 := savedNatural (fineEdgePacket micro1048576 6 18345440)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages219Details.flags3 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 18345440)) edges3.val (fineLast 6 18345440))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages219Details.band3 := storeFineBlock 6 18345440 edges3 flags3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages219Details.words9K3 := storedFineWords 9 band3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages219Details.words15K3 := storedFineWords 15 band3

noncomputable def fineVerified9P219 : AtomPage9 219 := finePage9 219 (joinFineWords (joinFineWords words9K0 words9K1) (joinFineWords words9K2 words9K3))

noncomputable def fineVerified15P219 : GridPage atomGrid15 219 := finePage15 219 (joinFineWords (joinFineWords words15K0 words15K1) (joinFineWords words15K2 words15K3))

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP.SharedBand

namespace SourceFineAtomPages261Details
end SourceFineAtomPages261Details
open SourceFineAtomPages261Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.edges0 := savedNatural (fineEdgePacket micro1048576 3 21048800)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.flags0 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21048800)) edges0.val (fineLast 3 21048800))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.band0 := storeFineBlock 3 21048800 edges0 flags0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.words9K0 := storedFineWords 9 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.words15K0 := storedFineWords 15 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.edges1 := savedNatural (fineEdgePacket micro1048576 3 21050848)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.flags1 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21050848)) edges1.val (fineLast 3 21050848))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.band1 := storeFineBlock 3 21050848 edges1 flags1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.words9K1 := storedFineWords 9 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.words15K1 := storedFineWords 15 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.edges2 := savedNatural (fineEdgePacket micro1048576 3 21052896)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.flags2 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21052896)) edges2.val (fineLast 3 21052896))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.band2 := storeFineBlock 3 21052896 edges2 flags2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.words9K2 := storedFineWords 9 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.words15K2 := storedFineWords 15 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.edges3 := savedNatural (fineEdgePacket micro1048576 3 21054944)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.flags3 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21054944)) edges3.val (fineLast 3 21054944))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.band3 := storeFineBlock 3 21054944 edges3 flags3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.words9K3 := storedFineWords 9 band3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.words15K3 := storedFineWords 15 band3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.edges4 := savedNatural (fineEdgePacket micro1048576 3 21056992)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.flags4 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21056992)) edges4.val (fineLast 3 21056992))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.band4 := storeFineBlock 3 21056992 edges4 flags4

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.words9K4 := storedFineWords 9 band4

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.words15K4 := storedFineWords 15 band4

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.edges5 := savedNatural (fineEdgePacket micro1048576 3 21059040)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.flags5 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21059040)) edges5.val (fineLast 3 21059040))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.band5 := storeFineBlock 3 21059040 edges5 flags5

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.words9K5 := storedFineWords 9 band5

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.words15K5 := storedFineWords 15 band5

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.edges6 := savedNatural (fineEdgePacket micro1048576 3 21061088)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.flags6 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21061088)) edges6.val (fineLast 3 21061088))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.band6 := storeFineBlock 3 21061088 edges6 flags6

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.words9K6 := storedFineWords 9 band6

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.words15K6 := storedFineWords 15 band6

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.edges7 := savedNatural (fineEdgePacket micro1048576 3 21063136)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.flags7 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21063136)) edges7.val (fineLast 3 21063136))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.band7 := storeFineBlock 3 21063136 edges7 flags7

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.words9K7 := storedFineWords 9 band7

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.words15K7 := storedFineWords 15 band7

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.edges8 := savedNatural (fineEdgePacket micro1048576 3 21065184)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.flags8 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21065184)) edges8.val (fineLast 3 21065184))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.band8 := storeFineBlock 3 21065184 edges8 flags8

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.words9K8 := storedFineWords 9 band8

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.words15K8 := storedFineWords 15 band8

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.edges9 := savedNatural (fineEdgePacket micro1048576 3 21067232)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.flags9 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21067232)) edges9.val (fineLast 3 21067232))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.band9 := storeFineBlock 3 21067232 edges9 flags9

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.words9K9 := storedFineWords 9 band9

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.words15K9 := storedFineWords 15 band9

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.edges10 := savedNatural (fineEdgePacket micro1048576 3 21069280)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.flags10 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21069280)) edges10.val (fineLast 3 21069280))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.band10 := storeFineBlock 3 21069280 edges10 flags10

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.words9K10 := storedFineWords 9 band10

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.words15K10 := storedFineWords 15 band10

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.edges11 := savedNatural (fineEdgePacket micro1048576 3 21071328)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.flags11 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21071328)) edges11.val (fineLast 3 21071328))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.band11 := storeFineBlock 3 21071328 edges11 flags11

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.words9K11 := storedFineWords 9 band11

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.words15K11 := storedFineWords 15 band11

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.edges12 := savedNatural (fineEdgePacket micro1048576 3 21073376)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.flags12 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21073376)) edges12.val (fineLast 3 21073376))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.band12 := storeFineBlock 3 21073376 edges12 flags12

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.words9K12 := storedFineWords 9 band12

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.words15K12 := storedFineWords 15 band12

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.edges13 := savedNatural (fineEdgePacket micro1048576 3 21075424)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.flags13 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21075424)) edges13.val (fineLast 3 21075424))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.band13 := storeFineBlock 3 21075424 edges13 flags13

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.words9K13 := storedFineWords 9 band13

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.words15K13 := storedFineWords 15 band13

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.edges14 := savedNatural (fineEdgePacket micro1048576 3 21077472)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.flags14 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21077472)) edges14.val (fineLast 3 21077472))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.band14 := storeFineBlock 3 21077472 edges14 flags14

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.words9K14 := storedFineWords 9 band14

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.words15K14 := storedFineWords 15 band14

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.edges15 := savedNatural (fineEdgePacket micro1048576 3 21079520)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.flags15 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21079520)) edges15.val (fineLast 3 21079520))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.band15 := storeFineBlock 3 21079520 edges15 flags15

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.words9K15 := storedFineWords 9 band15

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.words15K15 := storedFineWords 15 band15

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.edges16 := savedNatural (fineEdgePacket micro1048576 3 21081568)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.flags16 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21081568)) edges16.val (fineLast 3 21081568))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.band16 := storeFineBlock 3 21081568 edges16 flags16

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.words9K16 := storedFineWords 9 band16

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.words15K16 := storedFineWords 15 band16

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.edges17 := savedNatural (fineEdgePacket micro1048576 3 21083616)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.flags17 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21083616)) edges17.val (fineLast 3 21083616))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.band17 := storeFineBlock 3 21083616 edges17 flags17

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.words9K17 := storedFineWords 9 band17

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.words15K17 := storedFineWords 15 band17

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.edges18 := savedNatural (fineEdgePacket micro1048576 3 21085664)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.flags18 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21085664)) edges18.val (fineLast 3 21085664))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.band18 := storeFineBlock 3 21085664 edges18 flags18

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.words9K18 := storedFineWords 9 band18

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.words15K18 := storedFineWords 15 band18

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.edges19 := savedNatural (fineEdgePacket micro1048576 3 21087712)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.flags19 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21087712)) edges19.val (fineLast 3 21087712))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.band19 := storeFineBlock 3 21087712 edges19 flags19

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.words9K19 := storedFineWords 9 band19

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.words15K19 := storedFineWords 15 band19

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.edges20 := savedNatural (fineEdgePacket micro1048576 3 21089760)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.flags20 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21089760)) edges20.val (fineLast 3 21089760))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.band20 := storeFineBlock 3 21089760 edges20 flags20

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.words9K20 := storedFineWords 9 band20

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.words15K20 := storedFineWords 15 band20

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.edges21 := savedNatural (fineEdgePacket micro1048576 3 21091808)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.flags21 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21091808)) edges21.val (fineLast 3 21091808))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.band21 := storeFineBlock 3 21091808 edges21 flags21

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.words9K21 := storedFineWords 9 band21

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.words15K21 := storedFineWords 15 band21

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.edges22 := savedNatural (fineEdgePacket micro1048576 3 21093856)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.flags22 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21093856)) edges22.val (fineLast 3 21093856))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.band22 := storeFineBlock 3 21093856 edges22 flags22

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.words9K22 := storedFineWords 9 band22

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.words15K22 := storedFineWords 15 band22

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.edges23 := savedNatural (fineEdgePacket micro1048576 3 21095904)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.flags23 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21095904)) edges23.val (fineLast 3 21095904))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.band23 := storeFineBlock 3 21095904 edges23 flags23

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.words9K23 := storedFineWords 9 band23

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.words15K23 := storedFineWords 15 band23

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.edges24 := savedNatural (fineEdgePacket micro1048576 3 21097952)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.flags24 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21097952)) edges24.val (fineLast 3 21097952))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.band24 := storeFineBlock 3 21097952 edges24 flags24

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.words9K24 := storedFineWords 9 band24

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.words15K24 := storedFineWords 15 band24

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.edges25 := savedNatural (fineEdgePacket micro1048576 3 21100000)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.flags25 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21100000)) edges25.val (fineLast 3 21100000))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.band25 := storeFineBlock 3 21100000 edges25 flags25

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.words9K25 := storedFineWords 9 band25

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.words15K25 := storedFineWords 15 band25

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.edges26 := savedNatural (fineEdgePacket micro1048576 3 21102048)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.flags26 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21102048)) edges26.val (fineLast 3 21102048))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.band26 := storeFineBlock 3 21102048 edges26 flags26

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.words9K26 := storedFineWords 9 band26

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.words15K26 := storedFineWords 15 band26

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.edges27 := savedNatural (fineEdgePacket micro1048576 3 21104096)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.flags27 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21104096)) edges27.val (fineLast 3 21104096))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.band27 := storeFineBlock 3 21104096 edges27 flags27

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.words9K27 := storedFineWords 9 band27

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.words15K27 := storedFineWords 15 band27

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.edges28 := savedNatural (fineEdgePacket micro1048576 3 21106144)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.flags28 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21106144)) edges28.val (fineLast 3 21106144))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.band28 := storeFineBlock 3 21106144 edges28 flags28

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.words9K28 := storedFineWords 9 band28

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.words15K28 := storedFineWords 15 band28

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.edges29 := savedNatural (fineEdgePacket micro1048576 3 21108192)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.flags29 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21108192)) edges29.val (fineLast 3 21108192))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.band29 := storeFineBlock 3 21108192 edges29 flags29

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.words9K29 := storedFineWords 9 band29

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.words15K29 := storedFineWords 15 band29

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.edges30 := savedNatural (fineEdgePacket micro1048576 3 21110240)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.flags30 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21110240)) edges30.val (fineLast 3 21110240))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.band30 := storeFineBlock 3 21110240 edges30 flags30

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.words9K30 := storedFineWords 9 band30

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.words15K30 := storedFineWords 15 band30

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.edges31 := savedNatural (fineEdgePacket micro1048576 3 21112288)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.flags31 :=
  savedNatural (flagWord (8+3) (fineWidth (fineLast 3 21112288)) edges31.val (fineLast 3 21112288))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.band31 := storeFineBlock 3 21112288 edges31 flags31

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.words9K31 := storedFineWords 9 band31

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages261Details.words15K31 := storedFineWords 15 band31

noncomputable def fineVerified9P261 : AtomPage9 261 := finePage9 261 (joinFineWords (joinFineWords (joinFineWords (joinFineWords (joinFineWords words9K0 words9K1) (joinFineWords words9K2 words9K3)) (joinFineWords (joinFineWords words9K4 words9K5) (joinFineWords words9K6 words9K7))) (joinFineWords (joinFineWords (joinFineWords words9K8 words9K9) (joinFineWords words9K10 words9K11)) (joinFineWords (joinFineWords words9K12 words9K13) (joinFineWords words9K14 words9K15)))) (joinFineWords (joinFineWords (joinFineWords (joinFineWords words9K16 words9K17) (joinFineWords words9K18 words9K19)) (joinFineWords (joinFineWords words9K20 words9K21) (joinFineWords words9K22 words9K23))) (joinFineWords (joinFineWords (joinFineWords words9K24 words9K25) (joinFineWords words9K26 words9K27)) (joinFineWords (joinFineWords words9K28 words9K29) (joinFineWords words9K30 words9K31)))))

noncomputable def fineVerified15P261 : GridPage atomGrid15 261 := finePage15 261 (joinFineWords (joinFineWords (joinFineWords (joinFineWords (joinFineWords words15K0 words15K1) (joinFineWords words15K2 words15K3)) (joinFineWords (joinFineWords words15K4 words15K5) (joinFineWords words15K6 words15K7))) (joinFineWords (joinFineWords (joinFineWords words15K8 words15K9) (joinFineWords words15K10 words15K11)) (joinFineWords (joinFineWords words15K12 words15K13) (joinFineWords words15K14 words15K15)))) (joinFineWords (joinFineWords (joinFineWords (joinFineWords words15K16 words15K17) (joinFineWords words15K18 words15K19)) (joinFineWords (joinFineWords words15K20 words15K21) (joinFineWords words15K22 words15K23))) (joinFineWords (joinFineWords (joinFineWords words15K24 words15K25) (joinFineWords words15K26 words15K27)) (joinFineWords (joinFineWords words15K28 words15K29) (joinFineWords words15K30 words15K31)))))

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP.SharedBand

namespace SourceFineAtomPages56Details
end SourceFineAtomPages56Details
open SourceFineAtomPages56Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages56Details.edges0 := savedNatural (fineEdgePacket micro1048576 6 7613920)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages56Details.flags0 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 7613920)) edges0.val (fineLast 6 7613920))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages56Details.band0 := storeFineBlock 6 7613920 edges0 flags0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages56Details.words9K0 := storedFineWords 9 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages56Details.words15K0 := storedFineWords 15 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages56Details.edges1 := savedNatural (fineEdgePacket micro1048576 6 7630304)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages56Details.flags1 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 7630304)) edges1.val (fineLast 6 7630304))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages56Details.band1 := storeFineBlock 6 7630304 edges1 flags1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages56Details.words9K1 := storedFineWords 9 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages56Details.words15K1 := storedFineWords 15 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages56Details.edges2 := savedNatural (fineEdgePacket micro1048576 6 7646688)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages56Details.flags2 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 7646688)) edges2.val (fineLast 6 7646688))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages56Details.band2 := storeFineBlock 6 7646688 edges2 flags2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages56Details.words9K2 := storedFineWords 9 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages56Details.words15K2 := storedFineWords 15 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages56Details.edges3 := savedNatural (fineEdgePacket micro1048576 6 7663072)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages56Details.flags3 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 7663072)) edges3.val (fineLast 6 7663072))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages56Details.band3 := storeFineBlock 6 7663072 edges3 flags3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages56Details.words9K3 := storedFineWords 9 band3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages56Details.words15K3 := storedFineWords 15 band3

noncomputable def fineVerified9P56 : AtomPage9 56 := finePage9 56 (joinFineWords (joinFineWords words9K0 words9K1) (joinFineWords words9K2 words9K3))

noncomputable def fineVerified15P56 : GridPage atomGrid15 56 := finePage15 56 (joinFineWords (joinFineWords words15K0 words15K1) (joinFineWords words15K2 words15K3))

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP.SharedBand

namespace SourceFineAtomPages6Details
end SourceFineAtomPages6Details
open SourceFineAtomPages6Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages6Details.edges0 := savedNatural (fineEdgePacket micro1048576 6 4337120)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages6Details.flags0 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 4337120)) edges0.val (fineLast 6 4337120))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages6Details.band0 := storeFineBlock 6 4337120 edges0 flags0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages6Details.words9K0 := storedFineWords 9 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages6Details.words15K0 := storedFineWords 15 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages6Details.edges1 := savedNatural (fineEdgePacket micro1048576 6 4353504)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages6Details.flags1 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 4353504)) edges1.val (fineLast 6 4353504))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages6Details.band1 := storeFineBlock 6 4353504 edges1 flags1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages6Details.words9K1 := storedFineWords 9 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages6Details.words15K1 := storedFineWords 15 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages6Details.edges2 := savedNatural (fineEdgePacket micro1048576 6 4369888)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages6Details.flags2 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 4369888)) edges2.val (fineLast 6 4369888))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages6Details.band2 := storeFineBlock 6 4369888 edges2 flags2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages6Details.words9K2 := storedFineWords 9 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages6Details.words15K2 := storedFineWords 15 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages6Details.edges3 := savedNatural (fineEdgePacket micro1048576 6 4386272)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages6Details.flags3 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 4386272)) edges3.val (fineLast 6 4386272))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages6Details.band3 := storeFineBlock 6 4386272 edges3 flags3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages6Details.words9K3 := storedFineWords 9 band3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages6Details.words15K3 := storedFineWords 15 band3

noncomputable def fineVerified9P6 : AtomPage9 6 := finePage9 6 (joinFineWords (joinFineWords words9K0 words9K1) (joinFineWords words9K2 words9K3))

noncomputable def fineVerified15P6 : GridPage atomGrid15 6 := finePage15 6 (joinFineWords (joinFineWords words15K0 words15K1) (joinFineWords words15K2 words15K3))

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP.SharedBand

namespace SourceFineAtomPages73Details
end SourceFineAtomPages73Details
open SourceFineAtomPages73Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages73Details.edges0 := savedNatural (fineEdgePacket micro1048576 6 8728032)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages73Details.flags0 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 8728032)) edges0.val (fineLast 6 8728032))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages73Details.band0 := storeFineBlock 6 8728032 edges0 flags0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages73Details.words9K0 := storedFineWords 9 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages73Details.words15K0 := storedFineWords 15 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages73Details.edges1 := savedNatural (fineEdgePacket micro1048576 6 8744416)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages73Details.flags1 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 8744416)) edges1.val (fineLast 6 8744416))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages73Details.band1 := storeFineBlock 6 8744416 edges1 flags1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages73Details.words9K1 := storedFineWords 9 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages73Details.words15K1 := storedFineWords 15 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages73Details.edges2 := savedNatural (fineEdgePacket micro1048576 6 8760800)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages73Details.flags2 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 8760800)) edges2.val (fineLast 6 8760800))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages73Details.band2 := storeFineBlock 6 8760800 edges2 flags2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages73Details.words9K2 := storedFineWords 9 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages73Details.words15K2 := storedFineWords 15 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages73Details.edges3 := savedNatural (fineEdgePacket micro1048576 6 8777184)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages73Details.flags3 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 8777184)) edges3.val (fineLast 6 8777184))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages73Details.band3 := storeFineBlock 6 8777184 edges3 flags3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages73Details.words9K3 := storedFineWords 9 band3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages73Details.words15K3 := storedFineWords 15 band3

noncomputable def fineVerified9P73 : AtomPage9 73 := finePage9 73 (joinFineWords (joinFineWords words9K0 words9K1) (joinFineWords words9K2 words9K3))

noncomputable def fineVerified15P73 : GridPage atomGrid15 73 := finePage15 73 (joinFineWords (joinFineWords words15K0 words15K1) (joinFineWords words15K2 words15K3))

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP.SharedBand

namespace SourceFineAtomPages90Details
end SourceFineAtomPages90Details
open SourceFineAtomPages90Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages90Details.edges0 := savedNatural (fineEdgePacket micro1048576 6 9842144)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages90Details.flags0 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 9842144)) edges0.val (fineLast 6 9842144))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages90Details.band0 := storeFineBlock 6 9842144 edges0 flags0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages90Details.words9K0 := storedFineWords 9 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages90Details.words15K0 := storedFineWords 15 band0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages90Details.edges1 := savedNatural (fineEdgePacket micro1048576 6 9858528)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages90Details.flags1 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 9858528)) edges1.val (fineLast 6 9858528))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages90Details.band1 := storeFineBlock 6 9858528 edges1 flags1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages90Details.words9K1 := storedFineWords 9 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages90Details.words15K1 := storedFineWords 15 band1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages90Details.edges2 := savedNatural (fineEdgePacket micro1048576 6 9874912)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages90Details.flags2 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 9874912)) edges2.val (fineLast 6 9874912))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages90Details.band2 := storeFineBlock 6 9874912 edges2 flags2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages90Details.words9K2 := storedFineWords 9 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages90Details.words15K2 := storedFineWords 15 band2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages90Details.edges3 := savedNatural (fineEdgePacket micro1048576 6 9891296)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages90Details.flags3 :=
  savedNatural (flagWord (8+6) (fineWidth (fineLast 6 9891296)) edges3.val (fineLast 6 9891296))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages90Details.band3 := storeFineBlock 6 9891296 edges3 flags3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages90Details.words9K3 := storedFineWords 9 band3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineAtomPages90Details.words15K3 := storedFineWords 15 band3

noncomputable def fineVerified9P90 : AtomPage9 90 := finePage9 90 (joinFineWords (joinFineWords words9K0 words9K1) (joinFineWords words9K2 words9K3))

noncomputable def fineVerified15P90 : GridPage atomGrid15 90 := finePage15 90 (joinFineWords (joinFineWords words15K0 words15K1) (joinFineWords words15K2 words15K3))

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP.RegionSpec

private def leftWindow {R : ℕ+} (s : RegionSpec R) (p : Fin 4) (part : Fin 3)
    {start n k : ℕ} (g : s.geometry p part start n) (h : k ≤ n) :
    s.geometry p part start k := by
  let w := g.window 0 k (by simpa using h)
  exact ⟨w.lower, w.stop, w.root, by simpa only [Nat.zero_add] using w.lower_eq,
    by simpa only [Nat.zero_add] using w.stop_eq, by simpa only [Nat.zero_add] using w.root_eq,
    by simpa only [Nat.zero_add] using w.lowerFit, by simpa only [Nat.zero_add] using w.stopFit⟩

private def rightWindow {R : ℕ+} (s : RegionSpec R) (p : Fin 4) (part : Fin 3)
    {start n k : ℕ} (g : s.geometry p part start n) (h : k+k ≤ n) :
    s.geometry p part (start+k) k := by
  let w := g.window k k h
  exact ⟨w.lower, w.stop, w.root, by simpa only [Nat.add_assoc] using w.lower_eq,
    by simpa only [Nat.add_assoc] using w.stop_eq, by simpa only [Nat.add_assoc] using w.root_eq,
    by simpa only [Nat.add_assoc] using w.lowerFit, by simpa only [Nat.add_assoc] using w.stopFit⟩

def evaluateWindow {R : ℕ+} (s : RegionSpec R) (p : Fin 4) (part : Fin 3) (u : Bool) :
    (d start : ℕ) → s.geometry p part start (2^d) →
      TargetPiece s.width (s.cell p part u) start (2^d)
  | 0, start, g => s.oneCell p part u start g
  | d+1, start, g =>
    match s.tryVector p part u start (d+1) g with
    | some v => v
    | none => by
      have width : 2^d+2^d = 2^(d+1) := by rw [pow_succ, Nat.mul_two]
      let left := s.evaluateWindow p part u d start
        (leftWindow s p part (k:=2^d) g ((Nat.le_add_right _ _).trans width.le))
      let right := s.evaluateWindow p part u d (start+2^d) (rightWindow s p part g width.le)
      let result := left.join right
      exact ⟨result.data, by simpa only [← width] using result.correct⟩

def evaluateLocal {R : ℕ+} (s : RegionSpec R) (p : Fin 4) (part : Fin 3) (u : Bool)
    (g : s.fullGeometry p part) (d start : ℕ) (room : start+2^d ≤ s.layout.length p part+1) :
    TargetPiece s.width (s.cell p part u) start (2^d) :=
  s.evaluateWindow p part u d start (g.window start (2^d) room)

end Goldbach.SmallCompositeAP.RegionSpec
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP PrimePowerAP.Rank

namespace SourceWheelRank49Details
end SourceWheelRank49Details
open SourceWheelRank49Details

private abbrev SourceWheelRank49Details.smallPrimes : List ℕ := [2, 3, 5, 11, 13]

set_option maxRecDepth 20000 in
private noncomputable def SourceWheelRank49Details.table : {t : ℕ // t = prefixTable 14 4290 smallPrimes} := by
  refine ⟨?data,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 20000 in
noncomputable def wheelStage49 : CountStage 49 2129751844690470 := by
  let s0 := periodicStage 49 4290 2539 table.val smallPrimes table.property
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)
  let s1 := s0.sift 17 26 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  let s2 := s1.sift 19 31 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  let s3 := s2.sift 23 32 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  let s4 := s3.sift 29 22 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  let s5 := s4.sift 31 19 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  let s6 := s5.sift 37 4 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  let s7 := s6.sift 41 6 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  exact s7

end Goldbach.SmallCompositeAP
end
