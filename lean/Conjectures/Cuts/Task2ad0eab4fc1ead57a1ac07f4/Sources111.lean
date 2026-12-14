import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Cyclic
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.NodeBoxes
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Q9CalcA
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Seventh
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources100
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources101
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources102
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources103
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources104
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources105
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources106
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources107
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources108
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources109
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources11
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources110
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources112
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources113
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources114
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources115
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources117
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources119
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources12
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources121
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources123
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources13
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources15
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources16
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources17
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources21
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources22
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources42

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic33

def evaluateWord : ℕ → ℕ
  | 0 => 0x83060c183060c183060c183060c183060c1
  | 1 => 0x83060bf7f05fbf7f060bf7efe0bf7f060c1
  | 2 => 0x7f05fc17f05fbf82fe0bf8305fc17f05fc1
  | 3 => 0x7f05fbf83060c17efe0c17efdfbf8305fc1
  | 4 => 0x82f64d492960bd4b52a257b052c9a925ec1
  | 5 => 0x82fa24588e20be71162b87d05c448b11f41
  | 6 => 0x82fe0c082fe0bf7f0203f7f05fc18105fc1
  | 7 => 0x830203f81020c080fdfc081060407f02041
  | 8 => 0x83060bc83060c182f1e4183060c179060c1
  | 9 => 0x830a23189220c290c58c885064446312141
  | 10 => 0x830e498936e0c3b660c5b8706dc931261c1
  | 11 => 0x82f64ac6e95fc3b752a5b86fd2b75925ec1
  | 12 => 0x82fa23b78e1fc291162c884fdc3c7711f41
  | 13 => 0x82fe0c07efdfc1830204182fdfbf8105fc1
  | 14 => 0x83020418101fc080fdfc080fe0408302041
  | 15 => 0x83060c47f05fbf7ef1e3f7efe0bf89060c1
  | 16 => 0x830a24f7921fbe70c58b87cfe43c9f12141
  | 17 => 0x830e4e86f6dfbd4a60c257afedb7d1261c1
  | 18 => 0x7f0db986f6dfbdb7a0c2587052c9d125ec1
  | 19 => 0x7f09e317921fbe913d8b88505c449f11f41
  | 20 => 0x7f05fbc7f05fbf8311e3f8305fc18905fc1
  | 21 => 0x7f0203f8101fc08105fc081060408302041
  | 22 => 0x7efdfc07efdfc17f020417f060c181060c1
  | 23 => 0x7ef9e4578e1fc270ee2c87d064447712141
  | 24 => 0x7ef5bd46e95fc34ab2a5b7b06dc959261c1
  | 25 => 0x7f0dbe8936e0c34ba0c5b7afd2b73125ec1
  | 26 => 0x7f09e4f89220c2713d8c87cfdc3c6311f41
  | 27 => 0x7f05fc483060c17f11e417efdfbf7905fc1
  | 28 => 0x7f0204181020c08105fc080fe0407f02041
  | 29 => 0x7efdfc082fe0bf830203f82fe0bf81060c1
  | 30 => 0x7ef9e3b88e20be90ee2b884fe43c8b12141
  | 31 => 0x7ef5bac92960bdb6b2a2586fedb7a9261c1
  | _ => 0

def evaluate (i j : ℕ) : ℤ :=
  (PrimePowerAP.Packing.lane 7 j (evaluateWord i) : ℤ) - 64

def recoverWord : ℕ → ℕ
  | 0 => 0x7fb031f8ed06fefd201bfd818fc76837f7e900e01bf46ffb41f8c0c7fb00dfa37fda0fc6063fd92124248490
  | 1 => 0x816e6b06c144cb1c9f9c0b7358360a2658e4fce06b8eb36fb0f9c667eb035c759b7d87ce333f56e0dc248490
  | 2 => 0x808f2b0e02cb18f2a024047958701658c795012023cab180b30e3ca809011e558c059871e540492124248490
  | 3 => 0x7f70f19ed1855b0f1fdc0578930d7455378901602bc4aa6ba261bc480afee1e2ada30cf61e3fb920dc1b8490
  | 4 => 0x7f90d8f27d44e90d9fe4047958701658c795011fe4364e9f50f24367f9011e558c059871e54046e1241b8490
  | 5 => 0x7e31e19ec00aa6e2207bf18f0cf60055371103df8c7855b00261b8881efc63c2ad80130dc440f6e0dc248490
  | 6 => 0x806fd207930903031febfd818fc76837f7e900dfec0c9024c207bf480700dfa37fda0fc6063fd6e1241b8490
  | 7 => 0x816e6b06c144cb1c9f9bf58cc7cdf659b71d035f9c724cb05306b9a817035c759b7d87ce333f56e1241b8490
  | 8 => 0x81ee2261c0055b1e1f8bf18f0cf60055371103e07b88aa70019ec787e2fc63c2ad80130dc440f920dc1b8490
  | 9 => 0x7f70f19ed1855b0f1fdbfb878cf68c2ad878fedfdc3c55b4619ec3c7f6fee1e2ada30cf61e3fb92124248490
  | 10 => 0x80af1261ae8aa6f1202c0578930d74553789015fdc3c55b4619ec3c7f6fee1e2ada30cf61e3fb6e0dc248490
  | 11 => 0x7e31e19ec00aa6e2207c0f71130e002ad8f0fc607b88aa70019ec787e2fc63c2ad80130dc440f6e1241b8490
  | 12 => 0x7eb198f9becb36e3a06c0b7358360a2658e4fcdf9c724cb05306b9a817035c759b7d87ce333f5920dc1b8490
  | 13 => 0x7fb031f8ed06fefd201c037e903c98481818ff5fec0c9024c207bf480700dfa37fda0fc6063fd920dc1b8490
  | 14 => 0x81ee2261c0055b1e1f8c0f71130e002ad8f0fc5f8c7855b00261b8881efc63c2ad80130dc440f92124248490
  | 15 => 0x808f2b0e02cb18f2a023fc86c793ea27486cff1fe4364e9f50f24367f9011e558c059871e5404920dc1b8490
  | 16 => 0x80af1261ae8aa6f1202bfb878cf68c2ad878fee02bc4aa6ba261bc480afee1e2ada30cf61e3fb6e1241b8490
  | 17 => 0x7f90d8f27d44e90d9fe3fc86c793ea27486cff2023cab180b30e3ca809011e558c059871e54046e0dc248490
  | 18 => 0x7eb198f9becb36e3a06bf58cc7cdf659b71d03606b8eb36fb0f9c667eb035c759b7d87ce333f592124248490
  | 19 => 0x806fd207930903031fec037e903c98481818ff601bf46ffb41f8c0c7fb00dfa37fda0fc6063fd6e0dc248490
  | _ => 0

def recover (i j : ℕ) : ℤ :=
  (PrimePowerAP.Packing.lane 11 j (recoverWord i) : ℤ) - 1024

def expression (c i j : ℕ) : ℤ :=
  ∑ t ∈ Finset.range 32, recover c t * (evaluate t i * evaluate t j)

def coefficient (c i j : ℕ) : ℤ :=
  if j = residueMap33.difference c i then 2880 else 0

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic33
end

section
namespace Goldbach.SmallCompositeAP

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def edgeGroup1048576P0S0G0 : TargetPiece 96 (edgeSequence bandLayout1048576 0 0) 0 16384 :=
  (compactConsecutiveSlice bandLayout1048576 0 0 0 16384 12 3 (by decide) (by decide) (fun
    | 0 => savedPage _ _ _ fourValue1048576D12J1621
    | 1 => savedPage _ _ _ fourValue1048576D12J1622
    | 2 => savedPage _ _ _ fourValue1048576D12J1623
    | 3 => savedPage _ _ _ fourValue1048576D12J1624
    | 4 => savedPage _ _ _ fourValue1048576D12J1625
    | a+5 => ⟨_,rfl⟩)).withValue (by
    refine ⟨?v,?eq⟩
    case eq => conv => rhs; whnf)

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def edgeGroup1048576P1S0G12 : TargetPiece 96 (edgeSequence bandLayout1048576 1 0) 196608 16384 :=
  (compactConsecutiveSlice bandLayout1048576 1 0 196608 16384 12 3 (by decide) (by decide) (fun
    | 0 => savedPage _ _ _ fourValue1048576D12J1669
    | 1 => savedPage _ _ _ fourValue1048576D12J1670
    | 2 => savedPage _ _ _ fourValue1048576D12J1671
    | 3 => savedPage _ _ _ fourValue1048576D12J1672
    | 4 => savedPage _ _ _ fourValue1048576D12J1673
    | a+5 => ⟨_,rfl⟩)).withValue (by
    refine ⟨?v,?eq⟩
    case eq => conv => rhs; whnf)

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def edgeGroup1048576P1S2G11 : TargetPiece 96 (edgeSequence bandLayout1048576 1 2) 180224 16384 :=
  (compactConsecutiveSlice bandLayout1048576 1 2 180224 16384 12 3 (by decide) (by decide) (fun
    | 0 => savedPage _ _ _ fourValue1048576D12J1729
    | 1 => savedPage _ _ _ fourValue1048576D12J1730
    | 2 => savedPage _ _ _ fourValue1048576D12J1731
    | 3 => savedPage _ _ _ fourValue1048576D12J1732
    | 4 => savedPage _ _ _ fourValue1048576D12J1733
    | a+5 => ⟨_,rfl⟩)).withValue (by
    refine ⟨?v,?eq⟩
    case eq => conv => rhs; whnf)

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def edgeGroup1048576P1S2G19 : TargetPiece 96 (edgeSequence bandLayout1048576 1 2) 311296 16384 :=
  (compactConsecutiveSlice bandLayout1048576 1 2 311296 16384 12 3 (by decide) (by decide) (fun
    | 0 => savedPage _ _ _ fourValue1048576D12J1761
    | 1 => savedPage _ _ _ fourValue1048576D12J1762
    | 2 => savedPage _ _ _ fourValue1048576D12J1763
    | 3 => savedPage _ _ _ fourValue1048576D12J1764
    | 4 => savedPage _ _ _ fourValue1048576D12J1765
    | a+5 => ⟨_,rfl⟩)).withValue (by
    refine ⟨?v,?eq⟩
    case eq => conv => rhs; whnf)

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def edgeGroup1048576P2S2G16 : TargetPiece 96 (edgeSequence bandLayout1048576 2 2) 262144 16384 :=
  (compactConsecutiveSlice bandLayout1048576 2 2 262144 16384 12 3 (by decide) (by decide) (fun
    | 0 => savedPage _ _ _ fourValue1048576D12J1749
    | 1 => savedPage _ _ _ fourValue1048576D12J1750
    | 2 => savedPage _ _ _ fourValue1048576D12J1751
    | 3 => savedPage _ _ _ fourValue1048576D12J1752
    | 4 => savedPage _ _ _ fourValue1048576D12J1753
    | a+5 => ⟨_,rfl⟩)).withValue (by
    refine ⟨?v,?eq⟩
    case eq => conv => rhs; whnf)

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceFineClass15C0P96D4Details
end SourceFineClass15C0P96D4Details
open SourceFineClass15C0P96D4Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineClass15C0P96D4Details.bundle : FineResidueColumn 15 (SortedRows.grid15.group.residue 0) 96 4 :=
  ((((fineColumn15 (a:=(SortedRows.grid15.group.residue 0)) fineVerified15P96 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 0)) fineVerified15P97 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 0)) fineVerified15P98 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 0)) fineVerified15P99 (by decide +kernel)))).join (((fineColumn15 (a:=(SortedRows.grid15.group.residue 0)) fineVerified15P100 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 0)) fineVerified15P101 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 0)) fineVerified15P102 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 0)) fineVerified15P103 (by decide +kernel))))).join ((((fineColumn15 (a:=(SortedRows.grid15.group.residue 0)) fineVerified15P104 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 0)) fineVerified15P105 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 0)) fineVerified15P106 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 0)) fineVerified15P107 (by decide +kernel)))).join (((fineColumn15 (a:=(SortedRows.grid15.group.residue 0)) fineVerified15P108 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 0)) fineVerified15P109 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 0)) fineVerified15P110 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 0)) fineVerified15P111 (by decide +kernel)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fineClass15C0P96D4 : FineResidueColumn 15 (SortedRows.grid15.group.residue 0) 96 4 := by
  apply bundle.memo
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceFineClass15C1P32D4Details
end SourceFineClass15C1P32D4Details
open SourceFineClass15C1P32D4Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineClass15C1P32D4Details.bundle : FineResidueColumn 15 (SortedRows.grid15.group.residue 1) 32 4 :=
  ((((fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P32 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P33 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P34 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P35 (by decide +kernel)))).join (((fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P36 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P37 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P38 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P39 (by decide +kernel))))).join ((((fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P40 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P41 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P42 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P43 (by decide +kernel)))).join (((fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P44 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P45 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P46 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 1)) fineVerified15P47 (by decide +kernel)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fineClass15C1P32D4 : FineResidueColumn 15 (SortedRows.grid15.group.residue 1) 32 4 := by
  apply bundle.memo
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceFineClass15C2P176D4Details
end SourceFineClass15C2P176D4Details
open SourceFineClass15C2P176D4Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineClass15C2P176D4Details.bundle : FineResidueColumn 15 (SortedRows.grid15.group.residue 2) 176 4 :=
  ((((fineColumn15 (a:=(SortedRows.grid15.group.residue 2)) fineVerified15P176 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 2)) fineVerified15P177 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 2)) fineVerified15P178 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 2)) fineVerified15P179 (by decide +kernel)))).join (((fineColumn15 (a:=(SortedRows.grid15.group.residue 2)) fineVerified15P180 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 2)) fineVerified15P181 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 2)) fineVerified15P182 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 2)) fineVerified15P183 (by decide +kernel))))).join ((((fineColumn15 (a:=(SortedRows.grid15.group.residue 2)) fineVerified15P184 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 2)) fineVerified15P185 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 2)) fineVerified15P186 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 2)) fineVerified15P187 (by decide +kernel)))).join (((fineColumn15 (a:=(SortedRows.grid15.group.residue 2)) fineVerified15P188 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 2)) fineVerified15P189 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 2)) fineVerified15P190 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 2)) fineVerified15P191 (by decide +kernel)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fineClass15C2P176D4 : FineResidueColumn 15 (SortedRows.grid15.group.residue 2) 176 4 := by
  apply bundle.memo
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceFineClass15C3P256D4Details
end SourceFineClass15C3P256D4Details
open SourceFineClass15C3P256D4Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineClass15C3P256D4Details.bundle : FineResidueColumn 15 (SortedRows.grid15.group.residue 3) 256 4 :=
  ((((fineColumn15 (a:=(SortedRows.grid15.group.residue 3)) fineVerified15P256 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 3)) fineVerified15P257 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 3)) fineVerified15P258 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 3)) fineVerified15P259 (by decide +kernel)))).join (((fineColumn15 (a:=(SortedRows.grid15.group.residue 3)) fineVerified15P260 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 3)) fineVerified15P261 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 3)) fineVerified15P262 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 3)) fineVerified15P263 (by decide +kernel))))).join ((((fineColumn15 (a:=(SortedRows.grid15.group.residue 3)) fineVerified15P264 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 3)) fineVerified15P265 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 3)) fineVerified15P266 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 3)) fineVerified15P267 (by decide +kernel)))).join (((fineColumn15 (a:=(SortedRows.grid15.group.residue 3)) fineVerified15P268 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 3)) fineVerified15P269 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 3)) fineVerified15P270 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 3)) fineVerified15P271 (by decide +kernel)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fineClass15C3P256D4 : FineResidueColumn 15 (SortedRows.grid15.group.residue 3) 256 4 := by
  apply bundle.memo
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceFineClass15C5P208D4Details
end SourceFineClass15C5P208D4Details
open SourceFineClass15C5P208D4Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineClass15C5P208D4Details.bundle : FineResidueColumn 15 (SortedRows.grid15.group.residue 5) 208 4 :=
  ((((fineColumn15 (a:=(SortedRows.grid15.group.residue 5)) fineVerified15P208 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 5)) fineVerified15P209 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 5)) fineVerified15P210 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 5)) fineVerified15P211 (by decide +kernel)))).join (((fineColumn15 (a:=(SortedRows.grid15.group.residue 5)) fineVerified15P212 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 5)) fineVerified15P213 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 5)) fineVerified15P214 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 5)) fineVerified15P215 (by decide +kernel))))).join ((((fineColumn15 (a:=(SortedRows.grid15.group.residue 5)) fineVerified15P216 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 5)) fineVerified15P217 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 5)) fineVerified15P218 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 5)) fineVerified15P219 (by decide +kernel)))).join (((fineColumn15 (a:=(SortedRows.grid15.group.residue 5)) fineVerified15P220 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 5)) fineVerified15P221 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 5)) fineVerified15P222 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 5)) fineVerified15P223 (by decide +kernel)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fineClass15C5P208D4 : FineResidueColumn 15 (SortedRows.grid15.group.residue 5) 208 4 := by
  apply bundle.memo
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceFineClass15C7P48D4Details
end SourceFineClass15C7P48D4Details
open SourceFineClass15C7P48D4Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceFineClass15C7P48D4Details.bundle : FineResidueColumn 15 (SortedRows.grid15.group.residue 7) 48 4 :=
  ((((fineColumn15 (a:=(SortedRows.grid15.group.residue 7)) fineVerified15P48 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 7)) fineVerified15P49 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 7)) fineVerified15P50 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 7)) fineVerified15P51 (by decide +kernel)))).join (((fineColumn15 (a:=(SortedRows.grid15.group.residue 7)) fineVerified15P52 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 7)) fineVerified15P53 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 7)) fineVerified15P54 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 7)) fineVerified15P55 (by decide +kernel))))).join ((((fineColumn15 (a:=(SortedRows.grid15.group.residue 7)) fineVerified15P56 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 7)) fineVerified15P57 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 7)) fineVerified15P58 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 7)) fineVerified15P59 (by decide +kernel)))).join (((fineColumn15 (a:=(SortedRows.grid15.group.residue 7)) fineVerified15P60 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 7)) fineVerified15P61 (by decide +kernel))).join ((fineColumn15 (a:=(SortedRows.grid15.group.residue 7)) fineVerified15P62 (by decide +kernel)).join (fineColumn15 (a:=(SortedRows.grid15.group.residue 7)) fineVerified15P63 (by decide +kernel)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def fineClass15C7P48D4 : FineResidueColumn 15 (SortedRows.grid15.group.residue 7) 48 4 := by
  apply bundle.memo
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceInlineEdges1048576P3S0Details
end SourceInlineEdges1048576P3S0Details
open SourceInlineEdges1048576P3S0Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceInlineEdges1048576P3S0Details.allEdgesInPart : TargetPiece 96 (edgeSequence bandLayout1048576 3 0) 0 262132 :=
  ((((edgeGroup1048576P3S0G0).join (edgeGroup1048576P3S0G1)).join ((edgeGroup1048576P3S0G2).join (edgeGroup1048576P3S0G3))).join (((edgeGroup1048576P3S0G4).join (edgeGroup1048576P3S0G5)).join ((edgeGroup1048576P3S0G6).join (edgeGroup1048576P3S0G7)))).join ((((edgeGroup1048576P3S0G8).join (edgeGroup1048576P3S0G9)).join ((edgeGroup1048576P3S0G10).join (edgeGroup1048576P3S0G11))).join (((edgeGroup1048576P3S0G12).join (edgeGroup1048576P3S0G13)).join ((edgeGroup1048576P3S0G14).join (edgeGroup1048576P3S0G15))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def inlineEdges1048576P3S0 : {v : ℕ // v=phaseEdges bandLayout1048576 3 0} := by
  refine ⟨?number,?agreement⟩
  case agreement =>
    refine Eq.trans ?_ (phaseEdgesOfPieces bandLayout1048576 phaseRoom1048576 3 0 allEdgesInPart)
    conv => rhs; whnf

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T0 : AtomSource grid33 6 0 :=
  storeProjection grid33 CommonBands.hb0k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 0 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T64 : AtomSource grid33 6 64 :=
  storeProjection grid33 CommonBands.hb128k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 64 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T128 : AtomSource grid33 6 128 :=
  storeProjection grid33 CommonBands.hb256k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 128 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T192 : AtomSource grid33 6 192 :=
  storeProjection grid33 CommonBands.hb384k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 192 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T256 : AtomSource grid33 6 256 :=
  storeProjection grid33 CommonBands.hb512k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 256 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T320 : AtomSource grid33 6 320 :=
  storeProjection grid33 CommonBands.hb640k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 320 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T384 : AtomSource grid33 6 384 :=
  storeProjection grid33 CommonBands.hb768k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 384 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T448 : AtomSource grid33 6 448 :=
  storeProjection grid33 CommonBands.hb896k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 448 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T16032 : AtomSource grid33 5 16032 :=
  storeProjection grid33 CommonBands.hb32064k6 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16032 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T16064 : AtomSource grid33 5 16064 :=
  storeProjection grid33 CommonBands.hb32128k6 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16064 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T16096 : AtomSource grid33 5 16096 :=
  storeProjection grid33 CommonBands.hb32192k6 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16096 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T16128 : AtomSource grid33 5 16128 :=
  storeProjection grid33 CommonBands.hb32256k6 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16128 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T16160 : AtomSource grid33 5 16160 :=
  storeProjection grid33 CommonBands.hb32320k6 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16160 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T16192 : AtomSource grid33 5 16192 :=
  storeProjection grid33 CommonBands.hb32384k6 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16192 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T16224 : AtomSource grid33 5 16224 :=
  storeProjection grid33 CommonBands.hb32448k6 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16224 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T16256 : AtomSource grid33 5 16256 :=
  storeProjection grid33 CommonBands.hb32512k6 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16256 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T4096 : AtomSource grid33 6 4096 :=
  storeProjection grid33 CommonBands.hb8192k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 4096 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T4160 : AtomSource grid33 6 4160 :=
  storeProjection grid33 CommonBands.hb8320k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 4160 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T4224 : AtomSource grid33 6 4224 :=
  storeProjection grid33 CommonBands.hb8448k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 4224 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T4288 : AtomSource grid33 6 4288 :=
  storeProjection grid33 CommonBands.hb8576k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 4288 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T4352 : AtomSource grid33 6 4352 :=
  storeProjection grid33 CommonBands.hb8704k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 4352 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T4416 : AtomSource grid33 6 4416 :=
  storeProjection grid33 CommonBands.hb8832k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 4416 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T4480 : AtomSource grid33 6 4480 :=
  storeProjection grid33 CommonBands.hb8960k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 4480 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published33T4544 : AtomSource grid33 6 4544 :=
  storeProjection grid33 CommonBands.hb9088k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 4544 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T5632 : AtomSource grid51 6 5632 :=
  storeProjection grid51 CommonBands.hb11264k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 5632 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T5696 : AtomSource grid51 6 5696 :=
  storeProjection grid51 CommonBands.hb11392k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 5696 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T5760 : AtomSource grid51 6 5760 :=
  storeProjection grid51 CommonBands.hb11520k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 5760 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T5824 : AtomSource grid51 6 5824 :=
  storeProjection grid51 CommonBands.hb11648k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 5824 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T5888 : AtomSource grid51 6 5888 :=
  storeProjection grid51 CommonBands.hb11776k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 5888 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T5952 : AtomSource grid51 6 5952 :=
  storeProjection grid51 CommonBands.hb11904k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 5952 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T6016 : AtomSource grid51 6 6016 :=
  storeProjection grid51 CommonBands.hb12032k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 6016 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T6080 : AtomSource grid51 6 6080 :=
  storeProjection grid51 CommonBands.hb12160k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 6080 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T2048 : AtomSource grid51 6 2048 :=
  storeProjection grid51 CommonBands.hb4096k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 2048 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T2112 : AtomSource grid51 6 2112 :=
  storeProjection grid51 CommonBands.hb4224k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 2112 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T2176 : AtomSource grid51 6 2176 :=
  storeProjection grid51 CommonBands.hb4352k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 2176 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T2240 : AtomSource grid51 6 2240 :=
  storeProjection grid51 CommonBands.hb4480k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 2240 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T2304 : AtomSource grid51 6 2304 :=
  storeProjection grid51 CommonBands.hb4608k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 2304 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T2368 : AtomSource grid51 6 2368 :=
  storeProjection grid51 CommonBands.hb4736k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 2368 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T2432 : AtomSource grid51 6 2432 :=
  storeProjection grid51 CommonBands.hb4864k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 2432 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published51T2496 : AtomSource grid51 6 2496 :=
  storeProjection grid51 CommonBands.hb4992k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 2496 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP

noncomputable def referenceScalar9 : (m : Fin 7) → ScalarLayers.Scalar 9 (m.val+1)
  | ⟨0,_⟩ => Q9Family.s1
  | ⟨1,_⟩ => Q9Family.s2
  | ⟨2,_⟩ => Q9Family.s3
  | ⟨3,_⟩ => Q9Family.s4
  | ⟨4,_⟩ => Q9Family.s5
  | ⟨5,_⟩ => Q9Family.s6
  | ⟨6,_⟩ => Q9Family.s7
  | ⟨i+7,h⟩ => False.elim (by omega)

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

noncomputable def savedRow9_1 : RefinedRow9 1 := fineFirstRow9

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def basis8Certificate : PLift (∀ i j : Fin 20, expression 8 i.val j.val = coefficient 8 i.val j.val) :=
  ⟨by
  decide +kernel⟩

theorem basis8 : ∀ i j : Fin 20, expression 8 i.val j.val = coefficient 8 i.val j.val := basis8Certificate.down

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic33
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceInlineEdges1048576P0S0Details
end SourceInlineEdges1048576P0S0Details
open SourceInlineEdges1048576P0S0Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceInlineEdges1048576P0S0Details.allEdgesInPart : TargetPiece 96 (edgeSequence bandLayout1048576 0 0) 0 262132 :=
  ((((edgeGroup1048576P0S0G0).join (edgeGroup1048576P0S0G1)).join ((edgeGroup1048576P0S0G2).join (edgeGroup1048576P0S0G3))).join (((edgeGroup1048576P0S0G4).join (edgeGroup1048576P0S0G5)).join ((edgeGroup1048576P0S0G6).join (edgeGroup1048576P0S0G7)))).join ((((edgeGroup1048576P0S0G8).join (edgeGroup1048576P0S0G9)).join ((edgeGroup1048576P0S0G10).join (edgeGroup1048576P0S0G11))).join (((edgeGroup1048576P0S0G12).join (edgeGroup1048576P0S0G13)).join ((edgeGroup1048576P0S0G14).join (edgeGroup1048576P0S0G15))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def inlineEdges1048576P0S0 : {v : ℕ // v=phaseEdges bandLayout1048576 0 0} := by
  refine ⟨?number,?agreement⟩
  case agreement =>
    refine Eq.trans ?_ (phaseEdgesOfPieces bandLayout1048576 phaseRoom1048576 0 0 allEdgesInPart)
    conv => rhs; whnf

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceInlineEdges1048576P1S0Details
end SourceInlineEdges1048576P1S0Details
open SourceInlineEdges1048576P1S0Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceInlineEdges1048576P1S0Details.allEdgesInPart : TargetPiece 96 (edgeSequence bandLayout1048576 1 0) 0 262132 :=
  ((((edgeGroup1048576P1S0G0).join (edgeGroup1048576P1S0G1)).join ((edgeGroup1048576P1S0G2).join (edgeGroup1048576P1S0G3))).join (((edgeGroup1048576P1S0G4).join (edgeGroup1048576P1S0G5)).join ((edgeGroup1048576P1S0G6).join (edgeGroup1048576P1S0G7)))).join ((((edgeGroup1048576P1S0G8).join (edgeGroup1048576P1S0G9)).join ((edgeGroup1048576P1S0G10).join (edgeGroup1048576P1S0G11))).join (((edgeGroup1048576P1S0G12).join (edgeGroup1048576P1S0G13)).join ((edgeGroup1048576P1S0G14).join (edgeGroup1048576P1S0G15))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def inlineEdges1048576P1S0 : {v : ℕ // v=phaseEdges bandLayout1048576 1 0} := by
  refine ⟨?number,?agreement⟩
  case agreement =>
    refine Eq.trans ?_ (phaseEdgesOfPieces bandLayout1048576 phaseRoom1048576 1 0 allEdgesInPart)
    conv => rhs; whnf

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceInlineEdges1048576P2S2Details
end SourceInlineEdges1048576P2S2Details
open SourceInlineEdges1048576P2S2Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceInlineEdges1048576P2S2Details.allEdgesInPart : TargetPiece 96 (edgeSequence bandLayout1048576 2 2) 0 341465 :=
  ((((edgeGroup1048576P2S2G0).join (edgeGroup1048576P2S2G1)).join ((edgeGroup1048576P2S2G2).join ((edgeGroup1048576P2S2G3).join (edgeGroup1048576P2S2G4)))).join (((edgeGroup1048576P2S2G5).join (edgeGroup1048576P2S2G6)).join ((edgeGroup1048576P2S2G7).join ((edgeGroup1048576P2S2G8).join (edgeGroup1048576P2S2G9))))).join ((((edgeGroup1048576P2S2G10).join (edgeGroup1048576P2S2G11)).join ((edgeGroup1048576P2S2G12).join ((edgeGroup1048576P2S2G13).join (edgeGroup1048576P2S2G14)))).join (((edgeGroup1048576P2S2G15).join ((edgeGroup1048576P2S2G16).join (edgeGroup1048576P2S2G17))).join ((edgeGroup1048576P2S2G18).join ((edgeGroup1048576P2S2G19).join (edgeGroup1048576P2S2G20)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def inlineEdges1048576P2S2 : {v : ℕ // v=phaseEdges bandLayout1048576 2 2} := by
  refine ⟨?number,?agreement⟩
  case agreement =>
    refine Eq.trans ?_ (phaseEdgesOfPieces bandLayout1048576 phaseRoom1048576 2 2 allEdgesInPart)
    conv => rhs; whnf

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceGeometryTable1048576P3S0Details
end SourceGeometryTable1048576P3S0Details
open SourceGeometryTable1048576P3S0Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceGeometryTable1048576P3S0Details.original : GeometryColumns 262132 (fun i => phaseLower bandLayout1048576 3 0 (0+i)) (fun i => phaseStop bandLayout1048576 3 0 (0+i)) :=
  phaseGeometry _ phaseRoom1048576 3 0 0 262132 (by decide) inlineEdges1048576P3S0.property (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceGeometryTable1048576P3S0Details.numlower : {v : ℕ // v=original.lower} := by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceGeometryTable1048576P3S0Details.numstop : {v : ℕ // v=original.stop} := by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceGeometryTable1048576P3S0Details.numroot : {v : ℕ // v=original.root} := by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

noncomputable def geo1048576_3_0 : GeometryColumns 262132 (phaseLower bandLayout1048576 3 0) (phaseStop bandLayout1048576 3 0) := RegionSpec.atZero (original.memo numlower numstop numroot)

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceGeometryTable1048576P0S0Details
end SourceGeometryTable1048576P0S0Details
open SourceGeometryTable1048576P0S0Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceGeometryTable1048576P0S0Details.original : GeometryColumns 262132 (fun i => phaseLower bandLayout1048576 0 0 (0+i)) (fun i => phaseStop bandLayout1048576 0 0 (0+i)) :=
  phaseGeometry _ phaseRoom1048576 0 0 0 262132 (by decide) inlineEdges1048576P0S0.property (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceGeometryTable1048576P0S0Details.numlower : {v : ℕ // v=original.lower} := by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceGeometryTable1048576P0S0Details.numstop : {v : ℕ // v=original.stop} := by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceGeometryTable1048576P0S0Details.numroot : {v : ℕ // v=original.root} := by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

noncomputable def geo1048576_0_0 : GeometryColumns 262132 (phaseLower bandLayout1048576 0 0) (phaseStop bandLayout1048576 0 0) := RegionSpec.atZero (original.memo numlower numstop numroot)

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceGeometryTable1048576P1S0Details
end SourceGeometryTable1048576P1S0Details
open SourceGeometryTable1048576P1S0Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceGeometryTable1048576P1S0Details.original : GeometryColumns 262132 (fun i => phaseLower bandLayout1048576 1 0 (0+i)) (fun i => phaseStop bandLayout1048576 1 0 (0+i)) :=
  phaseGeometry _ phaseRoom1048576 1 0 0 262132 (by decide) inlineEdges1048576P1S0.property (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceGeometryTable1048576P1S0Details.numlower : {v : ℕ // v=original.lower} := by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceGeometryTable1048576P1S0Details.numstop : {v : ℕ // v=original.stop} := by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourceGeometryTable1048576P1S0Details.numroot : {v : ℕ // v=original.root} := by
  refine ⟨?v,?eq⟩
  case eq => conv => rhs; whnf

noncomputable def geo1048576_1_0 : GeometryColumns 262132 (phaseLower bandLayout1048576 1 0) (phaseStop bandLayout1048576 1 0) := RegionSpec.atZero (original.memo numlower numstop numroot)

end Goldbach.SmallCompositeAP
end
