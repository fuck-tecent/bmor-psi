import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Cyclic
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Hadamard
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.HistogramTools
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.NodeBoxes
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Rank
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Seventh
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.SlabData
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources1
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources101
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources104
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources121
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources36
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources42

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic39

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def basis2Certificate : PLift (∀ i j : Fin 24, expression 2 i.val j.val = coefficient 2 i.val j.val) :=
  ⟨by
  decide +kernel⟩

theorem basis2 : ∀ i j : Fin 24, expression 2 i.val j.val = coefficient 2 i.val j.val := basis2Certificate.down

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic39
end

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic39

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def basis21Certificate : PLift (∀ i j : Fin 24, expression 21 i.val j.val = coefficient 21 i.val j.val) :=
  ⟨by
  decide +kernel⟩

theorem basis21 : ∀ i j : Fin 24, expression 21 i.val j.val = coefficient 21 i.val j.val := basis21Certificate.down

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic39
end

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic39

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def basis4Certificate : PLift (∀ i j : Fin 24, expression 4 i.val j.val = coefficient 4 i.val j.val) :=
  ⟨by
  decide +kernel⟩

theorem basis4 : ∀ i j : Fin 24, expression 4 i.val j.val = coefficient 4 i.val j.val := basis4Certificate.down

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic39
end

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic39

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def basis7Certificate : PLift (∀ i j : Fin 24, expression 7 i.val j.val = coefficient 7 i.val j.val) :=
  ⟨by
  decide +kernel⟩

theorem basis7 : ∀ i j : Fin 24, expression 7 i.val j.val = coefficient 7 i.val j.val := basis7Certificate.down

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic39
end

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic39

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def basis9Certificate : PLift (∀ i j : Fin 24, expression 9 i.val j.val = coefficient 9 i.val j.val) :=
  ⟨by
  decide +kernel⟩

theorem basis9 : ∀ i j : Fin 24, expression 9 i.val j.val = coefficient 9 i.val j.val := basis9Certificate.down

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic39
end

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic27

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def basis13Certificate : PLift (∀ i j : Fin 18, expression 13 i.val j.val = coefficient 13 i.val j.val) :=
  ⟨by
  decide +kernel⟩

theorem basis13 : ∀ i j : Fin 18, expression 13 i.val j.val = coefficient 13 i.val j.val := basis13Certificate.down

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic27
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T512 : AtomSource grid39 6 512 :=
  storeProjection grid39 CommonBands.hb1024k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 512 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T576 : AtomSource grid39 6 576 :=
  storeProjection grid39 CommonBands.hb1152k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 576 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T640 : AtomSource grid39 6 640 :=
  storeProjection grid39 CommonBands.hb1280k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 640 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T704 : AtomSource grid39 6 704 :=
  storeProjection grid39 CommonBands.hb1408k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 704 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T768 : AtomSource grid39 6 768 :=
  storeProjection grid39 CommonBands.hb1536k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 768 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T832 : AtomSource grid39 6 832 :=
  storeProjection grid39 CommonBands.hb1664k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 832 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T896 : AtomSource grid39 6 896 :=
  storeProjection grid39 CommonBands.hb1792k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 896 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T960 : AtomSource grid39 6 960 :=
  storeProjection grid39 CommonBands.hb1920k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 960 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T5120 : AtomSource grid39 6 5120 :=
  storeProjection grid39 CommonBands.hb10240k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 5120 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T5184 : AtomSource grid39 6 5184 :=
  storeProjection grid39 CommonBands.hb10368k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 5184 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T5248 : AtomSource grid39 6 5248 :=
  storeProjection grid39 CommonBands.hb10496k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 5248 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T5312 : AtomSource grid39 6 5312 :=
  storeProjection grid39 CommonBands.hb10624k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 5312 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T5376 : AtomSource grid39 6 5376 :=
  storeProjection grid39 CommonBands.hb10752k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 5376 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T5440 : AtomSource grid39 6 5440 :=
  storeProjection grid39 CommonBands.hb10880k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 5440 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T5504 : AtomSource grid39 6 5504 :=
  storeProjection grid39 CommonBands.hb11008k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 5504 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T5568 : AtomSource grid39 6 5568 :=
  storeProjection grid39 CommonBands.hb11136k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 5568 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T6656 : AtomSource grid39 6 6656 :=
  storeProjection grid39 CommonBands.hb13312k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 6656 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T6720 : AtomSource grid39 6 6720 :=
  storeProjection grid39 CommonBands.hb13440k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 6720 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T6784 : AtomSource grid39 6 6784 :=
  storeProjection grid39 CommonBands.hb13568k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 6784 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T6848 : AtomSource grid39 6 6848 :=
  storeProjection grid39 CommonBands.hb13696k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 6848 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T6912 : AtomSource grid39 6 6912 :=
  storeProjection grid39 CommonBands.hb13824k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 6912 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T6976 : AtomSource grid39 6 6976 :=
  storeProjection grid39 CommonBands.hb13952k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 6976 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T7040 : AtomSource grid39 6 7040 :=
  storeProjection grid39 CommonBands.hb14080k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 7040 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T7104 : AtomSource grid39 6 7104 :=
  storeProjection grid39 CommonBands.hb14208k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 7104 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T7168 : AtomSource grid39 6 7168 :=
  storeProjection grid39 CommonBands.hb14336k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 7168 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T7232 : AtomSource grid39 6 7232 :=
  storeProjection grid39 CommonBands.hb14464k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 7232 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T7296 : AtomSource grid39 6 7296 :=
  storeProjection grid39 CommonBands.hb14592k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 7296 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T7360 : AtomSource grid39 6 7360 :=
  storeProjection grid39 CommonBands.hb14720k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 7360 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T7424 : AtomSource grid39 6 7424 :=
  storeProjection grid39 CommonBands.hb14848k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 7424 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T7488 : AtomSource grid39 6 7488 :=
  storeProjection grid39 CommonBands.hb14976k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 7488 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T7552 : AtomSource grid39 6 7552 :=
  storeProjection grid39 CommonBands.hb15104k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 7552 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T7616 : AtomSource grid39 6 7616 :=
  storeProjection grid39 CommonBands.hb15232k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 7616 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T7680 : AtomSource grid39 6 7680 :=
  storeProjection grid39 CommonBands.hb15360k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 7680 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T7744 : AtomSource grid39 6 7744 :=
  storeProjection grid39 CommonBands.hb15488k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 7744 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T7808 : AtomSource grid39 6 7808 :=
  storeProjection grid39 CommonBands.hb15616k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 7808 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T7872 : AtomSource grid39 6 7872 :=
  storeProjection grid39 CommonBands.hb15744k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 7872 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T7936 : AtomSource grid39 6 7936 :=
  storeProjection grid39 CommonBands.hb15872k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 7936 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T8000 : AtomSource grid39 6 8000 :=
  storeProjection grid39 CommonBands.hb16000k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 8000 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T8064 : AtomSource grid39 6 8064 :=
  storeProjection grid39 CommonBands.hb16128k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 8064 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T8128 : AtomSource grid39 6 8128 :=
  storeProjection grid39 CommonBands.hb16256k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 8128 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T9216 : AtomSource grid39 6 9216 :=
  storeProjection grid39 CommonBands.hb18432k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 9216 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T9280 : AtomSource grid39 6 9280 :=
  storeProjection grid39 CommonBands.hb18560k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 9280 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T9344 : AtomSource grid39 6 9344 :=
  storeProjection grid39 CommonBands.hb18688k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 9344 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T9408 : AtomSource grid39 6 9408 :=
  storeProjection grid39 CommonBands.hb18816k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 9408 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T9472 : AtomSource grid39 6 9472 :=
  storeProjection grid39 CommonBands.hb18944k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 9472 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T9536 : AtomSource grid39 6 9536 :=
  storeProjection grid39 CommonBands.hb19072k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 9536 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T9600 : AtomSource grid39 6 9600 :=
  storeProjection grid39 CommonBands.hb19200k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 9600 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T9664 : AtomSource grid39 6 9664 :=
  storeProjection grid39 CommonBands.hb19328k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 9664 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T10240 : AtomSource grid39 6 10240 :=
  storeProjection grid39 CommonBands.hb20480k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 10240 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T10304 : AtomSource grid39 6 10304 :=
  storeProjection grid39 CommonBands.hb20608k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 10304 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T10368 : AtomSource grid39 6 10368 :=
  storeProjection grid39 CommonBands.hb20736k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 10368 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T10432 : AtomSource grid39 6 10432 :=
  storeProjection grid39 CommonBands.hb20864k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 10432 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T10496 : AtomSource grid39 6 10496 :=
  storeProjection grid39 CommonBands.hb20992k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 10496 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T10560 : AtomSource grid39 6 10560 :=
  storeProjection grid39 CommonBands.hb21120k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 10560 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T10624 : AtomSource grid39 6 10624 :=
  storeProjection grid39 CommonBands.hb21248k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 10624 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T10688 : AtomSource grid39 6 10688 :=
  storeProjection grid39 CommonBands.hb21376k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 10688 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T13312 : AtomSource grid39 6 13312 :=
  storeProjection grid39 CommonBands.hb26624k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 13312 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T13376 : AtomSource grid39 6 13376 :=
  storeProjection grid39 CommonBands.hb26752k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 13376 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T13440 : AtomSource grid39 6 13440 :=
  storeProjection grid39 CommonBands.hb26880k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 13440 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T13504 : AtomSource grid39 6 13504 :=
  storeProjection grid39 CommonBands.hb27008k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 13504 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T13568 : AtomSource grid39 6 13568 :=
  storeProjection grid39 CommonBands.hb27136k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 13568 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T13632 : AtomSource grid39 6 13632 :=
  storeProjection grid39 CommonBands.hb27264k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 13632 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T13696 : AtomSource grid39 6 13696 :=
  storeProjection grid39 CommonBands.hb27392k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 13696 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T13760 : AtomSource grid39 6 13760 :=
  storeProjection grid39 CommonBands.hb27520k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 13760 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T14848 : AtomSource grid39 6 14848 :=
  storeProjection grid39 CommonBands.hb29696k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 14848 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T14912 : AtomSource grid39 6 14912 :=
  storeProjection grid39 CommonBands.hb29824k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 14912 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T14976 : AtomSource grid39 6 14976 :=
  storeProjection grid39 CommonBands.hb29952k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 14976 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T15040 : AtomSource grid39 6 15040 :=
  storeProjection grid39 CommonBands.hb30080k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 15040 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T15104 : AtomSource grid39 6 15104 :=
  storeProjection grid39 CommonBands.hb30208k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 15104 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T15168 : AtomSource grid39 6 15168 :=
  storeProjection grid39 CommonBands.hb30336k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 15168 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T15232 : AtomSource grid39 6 15232 :=
  storeProjection grid39 CommonBands.hb30464k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 15232 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T15296 : AtomSource grid39 6 15296 :=
  storeProjection grid39 CommonBands.hb30592k7 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 15296 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T16592 : AtomSource grid39 4 16592 :=
  storeProjection grid39 CommonBands.hb33184k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16592 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T16608 : AtomSource grid39 4 16608 :=
  storeProjection grid39 CommonBands.hb33216k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16608 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T16624 : AtomSource grid39 4 16624 :=
  storeProjection grid39 CommonBands.hb33248k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16624 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T16640 : AtomSource grid39 4 16640 :=
  storeProjection grid39 CommonBands.hb33280k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16640 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T16656 : AtomSource grid39 4 16656 :=
  storeProjection grid39 CommonBands.hb33312k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16656 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T16672 : AtomSource grid39 4 16672 :=
  storeProjection grid39 CommonBands.hb33344k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16672 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T16688 : AtomSource grid39 4 16688 :=
  storeProjection grid39 CommonBands.hb33376k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16688 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T16704 : AtomSource grid39 4 16704 :=
  storeProjection grid39 CommonBands.hb33408k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16704 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T16848 : AtomSource grid39 4 16848 :=
  storeProjection grid39 CommonBands.hb33696k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16848 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T16864 : AtomSource grid39 4 16864 :=
  storeProjection grid39 CommonBands.hb33728k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16864 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T16880 : AtomSource grid39 4 16880 :=
  storeProjection grid39 CommonBands.hb33760k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16880 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T16896 : AtomSource grid39 4 16896 :=
  storeProjection grid39 CommonBands.hb33792k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16896 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T16912 : AtomSource grid39 4 16912 :=
  storeProjection grid39 CommonBands.hb33824k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16912 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T16928 : AtomSource grid39 4 16928 :=
  storeProjection grid39 CommonBands.hb33856k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16928 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T16944 : AtomSource grid39 4 16944 :=
  storeProjection grid39 CommonBands.hb33888k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16944 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T16960 : AtomSource grid39 4 16960 :=
  storeProjection grid39 CommonBands.hb33920k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16960 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T16976 : AtomSource grid39 4 16976 :=
  storeProjection grid39 CommonBands.hb33952k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16976 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T16992 : AtomSource grid39 4 16992 :=
  storeProjection grid39 CommonBands.hb33984k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 16992 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T17008 : AtomSource grid39 4 17008 :=
  storeProjection grid39 CommonBands.hb34016k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17008 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T17024 : AtomSource grid39 4 17024 :=
  storeProjection grid39 CommonBands.hb34048k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17024 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T17040 : AtomSource grid39 4 17040 :=
  storeProjection grid39 CommonBands.hb34080k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17040 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T17056 : AtomSource grid39 4 17056 :=
  storeProjection grid39 CommonBands.hb34112k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17056 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T17072 : AtomSource grid39 4 17072 :=
  storeProjection grid39 CommonBands.hb34144k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17072 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T17088 : AtomSource grid39 4 17088 :=
  storeProjection grid39 CommonBands.hb34176k5 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17088 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T17296 : AtomSource grid39 3 17296 :=
  storeProjection grid39 CommonBands.hb34592k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17296 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T17304 : AtomSource grid39 3 17304 :=
  storeProjection grid39 CommonBands.hb34608k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17304 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T17312 : AtomSource grid39 3 17312 :=
  storeProjection grid39 CommonBands.hb34624k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17312 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T17320 : AtomSource grid39 3 17320 :=
  storeProjection grid39 CommonBands.hb34640k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17320 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T17328 : AtomSource grid39 3 17328 :=
  storeProjection grid39 CommonBands.hb34656k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17328 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T17336 : AtomSource grid39 3 17336 :=
  storeProjection grid39 CommonBands.hb34672k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17336 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T17344 : AtomSource grid39 3 17344 :=
  storeProjection grid39 CommonBands.hb34688k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17344 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published39T17352 : AtomSource grid39 3 17352 :=
  storeProjection grid39 CommonBands.hb34704k4 (fun i => e_group (p:=9) (q:=25) (r:=2) (by decide) (by decide) (by decide) 17352 i)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP

noncomputable def regionGeometry39P0S0 : regionSpec39.fullGeometry 0 0 :=
  RegionSpec.atZero columns262144P0S0T0N65528

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

noncomputable def regionGeometry39P1S2 : regionSpec39.fullGeometry 1 2 :=
  geo262144_1_2

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

noncomputable def regionGeometry39P2S0 : regionSpec39.fullGeometry 2 0 :=
  geo262144_2_0

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

noncomputable def regionGeometry39P3S2 : regionSpec39.fullGeometry 3 2 :=
  geo262144_3_2

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic39

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def plan : GroupProduct residueMap39 where
  points := 36
  denominator := 8640
  positive := by decide
  evaluate := evaluate
  recover := recover
  basis c := by
    change Fin 24 at c
    fin_cases c
    · exact basis0
    · exact basis1
    · exact basis2
    · exact basis3
    · exact basis4
    · exact basis5
    · exact basis6
    · exact basis7
    · exact basis8
    · exact basis9
    · exact basis10
    · exact basis11
    · exact basis12
    · exact basis13
    · exact basis14
    · exact basis15
    · exact basis16
    · exact basis17
    · exact basis18
    · exact basis19
    · exact basis20
    · exact basis21
    · exact basis22
    · exact basis23

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic39
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

noncomputable def columnSegment39T0D9 : AtomSource grid39 9 0 :=
  (sourceJoin (sourceJoin (sourceJoin published39T0 published39T64) (sourceJoin published39T128 published39T192)) (sourceJoin (sourceJoin published39T256 published39T320) (sourceJoin published39T384 published39T448)))

noncomputable def columnSegment39T512D9 : AtomSource grid39 9 512 :=
  (sourceJoin (sourceJoin (sourceJoin published39T512 published39T576) (sourceJoin published39T640 published39T704)) (sourceJoin (sourceJoin published39T768 published39T832) (sourceJoin published39T896 published39T960)))

noncomputable def columnSegment39T0D10 : AtomSource grid39 10 0 :=
  (sourceJoin columnSegment39T0D9 columnSegment39T512D9)

noncomputable def columnSegment39T1024D9 : AtomSource grid39 9 1024 :=
  (sourceJoin (sourceJoin (sourceJoin published39T1024 published39T1088) (sourceJoin published39T1152 published39T1216)) (sourceJoin (sourceJoin published39T1280 published39T1344) (sourceJoin published39T1408 published39T1472)))

noncomputable def columnSegment39T1536D9 : AtomSource grid39 9 1536 :=
  (sourceJoin (sourceJoin (sourceJoin published39T1536 published39T1600) (sourceJoin published39T1664 published39T1728)) (sourceJoin (sourceJoin published39T1792 published39T1856) (sourceJoin published39T1920 published39T1984)))

noncomputable def columnSegment39T1024D10 : AtomSource grid39 10 1024 :=
  (sourceJoin columnSegment39T1024D9 columnSegment39T1536D9)

noncomputable def columnSegment39T0D11 : AtomSource grid39 11 0 :=
  (sourceJoin columnSegment39T0D10 columnSegment39T1024D10)

noncomputable def columnSegment39T2048D9 : AtomSource grid39 9 2048 :=
  (sourceJoin (sourceJoin (sourceJoin published39T2048 published39T2112) (sourceJoin published39T2176 published39T2240)) (sourceJoin (sourceJoin published39T2304 published39T2368) (sourceJoin published39T2432 published39T2496)))

noncomputable def columnSegment39T2560D9 : AtomSource grid39 9 2560 :=
  (sourceJoin (sourceJoin (sourceJoin published39T2560 published39T2624) (sourceJoin published39T2688 published39T2752)) (sourceJoin (sourceJoin published39T2816 published39T2880) (sourceJoin published39T2944 published39T3008)))

noncomputable def columnSegment39T2048D10 : AtomSource grid39 10 2048 :=
  (sourceJoin columnSegment39T2048D9 columnSegment39T2560D9)

noncomputable def columnSegment39T3072D9 : AtomSource grid39 9 3072 :=
  (sourceJoin (sourceJoin (sourceJoin published39T3072 published39T3136) (sourceJoin published39T3200 published39T3264)) (sourceJoin (sourceJoin published39T3328 published39T3392) (sourceJoin published39T3456 published39T3520)))

noncomputable def columnSegment39T3584D9 : AtomSource grid39 9 3584 :=
  (sourceJoin (sourceJoin (sourceJoin published39T3584 published39T3648) (sourceJoin published39T3712 published39T3776)) (sourceJoin (sourceJoin published39T3840 published39T3904) (sourceJoin published39T3968 published39T4032)))

noncomputable def columnSegment39T3072D10 : AtomSource grid39 10 3072 :=
  (sourceJoin columnSegment39T3072D9 columnSegment39T3584D9)

noncomputable def columnSegment39T2048D11 : AtomSource grid39 11 2048 :=
  (sourceJoin columnSegment39T2048D10 columnSegment39T3072D10)

noncomputable def columnSegment39T0D12 : AtomSource grid39 12 0 :=
  (sourceJoin columnSegment39T0D11 columnSegment39T2048D11)

noncomputable def columnSegment39T4096D9 : AtomSource grid39 9 4096 :=
  (sourceJoin (sourceJoin (sourceJoin published39T4096 published39T4160) (sourceJoin published39T4224 published39T4288)) (sourceJoin (sourceJoin published39T4352 published39T4416) (sourceJoin published39T4480 published39T4544)))

noncomputable def columnSegment39T4608D9 : AtomSource grid39 9 4608 :=
  (sourceJoin (sourceJoin (sourceJoin published39T4608 published39T4672) (sourceJoin published39T4736 published39T4800)) (sourceJoin (sourceJoin published39T4864 published39T4928) (sourceJoin published39T4992 published39T5056)))

noncomputable def columnSegment39T4096D10 : AtomSource grid39 10 4096 :=
  (sourceJoin columnSegment39T4096D9 columnSegment39T4608D9)

noncomputable def columnSegment39T5120D9 : AtomSource grid39 9 5120 :=
  (sourceJoin (sourceJoin (sourceJoin published39T5120 published39T5184) (sourceJoin published39T5248 published39T5312)) (sourceJoin (sourceJoin published39T5376 published39T5440) (sourceJoin published39T5504 published39T5568)))

noncomputable def columnSegment39T5632D9 : AtomSource grid39 9 5632 :=
  (sourceJoin (sourceJoin (sourceJoin published39T5632 published39T5696) (sourceJoin published39T5760 published39T5824)) (sourceJoin (sourceJoin published39T5888 published39T5952) (sourceJoin published39T6016 published39T6080)))

noncomputable def columnSegment39T5120D10 : AtomSource grid39 10 5120 :=
  (sourceJoin columnSegment39T5120D9 columnSegment39T5632D9)

noncomputable def columnSegment39T4096D11 : AtomSource grid39 11 4096 :=
  (sourceJoin columnSegment39T4096D10 columnSegment39T5120D10)

noncomputable def columnSegment39T6144D9 : AtomSource grid39 9 6144 :=
  (sourceJoin (sourceJoin (sourceJoin published39T6144 published39T6208) (sourceJoin published39T6272 published39T6336)) (sourceJoin (sourceJoin published39T6400 published39T6464) (sourceJoin published39T6528 published39T6592)))

noncomputable def columnSegment39T6656D9 : AtomSource grid39 9 6656 :=
  (sourceJoin (sourceJoin (sourceJoin published39T6656 published39T6720) (sourceJoin published39T6784 published39T6848)) (sourceJoin (sourceJoin published39T6912 published39T6976) (sourceJoin published39T7040 published39T7104)))

noncomputable def columnSegment39T6144D10 : AtomSource grid39 10 6144 :=
  (sourceJoin columnSegment39T6144D9 columnSegment39T6656D9)

noncomputable def columnSegment39T7168D9 : AtomSource grid39 9 7168 :=
  (sourceJoin (sourceJoin (sourceJoin published39T7168 published39T7232) (sourceJoin published39T7296 published39T7360)) (sourceJoin (sourceJoin published39T7424 published39T7488) (sourceJoin published39T7552 published39T7616)))

noncomputable def columnSegment39T7680D9 : AtomSource grid39 9 7680 :=
  (sourceJoin (sourceJoin (sourceJoin published39T7680 published39T7744) (sourceJoin published39T7808 published39T7872)) (sourceJoin (sourceJoin published39T7936 published39T8000) (sourceJoin published39T8064 published39T8128)))

noncomputable def columnSegment39T7168D10 : AtomSource grid39 10 7168 :=
  (sourceJoin columnSegment39T7168D9 columnSegment39T7680D9)

noncomputable def columnSegment39T6144D11 : AtomSource grid39 11 6144 :=
  (sourceJoin columnSegment39T6144D10 columnSegment39T7168D10)

noncomputable def columnSegment39T4096D12 : AtomSource grid39 12 4096 :=
  (sourceJoin columnSegment39T4096D11 columnSegment39T6144D11)

noncomputable def columnSegment39T0D13 : AtomSource grid39 13 0 :=
  (sourceJoin columnSegment39T0D12 columnSegment39T4096D12)

noncomputable def columnSegment39T8192D9 : AtomSource grid39 9 8192 :=
  (sourceJoin (sourceJoin (sourceJoin published39T8192 published39T8256) (sourceJoin published39T8320 published39T8384)) (sourceJoin (sourceJoin published39T8448 published39T8512) (sourceJoin published39T8576 published39T8640)))

noncomputable def columnSegment39T8704D9 : AtomSource grid39 9 8704 :=
  (sourceJoin (sourceJoin (sourceJoin published39T8704 published39T8768) (sourceJoin published39T8832 published39T8896)) (sourceJoin (sourceJoin published39T8960 published39T9024) (sourceJoin published39T9088 published39T9152)))

noncomputable def columnSegment39T8192D10 : AtomSource grid39 10 8192 :=
  (sourceJoin columnSegment39T8192D9 columnSegment39T8704D9)

noncomputable def columnSegment39T9216D9 : AtomSource grid39 9 9216 :=
  (sourceJoin (sourceJoin (sourceJoin published39T9216 published39T9280) (sourceJoin published39T9344 published39T9408)) (sourceJoin (sourceJoin published39T9472 published39T9536) (sourceJoin published39T9600 published39T9664)))

noncomputable def columnSegment39T9728D9 : AtomSource grid39 9 9728 :=
  (sourceJoin (sourceJoin (sourceJoin published39T9728 published39T9792) (sourceJoin published39T9856 published39T9920)) (sourceJoin (sourceJoin published39T9984 published39T10048) (sourceJoin published39T10112 published39T10176)))

noncomputable def columnSegment39T9216D10 : AtomSource grid39 10 9216 :=
  (sourceJoin columnSegment39T9216D9 columnSegment39T9728D9)

noncomputable def columnSegment39T8192D11 : AtomSource grid39 11 8192 :=
  (sourceJoin columnSegment39T8192D10 columnSegment39T9216D10)

noncomputable def columnSegment39T10240D9 : AtomSource grid39 9 10240 :=
  (sourceJoin (sourceJoin (sourceJoin published39T10240 published39T10304) (sourceJoin published39T10368 published39T10432)) (sourceJoin (sourceJoin published39T10496 published39T10560) (sourceJoin published39T10624 published39T10688)))

noncomputable def columnSegment39T10752D9 : AtomSource grid39 9 10752 :=
  (sourceJoin (sourceJoin (sourceJoin published39T10752 published39T10816) (sourceJoin published39T10880 published39T10944)) (sourceJoin (sourceJoin published39T11008 published39T11072) (sourceJoin published39T11136 published39T11200)))

noncomputable def columnSegment39T10240D10 : AtomSource grid39 10 10240 :=
  (sourceJoin columnSegment39T10240D9 columnSegment39T10752D9)

noncomputable def columnSegment39T11264D9 : AtomSource grid39 9 11264 :=
  (sourceJoin (sourceJoin (sourceJoin published39T11264 published39T11328) (sourceJoin published39T11392 published39T11456)) (sourceJoin (sourceJoin published39T11520 published39T11584) (sourceJoin published39T11648 published39T11712)))

noncomputable def columnSegment39T11776D9 : AtomSource grid39 9 11776 :=
  (sourceJoin (sourceJoin (sourceJoin published39T11776 published39T11840) (sourceJoin published39T11904 published39T11968)) (sourceJoin (sourceJoin published39T12032 published39T12096) (sourceJoin published39T12160 published39T12224)))

noncomputable def columnSegment39T11264D10 : AtomSource grid39 10 11264 :=
  (sourceJoin columnSegment39T11264D9 columnSegment39T11776D9)

noncomputable def columnSegment39T10240D11 : AtomSource grid39 11 10240 :=
  (sourceJoin columnSegment39T10240D10 columnSegment39T11264D10)

noncomputable def columnSegment39T8192D12 : AtomSource grid39 12 8192 :=
  (sourceJoin columnSegment39T8192D11 columnSegment39T10240D11)

noncomputable def columnSegment39T12288D9 : AtomSource grid39 9 12288 :=
  (sourceJoin (sourceJoin (sourceJoin published39T12288 published39T12352) (sourceJoin published39T12416 published39T12480)) (sourceJoin (sourceJoin published39T12544 published39T12608) (sourceJoin published39T12672 published39T12736)))

noncomputable def columnSegment39T12800D9 : AtomSource grid39 9 12800 :=
  (sourceJoin (sourceJoin (sourceJoin published39T12800 published39T12864) (sourceJoin published39T12928 published39T12992)) (sourceJoin (sourceJoin published39T13056 published39T13120) (sourceJoin published39T13184 published39T13248)))

noncomputable def columnSegment39T12288D10 : AtomSource grid39 10 12288 :=
  (sourceJoin columnSegment39T12288D9 columnSegment39T12800D9)

noncomputable def columnSegment39T13312D9 : AtomSource grid39 9 13312 :=
  (sourceJoin (sourceJoin (sourceJoin published39T13312 published39T13376) (sourceJoin published39T13440 published39T13504)) (sourceJoin (sourceJoin published39T13568 published39T13632) (sourceJoin published39T13696 published39T13760)))

noncomputable def columnSegment39T13824D9 : AtomSource grid39 9 13824 :=
  (sourceJoin (sourceJoin (sourceJoin published39T13824 published39T13888) (sourceJoin published39T13952 published39T14016)) (sourceJoin (sourceJoin published39T14080 published39T14144) (sourceJoin published39T14208 published39T14272)))

noncomputable def columnSegment39T13312D10 : AtomSource grid39 10 13312 :=
  (sourceJoin columnSegment39T13312D9 columnSegment39T13824D9)

noncomputable def columnSegment39T12288D11 : AtomSource grid39 11 12288 :=
  (sourceJoin columnSegment39T12288D10 columnSegment39T13312D10)

noncomputable def columnSegment39T14336D9 : AtomSource grid39 9 14336 :=
  (sourceJoin (sourceJoin (sourceJoin published39T14336 published39T14400) (sourceJoin published39T14464 published39T14528)) (sourceJoin (sourceJoin published39T14592 published39T14656) (sourceJoin published39T14720 published39T14784)))

noncomputable def columnSegment39T14848D9 : AtomSource grid39 9 14848 :=
  (sourceJoin (sourceJoin (sourceJoin published39T14848 published39T14912) (sourceJoin published39T14976 published39T15040)) (sourceJoin (sourceJoin published39T15104 published39T15168) (sourceJoin published39T15232 published39T15296)))

noncomputable def columnSegment39T14336D10 : AtomSource grid39 10 14336 :=
  (sourceJoin columnSegment39T14336D9 columnSegment39T14848D9)

noncomputable def columnSegment39T15360D9 : AtomSource grid39 9 15360 :=
  (sourceJoin (sourceJoin (sourceJoin published39T15360 published39T15424) (sourceJoin published39T15488 published39T15552)) (sourceJoin (sourceJoin published39T15616 (sourceJoin published39T15680 published39T15712)) (sourceJoin (sourceJoin published39T15744 published39T15776) (sourceJoin published39T15808 published39T15840))))

noncomputable def columnSegment39T15872D9 : AtomSource grid39 9 15872 :=
  (sourceJoin (sourceJoin (sourceJoin (sourceJoin published39T15872 published39T15904) (sourceJoin published39T15936 published39T15968)) (sourceJoin (sourceJoin published39T16000 published39T16032) (sourceJoin published39T16064 published39T16096))) (sourceJoin (sourceJoin (sourceJoin published39T16128 published39T16160) (sourceJoin published39T16192 published39T16224)) (sourceJoin (sourceJoin published39T16256 published39T16288) (sourceJoin published39T16320 published39T16352))))

noncomputable def columnSegment39T15360D10 : AtomSource grid39 10 15360 :=
  (sourceJoin columnSegment39T15360D9 columnSegment39T15872D9)

noncomputable def columnSegment39T14336D11 : AtomSource grid39 11 14336 :=
  (sourceJoin columnSegment39T14336D10 columnSegment39T15360D10)

noncomputable def columnSegment39T12288D12 : AtomSource grid39 12 12288 :=
  (sourceJoin columnSegment39T12288D11 columnSegment39T14336D11)

noncomputable def columnSegment39T8192D13 : AtomSource grid39 13 8192 :=
  (sourceJoin columnSegment39T8192D12 columnSegment39T12288D12)

noncomputable def columnSegment39T0D14 : AtomSource grid39 14 0 :=
  (sourceJoin columnSegment39T0D13 columnSegment39T8192D13)

noncomputable def columnSegment39T16384D9 : AtomSource grid39 9 16384 :=
  (sourceJoin (sourceJoin (sourceJoin (sourceJoin (sourceJoin published39T16384 published39T16400) (sourceJoin published39T16416 published39T16432)) (sourceJoin (sourceJoin published39T16448 published39T16464) (sourceJoin published39T16480 published39T16496))) (sourceJoin (sourceJoin (sourceJoin published39T16512 published39T16528) (sourceJoin published39T16544 published39T16560)) (sourceJoin (sourceJoin published39T16576 published39T16592) (sourceJoin published39T16608 published39T16624)))) (sourceJoin (sourceJoin (sourceJoin (sourceJoin published39T16640 published39T16656) (sourceJoin published39T16672 published39T16688)) (sourceJoin (sourceJoin published39T16704 published39T16720) (sourceJoin published39T16736 published39T16752))) (sourceJoin (sourceJoin (sourceJoin published39T16768 published39T16784) (sourceJoin published39T16800 published39T16816)) (sourceJoin (sourceJoin published39T16832 published39T16848) (sourceJoin published39T16864 published39T16880)))))

noncomputable def columnSegment39T16896D9 : AtomSource grid39 9 16896 :=
  (sourceJoin (sourceJoin (sourceJoin (sourceJoin (sourceJoin published39T16896 published39T16912) (sourceJoin published39T16928 published39T16944)) (sourceJoin (sourceJoin published39T16960 published39T16976) (sourceJoin published39T16992 published39T17008))) (sourceJoin (sourceJoin (sourceJoin published39T17024 published39T17040) (sourceJoin published39T17056 published39T17072)) (sourceJoin (sourceJoin published39T17088 (sourceJoin published39T17104 published39T17112)) (sourceJoin (sourceJoin published39T17120 published39T17128) (sourceJoin published39T17136 published39T17144))))) (sourceJoin (sourceJoin (sourceJoin (sourceJoin (sourceJoin published39T17152 published39T17160) (sourceJoin published39T17168 published39T17176)) (sourceJoin (sourceJoin published39T17184 published39T17192) (sourceJoin published39T17200 published39T17208))) (sourceJoin (sourceJoin (sourceJoin published39T17216 published39T17224) (sourceJoin published39T17232 published39T17240)) (sourceJoin (sourceJoin published39T17248 published39T17256) (sourceJoin published39T17264 published39T17272)))) (sourceJoin (sourceJoin (sourceJoin (sourceJoin published39T17280 published39T17288) (sourceJoin published39T17296 published39T17304)) (sourceJoin (sourceJoin published39T17312 published39T17320) (sourceJoin published39T17328 published39T17336))) (sourceJoin (sourceJoin (sourceJoin published39T17344 published39T17352) (sourceJoin published39T17360 (sourceJoin (sourceJoin published39T17368 (sourceEmpty grid39 (by decide))) (sourceEmpty grid39 (by decide))))) (sourceEmpty grid39 (by decide))))))

noncomputable def columnSegment39T16384D10 : AtomSource grid39 10 16384 :=
  (sourceJoin columnSegment39T16384D9 columnSegment39T16896D9)

noncomputable def columnSegment39T16384D11 : AtomSource grid39 11 16384 :=
  (sourceJoin columnSegment39T16384D10 (sourceEmpty grid39 (by decide)))

noncomputable def columnSegment39T16384D12 : AtomSource grid39 12 16384 :=
  (sourceJoin columnSegment39T16384D11 (sourceEmpty grid39 (by decide)))

noncomputable def columnSegment39T16384D13 : AtomSource grid39 13 16384 :=
  (sourceJoin columnSegment39T16384D12 (sourceEmpty grid39 (by decide)))

noncomputable def columnSegment39T16384D14 : AtomSource grid39 14 16384 :=
  (sourceJoin columnSegment39T16384D13 (sourceEmpty grid39 (by decide)))

noncomputable def columnSegment39T0D15 : AtomSource grid39 15 0 :=
  (sourceJoin columnSegment39T0D14 columnSegment39T16384D14)

noncomputable def publishedFirst39 : GridRow grid39 1 := initialFromSource grid39 columnSegment39T0D15 (by decide)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def assembleSegments39 {a : ℕ} (ha : a < 39)
    (part0 : {v : ℕ // v=columnSegment39T0D9.data a})
    (part1 : {v : ℕ // v=columnSegment39T512D9.data a})
    (part2 : {v : ℕ // v=columnSegment39T1024D9.data a})
    (part3 : {v : ℕ // v=columnSegment39T1536D9.data a})
    (part4 : {v : ℕ // v=columnSegment39T2048D9.data a})
    (part5 : {v : ℕ // v=columnSegment39T2560D9.data a})
    (part6 : {v : ℕ // v=columnSegment39T3072D9.data a})
    (part7 : {v : ℕ // v=columnSegment39T3584D9.data a})
    (part8 : {v : ℕ // v=columnSegment39T4096D9.data a})
    (part9 : {v : ℕ // v=columnSegment39T4608D9.data a})
    (part10 : {v : ℕ // v=columnSegment39T5120D9.data a})
    (part11 : {v : ℕ // v=columnSegment39T5632D9.data a})
    (part12 : {v : ℕ // v=columnSegment39T6144D9.data a})
    (part13 : {v : ℕ // v=columnSegment39T6656D9.data a})
    (part14 : {v : ℕ // v=columnSegment39T7168D9.data a})
    (part15 : {v : ℕ // v=columnSegment39T7680D9.data a})
    (part16 : {v : ℕ // v=columnSegment39T8192D9.data a})
    (part17 : {v : ℕ // v=columnSegment39T8704D9.data a})
    (part18 : {v : ℕ // v=columnSegment39T9216D9.data a})
    (part19 : {v : ℕ // v=columnSegment39T9728D9.data a})
    (part20 : {v : ℕ // v=columnSegment39T10240D9.data a})
    (part21 : {v : ℕ // v=columnSegment39T10752D9.data a})
    (part22 : {v : ℕ // v=columnSegment39T11264D9.data a})
    (part23 : {v : ℕ // v=columnSegment39T11776D9.data a})
    (part24 : {v : ℕ // v=columnSegment39T12288D9.data a})
    (part25 : {v : ℕ // v=columnSegment39T12800D9.data a})
    (part26 : {v : ℕ // v=columnSegment39T13312D9.data a})
    (part27 : {v : ℕ // v=columnSegment39T13824D9.data a})
    (part28 : {v : ℕ // v=columnSegment39T14336D9.data a})
    (part29 : {v : ℕ // v=columnSegment39T14848D9.data a})
    (part30 : {v : ℕ // v=columnSegment39T15360D9.data a})
    (part31 : {v : ℕ // v=columnSegment39T15872D9.data a})
    (part32 : {v : ℕ // v=columnSegment39T16384D9.data a})
    (part33 : {v : ℕ // v=columnSegment39T16896D9.data a}) : AtomColumn grid39 15 0 a :=
  (combineColumns (g:=grid39) (d:=14) (t:=0) (a:=a)
    (combineColumns (g:=grid39) (d:=13) (t:=0) (a:=a)
      (combineColumns (g:=grid39) (d:=12) (t:=0) (a:=a)
        (combineColumns (g:=grid39) (d:=11) (t:=0) (a:=a)
          (combineColumns (g:=grid39) (d:=10) (t:=0) (a:=a)
            (combineColumns (g:=grid39) (d:=9) (t:=0) (a:=a)
              (columnOfSource columnSegment39T0D9 ha part0)
              (columnOfSource columnSegment39T512D9 ha part1))
            (combineColumns (g:=grid39) (d:=9) (t:=1024) (a:=a)
              (columnOfSource columnSegment39T1024D9 ha part2)
              (columnOfSource columnSegment39T1536D9 ha part3)))
          (combineColumns (g:=grid39) (d:=10) (t:=2048) (a:=a)
            (combineColumns (g:=grid39) (d:=9) (t:=2048) (a:=a)
              (columnOfSource columnSegment39T2048D9 ha part4)
              (columnOfSource columnSegment39T2560D9 ha part5))
            (combineColumns (g:=grid39) (d:=9) (t:=3072) (a:=a)
              (columnOfSource columnSegment39T3072D9 ha part6)
              (columnOfSource columnSegment39T3584D9 ha part7))))
        (combineColumns (g:=grid39) (d:=11) (t:=4096) (a:=a)
          (combineColumns (g:=grid39) (d:=10) (t:=4096) (a:=a)
            (combineColumns (g:=grid39) (d:=9) (t:=4096) (a:=a)
              (columnOfSource columnSegment39T4096D9 ha part8)
              (columnOfSource columnSegment39T4608D9 ha part9))
            (combineColumns (g:=grid39) (d:=9) (t:=5120) (a:=a)
              (columnOfSource columnSegment39T5120D9 ha part10)
              (columnOfSource columnSegment39T5632D9 ha part11)))
          (combineColumns (g:=grid39) (d:=10) (t:=6144) (a:=a)
            (combineColumns (g:=grid39) (d:=9) (t:=6144) (a:=a)
              (columnOfSource columnSegment39T6144D9 ha part12)
              (columnOfSource columnSegment39T6656D9 ha part13))
            (combineColumns (g:=grid39) (d:=9) (t:=7168) (a:=a)
              (columnOfSource columnSegment39T7168D9 ha part14)
              (columnOfSource columnSegment39T7680D9 ha part15)))))
      (combineColumns (g:=grid39) (d:=12) (t:=8192) (a:=a)
        (combineColumns (g:=grid39) (d:=11) (t:=8192) (a:=a)
          (combineColumns (g:=grid39) (d:=10) (t:=8192) (a:=a)
            (combineColumns (g:=grid39) (d:=9) (t:=8192) (a:=a)
              (columnOfSource columnSegment39T8192D9 ha part16)
              (columnOfSource columnSegment39T8704D9 ha part17))
            (combineColumns (g:=grid39) (d:=9) (t:=9216) (a:=a)
              (columnOfSource columnSegment39T9216D9 ha part18)
              (columnOfSource columnSegment39T9728D9 ha part19)))
          (combineColumns (g:=grid39) (d:=10) (t:=10240) (a:=a)
            (combineColumns (g:=grid39) (d:=9) (t:=10240) (a:=a)
              (columnOfSource columnSegment39T10240D9 ha part20)
              (columnOfSource columnSegment39T10752D9 ha part21))
            (combineColumns (g:=grid39) (d:=9) (t:=11264) (a:=a)
              (columnOfSource columnSegment39T11264D9 ha part22)
              (columnOfSource columnSegment39T11776D9 ha part23))))
        (combineColumns (g:=grid39) (d:=11) (t:=12288) (a:=a)
          (combineColumns (g:=grid39) (d:=10) (t:=12288) (a:=a)
            (combineColumns (g:=grid39) (d:=9) (t:=12288) (a:=a)
              (columnOfSource columnSegment39T12288D9 ha part24)
              (columnOfSource columnSegment39T12800D9 ha part25))
            (combineColumns (g:=grid39) (d:=9) (t:=13312) (a:=a)
              (columnOfSource columnSegment39T13312D9 ha part26)
              (columnOfSource columnSegment39T13824D9 ha part27)))
          (combineColumns (g:=grid39) (d:=10) (t:=14336) (a:=a)
            (combineColumns (g:=grid39) (d:=9) (t:=14336) (a:=a)
              (columnOfSource columnSegment39T14336D9 ha part28)
              (columnOfSource columnSegment39T14848D9 ha part29))
            (combineColumns (g:=grid39) (d:=9) (t:=15360) (a:=a)
              (columnOfSource columnSegment39T15360D9 ha part30)
              (columnOfSource columnSegment39T15872D9 ha part31))))))
    (combineColumns (g:=grid39) (d:=13) (t:=16384) (a:=a)
      (combineColumns (g:=grid39) (d:=12) (t:=16384) (a:=a)
        (combineColumns (g:=grid39) (d:=11) (t:=16384) (a:=a)
          (combineColumns (g:=grid39) (d:=10) (t:=16384) (a:=a)
            (combineColumns (g:=grid39) (d:=9) (t:=16384) (a:=a)
              (columnOfSource columnSegment39T16384D9 ha part32)
              (columnOfSource columnSegment39T16896D9 ha part33))
            (emptyColumn (d:=10) (t:=17408) (a:=a) grid39 ha (by decide)))
          (emptyColumn (d:=11) (t:=18432) (a:=a) grid39 ha (by decide)))
        (emptyColumn (d:=12) (t:=20480) (a:=a) grid39 ha (by decide)))
      (emptyColumn (d:=13) (t:=24576) (a:=a) grid39 ha (by decide))))

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourcePackedColumn39C0Details
end SourcePackedColumn39C0Details
open SourcePackedColumn39C0Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C0Details.part0 := savedNatural (columnSegment39T0D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C0Details.part1 := savedNatural (columnSegment39T512D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C0Details.part2 := savedNatural (columnSegment39T1024D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C0Details.part3 := savedNatural (columnSegment39T1536D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C0Details.part4 := savedNatural (columnSegment39T2048D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C0Details.part5 := savedNatural (columnSegment39T2560D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C0Details.part6 := savedNatural (columnSegment39T3072D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C0Details.part7 := savedNatural (columnSegment39T3584D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C0Details.part8 := savedNatural (columnSegment39T4096D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C0Details.part9 := savedNatural (columnSegment39T4608D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C0Details.part10 := savedNatural (columnSegment39T5120D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C0Details.part11 := savedNatural (columnSegment39T5632D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C0Details.part12 := savedNatural (columnSegment39T6144D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C0Details.part13 := savedNatural (columnSegment39T6656D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C0Details.part14 := savedNatural (columnSegment39T7168D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C0Details.part15 := savedNatural (columnSegment39T7680D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C0Details.part16 := savedNatural (columnSegment39T8192D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C0Details.part17 := savedNatural (columnSegment39T8704D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C0Details.part18 := savedNatural (columnSegment39T9216D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C0Details.part19 := savedNatural (columnSegment39T9728D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C0Details.part20 := savedNatural (columnSegment39T10240D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C0Details.part21 := savedNatural (columnSegment39T10752D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C0Details.part22 := savedNatural (columnSegment39T11264D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C0Details.part23 := savedNatural (columnSegment39T11776D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C0Details.part24 := savedNatural (columnSegment39T12288D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C0Details.part25 := savedNatural (columnSegment39T12800D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C0Details.part26 := savedNatural (columnSegment39T13312D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C0Details.part27 := savedNatural (columnSegment39T13824D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C0Details.part28 := savedNatural (columnSegment39T14336D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C0Details.part29 := savedNatural (columnSegment39T14848D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C0Details.part30 := savedNatural (columnSegment39T15360D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C0Details.part31 := savedNatural (columnSegment39T15872D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C0Details.part32 := savedNatural (columnSegment39T16384D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C0Details.part33 := savedNatural (columnSegment39T16896D9.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C0Details.assembled : AtomColumn grid39 15 0 1 :=
  assembleSegments39 (by decide) part0 part1 part2 part3 part4 part5 part6 part7 part8 part9 part10 part11 part12 part13 part14 part15 part16 part17 part18 part19 part20 part21 part22 part23 part24 part25 part26 part27 part28 part29 part30 part31 part32 part33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C0Details.numeral := savedNatural assembled.data

noncomputable def compactColumn39A1 : AtomColumn grid39 15 0 1 :=
  memoColumn assembled numeral

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourcePackedColumn39C1Details
end SourcePackedColumn39C1Details
open SourcePackedColumn39C1Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C1Details.part0 := savedNatural (columnSegment39T0D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C1Details.part1 := savedNatural (columnSegment39T512D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C1Details.part2 := savedNatural (columnSegment39T1024D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C1Details.part3 := savedNatural (columnSegment39T1536D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C1Details.part4 := savedNatural (columnSegment39T2048D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C1Details.part5 := savedNatural (columnSegment39T2560D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C1Details.part6 := savedNatural (columnSegment39T3072D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C1Details.part7 := savedNatural (columnSegment39T3584D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C1Details.part8 := savedNatural (columnSegment39T4096D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C1Details.part9 := savedNatural (columnSegment39T4608D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C1Details.part10 := savedNatural (columnSegment39T5120D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C1Details.part11 := savedNatural (columnSegment39T5632D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C1Details.part12 := savedNatural (columnSegment39T6144D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C1Details.part13 := savedNatural (columnSegment39T6656D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C1Details.part14 := savedNatural (columnSegment39T7168D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C1Details.part15 := savedNatural (columnSegment39T7680D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C1Details.part16 := savedNatural (columnSegment39T8192D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C1Details.part17 := savedNatural (columnSegment39T8704D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C1Details.part18 := savedNatural (columnSegment39T9216D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C1Details.part19 := savedNatural (columnSegment39T9728D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C1Details.part20 := savedNatural (columnSegment39T10240D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C1Details.part21 := savedNatural (columnSegment39T10752D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C1Details.part22 := savedNatural (columnSegment39T11264D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C1Details.part23 := savedNatural (columnSegment39T11776D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C1Details.part24 := savedNatural (columnSegment39T12288D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C1Details.part25 := savedNatural (columnSegment39T12800D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C1Details.part26 := savedNatural (columnSegment39T13312D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C1Details.part27 := savedNatural (columnSegment39T13824D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C1Details.part28 := savedNatural (columnSegment39T14336D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C1Details.part29 := savedNatural (columnSegment39T14848D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C1Details.part30 := savedNatural (columnSegment39T15360D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C1Details.part31 := savedNatural (columnSegment39T15872D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C1Details.part32 := savedNatural (columnSegment39T16384D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C1Details.part33 := savedNatural (columnSegment39T16896D9.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C1Details.assembled : AtomColumn grid39 15 0 2 :=
  assembleSegments39 (by decide) part0 part1 part2 part3 part4 part5 part6 part7 part8 part9 part10 part11 part12 part13 part14 part15 part16 part17 part18 part19 part20 part21 part22 part23 part24 part25 part26 part27 part28 part29 part30 part31 part32 part33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C1Details.numeral := savedNatural assembled.data

noncomputable def compactColumn39A2 : AtomColumn grid39 15 0 2 :=
  memoColumn assembled numeral

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourcePackedColumn39C10Details
end SourcePackedColumn39C10Details
open SourcePackedColumn39C10Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C10Details.part0 := savedNatural (columnSegment39T0D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C10Details.part1 := savedNatural (columnSegment39T512D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C10Details.part2 := savedNatural (columnSegment39T1024D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C10Details.part3 := savedNatural (columnSegment39T1536D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C10Details.part4 := savedNatural (columnSegment39T2048D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C10Details.part5 := savedNatural (columnSegment39T2560D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C10Details.part6 := savedNatural (columnSegment39T3072D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C10Details.part7 := savedNatural (columnSegment39T3584D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C10Details.part8 := savedNatural (columnSegment39T4096D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C10Details.part9 := savedNatural (columnSegment39T4608D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C10Details.part10 := savedNatural (columnSegment39T5120D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C10Details.part11 := savedNatural (columnSegment39T5632D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C10Details.part12 := savedNatural (columnSegment39T6144D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C10Details.part13 := savedNatural (columnSegment39T6656D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C10Details.part14 := savedNatural (columnSegment39T7168D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C10Details.part15 := savedNatural (columnSegment39T7680D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C10Details.part16 := savedNatural (columnSegment39T8192D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C10Details.part17 := savedNatural (columnSegment39T8704D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C10Details.part18 := savedNatural (columnSegment39T9216D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C10Details.part19 := savedNatural (columnSegment39T9728D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C10Details.part20 := savedNatural (columnSegment39T10240D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C10Details.part21 := savedNatural (columnSegment39T10752D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C10Details.part22 := savedNatural (columnSegment39T11264D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C10Details.part23 := savedNatural (columnSegment39T11776D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C10Details.part24 := savedNatural (columnSegment39T12288D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C10Details.part25 := savedNatural (columnSegment39T12800D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C10Details.part26 := savedNatural (columnSegment39T13312D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C10Details.part27 := savedNatural (columnSegment39T13824D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C10Details.part28 := savedNatural (columnSegment39T14336D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C10Details.part29 := savedNatural (columnSegment39T14848D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C10Details.part30 := savedNatural (columnSegment39T15360D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C10Details.part31 := savedNatural (columnSegment39T15872D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C10Details.part32 := savedNatural (columnSegment39T16384D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C10Details.part33 := savedNatural (columnSegment39T16896D9.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C10Details.assembled : AtomColumn grid39 15 0 17 :=
  assembleSegments39 (by decide) part0 part1 part2 part3 part4 part5 part6 part7 part8 part9 part10 part11 part12 part13 part14 part15 part16 part17 part18 part19 part20 part21 part22 part23 part24 part25 part26 part27 part28 part29 part30 part31 part32 part33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C10Details.numeral := savedNatural assembled.data

noncomputable def compactColumn39A17 : AtomColumn grid39 15 0 17 :=
  memoColumn assembled numeral

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourcePackedColumn39C12Details
end SourcePackedColumn39C12Details
open SourcePackedColumn39C12Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C12Details.part0 := savedNatural (columnSegment39T0D9.data 20)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C12Details.part1 := savedNatural (columnSegment39T512D9.data 20)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C12Details.part2 := savedNatural (columnSegment39T1024D9.data 20)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C12Details.part3 := savedNatural (columnSegment39T1536D9.data 20)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C12Details.part4 := savedNatural (columnSegment39T2048D9.data 20)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C12Details.part5 := savedNatural (columnSegment39T2560D9.data 20)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C12Details.part6 := savedNatural (columnSegment39T3072D9.data 20)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C12Details.part7 := savedNatural (columnSegment39T3584D9.data 20)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C12Details.part8 := savedNatural (columnSegment39T4096D9.data 20)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C12Details.part9 := savedNatural (columnSegment39T4608D9.data 20)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C12Details.part10 := savedNatural (columnSegment39T5120D9.data 20)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C12Details.part11 := savedNatural (columnSegment39T5632D9.data 20)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C12Details.part12 := savedNatural (columnSegment39T6144D9.data 20)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C12Details.part13 := savedNatural (columnSegment39T6656D9.data 20)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C12Details.part14 := savedNatural (columnSegment39T7168D9.data 20)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C12Details.part15 := savedNatural (columnSegment39T7680D9.data 20)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C12Details.part16 := savedNatural (columnSegment39T8192D9.data 20)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C12Details.part17 := savedNatural (columnSegment39T8704D9.data 20)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C12Details.part18 := savedNatural (columnSegment39T9216D9.data 20)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C12Details.part19 := savedNatural (columnSegment39T9728D9.data 20)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C12Details.part20 := savedNatural (columnSegment39T10240D9.data 20)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C12Details.part21 := savedNatural (columnSegment39T10752D9.data 20)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C12Details.part22 := savedNatural (columnSegment39T11264D9.data 20)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C12Details.part23 := savedNatural (columnSegment39T11776D9.data 20)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C12Details.part24 := savedNatural (columnSegment39T12288D9.data 20)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C12Details.part25 := savedNatural (columnSegment39T12800D9.data 20)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C12Details.part26 := savedNatural (columnSegment39T13312D9.data 20)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C12Details.part27 := savedNatural (columnSegment39T13824D9.data 20)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C12Details.part28 := savedNatural (columnSegment39T14336D9.data 20)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C12Details.part29 := savedNatural (columnSegment39T14848D9.data 20)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C12Details.part30 := savedNatural (columnSegment39T15360D9.data 20)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C12Details.part31 := savedNatural (columnSegment39T15872D9.data 20)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C12Details.part32 := savedNatural (columnSegment39T16384D9.data 20)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C12Details.part33 := savedNatural (columnSegment39T16896D9.data 20)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C12Details.assembled : AtomColumn grid39 15 0 20 :=
  assembleSegments39 (by decide) part0 part1 part2 part3 part4 part5 part6 part7 part8 part9 part10 part11 part12 part13 part14 part15 part16 part17 part18 part19 part20 part21 part22 part23 part24 part25 part26 part27 part28 part29 part30 part31 part32 part33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C12Details.numeral := savedNatural assembled.data

noncomputable def compactColumn39A20 : AtomColumn grid39 15 0 20 :=
  memoColumn assembled numeral

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourcePackedColumn39C13Details
end SourcePackedColumn39C13Details
open SourcePackedColumn39C13Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C13Details.part0 := savedNatural (columnSegment39T0D9.data 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C13Details.part1 := savedNatural (columnSegment39T512D9.data 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C13Details.part2 := savedNatural (columnSegment39T1024D9.data 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C13Details.part3 := savedNatural (columnSegment39T1536D9.data 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C13Details.part4 := savedNatural (columnSegment39T2048D9.data 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C13Details.part5 := savedNatural (columnSegment39T2560D9.data 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C13Details.part6 := savedNatural (columnSegment39T3072D9.data 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C13Details.part7 := savedNatural (columnSegment39T3584D9.data 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C13Details.part8 := savedNatural (columnSegment39T4096D9.data 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C13Details.part9 := savedNatural (columnSegment39T4608D9.data 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C13Details.part10 := savedNatural (columnSegment39T5120D9.data 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C13Details.part11 := savedNatural (columnSegment39T5632D9.data 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C13Details.part12 := savedNatural (columnSegment39T6144D9.data 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C13Details.part13 := savedNatural (columnSegment39T6656D9.data 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C13Details.part14 := savedNatural (columnSegment39T7168D9.data 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C13Details.part15 := savedNatural (columnSegment39T7680D9.data 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C13Details.part16 := savedNatural (columnSegment39T8192D9.data 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C13Details.part17 := savedNatural (columnSegment39T8704D9.data 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C13Details.part18 := savedNatural (columnSegment39T9216D9.data 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C13Details.part19 := savedNatural (columnSegment39T9728D9.data 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C13Details.part20 := savedNatural (columnSegment39T10240D9.data 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C13Details.part21 := savedNatural (columnSegment39T10752D9.data 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C13Details.part22 := savedNatural (columnSegment39T11264D9.data 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C13Details.part23 := savedNatural (columnSegment39T11776D9.data 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C13Details.part24 := savedNatural (columnSegment39T12288D9.data 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C13Details.part25 := savedNatural (columnSegment39T12800D9.data 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C13Details.part26 := savedNatural (columnSegment39T13312D9.data 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C13Details.part27 := savedNatural (columnSegment39T13824D9.data 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C13Details.part28 := savedNatural (columnSegment39T14336D9.data 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C13Details.part29 := savedNatural (columnSegment39T14848D9.data 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C13Details.part30 := savedNatural (columnSegment39T15360D9.data 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C13Details.part31 := savedNatural (columnSegment39T15872D9.data 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C13Details.part32 := savedNatural (columnSegment39T16384D9.data 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C13Details.part33 := savedNatural (columnSegment39T16896D9.data 22)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C13Details.assembled : AtomColumn grid39 15 0 22 :=
  assembleSegments39 (by decide) part0 part1 part2 part3 part4 part5 part6 part7 part8 part9 part10 part11 part12 part13 part14 part15 part16 part17 part18 part19 part20 part21 part22 part23 part24 part25 part26 part27 part28 part29 part30 part31 part32 part33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C13Details.numeral := savedNatural assembled.data

noncomputable def compactColumn39A22 : AtomColumn grid39 15 0 22 :=
  memoColumn assembled numeral

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourcePackedColumn39C2Details
end SourcePackedColumn39C2Details
open SourcePackedColumn39C2Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C2Details.part0 := savedNatural (columnSegment39T0D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C2Details.part1 := savedNatural (columnSegment39T512D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C2Details.part2 := savedNatural (columnSegment39T1024D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C2Details.part3 := savedNatural (columnSegment39T1536D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C2Details.part4 := savedNatural (columnSegment39T2048D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C2Details.part5 := savedNatural (columnSegment39T2560D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C2Details.part6 := savedNatural (columnSegment39T3072D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C2Details.part7 := savedNatural (columnSegment39T3584D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C2Details.part8 := savedNatural (columnSegment39T4096D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C2Details.part9 := savedNatural (columnSegment39T4608D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C2Details.part10 := savedNatural (columnSegment39T5120D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C2Details.part11 := savedNatural (columnSegment39T5632D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C2Details.part12 := savedNatural (columnSegment39T6144D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C2Details.part13 := savedNatural (columnSegment39T6656D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C2Details.part14 := savedNatural (columnSegment39T7168D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C2Details.part15 := savedNatural (columnSegment39T7680D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C2Details.part16 := savedNatural (columnSegment39T8192D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C2Details.part17 := savedNatural (columnSegment39T8704D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C2Details.part18 := savedNatural (columnSegment39T9216D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C2Details.part19 := savedNatural (columnSegment39T9728D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C2Details.part20 := savedNatural (columnSegment39T10240D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C2Details.part21 := savedNatural (columnSegment39T10752D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C2Details.part22 := savedNatural (columnSegment39T11264D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C2Details.part23 := savedNatural (columnSegment39T11776D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C2Details.part24 := savedNatural (columnSegment39T12288D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C2Details.part25 := savedNatural (columnSegment39T12800D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C2Details.part26 := savedNatural (columnSegment39T13312D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C2Details.part27 := savedNatural (columnSegment39T13824D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C2Details.part28 := savedNatural (columnSegment39T14336D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C2Details.part29 := savedNatural (columnSegment39T14848D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C2Details.part30 := savedNatural (columnSegment39T15360D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C2Details.part31 := savedNatural (columnSegment39T15872D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C2Details.part32 := savedNatural (columnSegment39T16384D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C2Details.part33 := savedNatural (columnSegment39T16896D9.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C2Details.assembled : AtomColumn grid39 15 0 4 :=
  assembleSegments39 (by decide) part0 part1 part2 part3 part4 part5 part6 part7 part8 part9 part10 part11 part12 part13 part14 part15 part16 part17 part18 part19 part20 part21 part22 part23 part24 part25 part26 part27 part28 part29 part30 part31 part32 part33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C2Details.numeral := savedNatural assembled.data

noncomputable def compactColumn39A4 : AtomColumn grid39 15 0 4 :=
  memoColumn assembled numeral

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourcePackedColumn39C21Details
end SourcePackedColumn39C21Details
open SourcePackedColumn39C21Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C21Details.part0 := savedNatural (columnSegment39T0D9.data 35)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C21Details.part1 := savedNatural (columnSegment39T512D9.data 35)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C21Details.part2 := savedNatural (columnSegment39T1024D9.data 35)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C21Details.part3 := savedNatural (columnSegment39T1536D9.data 35)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C21Details.part4 := savedNatural (columnSegment39T2048D9.data 35)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C21Details.part5 := savedNatural (columnSegment39T2560D9.data 35)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C21Details.part6 := savedNatural (columnSegment39T3072D9.data 35)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C21Details.part7 := savedNatural (columnSegment39T3584D9.data 35)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C21Details.part8 := savedNatural (columnSegment39T4096D9.data 35)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C21Details.part9 := savedNatural (columnSegment39T4608D9.data 35)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C21Details.part10 := savedNatural (columnSegment39T5120D9.data 35)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C21Details.part11 := savedNatural (columnSegment39T5632D9.data 35)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C21Details.part12 := savedNatural (columnSegment39T6144D9.data 35)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C21Details.part13 := savedNatural (columnSegment39T6656D9.data 35)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C21Details.part14 := savedNatural (columnSegment39T7168D9.data 35)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C21Details.part15 := savedNatural (columnSegment39T7680D9.data 35)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C21Details.part16 := savedNatural (columnSegment39T8192D9.data 35)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C21Details.part17 := savedNatural (columnSegment39T8704D9.data 35)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C21Details.part18 := savedNatural (columnSegment39T9216D9.data 35)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C21Details.part19 := savedNatural (columnSegment39T9728D9.data 35)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C21Details.part20 := savedNatural (columnSegment39T10240D9.data 35)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C21Details.part21 := savedNatural (columnSegment39T10752D9.data 35)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C21Details.part22 := savedNatural (columnSegment39T11264D9.data 35)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C21Details.part23 := savedNatural (columnSegment39T11776D9.data 35)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C21Details.part24 := savedNatural (columnSegment39T12288D9.data 35)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C21Details.part25 := savedNatural (columnSegment39T12800D9.data 35)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C21Details.part26 := savedNatural (columnSegment39T13312D9.data 35)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C21Details.part27 := savedNatural (columnSegment39T13824D9.data 35)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C21Details.part28 := savedNatural (columnSegment39T14336D9.data 35)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C21Details.part29 := savedNatural (columnSegment39T14848D9.data 35)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C21Details.part30 := savedNatural (columnSegment39T15360D9.data 35)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C21Details.part31 := savedNatural (columnSegment39T15872D9.data 35)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C21Details.part32 := savedNatural (columnSegment39T16384D9.data 35)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C21Details.part33 := savedNatural (columnSegment39T16896D9.data 35)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C21Details.assembled : AtomColumn grid39 15 0 35 :=
  assembleSegments39 (by decide) part0 part1 part2 part3 part4 part5 part6 part7 part8 part9 part10 part11 part12 part13 part14 part15 part16 part17 part18 part19 part20 part21 part22 part23 part24 part25 part26 part27 part28 part29 part30 part31 part32 part33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C21Details.numeral := savedNatural assembled.data

noncomputable def compactColumn39A35 : AtomColumn grid39 15 0 35 :=
  memoColumn assembled numeral

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourcePackedColumn39C3Details
end SourcePackedColumn39C3Details
open SourcePackedColumn39C3Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C3Details.part0 := savedNatural (columnSegment39T0D9.data 5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C3Details.part1 := savedNatural (columnSegment39T512D9.data 5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C3Details.part2 := savedNatural (columnSegment39T1024D9.data 5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C3Details.part3 := savedNatural (columnSegment39T1536D9.data 5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C3Details.part4 := savedNatural (columnSegment39T2048D9.data 5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C3Details.part5 := savedNatural (columnSegment39T2560D9.data 5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C3Details.part6 := savedNatural (columnSegment39T3072D9.data 5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C3Details.part7 := savedNatural (columnSegment39T3584D9.data 5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C3Details.part8 := savedNatural (columnSegment39T4096D9.data 5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C3Details.part9 := savedNatural (columnSegment39T4608D9.data 5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C3Details.part10 := savedNatural (columnSegment39T5120D9.data 5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C3Details.part11 := savedNatural (columnSegment39T5632D9.data 5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C3Details.part12 := savedNatural (columnSegment39T6144D9.data 5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C3Details.part13 := savedNatural (columnSegment39T6656D9.data 5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C3Details.part14 := savedNatural (columnSegment39T7168D9.data 5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C3Details.part15 := savedNatural (columnSegment39T7680D9.data 5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C3Details.part16 := savedNatural (columnSegment39T8192D9.data 5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C3Details.part17 := savedNatural (columnSegment39T8704D9.data 5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C3Details.part18 := savedNatural (columnSegment39T9216D9.data 5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C3Details.part19 := savedNatural (columnSegment39T9728D9.data 5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C3Details.part20 := savedNatural (columnSegment39T10240D9.data 5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C3Details.part21 := savedNatural (columnSegment39T10752D9.data 5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C3Details.part22 := savedNatural (columnSegment39T11264D9.data 5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C3Details.part23 := savedNatural (columnSegment39T11776D9.data 5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C3Details.part24 := savedNatural (columnSegment39T12288D9.data 5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C3Details.part25 := savedNatural (columnSegment39T12800D9.data 5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C3Details.part26 := savedNatural (columnSegment39T13312D9.data 5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C3Details.part27 := savedNatural (columnSegment39T13824D9.data 5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C3Details.part28 := savedNatural (columnSegment39T14336D9.data 5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C3Details.part29 := savedNatural (columnSegment39T14848D9.data 5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C3Details.part30 := savedNatural (columnSegment39T15360D9.data 5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C3Details.part31 := savedNatural (columnSegment39T15872D9.data 5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C3Details.part32 := savedNatural (columnSegment39T16384D9.data 5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C3Details.part33 := savedNatural (columnSegment39T16896D9.data 5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C3Details.assembled : AtomColumn grid39 15 0 5 :=
  assembleSegments39 (by decide) part0 part1 part2 part3 part4 part5 part6 part7 part8 part9 part10 part11 part12 part13 part14 part15 part16 part17 part18 part19 part20 part21 part22 part23 part24 part25 part26 part27 part28 part29 part30 part31 part32 part33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C3Details.numeral := savedNatural assembled.data

noncomputable def compactColumn39A5 : AtomColumn grid39 15 0 5 :=
  memoColumn assembled numeral

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourcePackedColumn39C7Details
end SourcePackedColumn39C7Details
open SourcePackedColumn39C7Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C7Details.part0 := savedNatural (columnSegment39T0D9.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C7Details.part1 := savedNatural (columnSegment39T512D9.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C7Details.part2 := savedNatural (columnSegment39T1024D9.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C7Details.part3 := savedNatural (columnSegment39T1536D9.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C7Details.part4 := savedNatural (columnSegment39T2048D9.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C7Details.part5 := savedNatural (columnSegment39T2560D9.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C7Details.part6 := savedNatural (columnSegment39T3072D9.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C7Details.part7 := savedNatural (columnSegment39T3584D9.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C7Details.part8 := savedNatural (columnSegment39T4096D9.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C7Details.part9 := savedNatural (columnSegment39T4608D9.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C7Details.part10 := savedNatural (columnSegment39T5120D9.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C7Details.part11 := savedNatural (columnSegment39T5632D9.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C7Details.part12 := savedNatural (columnSegment39T6144D9.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C7Details.part13 := savedNatural (columnSegment39T6656D9.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C7Details.part14 := savedNatural (columnSegment39T7168D9.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C7Details.part15 := savedNatural (columnSegment39T7680D9.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C7Details.part16 := savedNatural (columnSegment39T8192D9.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C7Details.part17 := savedNatural (columnSegment39T8704D9.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C7Details.part18 := savedNatural (columnSegment39T9216D9.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C7Details.part19 := savedNatural (columnSegment39T9728D9.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C7Details.part20 := savedNatural (columnSegment39T10240D9.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C7Details.part21 := savedNatural (columnSegment39T10752D9.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C7Details.part22 := savedNatural (columnSegment39T11264D9.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C7Details.part23 := savedNatural (columnSegment39T11776D9.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C7Details.part24 := savedNatural (columnSegment39T12288D9.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C7Details.part25 := savedNatural (columnSegment39T12800D9.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C7Details.part26 := savedNatural (columnSegment39T13312D9.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C7Details.part27 := savedNatural (columnSegment39T13824D9.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C7Details.part28 := savedNatural (columnSegment39T14336D9.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C7Details.part29 := savedNatural (columnSegment39T14848D9.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C7Details.part30 := savedNatural (columnSegment39T15360D9.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C7Details.part31 := savedNatural (columnSegment39T15872D9.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C7Details.part32 := savedNatural (columnSegment39T16384D9.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C7Details.part33 := savedNatural (columnSegment39T16896D9.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C7Details.assembled : AtomColumn grid39 15 0 11 :=
  assembleSegments39 (by decide) part0 part1 part2 part3 part4 part5 part6 part7 part8 part9 part10 part11 part12 part13 part14 part15 part16 part17 part18 part19 part20 part21 part22 part23 part24 part25 part26 part27 part28 part29 part30 part31 part32 part33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C7Details.numeral := savedNatural assembled.data

noncomputable def compactColumn39A11 : AtomColumn grid39 15 0 11 :=
  memoColumn assembled numeral

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourcePackedColumn39C8Details
end SourcePackedColumn39C8Details
open SourcePackedColumn39C8Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C8Details.part0 := savedNatural (columnSegment39T0D9.data 14)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C8Details.part1 := savedNatural (columnSegment39T512D9.data 14)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C8Details.part2 := savedNatural (columnSegment39T1024D9.data 14)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C8Details.part3 := savedNatural (columnSegment39T1536D9.data 14)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C8Details.part4 := savedNatural (columnSegment39T2048D9.data 14)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C8Details.part5 := savedNatural (columnSegment39T2560D9.data 14)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C8Details.part6 := savedNatural (columnSegment39T3072D9.data 14)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C8Details.part7 := savedNatural (columnSegment39T3584D9.data 14)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C8Details.part8 := savedNatural (columnSegment39T4096D9.data 14)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C8Details.part9 := savedNatural (columnSegment39T4608D9.data 14)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C8Details.part10 := savedNatural (columnSegment39T5120D9.data 14)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C8Details.part11 := savedNatural (columnSegment39T5632D9.data 14)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C8Details.part12 := savedNatural (columnSegment39T6144D9.data 14)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C8Details.part13 := savedNatural (columnSegment39T6656D9.data 14)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C8Details.part14 := savedNatural (columnSegment39T7168D9.data 14)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C8Details.part15 := savedNatural (columnSegment39T7680D9.data 14)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C8Details.part16 := savedNatural (columnSegment39T8192D9.data 14)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C8Details.part17 := savedNatural (columnSegment39T8704D9.data 14)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C8Details.part18 := savedNatural (columnSegment39T9216D9.data 14)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C8Details.part19 := savedNatural (columnSegment39T9728D9.data 14)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C8Details.part20 := savedNatural (columnSegment39T10240D9.data 14)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C8Details.part21 := savedNatural (columnSegment39T10752D9.data 14)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C8Details.part22 := savedNatural (columnSegment39T11264D9.data 14)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C8Details.part23 := savedNatural (columnSegment39T11776D9.data 14)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C8Details.part24 := savedNatural (columnSegment39T12288D9.data 14)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C8Details.part25 := savedNatural (columnSegment39T12800D9.data 14)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C8Details.part26 := savedNatural (columnSegment39T13312D9.data 14)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C8Details.part27 := savedNatural (columnSegment39T13824D9.data 14)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C8Details.part28 := savedNatural (columnSegment39T14336D9.data 14)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C8Details.part29 := savedNatural (columnSegment39T14848D9.data 14)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C8Details.part30 := savedNatural (columnSegment39T15360D9.data 14)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C8Details.part31 := savedNatural (columnSegment39T15872D9.data 14)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C8Details.part32 := savedNatural (columnSegment39T16384D9.data 14)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C8Details.part33 := savedNatural (columnSegment39T16896D9.data 14)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C8Details.assembled : AtomColumn grid39 15 0 14 :=
  assembleSegments39 (by decide) part0 part1 part2 part3 part4 part5 part6 part7 part8 part9 part10 part11 part12 part13 part14 part15 part16 part17 part18 part19 part20 part21 part22 part23 part24 part25 part26 part27 part28 part29 part30 part31 part32 part33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn39C8Details.numeral := savedNatural assembled.data

noncomputable def compactColumn39A14 : AtomColumn grid39 15 0 14 :=
  memoColumn assembled numeral

end Goldbach.SmallCompositeAP.SortedRows
end
