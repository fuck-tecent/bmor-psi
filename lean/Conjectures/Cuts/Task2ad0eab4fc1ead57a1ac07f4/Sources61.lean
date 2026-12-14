import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.HistogramTools
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Rank
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources1
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources100
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources102
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources110
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources111
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources112
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources12
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources120
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources121
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources126
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources33
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources42
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources43

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic21

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def basis1Certificate : PLift (∀ i j : Fin 12, expression 1 i.val j.val = coefficient 1 i.val j.val) :=
  ⟨by
  decide +kernel⟩

theorem basis1 : ∀ i j : Fin 12, expression 1 i.val j.val = coefficient 1 i.val j.val := basis1Certificate.down

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic21
end

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def basis9Certificate : PLift (∀ i j : Fin 20, expression 9 i.val j.val = coefficient 9 i.val j.val) :=
  ⟨by
  decide +kernel⟩

theorem basis9 : ∀ i j : Fin 20, expression 9 i.val j.val = coefficient 9 i.val j.val := basis9Certificate.down

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic33
end

section
namespace Goldbach.SmallCompositeAP

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def vectorValue21P0S1False : {v : ℕ // v=phaseCover bandLayout524288 104 12 191 uniformTable21.slope uniformTable21.budget uniformTable21.offset 0 1 false} := by
  refine ⟨?v,?eq⟩
  case eq =>
    refine Eq.trans ?_ (regionSpec21.fullCover 0 1 false geo524288_0_1 phaseRoom524288 4 (by decide) (by decide)).property
    conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def vectorValue21P0S1True : {v : ℕ // v=phaseCover bandLayout524288 104 12 191 uniformTable21.slope uniformTable21.budget uniformTable21.offset 0 1 true} := by
  refine ⟨?v,?eq⟩
  case eq =>
    refine Eq.trans ?_ (regionSpec21.fullCover 0 1 true geo524288_0_1 phaseRoom524288 4 (by decide) (by decide)).property
    conv => rhs; whnf


end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def vectorValue21P1S1False : {v : ℕ // v=phaseCover bandLayout524288 104 12 191 uniformTable21.slope uniformTable21.budget uniformTable21.offset 1 1 false} := by
  refine ⟨?v,?eq⟩
  case eq =>
    refine Eq.trans ?_ (regionSpec21.fullCover 1 1 false geo524288_1_1 phaseRoom524288 4 (by decide) (by decide)).property
    conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def vectorValue21P1S1True : {v : ℕ // v=phaseCover bandLayout524288 104 12 191 uniformTable21.slope uniformTable21.budget uniformTable21.offset 1 1 true} := by
  refine ⟨?v,?eq⟩
  case eq =>
    refine Eq.trans ?_ (regionSpec21.fullCover 1 1 true geo524288_1_1 phaseRoom524288 4 (by decide) (by decide)).property
    conv => rhs; whnf


end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def vectorValue21P2S1False : {v : ℕ // v=phaseCover bandLayout524288 104 12 191 uniformTable21.slope uniformTable21.budget uniformTable21.offset 2 1 false} := by
  refine ⟨?v,?eq⟩
  case eq =>
    refine Eq.trans ?_ (regionSpec21.fullCover 2 1 false geo524288_2_1 phaseRoom524288 4 (by decide) (by decide)).property
    conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def vectorValue21P2S1True : {v : ℕ // v=phaseCover bandLayout524288 104 12 191 uniformTable21.slope uniformTable21.budget uniformTable21.offset 2 1 true} := by
  refine ⟨?v,?eq⟩
  case eq =>
    refine Eq.trans ?_ (regionSpec21.fullCover 2 1 true geo524288_2_1 phaseRoom524288 4 (by decide) (by decide)).property
    conv => rhs; whnf


end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def vectorValue21P3S1False : {v : ℕ // v=phaseCover bandLayout524288 104 12 191 uniformTable21.slope uniformTable21.budget uniformTable21.offset 3 1 false} := by
  refine ⟨?v,?eq⟩
  case eq =>
    refine Eq.trans ?_ (regionSpec21.fullCover 3 1 false geo524288_3_1 phaseRoom524288 4 (by decide) (by decide)).property
    conv => rhs; whnf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def vectorValue21P3S1True : {v : ℕ // v=phaseCover bandLayout524288 104 12 191 uniformTable21.slope uniformTable21.budget uniformTable21.offset 3 1 true} := by
  refine ⟨?v,?eq⟩
  case eq =>
    refine Eq.trans ?_ (regionSpec21.fullCover 3 1 true geo524288_3_1 phaseRoom524288 4 (by decide) (by decide)).property
    conv => rhs; whnf


end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T22528 : AtomSource grid21 7 22528 :=
  storeProjection grid21 CommonBands.b22528k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T22656 : AtomSource grid21 7 22656 :=
  storeProjection grid21 CommonBands.b22656k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T22784 : AtomSource grid21 7 22784 :=
  storeProjection grid21 CommonBands.b22784k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T22912 : AtomSource grid21 7 22912 :=
  storeProjection grid21 CommonBands.b22912k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T23040 : AtomSource grid21 7 23040 :=
  storeProjection grid21 CommonBands.b23040k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T23168 : AtomSource grid21 7 23168 :=
  storeProjection grid21 CommonBands.b23168k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T23296 : AtomSource grid21 7 23296 :=
  storeProjection grid21 CommonBands.b23296k7 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T23424 : AtomSource grid21 7 23424 :=
  storeProjection grid21 CommonBands.b23424k7 (by intro i; rfl)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.SharedBand

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T34720 : AtomSource grid21 4 34720 :=
  storeProjection grid21 CommonBands.b34720k4 (by intro i; rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def published21T34736 : AtomSource grid21 2 34736 :=
  storeProjection grid21 CommonBands.b34736k2 (by intro i; rfl)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP

noncomputable def regionGeometry21P0S0 : regionSpec21.fullGeometry 0 0 :=
  geo524288_0_0

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

noncomputable def regionGeometry21P2S0 : regionSpec21.fullGeometry 2 0 :=
  geo524288_2_0

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

noncomputable def regionGeometry21P2S2 : regionSpec21.fullGeometry 2 2 :=
  geo524288_2_2

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

noncomputable def regionGeometry21P3S0 : regionSpec21.fullGeometry 3 0 :=
  geo524288_3_0

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

noncomputable def regionGeometry21P3S2 : regionSpec21.fullGeometry 3 2 :=
  geo524288_3_2

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP.SortedRows.Cyclotomic21

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def plan : GroupProduct residueMap21 where
  points := 16
  denominator := 24
  positive := by decide
  evaluate := evaluate
  recover := recover
  basis c := by
    change Fin 12 at c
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

end Goldbach.SmallCompositeAP.SortedRows.Cyclotomic21
end

section
namespace Goldbach.SmallCompositeAP

noncomputable def phaseValue21_0_1_false : {v : ℕ // v=phaseCover bandLayout524288 104 12 191 uniformTable21.slope uniformTable21.budget uniformTable21.offset 0 1 false} :=
  vectorValue21P0S1False

noncomputable def phaseValue21_0_1_true : {v : ℕ // v=phaseCover bandLayout524288 104 12 191 uniformTable21.slope uniformTable21.budget uniformTable21.offset 0 1 true} :=
  vectorValue21P0S1True


end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

noncomputable def phaseValue21_1_1_false : {v : ℕ // v=phaseCover bandLayout524288 104 12 191 uniformTable21.slope uniformTable21.budget uniformTable21.offset 1 1 false} :=
  vectorValue21P1S1False

noncomputable def phaseValue21_1_1_true : {v : ℕ // v=phaseCover bandLayout524288 104 12 191 uniformTable21.slope uniformTable21.budget uniformTable21.offset 1 1 true} :=
  vectorValue21P1S1True


end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

noncomputable def phaseValue21_2_1_false : {v : ℕ // v=phaseCover bandLayout524288 104 12 191 uniformTable21.slope uniformTable21.budget uniformTable21.offset 2 1 false} :=
  vectorValue21P2S1False

noncomputable def phaseValue21_2_1_true : {v : ℕ // v=phaseCover bandLayout524288 104 12 191 uniformTable21.slope uniformTable21.budget uniformTable21.offset 2 1 true} :=
  vectorValue21P2S1True


end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

noncomputable def phaseValue21_3_1_false : {v : ℕ // v=phaseCover bandLayout524288 104 12 191 uniformTable21.slope uniformTable21.budget uniformTable21.offset 3 1 false} :=
  vectorValue21P3S1False

noncomputable def phaseValue21_3_1_true : {v : ℕ // v=phaseCover bandLayout524288 104 12 191 uniformTable21.slope uniformTable21.budget uniformTable21.offset 3 1 true} :=
  vectorValue21P3S1True


end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

noncomputable def columnSegment21T0D10 : AtomSource grid21 10 0 :=
  (sourceJoin (sourceJoin (sourceJoin published21T0 published21T128) (sourceJoin published21T256 published21T384)) (sourceJoin (sourceJoin published21T512 published21T640) (sourceJoin published21T768 published21T896)))

noncomputable def columnSegment21T1024D10 : AtomSource grid21 10 1024 :=
  (sourceJoin (sourceJoin (sourceJoin published21T1024 published21T1152) (sourceJoin published21T1280 published21T1408)) (sourceJoin (sourceJoin published21T1536 published21T1664) (sourceJoin published21T1792 published21T1920)))

noncomputable def columnSegment21T0D11 : AtomSource grid21 11 0 :=
  (sourceJoin columnSegment21T0D10 columnSegment21T1024D10)

noncomputable def columnSegment21T2048D10 : AtomSource grid21 10 2048 :=
  (sourceJoin (sourceJoin (sourceJoin published21T2048 published21T2176) (sourceJoin published21T2304 published21T2432)) (sourceJoin (sourceJoin published21T2560 published21T2688) (sourceJoin published21T2816 published21T2944)))

noncomputable def columnSegment21T3072D10 : AtomSource grid21 10 3072 :=
  (sourceJoin (sourceJoin (sourceJoin published21T3072 published21T3200) (sourceJoin published21T3328 published21T3456)) (sourceJoin (sourceJoin published21T3584 published21T3712) (sourceJoin published21T3840 published21T3968)))

noncomputable def columnSegment21T2048D11 : AtomSource grid21 11 2048 :=
  (sourceJoin columnSegment21T2048D10 columnSegment21T3072D10)

noncomputable def columnSegment21T0D12 : AtomSource grid21 12 0 :=
  (sourceJoin columnSegment21T0D11 columnSegment21T2048D11)

noncomputable def columnSegment21T4096D10 : AtomSource grid21 10 4096 :=
  (sourceJoin (sourceJoin (sourceJoin published21T4096 published21T4224) (sourceJoin published21T4352 published21T4480)) (sourceJoin (sourceJoin published21T4608 published21T4736) (sourceJoin published21T4864 published21T4992)))

noncomputable def columnSegment21T5120D10 : AtomSource grid21 10 5120 :=
  (sourceJoin (sourceJoin (sourceJoin published21T5120 published21T5248) (sourceJoin published21T5376 published21T5504)) (sourceJoin (sourceJoin published21T5632 published21T5760) (sourceJoin published21T5888 published21T6016)))

noncomputable def columnSegment21T4096D11 : AtomSource grid21 11 4096 :=
  (sourceJoin columnSegment21T4096D10 columnSegment21T5120D10)

noncomputable def columnSegment21T6144D10 : AtomSource grid21 10 6144 :=
  (sourceJoin (sourceJoin (sourceJoin published21T6144 published21T6272) (sourceJoin published21T6400 published21T6528)) (sourceJoin (sourceJoin published21T6656 published21T6784) (sourceJoin published21T6912 published21T7040)))

noncomputable def columnSegment21T7168D10 : AtomSource grid21 10 7168 :=
  (sourceJoin (sourceJoin (sourceJoin published21T7168 published21T7296) (sourceJoin published21T7424 published21T7552)) (sourceJoin (sourceJoin published21T7680 published21T7808) (sourceJoin published21T7936 published21T8064)))

noncomputable def columnSegment21T6144D11 : AtomSource grid21 11 6144 :=
  (sourceJoin columnSegment21T6144D10 columnSegment21T7168D10)

noncomputable def columnSegment21T4096D12 : AtomSource grid21 12 4096 :=
  (sourceJoin columnSegment21T4096D11 columnSegment21T6144D11)

noncomputable def columnSegment21T0D13 : AtomSource grid21 13 0 :=
  (sourceJoin columnSegment21T0D12 columnSegment21T4096D12)

noncomputable def columnSegment21T8192D10 : AtomSource grid21 10 8192 :=
  (sourceJoin (sourceJoin (sourceJoin published21T8192 published21T8320) (sourceJoin published21T8448 published21T8576)) (sourceJoin (sourceJoin published21T8704 published21T8832) (sourceJoin published21T8960 published21T9088)))

noncomputable def columnSegment21T9216D10 : AtomSource grid21 10 9216 :=
  (sourceJoin (sourceJoin (sourceJoin published21T9216 published21T9344) (sourceJoin published21T9472 published21T9600)) (sourceJoin (sourceJoin published21T9728 published21T9856) (sourceJoin published21T9984 published21T10112)))

noncomputable def columnSegment21T8192D11 : AtomSource grid21 11 8192 :=
  (sourceJoin columnSegment21T8192D10 columnSegment21T9216D10)

noncomputable def columnSegment21T10240D10 : AtomSource grid21 10 10240 :=
  (sourceJoin (sourceJoin (sourceJoin published21T10240 published21T10368) (sourceJoin published21T10496 published21T10624)) (sourceJoin (sourceJoin published21T10752 published21T10880) (sourceJoin published21T11008 published21T11136)))

noncomputable def columnSegment21T11264D10 : AtomSource grid21 10 11264 :=
  (sourceJoin (sourceJoin (sourceJoin published21T11264 published21T11392) (sourceJoin published21T11520 published21T11648)) (sourceJoin (sourceJoin published21T11776 published21T11904) (sourceJoin published21T12032 published21T12160)))

noncomputable def columnSegment21T10240D11 : AtomSource grid21 11 10240 :=
  (sourceJoin columnSegment21T10240D10 columnSegment21T11264D10)

noncomputable def columnSegment21T8192D12 : AtomSource grid21 12 8192 :=
  (sourceJoin columnSegment21T8192D11 columnSegment21T10240D11)

noncomputable def columnSegment21T12288D10 : AtomSource grid21 10 12288 :=
  (sourceJoin (sourceJoin (sourceJoin published21T12288 published21T12416) (sourceJoin published21T12544 published21T12672)) (sourceJoin (sourceJoin published21T12800 published21T12928) (sourceJoin published21T13056 published21T13184)))

noncomputable def columnSegment21T13312D10 : AtomSource grid21 10 13312 :=
  (sourceJoin (sourceJoin (sourceJoin published21T13312 published21T13440) (sourceJoin published21T13568 published21T13696)) (sourceJoin (sourceJoin published21T13824 published21T13952) (sourceJoin published21T14080 published21T14208)))

noncomputable def columnSegment21T12288D11 : AtomSource grid21 11 12288 :=
  (sourceJoin columnSegment21T12288D10 columnSegment21T13312D10)

noncomputable def columnSegment21T14336D10 : AtomSource grid21 10 14336 :=
  (sourceJoin (sourceJoin (sourceJoin published21T14336 published21T14464) (sourceJoin published21T14592 published21T14720)) (sourceJoin (sourceJoin published21T14848 published21T14976) (sourceJoin published21T15104 published21T15232)))

noncomputable def columnSegment21T15360D10 : AtomSource grid21 10 15360 :=
  (sourceJoin (sourceJoin (sourceJoin published21T15360 published21T15488) (sourceJoin published21T15616 published21T15744)) (sourceJoin (sourceJoin published21T15872 published21T16000) (sourceJoin published21T16128 published21T16256)))

noncomputable def columnSegment21T14336D11 : AtomSource grid21 11 14336 :=
  (sourceJoin columnSegment21T14336D10 columnSegment21T15360D10)

noncomputable def columnSegment21T12288D12 : AtomSource grid21 12 12288 :=
  (sourceJoin columnSegment21T12288D11 columnSegment21T14336D11)

noncomputable def columnSegment21T8192D13 : AtomSource grid21 13 8192 :=
  (sourceJoin columnSegment21T8192D12 columnSegment21T12288D12)

noncomputable def columnSegment21T0D14 : AtomSource grid21 14 0 :=
  (sourceJoin columnSegment21T0D13 columnSegment21T8192D13)

noncomputable def columnSegment21T16384D10 : AtomSource grid21 10 16384 :=
  (sourceJoin (sourceJoin (sourceJoin published21T16384 published21T16512) (sourceJoin published21T16640 published21T16768)) (sourceJoin (sourceJoin published21T16896 published21T17024) (sourceJoin published21T17152 published21T17280)))

noncomputable def columnSegment21T17408D10 : AtomSource grid21 10 17408 :=
  (sourceJoin (sourceJoin (sourceJoin published21T17408 published21T17536) (sourceJoin published21T17664 published21T17792)) (sourceJoin (sourceJoin published21T17920 published21T18048) (sourceJoin published21T18176 published21T18304)))

noncomputable def columnSegment21T16384D11 : AtomSource grid21 11 16384 :=
  (sourceJoin columnSegment21T16384D10 columnSegment21T17408D10)

noncomputable def columnSegment21T18432D10 : AtomSource grid21 10 18432 :=
  (sourceJoin (sourceJoin (sourceJoin published21T18432 published21T18560) (sourceJoin published21T18688 published21T18816)) (sourceJoin (sourceJoin published21T18944 published21T19072) (sourceJoin published21T19200 published21T19328)))

noncomputable def columnSegment21T19456D10 : AtomSource grid21 10 19456 :=
  (sourceJoin (sourceJoin (sourceJoin published21T19456 published21T19584) (sourceJoin published21T19712 published21T19840)) (sourceJoin (sourceJoin published21T19968 published21T20096) (sourceJoin published21T20224 published21T20352)))

noncomputable def columnSegment21T18432D11 : AtomSource grid21 11 18432 :=
  (sourceJoin columnSegment21T18432D10 columnSegment21T19456D10)

noncomputable def columnSegment21T16384D12 : AtomSource grid21 12 16384 :=
  (sourceJoin columnSegment21T16384D11 columnSegment21T18432D11)

noncomputable def columnSegment21T20480D10 : AtomSource grid21 10 20480 :=
  (sourceJoin (sourceJoin (sourceJoin published21T20480 published21T20608) (sourceJoin published21T20736 published21T20864)) (sourceJoin (sourceJoin published21T20992 published21T21120) (sourceJoin published21T21248 published21T21376)))

noncomputable def columnSegment21T21504D10 : AtomSource grid21 10 21504 :=
  (sourceJoin (sourceJoin (sourceJoin published21T21504 published21T21632) (sourceJoin published21T21760 published21T21888)) (sourceJoin (sourceJoin published21T22016 published21T22144) (sourceJoin published21T22272 published21T22400)))

noncomputable def columnSegment21T20480D11 : AtomSource grid21 11 20480 :=
  (sourceJoin columnSegment21T20480D10 columnSegment21T21504D10)

noncomputable def columnSegment21T22528D10 : AtomSource grid21 10 22528 :=
  (sourceJoin (sourceJoin (sourceJoin published21T22528 published21T22656) (sourceJoin published21T22784 published21T22912)) (sourceJoin (sourceJoin published21T23040 published21T23168) (sourceJoin published21T23296 published21T23424)))

noncomputable def columnSegment21T23552D10 : AtomSource grid21 10 23552 :=
  (sourceJoin (sourceJoin (sourceJoin published21T23552 published21T23680) (sourceJoin published21T23808 published21T23936)) (sourceJoin (sourceJoin published21T24064 published21T24192) (sourceJoin published21T24320 published21T24448)))

noncomputable def columnSegment21T22528D11 : AtomSource grid21 11 22528 :=
  (sourceJoin columnSegment21T22528D10 columnSegment21T23552D10)

noncomputable def columnSegment21T20480D12 : AtomSource grid21 12 20480 :=
  (sourceJoin columnSegment21T20480D11 columnSegment21T22528D11)

noncomputable def columnSegment21T16384D13 : AtomSource grid21 13 16384 :=
  (sourceJoin columnSegment21T16384D12 columnSegment21T20480D12)

noncomputable def columnSegment21T24576D10 : AtomSource grid21 10 24576 :=
  (sourceJoin (sourceJoin (sourceJoin published21T24576 published21T24704) (sourceJoin published21T24832 published21T24960)) (sourceJoin (sourceJoin published21T25088 published21T25216) (sourceJoin published21T25344 published21T25472)))

noncomputable def columnSegment21T25600D10 : AtomSource grid21 10 25600 :=
  (sourceJoin (sourceJoin (sourceJoin published21T25600 published21T25728) (sourceJoin published21T25856 published21T25984)) (sourceJoin (sourceJoin published21T26112 published21T26240) (sourceJoin published21T26368 published21T26496)))

noncomputable def columnSegment21T24576D11 : AtomSource grid21 11 24576 :=
  (sourceJoin columnSegment21T24576D10 columnSegment21T25600D10)

noncomputable def columnSegment21T26624D10 : AtomSource grid21 10 26624 :=
  (sourceJoin (sourceJoin (sourceJoin published21T26624 published21T26752) (sourceJoin published21T26880 published21T27008)) (sourceJoin (sourceJoin published21T27136 published21T27264) (sourceJoin published21T27392 published21T27520)))

noncomputable def columnSegment21T27648D10 : AtomSource grid21 10 27648 :=
  (sourceJoin (sourceJoin (sourceJoin published21T27648 published21T27776) (sourceJoin published21T27904 published21T28032)) (sourceJoin (sourceJoin published21T28160 published21T28288) (sourceJoin published21T28416 published21T28544)))

noncomputable def columnSegment21T26624D11 : AtomSource grid21 11 26624 :=
  (sourceJoin columnSegment21T26624D10 columnSegment21T27648D10)

noncomputable def columnSegment21T24576D12 : AtomSource grid21 12 24576 :=
  (sourceJoin columnSegment21T24576D11 columnSegment21T26624D11)

noncomputable def columnSegment21T28672D10 : AtomSource grid21 10 28672 :=
  (sourceJoin (sourceJoin (sourceJoin published21T28672 published21T28800) (sourceJoin published21T28928 published21T29056)) (sourceJoin (sourceJoin published21T29184 published21T29312) (sourceJoin published21T29440 published21T29568)))

noncomputable def columnSegment21T29696D10 : AtomSource grid21 10 29696 :=
  (sourceJoin (sourceJoin (sourceJoin published21T29696 published21T29824) (sourceJoin published21T29952 published21T30080)) (sourceJoin (sourceJoin published21T30208 published21T30336) (sourceJoin published21T30464 published21T30592)))

noncomputable def columnSegment21T28672D11 : AtomSource grid21 11 28672 :=
  (sourceJoin columnSegment21T28672D10 columnSegment21T29696D10)

noncomputable def columnSegment21T30720D10 : AtomSource grid21 10 30720 :=
  (sourceJoin (sourceJoin (sourceJoin published21T30720 published21T30848) (sourceJoin published21T30976 published21T31104)) (sourceJoin (sourceJoin published21T31232 (sourceJoin published21T31360 published21T31424)) (sourceJoin (sourceJoin published21T31488 published21T31552) (sourceJoin published21T31616 published21T31680))))

noncomputable def columnSegment21T31744D10 : AtomSource grid21 10 31744 :=
  (sourceJoin (sourceJoin (sourceJoin (sourceJoin published21T31744 published21T31808) (sourceJoin published21T31872 published21T31936)) (sourceJoin (sourceJoin published21T32000 published21T32064) (sourceJoin published21T32128 published21T32192))) (sourceJoin (sourceJoin (sourceJoin published21T32256 published21T32320) (sourceJoin published21T32384 published21T32448)) (sourceJoin (sourceJoin published21T32512 published21T32576) (sourceJoin published21T32640 published21T32704))))

noncomputable def columnSegment21T30720D11 : AtomSource grid21 11 30720 :=
  (sourceJoin columnSegment21T30720D10 columnSegment21T31744D10)

noncomputable def columnSegment21T28672D12 : AtomSource grid21 12 28672 :=
  (sourceJoin columnSegment21T28672D11 columnSegment21T30720D11)

noncomputable def columnSegment21T24576D13 : AtomSource grid21 13 24576 :=
  (sourceJoin columnSegment21T24576D12 columnSegment21T28672D12)

noncomputable def columnSegment21T16384D14 : AtomSource grid21 14 16384 :=
  (sourceJoin columnSegment21T16384D13 columnSegment21T24576D13)

noncomputable def columnSegment21T0D15 : AtomSource grid21 15 0 :=
  (sourceJoin columnSegment21T0D14 columnSegment21T16384D14)

noncomputable def columnSegment21T32768D10 : AtomSource grid21 10 32768 :=
  (sourceJoin (sourceJoin (sourceJoin (sourceJoin (sourceJoin published21T32768 published21T32800) (sourceJoin published21T32832 published21T32864)) (sourceJoin (sourceJoin published21T32896 published21T32928) (sourceJoin published21T32960 published21T32992))) (sourceJoin (sourceJoin (sourceJoin published21T33024 published21T33056) (sourceJoin published21T33088 published21T33120)) (sourceJoin (sourceJoin published21T33152 published21T33184) (sourceJoin published21T33216 published21T33248)))) (sourceJoin (sourceJoin (sourceJoin (sourceJoin published21T33280 published21T33312) (sourceJoin published21T33344 published21T33376)) (sourceJoin (sourceJoin published21T33408 published21T33440) (sourceJoin published21T33472 published21T33504))) (sourceJoin (sourceJoin (sourceJoin published21T33536 published21T33568) (sourceJoin published21T33600 published21T33632)) (sourceJoin (sourceJoin published21T33664 published21T33696) (sourceJoin published21T33728 published21T33760)))))

noncomputable def columnSegment21T33792D10 : AtomSource grid21 10 33792 :=
  (sourceJoin (sourceJoin (sourceJoin (sourceJoin (sourceJoin published21T33792 published21T33824) (sourceJoin published21T33856 published21T33888)) (sourceJoin (sourceJoin published21T33920 published21T33952) (sourceJoin published21T33984 published21T34016))) (sourceJoin (sourceJoin (sourceJoin published21T34048 published21T34080) (sourceJoin published21T34112 published21T34144)) (sourceJoin (sourceJoin published21T34176 (sourceJoin published21T34208 published21T34224)) (sourceJoin (sourceJoin published21T34240 published21T34256) (sourceJoin published21T34272 published21T34288))))) (sourceJoin (sourceJoin (sourceJoin (sourceJoin (sourceJoin published21T34304 published21T34320) (sourceJoin published21T34336 published21T34352)) (sourceJoin (sourceJoin published21T34368 published21T34384) (sourceJoin published21T34400 published21T34416))) (sourceJoin (sourceJoin (sourceJoin published21T34432 published21T34448) (sourceJoin published21T34464 published21T34480)) (sourceJoin (sourceJoin published21T34496 published21T34512) (sourceJoin published21T34528 published21T34544)))) (sourceJoin (sourceJoin (sourceJoin (sourceJoin published21T34560 published21T34576) (sourceJoin published21T34592 published21T34608)) (sourceJoin (sourceJoin published21T34624 published21T34640) (sourceJoin published21T34656 published21T34672))) (sourceJoin (sourceJoin (sourceJoin published21T34688 published21T34704) (sourceJoin published21T34720 (sourceJoin (sourceJoin published21T34736 (sourceEmpty grid21 (by decide))) (sourceEmpty grid21 (by decide))))) (sourceEmpty grid21 (by decide))))))

noncomputable def columnSegment21T32768D11 : AtomSource grid21 11 32768 :=
  (sourceJoin columnSegment21T32768D10 columnSegment21T33792D10)

noncomputable def columnSegment21T32768D12 : AtomSource grid21 12 32768 :=
  (sourceJoin columnSegment21T32768D11 (sourceEmpty grid21 (by decide)))

noncomputable def columnSegment21T32768D13 : AtomSource grid21 13 32768 :=
  (sourceJoin columnSegment21T32768D12 (sourceEmpty grid21 (by decide)))

noncomputable def columnSegment21T32768D14 : AtomSource grid21 14 32768 :=
  (sourceJoin columnSegment21T32768D13 (sourceEmpty grid21 (by decide)))

noncomputable def columnSegment21T32768D15 : AtomSource grid21 15 32768 :=
  (sourceJoin columnSegment21T32768D14 (sourceEmpty grid21 (by decide)))

noncomputable def columnSegment21T0D16 : AtomSource grid21 16 0 :=
  (sourceJoin columnSegment21T0D15 columnSegment21T32768D15)

noncomputable def publishedFirst21 : GridRow grid21 1 := initialFromSource grid21 columnSegment21T0D16 (by decide)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def assembleSegments21 {a : ℕ} (ha : a < 21)
    (part0 : {v : ℕ // v=columnSegment21T0D10.data a})
    (part1 : {v : ℕ // v=columnSegment21T1024D10.data a})
    (part2 : {v : ℕ // v=columnSegment21T2048D10.data a})
    (part3 : {v : ℕ // v=columnSegment21T3072D10.data a})
    (part4 : {v : ℕ // v=columnSegment21T4096D10.data a})
    (part5 : {v : ℕ // v=columnSegment21T5120D10.data a})
    (part6 : {v : ℕ // v=columnSegment21T6144D10.data a})
    (part7 : {v : ℕ // v=columnSegment21T7168D10.data a})
    (part8 : {v : ℕ // v=columnSegment21T8192D10.data a})
    (part9 : {v : ℕ // v=columnSegment21T9216D10.data a})
    (part10 : {v : ℕ // v=columnSegment21T10240D10.data a})
    (part11 : {v : ℕ // v=columnSegment21T11264D10.data a})
    (part12 : {v : ℕ // v=columnSegment21T12288D10.data a})
    (part13 : {v : ℕ // v=columnSegment21T13312D10.data a})
    (part14 : {v : ℕ // v=columnSegment21T14336D10.data a})
    (part15 : {v : ℕ // v=columnSegment21T15360D10.data a})
    (part16 : {v : ℕ // v=columnSegment21T16384D10.data a})
    (part17 : {v : ℕ // v=columnSegment21T17408D10.data a})
    (part18 : {v : ℕ // v=columnSegment21T18432D10.data a})
    (part19 : {v : ℕ // v=columnSegment21T19456D10.data a})
    (part20 : {v : ℕ // v=columnSegment21T20480D10.data a})
    (part21 : {v : ℕ // v=columnSegment21T21504D10.data a})
    (part22 : {v : ℕ // v=columnSegment21T22528D10.data a})
    (part23 : {v : ℕ // v=columnSegment21T23552D10.data a})
    (part24 : {v : ℕ // v=columnSegment21T24576D10.data a})
    (part25 : {v : ℕ // v=columnSegment21T25600D10.data a})
    (part26 : {v : ℕ // v=columnSegment21T26624D10.data a})
    (part27 : {v : ℕ // v=columnSegment21T27648D10.data a})
    (part28 : {v : ℕ // v=columnSegment21T28672D10.data a})
    (part29 : {v : ℕ // v=columnSegment21T29696D10.data a})
    (part30 : {v : ℕ // v=columnSegment21T30720D10.data a})
    (part31 : {v : ℕ // v=columnSegment21T31744D10.data a})
    (part32 : {v : ℕ // v=columnSegment21T32768D10.data a})
    (part33 : {v : ℕ // v=columnSegment21T33792D10.data a}) : AtomColumn grid21 16 0 a :=
  (combineColumns (g:=grid21) (d:=15) (t:=0) (a:=a)
    (combineColumns (g:=grid21) (d:=14) (t:=0) (a:=a)
      (combineColumns (g:=grid21) (d:=13) (t:=0) (a:=a)
        (combineColumns (g:=grid21) (d:=12) (t:=0) (a:=a)
          (combineColumns (g:=grid21) (d:=11) (t:=0) (a:=a)
            (combineColumns (g:=grid21) (d:=10) (t:=0) (a:=a)
              (columnOfSource columnSegment21T0D10 ha part0)
              (columnOfSource columnSegment21T1024D10 ha part1))
            (combineColumns (g:=grid21) (d:=10) (t:=2048) (a:=a)
              (columnOfSource columnSegment21T2048D10 ha part2)
              (columnOfSource columnSegment21T3072D10 ha part3)))
          (combineColumns (g:=grid21) (d:=11) (t:=4096) (a:=a)
            (combineColumns (g:=grid21) (d:=10) (t:=4096) (a:=a)
              (columnOfSource columnSegment21T4096D10 ha part4)
              (columnOfSource columnSegment21T5120D10 ha part5))
            (combineColumns (g:=grid21) (d:=10) (t:=6144) (a:=a)
              (columnOfSource columnSegment21T6144D10 ha part6)
              (columnOfSource columnSegment21T7168D10 ha part7))))
        (combineColumns (g:=grid21) (d:=12) (t:=8192) (a:=a)
          (combineColumns (g:=grid21) (d:=11) (t:=8192) (a:=a)
            (combineColumns (g:=grid21) (d:=10) (t:=8192) (a:=a)
              (columnOfSource columnSegment21T8192D10 ha part8)
              (columnOfSource columnSegment21T9216D10 ha part9))
            (combineColumns (g:=grid21) (d:=10) (t:=10240) (a:=a)
              (columnOfSource columnSegment21T10240D10 ha part10)
              (columnOfSource columnSegment21T11264D10 ha part11)))
          (combineColumns (g:=grid21) (d:=11) (t:=12288) (a:=a)
            (combineColumns (g:=grid21) (d:=10) (t:=12288) (a:=a)
              (columnOfSource columnSegment21T12288D10 ha part12)
              (columnOfSource columnSegment21T13312D10 ha part13))
            (combineColumns (g:=grid21) (d:=10) (t:=14336) (a:=a)
              (columnOfSource columnSegment21T14336D10 ha part14)
              (columnOfSource columnSegment21T15360D10 ha part15)))))
      (combineColumns (g:=grid21) (d:=13) (t:=16384) (a:=a)
        (combineColumns (g:=grid21) (d:=12) (t:=16384) (a:=a)
          (combineColumns (g:=grid21) (d:=11) (t:=16384) (a:=a)
            (combineColumns (g:=grid21) (d:=10) (t:=16384) (a:=a)
              (columnOfSource columnSegment21T16384D10 ha part16)
              (columnOfSource columnSegment21T17408D10 ha part17))
            (combineColumns (g:=grid21) (d:=10) (t:=18432) (a:=a)
              (columnOfSource columnSegment21T18432D10 ha part18)
              (columnOfSource columnSegment21T19456D10 ha part19)))
          (combineColumns (g:=grid21) (d:=11) (t:=20480) (a:=a)
            (combineColumns (g:=grid21) (d:=10) (t:=20480) (a:=a)
              (columnOfSource columnSegment21T20480D10 ha part20)
              (columnOfSource columnSegment21T21504D10 ha part21))
            (combineColumns (g:=grid21) (d:=10) (t:=22528) (a:=a)
              (columnOfSource columnSegment21T22528D10 ha part22)
              (columnOfSource columnSegment21T23552D10 ha part23))))
        (combineColumns (g:=grid21) (d:=12) (t:=24576) (a:=a)
          (combineColumns (g:=grid21) (d:=11) (t:=24576) (a:=a)
            (combineColumns (g:=grid21) (d:=10) (t:=24576) (a:=a)
              (columnOfSource columnSegment21T24576D10 ha part24)
              (columnOfSource columnSegment21T25600D10 ha part25))
            (combineColumns (g:=grid21) (d:=10) (t:=26624) (a:=a)
              (columnOfSource columnSegment21T26624D10 ha part26)
              (columnOfSource columnSegment21T27648D10 ha part27)))
          (combineColumns (g:=grid21) (d:=11) (t:=28672) (a:=a)
            (combineColumns (g:=grid21) (d:=10) (t:=28672) (a:=a)
              (columnOfSource columnSegment21T28672D10 ha part28)
              (columnOfSource columnSegment21T29696D10 ha part29))
            (combineColumns (g:=grid21) (d:=10) (t:=30720) (a:=a)
              (columnOfSource columnSegment21T30720D10 ha part30)
              (columnOfSource columnSegment21T31744D10 ha part31))))))
    (combineColumns (g:=grid21) (d:=14) (t:=32768) (a:=a)
      (combineColumns (g:=grid21) (d:=13) (t:=32768) (a:=a)
        (combineColumns (g:=grid21) (d:=12) (t:=32768) (a:=a)
          (combineColumns (g:=grid21) (d:=11) (t:=32768) (a:=a)
            (combineColumns (g:=grid21) (d:=10) (t:=32768) (a:=a)
              (columnOfSource columnSegment21T32768D10 ha part32)
              (columnOfSource columnSegment21T33792D10 ha part33))
            (emptyColumn (d:=11) (t:=34816) (a:=a) grid21 ha (by decide)))
          (emptyColumn (d:=12) (t:=36864) (a:=a) grid21 ha (by decide)))
        (emptyColumn (d:=13) (t:=40960) (a:=a) grid21 ha (by decide)))
      (emptyColumn (d:=14) (t:=49152) (a:=a) grid21 ha (by decide))))

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourcePackedColumn21C0Details
end SourcePackedColumn21C0Details
open SourcePackedColumn21C0Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C0Details.part0 := savedNatural (columnSegment21T0D10.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C0Details.part1 := savedNatural (columnSegment21T1024D10.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C0Details.part2 := savedNatural (columnSegment21T2048D10.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C0Details.part3 := savedNatural (columnSegment21T3072D10.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C0Details.part4 := savedNatural (columnSegment21T4096D10.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C0Details.part5 := savedNatural (columnSegment21T5120D10.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C0Details.part6 := savedNatural (columnSegment21T6144D10.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C0Details.part7 := savedNatural (columnSegment21T7168D10.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C0Details.part8 := savedNatural (columnSegment21T8192D10.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C0Details.part9 := savedNatural (columnSegment21T9216D10.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C0Details.part10 := savedNatural (columnSegment21T10240D10.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C0Details.part11 := savedNatural (columnSegment21T11264D10.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C0Details.part12 := savedNatural (columnSegment21T12288D10.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C0Details.part13 := savedNatural (columnSegment21T13312D10.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C0Details.part14 := savedNatural (columnSegment21T14336D10.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C0Details.part15 := savedNatural (columnSegment21T15360D10.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C0Details.part16 := savedNatural (columnSegment21T16384D10.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C0Details.part17 := savedNatural (columnSegment21T17408D10.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C0Details.part18 := savedNatural (columnSegment21T18432D10.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C0Details.part19 := savedNatural (columnSegment21T19456D10.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C0Details.part20 := savedNatural (columnSegment21T20480D10.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C0Details.part21 := savedNatural (columnSegment21T21504D10.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C0Details.part22 := savedNatural (columnSegment21T22528D10.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C0Details.part23 := savedNatural (columnSegment21T23552D10.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C0Details.part24 := savedNatural (columnSegment21T24576D10.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C0Details.part25 := savedNatural (columnSegment21T25600D10.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C0Details.part26 := savedNatural (columnSegment21T26624D10.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C0Details.part27 := savedNatural (columnSegment21T27648D10.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C0Details.part28 := savedNatural (columnSegment21T28672D10.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C0Details.part29 := savedNatural (columnSegment21T29696D10.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C0Details.part30 := savedNatural (columnSegment21T30720D10.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C0Details.part31 := savedNatural (columnSegment21T31744D10.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C0Details.part32 := savedNatural (columnSegment21T32768D10.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C0Details.part33 := savedNatural (columnSegment21T33792D10.data 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C0Details.assembled : AtomColumn grid21 16 0 1 :=
  assembleSegments21 (by decide) part0 part1 part2 part3 part4 part5 part6 part7 part8 part9 part10 part11 part12 part13 part14 part15 part16 part17 part18 part19 part20 part21 part22 part23 part24 part25 part26 part27 part28 part29 part30 part31 part32 part33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C0Details.numeral := savedNatural assembled.data

noncomputable def compactColumn21A1 : AtomColumn grid21 16 0 1 :=
  memoColumn assembled numeral

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourcePackedColumn21C1Details
end SourcePackedColumn21C1Details
open SourcePackedColumn21C1Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C1Details.part0 := savedNatural (columnSegment21T0D10.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C1Details.part1 := savedNatural (columnSegment21T1024D10.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C1Details.part2 := savedNatural (columnSegment21T2048D10.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C1Details.part3 := savedNatural (columnSegment21T3072D10.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C1Details.part4 := savedNatural (columnSegment21T4096D10.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C1Details.part5 := savedNatural (columnSegment21T5120D10.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C1Details.part6 := savedNatural (columnSegment21T6144D10.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C1Details.part7 := savedNatural (columnSegment21T7168D10.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C1Details.part8 := savedNatural (columnSegment21T8192D10.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C1Details.part9 := savedNatural (columnSegment21T9216D10.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C1Details.part10 := savedNatural (columnSegment21T10240D10.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C1Details.part11 := savedNatural (columnSegment21T11264D10.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C1Details.part12 := savedNatural (columnSegment21T12288D10.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C1Details.part13 := savedNatural (columnSegment21T13312D10.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C1Details.part14 := savedNatural (columnSegment21T14336D10.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C1Details.part15 := savedNatural (columnSegment21T15360D10.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C1Details.part16 := savedNatural (columnSegment21T16384D10.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C1Details.part17 := savedNatural (columnSegment21T17408D10.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C1Details.part18 := savedNatural (columnSegment21T18432D10.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C1Details.part19 := savedNatural (columnSegment21T19456D10.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C1Details.part20 := savedNatural (columnSegment21T20480D10.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C1Details.part21 := savedNatural (columnSegment21T21504D10.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C1Details.part22 := savedNatural (columnSegment21T22528D10.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C1Details.part23 := savedNatural (columnSegment21T23552D10.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C1Details.part24 := savedNatural (columnSegment21T24576D10.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C1Details.part25 := savedNatural (columnSegment21T25600D10.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C1Details.part26 := savedNatural (columnSegment21T26624D10.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C1Details.part27 := savedNatural (columnSegment21T27648D10.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C1Details.part28 := savedNatural (columnSegment21T28672D10.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C1Details.part29 := savedNatural (columnSegment21T29696D10.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C1Details.part30 := savedNatural (columnSegment21T30720D10.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C1Details.part31 := savedNatural (columnSegment21T31744D10.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C1Details.part32 := savedNatural (columnSegment21T32768D10.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C1Details.part33 := savedNatural (columnSegment21T33792D10.data 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C1Details.assembled : AtomColumn grid21 16 0 2 :=
  assembleSegments21 (by decide) part0 part1 part2 part3 part4 part5 part6 part7 part8 part9 part10 part11 part12 part13 part14 part15 part16 part17 part18 part19 part20 part21 part22 part23 part24 part25 part26 part27 part28 part29 part30 part31 part32 part33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C1Details.numeral := savedNatural assembled.data

noncomputable def compactColumn21A2 : AtomColumn grid21 16 0 2 :=
  memoColumn assembled numeral

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourcePackedColumn21C10Details
end SourcePackedColumn21C10Details
open SourcePackedColumn21C10Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C10Details.part0 := savedNatural (columnSegment21T0D10.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C10Details.part1 := savedNatural (columnSegment21T1024D10.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C10Details.part2 := savedNatural (columnSegment21T2048D10.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C10Details.part3 := savedNatural (columnSegment21T3072D10.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C10Details.part4 := savedNatural (columnSegment21T4096D10.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C10Details.part5 := savedNatural (columnSegment21T5120D10.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C10Details.part6 := savedNatural (columnSegment21T6144D10.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C10Details.part7 := savedNatural (columnSegment21T7168D10.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C10Details.part8 := savedNatural (columnSegment21T8192D10.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C10Details.part9 := savedNatural (columnSegment21T9216D10.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C10Details.part10 := savedNatural (columnSegment21T10240D10.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C10Details.part11 := savedNatural (columnSegment21T11264D10.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C10Details.part12 := savedNatural (columnSegment21T12288D10.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C10Details.part13 := savedNatural (columnSegment21T13312D10.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C10Details.part14 := savedNatural (columnSegment21T14336D10.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C10Details.part15 := savedNatural (columnSegment21T15360D10.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C10Details.part16 := savedNatural (columnSegment21T16384D10.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C10Details.part17 := savedNatural (columnSegment21T17408D10.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C10Details.part18 := savedNatural (columnSegment21T18432D10.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C10Details.part19 := savedNatural (columnSegment21T19456D10.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C10Details.part20 := savedNatural (columnSegment21T20480D10.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C10Details.part21 := savedNatural (columnSegment21T21504D10.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C10Details.part22 := savedNatural (columnSegment21T22528D10.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C10Details.part23 := savedNatural (columnSegment21T23552D10.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C10Details.part24 := savedNatural (columnSegment21T24576D10.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C10Details.part25 := savedNatural (columnSegment21T25600D10.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C10Details.part26 := savedNatural (columnSegment21T26624D10.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C10Details.part27 := savedNatural (columnSegment21T27648D10.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C10Details.part28 := savedNatural (columnSegment21T28672D10.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C10Details.part29 := savedNatural (columnSegment21T29696D10.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C10Details.part30 := savedNatural (columnSegment21T30720D10.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C10Details.part31 := savedNatural (columnSegment21T31744D10.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C10Details.part32 := savedNatural (columnSegment21T32768D10.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C10Details.part33 := savedNatural (columnSegment21T33792D10.data 19)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C10Details.assembled : AtomColumn grid21 16 0 19 :=
  assembleSegments21 (by decide) part0 part1 part2 part3 part4 part5 part6 part7 part8 part9 part10 part11 part12 part13 part14 part15 part16 part17 part18 part19 part20 part21 part22 part23 part24 part25 part26 part27 part28 part29 part30 part31 part32 part33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C10Details.numeral := savedNatural assembled.data

noncomputable def compactColumn21A19 : AtomColumn grid21 16 0 19 :=
  memoColumn assembled numeral

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourcePackedColumn21C11Details
end SourcePackedColumn21C11Details
open SourcePackedColumn21C11Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C11Details.part0 := savedNatural (columnSegment21T0D10.data 20)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C11Details.part1 := savedNatural (columnSegment21T1024D10.data 20)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C11Details.part2 := savedNatural (columnSegment21T2048D10.data 20)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C11Details.part3 := savedNatural (columnSegment21T3072D10.data 20)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C11Details.part4 := savedNatural (columnSegment21T4096D10.data 20)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C11Details.part5 := savedNatural (columnSegment21T5120D10.data 20)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C11Details.part6 := savedNatural (columnSegment21T6144D10.data 20)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C11Details.part7 := savedNatural (columnSegment21T7168D10.data 20)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C11Details.part8 := savedNatural (columnSegment21T8192D10.data 20)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C11Details.part9 := savedNatural (columnSegment21T9216D10.data 20)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C11Details.part10 := savedNatural (columnSegment21T10240D10.data 20)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C11Details.part11 := savedNatural (columnSegment21T11264D10.data 20)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C11Details.part12 := savedNatural (columnSegment21T12288D10.data 20)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C11Details.part13 := savedNatural (columnSegment21T13312D10.data 20)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C11Details.part14 := savedNatural (columnSegment21T14336D10.data 20)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C11Details.part15 := savedNatural (columnSegment21T15360D10.data 20)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C11Details.part16 := savedNatural (columnSegment21T16384D10.data 20)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C11Details.part17 := savedNatural (columnSegment21T17408D10.data 20)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C11Details.part18 := savedNatural (columnSegment21T18432D10.data 20)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C11Details.part19 := savedNatural (columnSegment21T19456D10.data 20)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C11Details.part20 := savedNatural (columnSegment21T20480D10.data 20)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C11Details.part21 := savedNatural (columnSegment21T21504D10.data 20)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C11Details.part22 := savedNatural (columnSegment21T22528D10.data 20)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C11Details.part23 := savedNatural (columnSegment21T23552D10.data 20)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C11Details.part24 := savedNatural (columnSegment21T24576D10.data 20)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C11Details.part25 := savedNatural (columnSegment21T25600D10.data 20)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C11Details.part26 := savedNatural (columnSegment21T26624D10.data 20)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C11Details.part27 := savedNatural (columnSegment21T27648D10.data 20)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C11Details.part28 := savedNatural (columnSegment21T28672D10.data 20)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C11Details.part29 := savedNatural (columnSegment21T29696D10.data 20)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C11Details.part30 := savedNatural (columnSegment21T30720D10.data 20)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C11Details.part31 := savedNatural (columnSegment21T31744D10.data 20)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C11Details.part32 := savedNatural (columnSegment21T32768D10.data 20)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C11Details.part33 := savedNatural (columnSegment21T33792D10.data 20)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C11Details.assembled : AtomColumn grid21 16 0 20 :=
  assembleSegments21 (by decide) part0 part1 part2 part3 part4 part5 part6 part7 part8 part9 part10 part11 part12 part13 part14 part15 part16 part17 part18 part19 part20 part21 part22 part23 part24 part25 part26 part27 part28 part29 part30 part31 part32 part33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C11Details.numeral := savedNatural assembled.data

noncomputable def compactColumn21A20 : AtomColumn grid21 16 0 20 :=
  memoColumn assembled numeral

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourcePackedColumn21C2Details
end SourcePackedColumn21C2Details
open SourcePackedColumn21C2Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C2Details.part0 := savedNatural (columnSegment21T0D10.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C2Details.part1 := savedNatural (columnSegment21T1024D10.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C2Details.part2 := savedNatural (columnSegment21T2048D10.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C2Details.part3 := savedNatural (columnSegment21T3072D10.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C2Details.part4 := savedNatural (columnSegment21T4096D10.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C2Details.part5 := savedNatural (columnSegment21T5120D10.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C2Details.part6 := savedNatural (columnSegment21T6144D10.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C2Details.part7 := savedNatural (columnSegment21T7168D10.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C2Details.part8 := savedNatural (columnSegment21T8192D10.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C2Details.part9 := savedNatural (columnSegment21T9216D10.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C2Details.part10 := savedNatural (columnSegment21T10240D10.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C2Details.part11 := savedNatural (columnSegment21T11264D10.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C2Details.part12 := savedNatural (columnSegment21T12288D10.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C2Details.part13 := savedNatural (columnSegment21T13312D10.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C2Details.part14 := savedNatural (columnSegment21T14336D10.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C2Details.part15 := savedNatural (columnSegment21T15360D10.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C2Details.part16 := savedNatural (columnSegment21T16384D10.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C2Details.part17 := savedNatural (columnSegment21T17408D10.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C2Details.part18 := savedNatural (columnSegment21T18432D10.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C2Details.part19 := savedNatural (columnSegment21T19456D10.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C2Details.part20 := savedNatural (columnSegment21T20480D10.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C2Details.part21 := savedNatural (columnSegment21T21504D10.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C2Details.part22 := savedNatural (columnSegment21T22528D10.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C2Details.part23 := savedNatural (columnSegment21T23552D10.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C2Details.part24 := savedNatural (columnSegment21T24576D10.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C2Details.part25 := savedNatural (columnSegment21T25600D10.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C2Details.part26 := savedNatural (columnSegment21T26624D10.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C2Details.part27 := savedNatural (columnSegment21T27648D10.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C2Details.part28 := savedNatural (columnSegment21T28672D10.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C2Details.part29 := savedNatural (columnSegment21T29696D10.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C2Details.part30 := savedNatural (columnSegment21T30720D10.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C2Details.part31 := savedNatural (columnSegment21T31744D10.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C2Details.part32 := savedNatural (columnSegment21T32768D10.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C2Details.part33 := savedNatural (columnSegment21T33792D10.data 4)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C2Details.assembled : AtomColumn grid21 16 0 4 :=
  assembleSegments21 (by decide) part0 part1 part2 part3 part4 part5 part6 part7 part8 part9 part10 part11 part12 part13 part14 part15 part16 part17 part18 part19 part20 part21 part22 part23 part24 part25 part26 part27 part28 part29 part30 part31 part32 part33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C2Details.numeral := savedNatural assembled.data

noncomputable def compactColumn21A4 : AtomColumn grid21 16 0 4 :=
  memoColumn assembled numeral

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourcePackedColumn21C3Details
end SourcePackedColumn21C3Details
open SourcePackedColumn21C3Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C3Details.part0 := savedNatural (columnSegment21T0D10.data 5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C3Details.part1 := savedNatural (columnSegment21T1024D10.data 5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C3Details.part2 := savedNatural (columnSegment21T2048D10.data 5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C3Details.part3 := savedNatural (columnSegment21T3072D10.data 5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C3Details.part4 := savedNatural (columnSegment21T4096D10.data 5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C3Details.part5 := savedNatural (columnSegment21T5120D10.data 5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C3Details.part6 := savedNatural (columnSegment21T6144D10.data 5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C3Details.part7 := savedNatural (columnSegment21T7168D10.data 5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C3Details.part8 := savedNatural (columnSegment21T8192D10.data 5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C3Details.part9 := savedNatural (columnSegment21T9216D10.data 5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C3Details.part10 := savedNatural (columnSegment21T10240D10.data 5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C3Details.part11 := savedNatural (columnSegment21T11264D10.data 5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C3Details.part12 := savedNatural (columnSegment21T12288D10.data 5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C3Details.part13 := savedNatural (columnSegment21T13312D10.data 5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C3Details.part14 := savedNatural (columnSegment21T14336D10.data 5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C3Details.part15 := savedNatural (columnSegment21T15360D10.data 5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C3Details.part16 := savedNatural (columnSegment21T16384D10.data 5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C3Details.part17 := savedNatural (columnSegment21T17408D10.data 5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C3Details.part18 := savedNatural (columnSegment21T18432D10.data 5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C3Details.part19 := savedNatural (columnSegment21T19456D10.data 5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C3Details.part20 := savedNatural (columnSegment21T20480D10.data 5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C3Details.part21 := savedNatural (columnSegment21T21504D10.data 5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C3Details.part22 := savedNatural (columnSegment21T22528D10.data 5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C3Details.part23 := savedNatural (columnSegment21T23552D10.data 5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C3Details.part24 := savedNatural (columnSegment21T24576D10.data 5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C3Details.part25 := savedNatural (columnSegment21T25600D10.data 5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C3Details.part26 := savedNatural (columnSegment21T26624D10.data 5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C3Details.part27 := savedNatural (columnSegment21T27648D10.data 5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C3Details.part28 := savedNatural (columnSegment21T28672D10.data 5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C3Details.part29 := savedNatural (columnSegment21T29696D10.data 5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C3Details.part30 := savedNatural (columnSegment21T30720D10.data 5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C3Details.part31 := savedNatural (columnSegment21T31744D10.data 5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C3Details.part32 := savedNatural (columnSegment21T32768D10.data 5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C3Details.part33 := savedNatural (columnSegment21T33792D10.data 5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C3Details.assembled : AtomColumn grid21 16 0 5 :=
  assembleSegments21 (by decide) part0 part1 part2 part3 part4 part5 part6 part7 part8 part9 part10 part11 part12 part13 part14 part15 part16 part17 part18 part19 part20 part21 part22 part23 part24 part25 part26 part27 part28 part29 part30 part31 part32 part33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C3Details.numeral := savedNatural assembled.data

noncomputable def compactColumn21A5 : AtomColumn grid21 16 0 5 :=
  memoColumn assembled numeral

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourcePackedColumn21C4Details
end SourcePackedColumn21C4Details
open SourcePackedColumn21C4Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C4Details.part0 := savedNatural (columnSegment21T0D10.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C4Details.part1 := savedNatural (columnSegment21T1024D10.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C4Details.part2 := savedNatural (columnSegment21T2048D10.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C4Details.part3 := savedNatural (columnSegment21T3072D10.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C4Details.part4 := savedNatural (columnSegment21T4096D10.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C4Details.part5 := savedNatural (columnSegment21T5120D10.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C4Details.part6 := savedNatural (columnSegment21T6144D10.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C4Details.part7 := savedNatural (columnSegment21T7168D10.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C4Details.part8 := savedNatural (columnSegment21T8192D10.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C4Details.part9 := savedNatural (columnSegment21T9216D10.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C4Details.part10 := savedNatural (columnSegment21T10240D10.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C4Details.part11 := savedNatural (columnSegment21T11264D10.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C4Details.part12 := savedNatural (columnSegment21T12288D10.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C4Details.part13 := savedNatural (columnSegment21T13312D10.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C4Details.part14 := savedNatural (columnSegment21T14336D10.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C4Details.part15 := savedNatural (columnSegment21T15360D10.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C4Details.part16 := savedNatural (columnSegment21T16384D10.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C4Details.part17 := savedNatural (columnSegment21T17408D10.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C4Details.part18 := savedNatural (columnSegment21T18432D10.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C4Details.part19 := savedNatural (columnSegment21T19456D10.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C4Details.part20 := savedNatural (columnSegment21T20480D10.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C4Details.part21 := savedNatural (columnSegment21T21504D10.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C4Details.part22 := savedNatural (columnSegment21T22528D10.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C4Details.part23 := savedNatural (columnSegment21T23552D10.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C4Details.part24 := savedNatural (columnSegment21T24576D10.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C4Details.part25 := savedNatural (columnSegment21T25600D10.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C4Details.part26 := savedNatural (columnSegment21T26624D10.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C4Details.part27 := savedNatural (columnSegment21T27648D10.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C4Details.part28 := savedNatural (columnSegment21T28672D10.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C4Details.part29 := savedNatural (columnSegment21T29696D10.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C4Details.part30 := savedNatural (columnSegment21T30720D10.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C4Details.part31 := savedNatural (columnSegment21T31744D10.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C4Details.part32 := savedNatural (columnSegment21T32768D10.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C4Details.part33 := savedNatural (columnSegment21T33792D10.data 8)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C4Details.assembled : AtomColumn grid21 16 0 8 :=
  assembleSegments21 (by decide) part0 part1 part2 part3 part4 part5 part6 part7 part8 part9 part10 part11 part12 part13 part14 part15 part16 part17 part18 part19 part20 part21 part22 part23 part24 part25 part26 part27 part28 part29 part30 part31 part32 part33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C4Details.numeral := savedNatural assembled.data

noncomputable def compactColumn21A8 : AtomColumn grid21 16 0 8 :=
  memoColumn assembled numeral

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourcePackedColumn21C5Details
end SourcePackedColumn21C5Details
open SourcePackedColumn21C5Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C5Details.part0 := savedNatural (columnSegment21T0D10.data 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C5Details.part1 := savedNatural (columnSegment21T1024D10.data 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C5Details.part2 := savedNatural (columnSegment21T2048D10.data 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C5Details.part3 := savedNatural (columnSegment21T3072D10.data 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C5Details.part4 := savedNatural (columnSegment21T4096D10.data 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C5Details.part5 := savedNatural (columnSegment21T5120D10.data 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C5Details.part6 := savedNatural (columnSegment21T6144D10.data 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C5Details.part7 := savedNatural (columnSegment21T7168D10.data 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C5Details.part8 := savedNatural (columnSegment21T8192D10.data 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C5Details.part9 := savedNatural (columnSegment21T9216D10.data 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C5Details.part10 := savedNatural (columnSegment21T10240D10.data 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C5Details.part11 := savedNatural (columnSegment21T11264D10.data 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C5Details.part12 := savedNatural (columnSegment21T12288D10.data 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C5Details.part13 := savedNatural (columnSegment21T13312D10.data 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C5Details.part14 := savedNatural (columnSegment21T14336D10.data 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C5Details.part15 := savedNatural (columnSegment21T15360D10.data 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C5Details.part16 := savedNatural (columnSegment21T16384D10.data 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C5Details.part17 := savedNatural (columnSegment21T17408D10.data 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C5Details.part18 := savedNatural (columnSegment21T18432D10.data 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C5Details.part19 := savedNatural (columnSegment21T19456D10.data 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C5Details.part20 := savedNatural (columnSegment21T20480D10.data 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C5Details.part21 := savedNatural (columnSegment21T21504D10.data 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C5Details.part22 := savedNatural (columnSegment21T22528D10.data 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C5Details.part23 := savedNatural (columnSegment21T23552D10.data 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C5Details.part24 := savedNatural (columnSegment21T24576D10.data 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C5Details.part25 := savedNatural (columnSegment21T25600D10.data 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C5Details.part26 := savedNatural (columnSegment21T26624D10.data 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C5Details.part27 := savedNatural (columnSegment21T27648D10.data 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C5Details.part28 := savedNatural (columnSegment21T28672D10.data 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C5Details.part29 := savedNatural (columnSegment21T29696D10.data 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C5Details.part30 := savedNatural (columnSegment21T30720D10.data 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C5Details.part31 := savedNatural (columnSegment21T31744D10.data 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C5Details.part32 := savedNatural (columnSegment21T32768D10.data 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C5Details.part33 := savedNatural (columnSegment21T33792D10.data 10)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C5Details.assembled : AtomColumn grid21 16 0 10 :=
  assembleSegments21 (by decide) part0 part1 part2 part3 part4 part5 part6 part7 part8 part9 part10 part11 part12 part13 part14 part15 part16 part17 part18 part19 part20 part21 part22 part23 part24 part25 part26 part27 part28 part29 part30 part31 part32 part33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C5Details.numeral := savedNatural assembled.data

noncomputable def compactColumn21A10 : AtomColumn grid21 16 0 10 :=
  memoColumn assembled numeral

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourcePackedColumn21C6Details
end SourcePackedColumn21C6Details
open SourcePackedColumn21C6Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C6Details.part0 := savedNatural (columnSegment21T0D10.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C6Details.part1 := savedNatural (columnSegment21T1024D10.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C6Details.part2 := savedNatural (columnSegment21T2048D10.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C6Details.part3 := savedNatural (columnSegment21T3072D10.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C6Details.part4 := savedNatural (columnSegment21T4096D10.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C6Details.part5 := savedNatural (columnSegment21T5120D10.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C6Details.part6 := savedNatural (columnSegment21T6144D10.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C6Details.part7 := savedNatural (columnSegment21T7168D10.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C6Details.part8 := savedNatural (columnSegment21T8192D10.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C6Details.part9 := savedNatural (columnSegment21T9216D10.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C6Details.part10 := savedNatural (columnSegment21T10240D10.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C6Details.part11 := savedNatural (columnSegment21T11264D10.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C6Details.part12 := savedNatural (columnSegment21T12288D10.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C6Details.part13 := savedNatural (columnSegment21T13312D10.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C6Details.part14 := savedNatural (columnSegment21T14336D10.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C6Details.part15 := savedNatural (columnSegment21T15360D10.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C6Details.part16 := savedNatural (columnSegment21T16384D10.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C6Details.part17 := savedNatural (columnSegment21T17408D10.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C6Details.part18 := savedNatural (columnSegment21T18432D10.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C6Details.part19 := savedNatural (columnSegment21T19456D10.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C6Details.part20 := savedNatural (columnSegment21T20480D10.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C6Details.part21 := savedNatural (columnSegment21T21504D10.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C6Details.part22 := savedNatural (columnSegment21T22528D10.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C6Details.part23 := savedNatural (columnSegment21T23552D10.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C6Details.part24 := savedNatural (columnSegment21T24576D10.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C6Details.part25 := savedNatural (columnSegment21T25600D10.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C6Details.part26 := savedNatural (columnSegment21T26624D10.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C6Details.part27 := savedNatural (columnSegment21T27648D10.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C6Details.part28 := savedNatural (columnSegment21T28672D10.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C6Details.part29 := savedNatural (columnSegment21T29696D10.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C6Details.part30 := savedNatural (columnSegment21T30720D10.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C6Details.part31 := savedNatural (columnSegment21T31744D10.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C6Details.part32 := savedNatural (columnSegment21T32768D10.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C6Details.part33 := savedNatural (columnSegment21T33792D10.data 11)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C6Details.assembled : AtomColumn grid21 16 0 11 :=
  assembleSegments21 (by decide) part0 part1 part2 part3 part4 part5 part6 part7 part8 part9 part10 part11 part12 part13 part14 part15 part16 part17 part18 part19 part20 part21 part22 part23 part24 part25 part26 part27 part28 part29 part30 part31 part32 part33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C6Details.numeral := savedNatural assembled.data

noncomputable def compactColumn21A11 : AtomColumn grid21 16 0 11 :=
  memoColumn assembled numeral

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourcePackedColumn21C7Details
end SourcePackedColumn21C7Details
open SourcePackedColumn21C7Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C7Details.part0 := savedNatural (columnSegment21T0D10.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C7Details.part1 := savedNatural (columnSegment21T1024D10.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C7Details.part2 := savedNatural (columnSegment21T2048D10.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C7Details.part3 := savedNatural (columnSegment21T3072D10.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C7Details.part4 := savedNatural (columnSegment21T4096D10.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C7Details.part5 := savedNatural (columnSegment21T5120D10.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C7Details.part6 := savedNatural (columnSegment21T6144D10.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C7Details.part7 := savedNatural (columnSegment21T7168D10.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C7Details.part8 := savedNatural (columnSegment21T8192D10.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C7Details.part9 := savedNatural (columnSegment21T9216D10.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C7Details.part10 := savedNatural (columnSegment21T10240D10.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C7Details.part11 := savedNatural (columnSegment21T11264D10.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C7Details.part12 := savedNatural (columnSegment21T12288D10.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C7Details.part13 := savedNatural (columnSegment21T13312D10.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C7Details.part14 := savedNatural (columnSegment21T14336D10.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C7Details.part15 := savedNatural (columnSegment21T15360D10.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C7Details.part16 := savedNatural (columnSegment21T16384D10.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C7Details.part17 := savedNatural (columnSegment21T17408D10.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C7Details.part18 := savedNatural (columnSegment21T18432D10.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C7Details.part19 := savedNatural (columnSegment21T19456D10.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C7Details.part20 := savedNatural (columnSegment21T20480D10.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C7Details.part21 := savedNatural (columnSegment21T21504D10.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C7Details.part22 := savedNatural (columnSegment21T22528D10.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C7Details.part23 := savedNatural (columnSegment21T23552D10.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C7Details.part24 := savedNatural (columnSegment21T24576D10.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C7Details.part25 := savedNatural (columnSegment21T25600D10.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C7Details.part26 := savedNatural (columnSegment21T26624D10.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C7Details.part27 := savedNatural (columnSegment21T27648D10.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C7Details.part28 := savedNatural (columnSegment21T28672D10.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C7Details.part29 := savedNatural (columnSegment21T29696D10.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C7Details.part30 := savedNatural (columnSegment21T30720D10.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C7Details.part31 := savedNatural (columnSegment21T31744D10.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C7Details.part32 := savedNatural (columnSegment21T32768D10.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C7Details.part33 := savedNatural (columnSegment21T33792D10.data 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C7Details.assembled : AtomColumn grid21 16 0 13 :=
  assembleSegments21 (by decide) part0 part1 part2 part3 part4 part5 part6 part7 part8 part9 part10 part11 part12 part13 part14 part15 part16 part17 part18 part19 part20 part21 part22 part23 part24 part25 part26 part27 part28 part29 part30 part31 part32 part33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C7Details.numeral := savedNatural assembled.data

noncomputable def compactColumn21A13 : AtomColumn grid21 16 0 13 :=
  memoColumn assembled numeral

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourcePackedColumn21C8Details
end SourcePackedColumn21C8Details
open SourcePackedColumn21C8Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C8Details.part0 := savedNatural (columnSegment21T0D10.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C8Details.part1 := savedNatural (columnSegment21T1024D10.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C8Details.part2 := savedNatural (columnSegment21T2048D10.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C8Details.part3 := savedNatural (columnSegment21T3072D10.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C8Details.part4 := savedNatural (columnSegment21T4096D10.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C8Details.part5 := savedNatural (columnSegment21T5120D10.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C8Details.part6 := savedNatural (columnSegment21T6144D10.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C8Details.part7 := savedNatural (columnSegment21T7168D10.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C8Details.part8 := savedNatural (columnSegment21T8192D10.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C8Details.part9 := savedNatural (columnSegment21T9216D10.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C8Details.part10 := savedNatural (columnSegment21T10240D10.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C8Details.part11 := savedNatural (columnSegment21T11264D10.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C8Details.part12 := savedNatural (columnSegment21T12288D10.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C8Details.part13 := savedNatural (columnSegment21T13312D10.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C8Details.part14 := savedNatural (columnSegment21T14336D10.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C8Details.part15 := savedNatural (columnSegment21T15360D10.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C8Details.part16 := savedNatural (columnSegment21T16384D10.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C8Details.part17 := savedNatural (columnSegment21T17408D10.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C8Details.part18 := savedNatural (columnSegment21T18432D10.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C8Details.part19 := savedNatural (columnSegment21T19456D10.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C8Details.part20 := savedNatural (columnSegment21T20480D10.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C8Details.part21 := savedNatural (columnSegment21T21504D10.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C8Details.part22 := savedNatural (columnSegment21T22528D10.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C8Details.part23 := savedNatural (columnSegment21T23552D10.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C8Details.part24 := savedNatural (columnSegment21T24576D10.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C8Details.part25 := savedNatural (columnSegment21T25600D10.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C8Details.part26 := savedNatural (columnSegment21T26624D10.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C8Details.part27 := savedNatural (columnSegment21T27648D10.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C8Details.part28 := savedNatural (columnSegment21T28672D10.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C8Details.part29 := savedNatural (columnSegment21T29696D10.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C8Details.part30 := savedNatural (columnSegment21T30720D10.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C8Details.part31 := savedNatural (columnSegment21T31744D10.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C8Details.part32 := savedNatural (columnSegment21T32768D10.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C8Details.part33 := savedNatural (columnSegment21T33792D10.data 16)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C8Details.assembled : AtomColumn grid21 16 0 16 :=
  assembleSegments21 (by decide) part0 part1 part2 part3 part4 part5 part6 part7 part8 part9 part10 part11 part12 part13 part14 part15 part16 part17 part18 part19 part20 part21 part22 part23 part24 part25 part26 part27 part28 part29 part30 part31 part32 part33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C8Details.numeral := savedNatural assembled.data

noncomputable def compactColumn21A16 : AtomColumn grid21 16 0 16 :=
  memoColumn assembled numeral

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourcePackedColumn21C9Details
end SourcePackedColumn21C9Details
open SourcePackedColumn21C9Details

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C9Details.part0 := savedNatural (columnSegment21T0D10.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C9Details.part1 := savedNatural (columnSegment21T1024D10.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C9Details.part2 := savedNatural (columnSegment21T2048D10.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C9Details.part3 := savedNatural (columnSegment21T3072D10.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C9Details.part4 := savedNatural (columnSegment21T4096D10.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C9Details.part5 := savedNatural (columnSegment21T5120D10.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C9Details.part6 := savedNatural (columnSegment21T6144D10.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C9Details.part7 := savedNatural (columnSegment21T7168D10.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C9Details.part8 := savedNatural (columnSegment21T8192D10.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C9Details.part9 := savedNatural (columnSegment21T9216D10.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C9Details.part10 := savedNatural (columnSegment21T10240D10.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C9Details.part11 := savedNatural (columnSegment21T11264D10.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C9Details.part12 := savedNatural (columnSegment21T12288D10.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C9Details.part13 := savedNatural (columnSegment21T13312D10.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C9Details.part14 := savedNatural (columnSegment21T14336D10.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C9Details.part15 := savedNatural (columnSegment21T15360D10.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C9Details.part16 := savedNatural (columnSegment21T16384D10.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C9Details.part17 := savedNatural (columnSegment21T17408D10.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C9Details.part18 := savedNatural (columnSegment21T18432D10.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C9Details.part19 := savedNatural (columnSegment21T19456D10.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C9Details.part20 := savedNatural (columnSegment21T20480D10.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C9Details.part21 := savedNatural (columnSegment21T21504D10.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C9Details.part22 := savedNatural (columnSegment21T22528D10.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C9Details.part23 := savedNatural (columnSegment21T23552D10.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C9Details.part24 := savedNatural (columnSegment21T24576D10.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C9Details.part25 := savedNatural (columnSegment21T25600D10.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C9Details.part26 := savedNatural (columnSegment21T26624D10.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C9Details.part27 := savedNatural (columnSegment21T27648D10.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C9Details.part28 := savedNatural (columnSegment21T28672D10.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C9Details.part29 := savedNatural (columnSegment21T29696D10.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C9Details.part30 := savedNatural (columnSegment21T30720D10.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C9Details.part31 := savedNatural (columnSegment21T31744D10.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C9Details.part32 := savedNatural (columnSegment21T32768D10.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C9Details.part33 := savedNatural (columnSegment21T33792D10.data 17)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C9Details.assembled : AtomColumn grid21 16 0 17 :=
  assembleSegments21 (by decide) part0 part1 part2 part3 part4 part5 part6 part7 part8 part9 part10 part11 part12 part13 part14 part15 part16 part17 part18 part19 part20 part21 part22 part23 part24 part25 part26 part27 part28 part29 part30 part31 part32 part33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private noncomputable def SourcePackedColumn21C9Details.numeral := savedNatural assembled.data

noncomputable def compactColumn21A17 : AtomColumn grid21 16 0 17 :=
  memoColumn assembled numeral

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

namespace SourceSortedRow21D1Details
end SourceSortedRow21D1Details
open SourceSortedRow21D1Details

private noncomputable def SourceSortedRow21D1Details.columns : (a : ℕ) → Option (AtomColumn grid21 16 0 a)
  | 1 => some compactColumn21A1
  | 2 => some compactColumn21A2
  | 4 => some compactColumn21A4
  | 5 => some compactColumn21A5
  | 8 => some compactColumn21A8
  | 10 => some compactColumn21A10
  | 11 => some compactColumn21A11
  | 13 => some compactColumn21A13
  | 16 => some compactColumn21A16
  | 17 => some compactColumn21A17
  | 19 => some compactColumn21A19
  | 20 => some compactColumn21A20
  | _ => none

noncomputable def row21_1 : GridRow grid21 1 :=
  initialFromSource grid21 (sourceFromColumns columnSegment21T0D16 columns) (by decide)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

noncomputable def cyclotomicPoint21D2 (t : ℕ) : ℕ :=
  GroupProduct.signedPoint Cyclotomic21.plan (26*gridSpan grid21 2) t row21_1.data row21_1.data true

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue21D2T0 := savedNatural (cyclotomicPoint21D2 0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue21D2T1 := savedNatural (cyclotomicPoint21D2 1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue21D2T2 := savedNatural (cyclotomicPoint21D2 2)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue21D2T15 := savedNatural (cyclotomicPoint21D2 15)

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.ScalarLayers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue21D2T6 := savedNatural (cyclotomicPoint21D2 6)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue21D2T7 := savedNatural (cyclotomicPoint21D2 7)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def cyclotomicValue21D2T8 := savedNatural (cyclotomicPoint21D2 8)

end Goldbach.SmallCompositeAP.SortedRows
end
