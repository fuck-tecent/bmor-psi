import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources1
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources111
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources114
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources127
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources14
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources20
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources24
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources29
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources30
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources31
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources34
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources37
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources48
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources49
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources52
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources6
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources69
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources7
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources71
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources8
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources81
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources82
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources83
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources84
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources86
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources88
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources89
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources92
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources93
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources95
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources96
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources97

section
namespace Goldbach.SmallCompositeAP

namespace SourceBinMomentCase9C0P0S1Details
end SourceBinMomentCase9C0P0S1Details
open SourceBinMomentCase9C0P0S1Details

private noncomputable def SourceBinMomentCase9C0P0S1Details.binValues9C0P0S1 : Fin 7 → Bool → ℕ
  | ⟨0,_⟩,false => binMoment9C0P0S1K1False.val
  | ⟨0,_⟩,true => binMoment9C0P0S1K1True.val
  | ⟨1,_⟩,false => binMoment9C0P0S1K2False.val
  | ⟨1,_⟩,true => binMoment9C0P0S1K2True.val
  | ⟨2,_⟩,false => binMoment9C0P0S1K3False.val
  | ⟨2,_⟩,true => binMoment9C0P0S1K3True.val
  | ⟨3,_⟩,false => binMoment9C0P0S1K4False.val
  | ⟨3,_⟩,true => binMoment9C0P0S1K4True.val
  | ⟨4,_⟩,false => binMoment9C0P0S1K5False.val
  | ⟨4,_⟩,true => binMoment9C0P0S1K5True.val
  | ⟨5,_⟩,false => binMoment9C0P0S1K6False.val
  | ⟨5,_⟩,true => binMoment9C0P0S1K6True.val
  | ⟨6,_⟩,false => binMoment9C0P0S1K7False.val
  | ⟨6,_⟩,true => binMoment9C0P0S1K7True.val
  | ⟨i+7,h⟩,_ => False.elim (by omega)

private theorem SourceBinMomentCase9C0P0S1Details.agrees (m : Fin 7) (v : Bool) : binValues9C0P0S1 m v=binSample9 (verifiedFamily9.rows m) 0 0 1 v := by
  match m,v with
  | ⟨0,_⟩,false => exact binMoment9C0P0S1K1False.property
  | ⟨0,_⟩,true => exact binMoment9C0P0S1K1True.property
  | ⟨1,_⟩,false => exact binMoment9C0P0S1K2False.property
  | ⟨1,_⟩,true => exact binMoment9C0P0S1K2True.property
  | ⟨2,_⟩,false => exact binMoment9C0P0S1K3False.property
  | ⟨2,_⟩,true => exact binMoment9C0P0S1K3True.property
  | ⟨3,_⟩,false => exact binMoment9C0P0S1K4False.property
  | ⟨3,_⟩,true => exact binMoment9C0P0S1K4True.property
  | ⟨4,_⟩,false => exact binMoment9C0P0S1K5False.property
  | ⟨4,_⟩,true => exact binMoment9C0P0S1K5True.property
  | ⟨5,_⟩,false => exact binMoment9C0P0S1K6False.property
  | ⟨5,_⟩,true => exact binMoment9C0P0S1K6True.property
  | ⟨6,_⟩,false => exact binMoment9C0P0S1K7False.property
  | ⟨6,_⟩,true => exact binMoment9C0P0S1K7True.property
  | ⟨i+7,h⟩,_ => exact False.elim (by omega)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem binMomentCase9C0P0S1 (u : Bool) : BinCheck9 (binBatches9 verifiedFamily9 0) 0 1 u := by
  apply binCheckOfSamples9 verifiedFamily9 0 0 1 u (binWindowTarget9P0S1 u) binValues9C0P0S1 agrees
  cases u <;> decide +kernel

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceBinMomentCase9C0P2S2Details
end SourceBinMomentCase9C0P2S2Details
open SourceBinMomentCase9C0P2S2Details

private noncomputable def SourceBinMomentCase9C0P2S2Details.binValues9C0P2S2 : Fin 7 → Bool → ℕ
  | ⟨0,_⟩,false => binMoment9C0P2S2K1False.val
  | ⟨0,_⟩,true => binMoment9C0P2S2K1True.val
  | ⟨1,_⟩,false => binMoment9C0P2S2K2False.val
  | ⟨1,_⟩,true => binMoment9C0P2S2K2True.val
  | ⟨2,_⟩,false => binMoment9C0P2S2K3False.val
  | ⟨2,_⟩,true => binMoment9C0P2S2K3True.val
  | ⟨3,_⟩,false => binMoment9C0P2S2K4False.val
  | ⟨3,_⟩,true => binMoment9C0P2S2K4True.val
  | ⟨4,_⟩,false => binMoment9C0P2S2K5False.val
  | ⟨4,_⟩,true => binMoment9C0P2S2K5True.val
  | ⟨5,_⟩,false => binMoment9C0P2S2K6False.val
  | ⟨5,_⟩,true => binMoment9C0P2S2K6True.val
  | ⟨6,_⟩,false => binMoment9C0P2S2K7False.val
  | ⟨6,_⟩,true => binMoment9C0P2S2K7True.val
  | ⟨i+7,h⟩,_ => False.elim (by omega)

private theorem SourceBinMomentCase9C0P2S2Details.agrees (m : Fin 7) (v : Bool) : binValues9C0P2S2 m v=binSample9 (verifiedFamily9.rows m) 0 2 2 v := by
  match m,v with
  | ⟨0,_⟩,false => exact binMoment9C0P2S2K1False.property
  | ⟨0,_⟩,true => exact binMoment9C0P2S2K1True.property
  | ⟨1,_⟩,false => exact binMoment9C0P2S2K2False.property
  | ⟨1,_⟩,true => exact binMoment9C0P2S2K2True.property
  | ⟨2,_⟩,false => exact binMoment9C0P2S2K3False.property
  | ⟨2,_⟩,true => exact binMoment9C0P2S2K3True.property
  | ⟨3,_⟩,false => exact binMoment9C0P2S2K4False.property
  | ⟨3,_⟩,true => exact binMoment9C0P2S2K4True.property
  | ⟨4,_⟩,false => exact binMoment9C0P2S2K5False.property
  | ⟨4,_⟩,true => exact binMoment9C0P2S2K5True.property
  | ⟨5,_⟩,false => exact binMoment9C0P2S2K6False.property
  | ⟨5,_⟩,true => exact binMoment9C0P2S2K6True.property
  | ⟨6,_⟩,false => exact binMoment9C0P2S2K7False.property
  | ⟨6,_⟩,true => exact binMoment9C0P2S2K7True.property
  | ⟨i+7,h⟩,_ => exact False.elim (by omega)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem binMomentCase9C0P2S2 (u : Bool) : BinCheck9 (binBatches9 verifiedFamily9 0) 2 2 u := by
  apply binCheckOfSamples9 verifiedFamily9 0 2 2 u (binWindowTarget9P2S2 u) binValues9C0P2S2 agrees
  cases u <;> decide +kernel

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceBinMomentCase9C1P0S1Details
end SourceBinMomentCase9C1P0S1Details
open SourceBinMomentCase9C1P0S1Details

private noncomputable def SourceBinMomentCase9C1P0S1Details.binValues9C1P0S1 : Fin 7 → Bool → ℕ
  | ⟨0,_⟩,false => binMoment9C1P0S1K1False.val
  | ⟨0,_⟩,true => binMoment9C1P0S1K1True.val
  | ⟨1,_⟩,false => binMoment9C1P0S1K2False.val
  | ⟨1,_⟩,true => binMoment9C1P0S1K2True.val
  | ⟨2,_⟩,false => binMoment9C1P0S1K3False.val
  | ⟨2,_⟩,true => binMoment9C1P0S1K3True.val
  | ⟨3,_⟩,false => binMoment9C1P0S1K4False.val
  | ⟨3,_⟩,true => binMoment9C1P0S1K4True.val
  | ⟨4,_⟩,false => binMoment9C1P0S1K5False.val
  | ⟨4,_⟩,true => binMoment9C1P0S1K5True.val
  | ⟨5,_⟩,false => binMoment9C1P0S1K6False.val
  | ⟨5,_⟩,true => binMoment9C1P0S1K6True.val
  | ⟨6,_⟩,false => binMoment9C1P0S1K7False.val
  | ⟨6,_⟩,true => binMoment9C1P0S1K7True.val
  | ⟨i+7,h⟩,_ => False.elim (by omega)

private theorem SourceBinMomentCase9C1P0S1Details.agrees (m : Fin 7) (v : Bool) : binValues9C1P0S1 m v=binSample9 (verifiedFamily9.rows m) 1 0 1 v := by
  match m,v with
  | ⟨0,_⟩,false => exact binMoment9C1P0S1K1False.property
  | ⟨0,_⟩,true => exact binMoment9C1P0S1K1True.property
  | ⟨1,_⟩,false => exact binMoment9C1P0S1K2False.property
  | ⟨1,_⟩,true => exact binMoment9C1P0S1K2True.property
  | ⟨2,_⟩,false => exact binMoment9C1P0S1K3False.property
  | ⟨2,_⟩,true => exact binMoment9C1P0S1K3True.property
  | ⟨3,_⟩,false => exact binMoment9C1P0S1K4False.property
  | ⟨3,_⟩,true => exact binMoment9C1P0S1K4True.property
  | ⟨4,_⟩,false => exact binMoment9C1P0S1K5False.property
  | ⟨4,_⟩,true => exact binMoment9C1P0S1K5True.property
  | ⟨5,_⟩,false => exact binMoment9C1P0S1K6False.property
  | ⟨5,_⟩,true => exact binMoment9C1P0S1K6True.property
  | ⟨6,_⟩,false => exact binMoment9C1P0S1K7False.property
  | ⟨6,_⟩,true => exact binMoment9C1P0S1K7True.property
  | ⟨i+7,h⟩,_ => exact False.elim (by omega)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem binMomentCase9C1P0S1 (u : Bool) : BinCheck9 (binBatches9 verifiedFamily9 1) 0 1 u := by
  apply binCheckOfSamples9 verifiedFamily9 1 0 1 u (binWindowTarget9P0S1 u) binValues9C1P0S1 agrees
  cases u <;> decide +kernel

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceBinMomentCase9C1P1S0Details
end SourceBinMomentCase9C1P1S0Details
open SourceBinMomentCase9C1P1S0Details

private noncomputable def SourceBinMomentCase9C1P1S0Details.binValues9C1P1S0 : Fin 7 → Bool → ℕ
  | ⟨0,_⟩,false => binMoment9C1P1S0K1False.val
  | ⟨0,_⟩,true => binMoment9C1P1S0K1True.val
  | ⟨1,_⟩,false => binMoment9C1P1S0K2False.val
  | ⟨1,_⟩,true => binMoment9C1P1S0K2True.val
  | ⟨2,_⟩,false => binMoment9C1P1S0K3False.val
  | ⟨2,_⟩,true => binMoment9C1P1S0K3True.val
  | ⟨3,_⟩,false => binMoment9C1P1S0K4False.val
  | ⟨3,_⟩,true => binMoment9C1P1S0K4True.val
  | ⟨4,_⟩,false => binMoment9C1P1S0K5False.val
  | ⟨4,_⟩,true => binMoment9C1P1S0K5True.val
  | ⟨5,_⟩,false => binMoment9C1P1S0K6False.val
  | ⟨5,_⟩,true => binMoment9C1P1S0K6True.val
  | ⟨6,_⟩,false => binMoment9C1P1S0K7False.val
  | ⟨6,_⟩,true => binMoment9C1P1S0K7True.val
  | ⟨i+7,h⟩,_ => False.elim (by omega)

private theorem SourceBinMomentCase9C1P1S0Details.agrees (m : Fin 7) (v : Bool) : binValues9C1P1S0 m v=binSample9 (verifiedFamily9.rows m) 1 1 0 v := by
  match m,v with
  | ⟨0,_⟩,false => exact binMoment9C1P1S0K1False.property
  | ⟨0,_⟩,true => exact binMoment9C1P1S0K1True.property
  | ⟨1,_⟩,false => exact binMoment9C1P1S0K2False.property
  | ⟨1,_⟩,true => exact binMoment9C1P1S0K2True.property
  | ⟨2,_⟩,false => exact binMoment9C1P1S0K3False.property
  | ⟨2,_⟩,true => exact binMoment9C1P1S0K3True.property
  | ⟨3,_⟩,false => exact binMoment9C1P1S0K4False.property
  | ⟨3,_⟩,true => exact binMoment9C1P1S0K4True.property
  | ⟨4,_⟩,false => exact binMoment9C1P1S0K5False.property
  | ⟨4,_⟩,true => exact binMoment9C1P1S0K5True.property
  | ⟨5,_⟩,false => exact binMoment9C1P1S0K6False.property
  | ⟨5,_⟩,true => exact binMoment9C1P1S0K6True.property
  | ⟨6,_⟩,false => exact binMoment9C1P1S0K7False.property
  | ⟨6,_⟩,true => exact binMoment9C1P1S0K7True.property
  | ⟨i+7,h⟩,_ => exact False.elim (by omega)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem binMomentCase9C1P1S0 (u : Bool) : BinCheck9 (binBatches9 verifiedFamily9 1) 1 0 u := by
  apply binCheckOfSamples9 verifiedFamily9 1 1 0 u (binWindowTarget9P1S0 u) binValues9C1P1S0 agrees
  cases u <;> decide +kernel

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceBinMomentCase9C1P1S1Details
end SourceBinMomentCase9C1P1S1Details
open SourceBinMomentCase9C1P1S1Details

private noncomputable def SourceBinMomentCase9C1P1S1Details.binValues9C1P1S1 : Fin 7 → Bool → ℕ
  | ⟨0,_⟩,false => binMoment9C1P1S1K1False.val
  | ⟨0,_⟩,true => binMoment9C1P1S1K1True.val
  | ⟨1,_⟩,false => binMoment9C1P1S1K2False.val
  | ⟨1,_⟩,true => binMoment9C1P1S1K2True.val
  | ⟨2,_⟩,false => binMoment9C1P1S1K3False.val
  | ⟨2,_⟩,true => binMoment9C1P1S1K3True.val
  | ⟨3,_⟩,false => binMoment9C1P1S1K4False.val
  | ⟨3,_⟩,true => binMoment9C1P1S1K4True.val
  | ⟨4,_⟩,false => binMoment9C1P1S1K5False.val
  | ⟨4,_⟩,true => binMoment9C1P1S1K5True.val
  | ⟨5,_⟩,false => binMoment9C1P1S1K6False.val
  | ⟨5,_⟩,true => binMoment9C1P1S1K6True.val
  | ⟨6,_⟩,false => binMoment9C1P1S1K7False.val
  | ⟨6,_⟩,true => binMoment9C1P1S1K7True.val
  | ⟨i+7,h⟩,_ => False.elim (by omega)

private theorem SourceBinMomentCase9C1P1S1Details.agrees (m : Fin 7) (v : Bool) : binValues9C1P1S1 m v=binSample9 (verifiedFamily9.rows m) 1 1 1 v := by
  match m,v with
  | ⟨0,_⟩,false => exact binMoment9C1P1S1K1False.property
  | ⟨0,_⟩,true => exact binMoment9C1P1S1K1True.property
  | ⟨1,_⟩,false => exact binMoment9C1P1S1K2False.property
  | ⟨1,_⟩,true => exact binMoment9C1P1S1K2True.property
  | ⟨2,_⟩,false => exact binMoment9C1P1S1K3False.property
  | ⟨2,_⟩,true => exact binMoment9C1P1S1K3True.property
  | ⟨3,_⟩,false => exact binMoment9C1P1S1K4False.property
  | ⟨3,_⟩,true => exact binMoment9C1P1S1K4True.property
  | ⟨4,_⟩,false => exact binMoment9C1P1S1K5False.property
  | ⟨4,_⟩,true => exact binMoment9C1P1S1K5True.property
  | ⟨5,_⟩,false => exact binMoment9C1P1S1K6False.property
  | ⟨5,_⟩,true => exact binMoment9C1P1S1K6True.property
  | ⟨6,_⟩,false => exact binMoment9C1P1S1K7False.property
  | ⟨6,_⟩,true => exact binMoment9C1P1S1K7True.property
  | ⟨i+7,h⟩,_ => exact False.elim (by omega)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem binMomentCase9C1P1S1 (u : Bool) : BinCheck9 (binBatches9 verifiedFamily9 1) 1 1 u := by
  apply binCheckOfSamples9 verifiedFamily9 1 1 1 u (binWindowTarget9P1S1 u) binValues9C1P1S1 agrees
  cases u <;> decide +kernel

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceBinMomentCase9C1P2S1Details
end SourceBinMomentCase9C1P2S1Details
open SourceBinMomentCase9C1P2S1Details

private noncomputable def SourceBinMomentCase9C1P2S1Details.binValues9C1P2S1 : Fin 7 → Bool → ℕ
  | ⟨0,_⟩,false => binMoment9C1P2S1K1False.val
  | ⟨0,_⟩,true => binMoment9C1P2S1K1True.val
  | ⟨1,_⟩,false => binMoment9C1P2S1K2False.val
  | ⟨1,_⟩,true => binMoment9C1P2S1K2True.val
  | ⟨2,_⟩,false => binMoment9C1P2S1K3False.val
  | ⟨2,_⟩,true => binMoment9C1P2S1K3True.val
  | ⟨3,_⟩,false => binMoment9C1P2S1K4False.val
  | ⟨3,_⟩,true => binMoment9C1P2S1K4True.val
  | ⟨4,_⟩,false => binMoment9C1P2S1K5False.val
  | ⟨4,_⟩,true => binMoment9C1P2S1K5True.val
  | ⟨5,_⟩,false => binMoment9C1P2S1K6False.val
  | ⟨5,_⟩,true => binMoment9C1P2S1K6True.val
  | ⟨6,_⟩,false => binMoment9C1P2S1K7False.val
  | ⟨6,_⟩,true => binMoment9C1P2S1K7True.val
  | ⟨i+7,h⟩,_ => False.elim (by omega)

private theorem SourceBinMomentCase9C1P2S1Details.agrees (m : Fin 7) (v : Bool) : binValues9C1P2S1 m v=binSample9 (verifiedFamily9.rows m) 1 2 1 v := by
  match m,v with
  | ⟨0,_⟩,false => exact binMoment9C1P2S1K1False.property
  | ⟨0,_⟩,true => exact binMoment9C1P2S1K1True.property
  | ⟨1,_⟩,false => exact binMoment9C1P2S1K2False.property
  | ⟨1,_⟩,true => exact binMoment9C1P2S1K2True.property
  | ⟨2,_⟩,false => exact binMoment9C1P2S1K3False.property
  | ⟨2,_⟩,true => exact binMoment9C1P2S1K3True.property
  | ⟨3,_⟩,false => exact binMoment9C1P2S1K4False.property
  | ⟨3,_⟩,true => exact binMoment9C1P2S1K4True.property
  | ⟨4,_⟩,false => exact binMoment9C1P2S1K5False.property
  | ⟨4,_⟩,true => exact binMoment9C1P2S1K5True.property
  | ⟨5,_⟩,false => exact binMoment9C1P2S1K6False.property
  | ⟨5,_⟩,true => exact binMoment9C1P2S1K6True.property
  | ⟨6,_⟩,false => exact binMoment9C1P2S1K7False.property
  | ⟨6,_⟩,true => exact binMoment9C1P2S1K7True.property
  | ⟨i+7,h⟩,_ => exact False.elim (by omega)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem binMomentCase9C1P2S1 (u : Bool) : BinCheck9 (binBatches9 verifiedFamily9 1) 2 1 u := by
  apply binCheckOfSamples9 verifiedFamily9 1 2 1 u (binWindowTarget9P2S1 u) binValues9C1P2S1 agrees
  cases u <;> decide +kernel

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceBinMomentCase9C1P3S1Details
end SourceBinMomentCase9C1P3S1Details
open SourceBinMomentCase9C1P3S1Details

private noncomputable def SourceBinMomentCase9C1P3S1Details.binValues9C1P3S1 : Fin 7 → Bool → ℕ
  | ⟨0,_⟩,false => binMoment9C1P3S1K1False.val
  | ⟨0,_⟩,true => binMoment9C1P3S1K1True.val
  | ⟨1,_⟩,false => binMoment9C1P3S1K2False.val
  | ⟨1,_⟩,true => binMoment9C1P3S1K2True.val
  | ⟨2,_⟩,false => binMoment9C1P3S1K3False.val
  | ⟨2,_⟩,true => binMoment9C1P3S1K3True.val
  | ⟨3,_⟩,false => binMoment9C1P3S1K4False.val
  | ⟨3,_⟩,true => binMoment9C1P3S1K4True.val
  | ⟨4,_⟩,false => binMoment9C1P3S1K5False.val
  | ⟨4,_⟩,true => binMoment9C1P3S1K5True.val
  | ⟨5,_⟩,false => binMoment9C1P3S1K6False.val
  | ⟨5,_⟩,true => binMoment9C1P3S1K6True.val
  | ⟨6,_⟩,false => binMoment9C1P3S1K7False.val
  | ⟨6,_⟩,true => binMoment9C1P3S1K7True.val
  | ⟨i+7,h⟩,_ => False.elim (by omega)

private theorem SourceBinMomentCase9C1P3S1Details.agrees (m : Fin 7) (v : Bool) : binValues9C1P3S1 m v=binSample9 (verifiedFamily9.rows m) 1 3 1 v := by
  match m,v with
  | ⟨0,_⟩,false => exact binMoment9C1P3S1K1False.property
  | ⟨0,_⟩,true => exact binMoment9C1P3S1K1True.property
  | ⟨1,_⟩,false => exact binMoment9C1P3S1K2False.property
  | ⟨1,_⟩,true => exact binMoment9C1P3S1K2True.property
  | ⟨2,_⟩,false => exact binMoment9C1P3S1K3False.property
  | ⟨2,_⟩,true => exact binMoment9C1P3S1K3True.property
  | ⟨3,_⟩,false => exact binMoment9C1P3S1K4False.property
  | ⟨3,_⟩,true => exact binMoment9C1P3S1K4True.property
  | ⟨4,_⟩,false => exact binMoment9C1P3S1K5False.property
  | ⟨4,_⟩,true => exact binMoment9C1P3S1K5True.property
  | ⟨5,_⟩,false => exact binMoment9C1P3S1K6False.property
  | ⟨5,_⟩,true => exact binMoment9C1P3S1K6True.property
  | ⟨6,_⟩,false => exact binMoment9C1P3S1K7False.property
  | ⟨6,_⟩,true => exact binMoment9C1P3S1K7True.property
  | ⟨i+7,h⟩,_ => exact False.elim (by omega)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem binMomentCase9C1P3S1 (u : Bool) : BinCheck9 (binBatches9 verifiedFamily9 1) 3 1 u := by
  apply binCheckOfSamples9 verifiedFamily9 1 3 1 u (binWindowTarget9P3S1 u) binValues9C1P3S1 agrees
  cases u <;> decide +kernel

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceBinMomentCase9C2P2S2Details
end SourceBinMomentCase9C2P2S2Details
open SourceBinMomentCase9C2P2S2Details

private noncomputable def SourceBinMomentCase9C2P2S2Details.binValues9C2P2S2 : Fin 7 → Bool → ℕ
  | ⟨0,_⟩,false => binMoment9C2P2S2K1False.val
  | ⟨0,_⟩,true => binMoment9C2P2S2K1True.val
  | ⟨1,_⟩,false => binMoment9C2P2S2K2False.val
  | ⟨1,_⟩,true => binMoment9C2P2S2K2True.val
  | ⟨2,_⟩,false => binMoment9C2P2S2K3False.val
  | ⟨2,_⟩,true => binMoment9C2P2S2K3True.val
  | ⟨3,_⟩,false => binMoment9C2P2S2K4False.val
  | ⟨3,_⟩,true => binMoment9C2P2S2K4True.val
  | ⟨4,_⟩,false => binMoment9C2P2S2K5False.val
  | ⟨4,_⟩,true => binMoment9C2P2S2K5True.val
  | ⟨5,_⟩,false => binMoment9C2P2S2K6False.val
  | ⟨5,_⟩,true => binMoment9C2P2S2K6True.val
  | ⟨6,_⟩,false => binMoment9C2P2S2K7False.val
  | ⟨6,_⟩,true => binMoment9C2P2S2K7True.val
  | ⟨i+7,h⟩,_ => False.elim (by omega)

private theorem SourceBinMomentCase9C2P2S2Details.agrees (m : Fin 7) (v : Bool) : binValues9C2P2S2 m v=binSample9 (verifiedFamily9.rows m) 2 2 2 v := by
  match m,v with
  | ⟨0,_⟩,false => exact binMoment9C2P2S2K1False.property
  | ⟨0,_⟩,true => exact binMoment9C2P2S2K1True.property
  | ⟨1,_⟩,false => exact binMoment9C2P2S2K2False.property
  | ⟨1,_⟩,true => exact binMoment9C2P2S2K2True.property
  | ⟨2,_⟩,false => exact binMoment9C2P2S2K3False.property
  | ⟨2,_⟩,true => exact binMoment9C2P2S2K3True.property
  | ⟨3,_⟩,false => exact binMoment9C2P2S2K4False.property
  | ⟨3,_⟩,true => exact binMoment9C2P2S2K4True.property
  | ⟨4,_⟩,false => exact binMoment9C2P2S2K5False.property
  | ⟨4,_⟩,true => exact binMoment9C2P2S2K5True.property
  | ⟨5,_⟩,false => exact binMoment9C2P2S2K6False.property
  | ⟨5,_⟩,true => exact binMoment9C2P2S2K6True.property
  | ⟨6,_⟩,false => exact binMoment9C2P2S2K7False.property
  | ⟨6,_⟩,true => exact binMoment9C2P2S2K7True.property
  | ⟨i+7,h⟩,_ => exact False.elim (by omega)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem binMomentCase9C2P2S2 (u : Bool) : BinCheck9 (binBatches9 verifiedFamily9 2) 2 2 u := by
  apply binCheckOfSamples9 verifiedFamily9 2 2 2 u (binWindowTarget9P2S2 u) binValues9C2P2S2 agrees
  cases u <;> decide +kernel

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceBinMomentCase9C3P1S1Details
end SourceBinMomentCase9C3P1S1Details
open SourceBinMomentCase9C3P1S1Details

private noncomputable def SourceBinMomentCase9C3P1S1Details.binValues9C3P1S1 : Fin 7 → Bool → ℕ
  | ⟨0,_⟩,false => binMoment9C3P1S1K1False.val
  | ⟨0,_⟩,true => binMoment9C3P1S1K1True.val
  | ⟨1,_⟩,false => binMoment9C3P1S1K2False.val
  | ⟨1,_⟩,true => binMoment9C3P1S1K2True.val
  | ⟨2,_⟩,false => binMoment9C3P1S1K3False.val
  | ⟨2,_⟩,true => binMoment9C3P1S1K3True.val
  | ⟨3,_⟩,false => binMoment9C3P1S1K4False.val
  | ⟨3,_⟩,true => binMoment9C3P1S1K4True.val
  | ⟨4,_⟩,false => binMoment9C3P1S1K5False.val
  | ⟨4,_⟩,true => binMoment9C3P1S1K5True.val
  | ⟨5,_⟩,false => binMoment9C3P1S1K6False.val
  | ⟨5,_⟩,true => binMoment9C3P1S1K6True.val
  | ⟨6,_⟩,false => binMoment9C3P1S1K7False.val
  | ⟨6,_⟩,true => binMoment9C3P1S1K7True.val
  | ⟨i+7,h⟩,_ => False.elim (by omega)

private theorem SourceBinMomentCase9C3P1S1Details.agrees (m : Fin 7) (v : Bool) : binValues9C3P1S1 m v=binSample9 (verifiedFamily9.rows m) 3 1 1 v := by
  match m,v with
  | ⟨0,_⟩,false => exact binMoment9C3P1S1K1False.property
  | ⟨0,_⟩,true => exact binMoment9C3P1S1K1True.property
  | ⟨1,_⟩,false => exact binMoment9C3P1S1K2False.property
  | ⟨1,_⟩,true => exact binMoment9C3P1S1K2True.property
  | ⟨2,_⟩,false => exact binMoment9C3P1S1K3False.property
  | ⟨2,_⟩,true => exact binMoment9C3P1S1K3True.property
  | ⟨3,_⟩,false => exact binMoment9C3P1S1K4False.property
  | ⟨3,_⟩,true => exact binMoment9C3P1S1K4True.property
  | ⟨4,_⟩,false => exact binMoment9C3P1S1K5False.property
  | ⟨4,_⟩,true => exact binMoment9C3P1S1K5True.property
  | ⟨5,_⟩,false => exact binMoment9C3P1S1K6False.property
  | ⟨5,_⟩,true => exact binMoment9C3P1S1K6True.property
  | ⟨6,_⟩,false => exact binMoment9C3P1S1K7False.property
  | ⟨6,_⟩,true => exact binMoment9C3P1S1K7True.property
  | ⟨i+7,h⟩,_ => exact False.elim (by omega)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem binMomentCase9C3P1S1 (u : Bool) : BinCheck9 (binBatches9 verifiedFamily9 3) 1 1 u := by
  apply binCheckOfSamples9 verifiedFamily9 3 1 1 u (binWindowTarget9P1S1 u) binValues9C3P1S1 agrees
  cases u <;> decide +kernel

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceBinMomentCase9C3P2S1Details
end SourceBinMomentCase9C3P2S1Details
open SourceBinMomentCase9C3P2S1Details

private noncomputable def SourceBinMomentCase9C3P2S1Details.binValues9C3P2S1 : Fin 7 → Bool → ℕ
  | ⟨0,_⟩,false => binMoment9C3P2S1K1False.val
  | ⟨0,_⟩,true => binMoment9C3P2S1K1True.val
  | ⟨1,_⟩,false => binMoment9C3P2S1K2False.val
  | ⟨1,_⟩,true => binMoment9C3P2S1K2True.val
  | ⟨2,_⟩,false => binMoment9C3P2S1K3False.val
  | ⟨2,_⟩,true => binMoment9C3P2S1K3True.val
  | ⟨3,_⟩,false => binMoment9C3P2S1K4False.val
  | ⟨3,_⟩,true => binMoment9C3P2S1K4True.val
  | ⟨4,_⟩,false => binMoment9C3P2S1K5False.val
  | ⟨4,_⟩,true => binMoment9C3P2S1K5True.val
  | ⟨5,_⟩,false => binMoment9C3P2S1K6False.val
  | ⟨5,_⟩,true => binMoment9C3P2S1K6True.val
  | ⟨6,_⟩,false => binMoment9C3P2S1K7False.val
  | ⟨6,_⟩,true => binMoment9C3P2S1K7True.val
  | ⟨i+7,h⟩,_ => False.elim (by omega)

private theorem SourceBinMomentCase9C3P2S1Details.agrees (m : Fin 7) (v : Bool) : binValues9C3P2S1 m v=binSample9 (verifiedFamily9.rows m) 3 2 1 v := by
  match m,v with
  | ⟨0,_⟩,false => exact binMoment9C3P2S1K1False.property
  | ⟨0,_⟩,true => exact binMoment9C3P2S1K1True.property
  | ⟨1,_⟩,false => exact binMoment9C3P2S1K2False.property
  | ⟨1,_⟩,true => exact binMoment9C3P2S1K2True.property
  | ⟨2,_⟩,false => exact binMoment9C3P2S1K3False.property
  | ⟨2,_⟩,true => exact binMoment9C3P2S1K3True.property
  | ⟨3,_⟩,false => exact binMoment9C3P2S1K4False.property
  | ⟨3,_⟩,true => exact binMoment9C3P2S1K4True.property
  | ⟨4,_⟩,false => exact binMoment9C3P2S1K5False.property
  | ⟨4,_⟩,true => exact binMoment9C3P2S1K5True.property
  | ⟨5,_⟩,false => exact binMoment9C3P2S1K6False.property
  | ⟨5,_⟩,true => exact binMoment9C3P2S1K6True.property
  | ⟨6,_⟩,false => exact binMoment9C3P2S1K7False.property
  | ⟨6,_⟩,true => exact binMoment9C3P2S1K7True.property
  | ⟨i+7,h⟩,_ => exact False.elim (by omega)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem binMomentCase9C3P2S1 (u : Bool) : BinCheck9 (binBatches9 verifiedFamily9 3) 2 1 u := by
  apply binCheckOfSamples9 verifiedFamily9 3 2 1 u (binWindowTarget9P2S1 u) binValues9C3P2S1 agrees
  cases u <;> decide +kernel

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceBinMomentCase9C3P2S2Details
end SourceBinMomentCase9C3P2S2Details
open SourceBinMomentCase9C3P2S2Details

private noncomputable def SourceBinMomentCase9C3P2S2Details.binValues9C3P2S2 : Fin 7 → Bool → ℕ
  | ⟨0,_⟩,false => binMoment9C3P2S2K1False.val
  | ⟨0,_⟩,true => binMoment9C3P2S2K1True.val
  | ⟨1,_⟩,false => binMoment9C3P2S2K2False.val
  | ⟨1,_⟩,true => binMoment9C3P2S2K2True.val
  | ⟨2,_⟩,false => binMoment9C3P2S2K3False.val
  | ⟨2,_⟩,true => binMoment9C3P2S2K3True.val
  | ⟨3,_⟩,false => binMoment9C3P2S2K4False.val
  | ⟨3,_⟩,true => binMoment9C3P2S2K4True.val
  | ⟨4,_⟩,false => binMoment9C3P2S2K5False.val
  | ⟨4,_⟩,true => binMoment9C3P2S2K5True.val
  | ⟨5,_⟩,false => binMoment9C3P2S2K6False.val
  | ⟨5,_⟩,true => binMoment9C3P2S2K6True.val
  | ⟨6,_⟩,false => binMoment9C3P2S2K7False.val
  | ⟨6,_⟩,true => binMoment9C3P2S2K7True.val
  | ⟨i+7,h⟩,_ => False.elim (by omega)

private theorem SourceBinMomentCase9C3P2S2Details.agrees (m : Fin 7) (v : Bool) : binValues9C3P2S2 m v=binSample9 (verifiedFamily9.rows m) 3 2 2 v := by
  match m,v with
  | ⟨0,_⟩,false => exact binMoment9C3P2S2K1False.property
  | ⟨0,_⟩,true => exact binMoment9C3P2S2K1True.property
  | ⟨1,_⟩,false => exact binMoment9C3P2S2K2False.property
  | ⟨1,_⟩,true => exact binMoment9C3P2S2K2True.property
  | ⟨2,_⟩,false => exact binMoment9C3P2S2K3False.property
  | ⟨2,_⟩,true => exact binMoment9C3P2S2K3True.property
  | ⟨3,_⟩,false => exact binMoment9C3P2S2K4False.property
  | ⟨3,_⟩,true => exact binMoment9C3P2S2K4True.property
  | ⟨4,_⟩,false => exact binMoment9C3P2S2K5False.property
  | ⟨4,_⟩,true => exact binMoment9C3P2S2K5True.property
  | ⟨5,_⟩,false => exact binMoment9C3P2S2K6False.property
  | ⟨5,_⟩,true => exact binMoment9C3P2S2K6True.property
  | ⟨6,_⟩,false => exact binMoment9C3P2S2K7False.property
  | ⟨6,_⟩,true => exact binMoment9C3P2S2K7True.property
  | ⟨i+7,h⟩,_ => exact False.elim (by omega)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem binMomentCase9C3P2S2 (u : Bool) : BinCheck9 (binBatches9 verifiedFamily9 3) 2 2 u := by
  apply binCheckOfSamples9 verifiedFamily9 3 2 2 u (binWindowTarget9P2S2 u) binValues9C3P2S2 agrees
  cases u <;> decide +kernel

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceBinMomentCase9C3P3S1Details
end SourceBinMomentCase9C3P3S1Details
open SourceBinMomentCase9C3P3S1Details

private noncomputable def SourceBinMomentCase9C3P3S1Details.binValues9C3P3S1 : Fin 7 → Bool → ℕ
  | ⟨0,_⟩,false => binMoment9C3P3S1K1False.val
  | ⟨0,_⟩,true => binMoment9C3P3S1K1True.val
  | ⟨1,_⟩,false => binMoment9C3P3S1K2False.val
  | ⟨1,_⟩,true => binMoment9C3P3S1K2True.val
  | ⟨2,_⟩,false => binMoment9C3P3S1K3False.val
  | ⟨2,_⟩,true => binMoment9C3P3S1K3True.val
  | ⟨3,_⟩,false => binMoment9C3P3S1K4False.val
  | ⟨3,_⟩,true => binMoment9C3P3S1K4True.val
  | ⟨4,_⟩,false => binMoment9C3P3S1K5False.val
  | ⟨4,_⟩,true => binMoment9C3P3S1K5True.val
  | ⟨5,_⟩,false => binMoment9C3P3S1K6False.val
  | ⟨5,_⟩,true => binMoment9C3P3S1K6True.val
  | ⟨6,_⟩,false => binMoment9C3P3S1K7False.val
  | ⟨6,_⟩,true => binMoment9C3P3S1K7True.val
  | ⟨i+7,h⟩,_ => False.elim (by omega)

private theorem SourceBinMomentCase9C3P3S1Details.agrees (m : Fin 7) (v : Bool) : binValues9C3P3S1 m v=binSample9 (verifiedFamily9.rows m) 3 3 1 v := by
  match m,v with
  | ⟨0,_⟩,false => exact binMoment9C3P3S1K1False.property
  | ⟨0,_⟩,true => exact binMoment9C3P3S1K1True.property
  | ⟨1,_⟩,false => exact binMoment9C3P3S1K2False.property
  | ⟨1,_⟩,true => exact binMoment9C3P3S1K2True.property
  | ⟨2,_⟩,false => exact binMoment9C3P3S1K3False.property
  | ⟨2,_⟩,true => exact binMoment9C3P3S1K3True.property
  | ⟨3,_⟩,false => exact binMoment9C3P3S1K4False.property
  | ⟨3,_⟩,true => exact binMoment9C3P3S1K4True.property
  | ⟨4,_⟩,false => exact binMoment9C3P3S1K5False.property
  | ⟨4,_⟩,true => exact binMoment9C3P3S1K5True.property
  | ⟨5,_⟩,false => exact binMoment9C3P3S1K6False.property
  | ⟨5,_⟩,true => exact binMoment9C3P3S1K6True.property
  | ⟨6,_⟩,false => exact binMoment9C3P3S1K7False.property
  | ⟨6,_⟩,true => exact binMoment9C3P3S1K7True.property
  | ⟨i+7,h⟩,_ => exact False.elim (by omega)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem binMomentCase9C3P3S1 (u : Bool) : BinCheck9 (binBatches9 verifiedFamily9 3) 3 1 u := by
  apply binCheckOfSamples9 verifiedFamily9 3 3 1 u (binWindowTarget9P3S1 u) binValues9C3P3S1 agrees
  cases u <;> decide +kernel

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceBinMomentCase9C4P0S1Details
end SourceBinMomentCase9C4P0S1Details
open SourceBinMomentCase9C4P0S1Details

private noncomputable def SourceBinMomentCase9C4P0S1Details.binValues9C4P0S1 : Fin 7 → Bool → ℕ
  | ⟨0,_⟩,false => binMoment9C4P0S1K1False.val
  | ⟨0,_⟩,true => binMoment9C4P0S1K1True.val
  | ⟨1,_⟩,false => binMoment9C4P0S1K2False.val
  | ⟨1,_⟩,true => binMoment9C4P0S1K2True.val
  | ⟨2,_⟩,false => binMoment9C4P0S1K3False.val
  | ⟨2,_⟩,true => binMoment9C4P0S1K3True.val
  | ⟨3,_⟩,false => binMoment9C4P0S1K4False.val
  | ⟨3,_⟩,true => binMoment9C4P0S1K4True.val
  | ⟨4,_⟩,false => binMoment9C4P0S1K5False.val
  | ⟨4,_⟩,true => binMoment9C4P0S1K5True.val
  | ⟨5,_⟩,false => binMoment9C4P0S1K6False.val
  | ⟨5,_⟩,true => binMoment9C4P0S1K6True.val
  | ⟨6,_⟩,false => binMoment9C4P0S1K7False.val
  | ⟨6,_⟩,true => binMoment9C4P0S1K7True.val
  | ⟨i+7,h⟩,_ => False.elim (by omega)

private theorem SourceBinMomentCase9C4P0S1Details.agrees (m : Fin 7) (v : Bool) : binValues9C4P0S1 m v=binSample9 (verifiedFamily9.rows m) 4 0 1 v := by
  match m,v with
  | ⟨0,_⟩,false => exact binMoment9C4P0S1K1False.property
  | ⟨0,_⟩,true => exact binMoment9C4P0S1K1True.property
  | ⟨1,_⟩,false => exact binMoment9C4P0S1K2False.property
  | ⟨1,_⟩,true => exact binMoment9C4P0S1K2True.property
  | ⟨2,_⟩,false => exact binMoment9C4P0S1K3False.property
  | ⟨2,_⟩,true => exact binMoment9C4P0S1K3True.property
  | ⟨3,_⟩,false => exact binMoment9C4P0S1K4False.property
  | ⟨3,_⟩,true => exact binMoment9C4P0S1K4True.property
  | ⟨4,_⟩,false => exact binMoment9C4P0S1K5False.property
  | ⟨4,_⟩,true => exact binMoment9C4P0S1K5True.property
  | ⟨5,_⟩,false => exact binMoment9C4P0S1K6False.property
  | ⟨5,_⟩,true => exact binMoment9C4P0S1K6True.property
  | ⟨6,_⟩,false => exact binMoment9C4P0S1K7False.property
  | ⟨6,_⟩,true => exact binMoment9C4P0S1K7True.property
  | ⟨i+7,h⟩,_ => exact False.elim (by omega)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem binMomentCase9C4P0S1 (u : Bool) : BinCheck9 (binBatches9 verifiedFamily9 4) 0 1 u := by
  apply binCheckOfSamples9 verifiedFamily9 4 0 1 u (binWindowTarget9P0S1 u) binValues9C4P0S1 agrees
  cases u <;> decide +kernel

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceBinMomentCase9C4P0S2Details
end SourceBinMomentCase9C4P0S2Details
open SourceBinMomentCase9C4P0S2Details

private noncomputable def SourceBinMomentCase9C4P0S2Details.binValues9C4P0S2 : Fin 7 → Bool → ℕ
  | ⟨0,_⟩,false => binMoment9C4P0S2K1False.val
  | ⟨0,_⟩,true => binMoment9C4P0S2K1True.val
  | ⟨1,_⟩,false => binMoment9C4P0S2K2False.val
  | ⟨1,_⟩,true => binMoment9C4P0S2K2True.val
  | ⟨2,_⟩,false => binMoment9C4P0S2K3False.val
  | ⟨2,_⟩,true => binMoment9C4P0S2K3True.val
  | ⟨3,_⟩,false => binMoment9C4P0S2K4False.val
  | ⟨3,_⟩,true => binMoment9C4P0S2K4True.val
  | ⟨4,_⟩,false => binMoment9C4P0S2K5False.val
  | ⟨4,_⟩,true => binMoment9C4P0S2K5True.val
  | ⟨5,_⟩,false => binMoment9C4P0S2K6False.val
  | ⟨5,_⟩,true => binMoment9C4P0S2K6True.val
  | ⟨6,_⟩,false => binMoment9C4P0S2K7False.val
  | ⟨6,_⟩,true => binMoment9C4P0S2K7True.val
  | ⟨i+7,h⟩,_ => False.elim (by omega)

private theorem SourceBinMomentCase9C4P0S2Details.agrees (m : Fin 7) (v : Bool) : binValues9C4P0S2 m v=binSample9 (verifiedFamily9.rows m) 4 0 2 v := by
  match m,v with
  | ⟨0,_⟩,false => exact binMoment9C4P0S2K1False.property
  | ⟨0,_⟩,true => exact binMoment9C4P0S2K1True.property
  | ⟨1,_⟩,false => exact binMoment9C4P0S2K2False.property
  | ⟨1,_⟩,true => exact binMoment9C4P0S2K2True.property
  | ⟨2,_⟩,false => exact binMoment9C4P0S2K3False.property
  | ⟨2,_⟩,true => exact binMoment9C4P0S2K3True.property
  | ⟨3,_⟩,false => exact binMoment9C4P0S2K4False.property
  | ⟨3,_⟩,true => exact binMoment9C4P0S2K4True.property
  | ⟨4,_⟩,false => exact binMoment9C4P0S2K5False.property
  | ⟨4,_⟩,true => exact binMoment9C4P0S2K5True.property
  | ⟨5,_⟩,false => exact binMoment9C4P0S2K6False.property
  | ⟨5,_⟩,true => exact binMoment9C4P0S2K6True.property
  | ⟨6,_⟩,false => exact binMoment9C4P0S2K7False.property
  | ⟨6,_⟩,true => exact binMoment9C4P0S2K7True.property
  | ⟨i+7,h⟩,_ => exact False.elim (by omega)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem binMomentCase9C4P0S2 (u : Bool) : BinCheck9 (binBatches9 verifiedFamily9 4) 0 2 u := by
  apply binCheckOfSamples9 verifiedFamily9 4 0 2 u (binWindowTarget9P0S2 u) binValues9C4P0S2 agrees
  cases u <;> decide +kernel

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceBinMomentCase9C4P1S2Details
end SourceBinMomentCase9C4P1S2Details
open SourceBinMomentCase9C4P1S2Details

private noncomputable def SourceBinMomentCase9C4P1S2Details.binValues9C4P1S2 : Fin 7 → Bool → ℕ
  | ⟨0,_⟩,false => binMoment9C4P1S2K1False.val
  | ⟨0,_⟩,true => binMoment9C4P1S2K1True.val
  | ⟨1,_⟩,false => binMoment9C4P1S2K2False.val
  | ⟨1,_⟩,true => binMoment9C4P1S2K2True.val
  | ⟨2,_⟩,false => binMoment9C4P1S2K3False.val
  | ⟨2,_⟩,true => binMoment9C4P1S2K3True.val
  | ⟨3,_⟩,false => binMoment9C4P1S2K4False.val
  | ⟨3,_⟩,true => binMoment9C4P1S2K4True.val
  | ⟨4,_⟩,false => binMoment9C4P1S2K5False.val
  | ⟨4,_⟩,true => binMoment9C4P1S2K5True.val
  | ⟨5,_⟩,false => binMoment9C4P1S2K6False.val
  | ⟨5,_⟩,true => binMoment9C4P1S2K6True.val
  | ⟨6,_⟩,false => binMoment9C4P1S2K7False.val
  | ⟨6,_⟩,true => binMoment9C4P1S2K7True.val
  | ⟨i+7,h⟩,_ => False.elim (by omega)

private theorem SourceBinMomentCase9C4P1S2Details.agrees (m : Fin 7) (v : Bool) : binValues9C4P1S2 m v=binSample9 (verifiedFamily9.rows m) 4 1 2 v := by
  match m,v with
  | ⟨0,_⟩,false => exact binMoment9C4P1S2K1False.property
  | ⟨0,_⟩,true => exact binMoment9C4P1S2K1True.property
  | ⟨1,_⟩,false => exact binMoment9C4P1S2K2False.property
  | ⟨1,_⟩,true => exact binMoment9C4P1S2K2True.property
  | ⟨2,_⟩,false => exact binMoment9C4P1S2K3False.property
  | ⟨2,_⟩,true => exact binMoment9C4P1S2K3True.property
  | ⟨3,_⟩,false => exact binMoment9C4P1S2K4False.property
  | ⟨3,_⟩,true => exact binMoment9C4P1S2K4True.property
  | ⟨4,_⟩,false => exact binMoment9C4P1S2K5False.property
  | ⟨4,_⟩,true => exact binMoment9C4P1S2K5True.property
  | ⟨5,_⟩,false => exact binMoment9C4P1S2K6False.property
  | ⟨5,_⟩,true => exact binMoment9C4P1S2K6True.property
  | ⟨6,_⟩,false => exact binMoment9C4P1S2K7False.property
  | ⟨6,_⟩,true => exact binMoment9C4P1S2K7True.property
  | ⟨i+7,h⟩,_ => exact False.elim (by omega)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem binMomentCase9C4P1S2 (u : Bool) : BinCheck9 (binBatches9 verifiedFamily9 4) 1 2 u := by
  apply binCheckOfSamples9 verifiedFamily9 4 1 2 u (binWindowTarget9P1S2 u) binValues9C4P1S2 agrees
  cases u <;> decide +kernel

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceBinMomentCase9C4P2S1Details
end SourceBinMomentCase9C4P2S1Details
open SourceBinMomentCase9C4P2S1Details

private noncomputable def SourceBinMomentCase9C4P2S1Details.binValues9C4P2S1 : Fin 7 → Bool → ℕ
  | ⟨0,_⟩,false => binMoment9C4P2S1K1False.val
  | ⟨0,_⟩,true => binMoment9C4P2S1K1True.val
  | ⟨1,_⟩,false => binMoment9C4P2S1K2False.val
  | ⟨1,_⟩,true => binMoment9C4P2S1K2True.val
  | ⟨2,_⟩,false => binMoment9C4P2S1K3False.val
  | ⟨2,_⟩,true => binMoment9C4P2S1K3True.val
  | ⟨3,_⟩,false => binMoment9C4P2S1K4False.val
  | ⟨3,_⟩,true => binMoment9C4P2S1K4True.val
  | ⟨4,_⟩,false => binMoment9C4P2S1K5False.val
  | ⟨4,_⟩,true => binMoment9C4P2S1K5True.val
  | ⟨5,_⟩,false => binMoment9C4P2S1K6False.val
  | ⟨5,_⟩,true => binMoment9C4P2S1K6True.val
  | ⟨6,_⟩,false => binMoment9C4P2S1K7False.val
  | ⟨6,_⟩,true => binMoment9C4P2S1K7True.val
  | ⟨i+7,h⟩,_ => False.elim (by omega)

private theorem SourceBinMomentCase9C4P2S1Details.agrees (m : Fin 7) (v : Bool) : binValues9C4P2S1 m v=binSample9 (verifiedFamily9.rows m) 4 2 1 v := by
  match m,v with
  | ⟨0,_⟩,false => exact binMoment9C4P2S1K1False.property
  | ⟨0,_⟩,true => exact binMoment9C4P2S1K1True.property
  | ⟨1,_⟩,false => exact binMoment9C4P2S1K2False.property
  | ⟨1,_⟩,true => exact binMoment9C4P2S1K2True.property
  | ⟨2,_⟩,false => exact binMoment9C4P2S1K3False.property
  | ⟨2,_⟩,true => exact binMoment9C4P2S1K3True.property
  | ⟨3,_⟩,false => exact binMoment9C4P2S1K4False.property
  | ⟨3,_⟩,true => exact binMoment9C4P2S1K4True.property
  | ⟨4,_⟩,false => exact binMoment9C4P2S1K5False.property
  | ⟨4,_⟩,true => exact binMoment9C4P2S1K5True.property
  | ⟨5,_⟩,false => exact binMoment9C4P2S1K6False.property
  | ⟨5,_⟩,true => exact binMoment9C4P2S1K6True.property
  | ⟨6,_⟩,false => exact binMoment9C4P2S1K7False.property
  | ⟨6,_⟩,true => exact binMoment9C4P2S1K7True.property
  | ⟨i+7,h⟩,_ => exact False.elim (by omega)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem binMomentCase9C4P2S1 (u : Bool) : BinCheck9 (binBatches9 verifiedFamily9 4) 2 1 u := by
  apply binCheckOfSamples9 verifiedFamily9 4 2 1 u (binWindowTarget9P2S1 u) binValues9C4P2S1 agrees
  cases u <;> decide +kernel

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceBinMomentCase9C4P2S2Details
end SourceBinMomentCase9C4P2S2Details
open SourceBinMomentCase9C4P2S2Details

private noncomputable def SourceBinMomentCase9C4P2S2Details.binValues9C4P2S2 : Fin 7 → Bool → ℕ
  | ⟨0,_⟩,false => binMoment9C4P2S2K1False.val
  | ⟨0,_⟩,true => binMoment9C4P2S2K1True.val
  | ⟨1,_⟩,false => binMoment9C4P2S2K2False.val
  | ⟨1,_⟩,true => binMoment9C4P2S2K2True.val
  | ⟨2,_⟩,false => binMoment9C4P2S2K3False.val
  | ⟨2,_⟩,true => binMoment9C4P2S2K3True.val
  | ⟨3,_⟩,false => binMoment9C4P2S2K4False.val
  | ⟨3,_⟩,true => binMoment9C4P2S2K4True.val
  | ⟨4,_⟩,false => binMoment9C4P2S2K5False.val
  | ⟨4,_⟩,true => binMoment9C4P2S2K5True.val
  | ⟨5,_⟩,false => binMoment9C4P2S2K6False.val
  | ⟨5,_⟩,true => binMoment9C4P2S2K6True.val
  | ⟨6,_⟩,false => binMoment9C4P2S2K7False.val
  | ⟨6,_⟩,true => binMoment9C4P2S2K7True.val
  | ⟨i+7,h⟩,_ => False.elim (by omega)

private theorem SourceBinMomentCase9C4P2S2Details.agrees (m : Fin 7) (v : Bool) : binValues9C4P2S2 m v=binSample9 (verifiedFamily9.rows m) 4 2 2 v := by
  match m,v with
  | ⟨0,_⟩,false => exact binMoment9C4P2S2K1False.property
  | ⟨0,_⟩,true => exact binMoment9C4P2S2K1True.property
  | ⟨1,_⟩,false => exact binMoment9C4P2S2K2False.property
  | ⟨1,_⟩,true => exact binMoment9C4P2S2K2True.property
  | ⟨2,_⟩,false => exact binMoment9C4P2S2K3False.property
  | ⟨2,_⟩,true => exact binMoment9C4P2S2K3True.property
  | ⟨3,_⟩,false => exact binMoment9C4P2S2K4False.property
  | ⟨3,_⟩,true => exact binMoment9C4P2S2K4True.property
  | ⟨4,_⟩,false => exact binMoment9C4P2S2K5False.property
  | ⟨4,_⟩,true => exact binMoment9C4P2S2K5True.property
  | ⟨5,_⟩,false => exact binMoment9C4P2S2K6False.property
  | ⟨5,_⟩,true => exact binMoment9C4P2S2K6True.property
  | ⟨6,_⟩,false => exact binMoment9C4P2S2K7False.property
  | ⟨6,_⟩,true => exact binMoment9C4P2S2K7True.property
  | ⟨i+7,h⟩,_ => exact False.elim (by omega)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem binMomentCase9C4P2S2 (u : Bool) : BinCheck9 (binBatches9 verifiedFamily9 4) 2 2 u := by
  apply binCheckOfSamples9 verifiedFamily9 4 2 2 u (binWindowTarget9P2S2 u) binValues9C4P2S2 agrees
  cases u <;> decide +kernel

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceBinMomentCase9C4P3S0Details
end SourceBinMomentCase9C4P3S0Details
open SourceBinMomentCase9C4P3S0Details

private noncomputable def SourceBinMomentCase9C4P3S0Details.binValues9C4P3S0 : Fin 7 → Bool → ℕ
  | ⟨0,_⟩,false => binMoment9C4P3S0K1False.val
  | ⟨0,_⟩,true => binMoment9C4P3S0K1True.val
  | ⟨1,_⟩,false => binMoment9C4P3S0K2False.val
  | ⟨1,_⟩,true => binMoment9C4P3S0K2True.val
  | ⟨2,_⟩,false => binMoment9C4P3S0K3False.val
  | ⟨2,_⟩,true => binMoment9C4P3S0K3True.val
  | ⟨3,_⟩,false => binMoment9C4P3S0K4False.val
  | ⟨3,_⟩,true => binMoment9C4P3S0K4True.val
  | ⟨4,_⟩,false => binMoment9C4P3S0K5False.val
  | ⟨4,_⟩,true => binMoment9C4P3S0K5True.val
  | ⟨5,_⟩,false => binMoment9C4P3S0K6False.val
  | ⟨5,_⟩,true => binMoment9C4P3S0K6True.val
  | ⟨6,_⟩,false => binMoment9C4P3S0K7False.val
  | ⟨6,_⟩,true => binMoment9C4P3S0K7True.val
  | ⟨i+7,h⟩,_ => False.elim (by omega)

private theorem SourceBinMomentCase9C4P3S0Details.agrees (m : Fin 7) (v : Bool) : binValues9C4P3S0 m v=binSample9 (verifiedFamily9.rows m) 4 3 0 v := by
  match m,v with
  | ⟨0,_⟩,false => exact binMoment9C4P3S0K1False.property
  | ⟨0,_⟩,true => exact binMoment9C4P3S0K1True.property
  | ⟨1,_⟩,false => exact binMoment9C4P3S0K2False.property
  | ⟨1,_⟩,true => exact binMoment9C4P3S0K2True.property
  | ⟨2,_⟩,false => exact binMoment9C4P3S0K3False.property
  | ⟨2,_⟩,true => exact binMoment9C4P3S0K3True.property
  | ⟨3,_⟩,false => exact binMoment9C4P3S0K4False.property
  | ⟨3,_⟩,true => exact binMoment9C4P3S0K4True.property
  | ⟨4,_⟩,false => exact binMoment9C4P3S0K5False.property
  | ⟨4,_⟩,true => exact binMoment9C4P3S0K5True.property
  | ⟨5,_⟩,false => exact binMoment9C4P3S0K6False.property
  | ⟨5,_⟩,true => exact binMoment9C4P3S0K6True.property
  | ⟨6,_⟩,false => exact binMoment9C4P3S0K7False.property
  | ⟨6,_⟩,true => exact binMoment9C4P3S0K7True.property
  | ⟨i+7,h⟩,_ => exact False.elim (by omega)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem binMomentCase9C4P3S0 (u : Bool) : BinCheck9 (binBatches9 verifiedFamily9 4) 3 0 u := by
  apply binCheckOfSamples9 verifiedFamily9 4 3 0 u (binWindowTarget9P3S0 u) binValues9C4P3S0 agrees
  cases u <;> decide +kernel

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceBinMomentCase9C5P0S0Details
end SourceBinMomentCase9C5P0S0Details
open SourceBinMomentCase9C5P0S0Details

private noncomputable def SourceBinMomentCase9C5P0S0Details.binValues9C5P0S0 : Fin 7 → Bool → ℕ
  | ⟨0,_⟩,false => binMoment9C5P0S0K1False.val
  | ⟨0,_⟩,true => binMoment9C5P0S0K1True.val
  | ⟨1,_⟩,false => binMoment9C5P0S0K2False.val
  | ⟨1,_⟩,true => binMoment9C5P0S0K2True.val
  | ⟨2,_⟩,false => binMoment9C5P0S0K3False.val
  | ⟨2,_⟩,true => binMoment9C5P0S0K3True.val
  | ⟨3,_⟩,false => binMoment9C5P0S0K4False.val
  | ⟨3,_⟩,true => binMoment9C5P0S0K4True.val
  | ⟨4,_⟩,false => binMoment9C5P0S0K5False.val
  | ⟨4,_⟩,true => binMoment9C5P0S0K5True.val
  | ⟨5,_⟩,false => binMoment9C5P0S0K6False.val
  | ⟨5,_⟩,true => binMoment9C5P0S0K6True.val
  | ⟨6,_⟩,false => binMoment9C5P0S0K7False.val
  | ⟨6,_⟩,true => binMoment9C5P0S0K7True.val
  | ⟨i+7,h⟩,_ => False.elim (by omega)

private theorem SourceBinMomentCase9C5P0S0Details.agrees (m : Fin 7) (v : Bool) : binValues9C5P0S0 m v=binSample9 (verifiedFamily9.rows m) 5 0 0 v := by
  match m,v with
  | ⟨0,_⟩,false => exact binMoment9C5P0S0K1False.property
  | ⟨0,_⟩,true => exact binMoment9C5P0S0K1True.property
  | ⟨1,_⟩,false => exact binMoment9C5P0S0K2False.property
  | ⟨1,_⟩,true => exact binMoment9C5P0S0K2True.property
  | ⟨2,_⟩,false => exact binMoment9C5P0S0K3False.property
  | ⟨2,_⟩,true => exact binMoment9C5P0S0K3True.property
  | ⟨3,_⟩,false => exact binMoment9C5P0S0K4False.property
  | ⟨3,_⟩,true => exact binMoment9C5P0S0K4True.property
  | ⟨4,_⟩,false => exact binMoment9C5P0S0K5False.property
  | ⟨4,_⟩,true => exact binMoment9C5P0S0K5True.property
  | ⟨5,_⟩,false => exact binMoment9C5P0S0K6False.property
  | ⟨5,_⟩,true => exact binMoment9C5P0S0K6True.property
  | ⟨6,_⟩,false => exact binMoment9C5P0S0K7False.property
  | ⟨6,_⟩,true => exact binMoment9C5P0S0K7True.property
  | ⟨i+7,h⟩,_ => exact False.elim (by omega)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem binMomentCase9C5P0S0 (u : Bool) : BinCheck9 (binBatches9 verifiedFamily9 5) 0 0 u := by
  apply binCheckOfSamples9 verifiedFamily9 5 0 0 u (binWindowTarget9P0S0 u) binValues9C5P0S0 agrees
  cases u <;> decide +kernel

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceBinMomentCase9C5P0S1Details
end SourceBinMomentCase9C5P0S1Details
open SourceBinMomentCase9C5P0S1Details

private noncomputable def SourceBinMomentCase9C5P0S1Details.binValues9C5P0S1 : Fin 7 → Bool → ℕ
  | ⟨0,_⟩,false => binMoment9C5P0S1K1False.val
  | ⟨0,_⟩,true => binMoment9C5P0S1K1True.val
  | ⟨1,_⟩,false => binMoment9C5P0S1K2False.val
  | ⟨1,_⟩,true => binMoment9C5P0S1K2True.val
  | ⟨2,_⟩,false => binMoment9C5P0S1K3False.val
  | ⟨2,_⟩,true => binMoment9C5P0S1K3True.val
  | ⟨3,_⟩,false => binMoment9C5P0S1K4False.val
  | ⟨3,_⟩,true => binMoment9C5P0S1K4True.val
  | ⟨4,_⟩,false => binMoment9C5P0S1K5False.val
  | ⟨4,_⟩,true => binMoment9C5P0S1K5True.val
  | ⟨5,_⟩,false => binMoment9C5P0S1K6False.val
  | ⟨5,_⟩,true => binMoment9C5P0S1K6True.val
  | ⟨6,_⟩,false => binMoment9C5P0S1K7False.val
  | ⟨6,_⟩,true => binMoment9C5P0S1K7True.val
  | ⟨i+7,h⟩,_ => False.elim (by omega)

private theorem SourceBinMomentCase9C5P0S1Details.agrees (m : Fin 7) (v : Bool) : binValues9C5P0S1 m v=binSample9 (verifiedFamily9.rows m) 5 0 1 v := by
  match m,v with
  | ⟨0,_⟩,false => exact binMoment9C5P0S1K1False.property
  | ⟨0,_⟩,true => exact binMoment9C5P0S1K1True.property
  | ⟨1,_⟩,false => exact binMoment9C5P0S1K2False.property
  | ⟨1,_⟩,true => exact binMoment9C5P0S1K2True.property
  | ⟨2,_⟩,false => exact binMoment9C5P0S1K3False.property
  | ⟨2,_⟩,true => exact binMoment9C5P0S1K3True.property
  | ⟨3,_⟩,false => exact binMoment9C5P0S1K4False.property
  | ⟨3,_⟩,true => exact binMoment9C5P0S1K4True.property
  | ⟨4,_⟩,false => exact binMoment9C5P0S1K5False.property
  | ⟨4,_⟩,true => exact binMoment9C5P0S1K5True.property
  | ⟨5,_⟩,false => exact binMoment9C5P0S1K6False.property
  | ⟨5,_⟩,true => exact binMoment9C5P0S1K6True.property
  | ⟨6,_⟩,false => exact binMoment9C5P0S1K7False.property
  | ⟨6,_⟩,true => exact binMoment9C5P0S1K7True.property
  | ⟨i+7,h⟩,_ => exact False.elim (by omega)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem binMomentCase9C5P0S1 (u : Bool) : BinCheck9 (binBatches9 verifiedFamily9 5) 0 1 u := by
  apply binCheckOfSamples9 verifiedFamily9 5 0 1 u (binWindowTarget9P0S1 u) binValues9C5P0S1 agrees
  cases u <;> decide +kernel

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceBinMomentCase9C5P1S0Details
end SourceBinMomentCase9C5P1S0Details
open SourceBinMomentCase9C5P1S0Details

private noncomputable def SourceBinMomentCase9C5P1S0Details.binValues9C5P1S0 : Fin 7 → Bool → ℕ
  | ⟨0,_⟩,false => binMoment9C5P1S0K1False.val
  | ⟨0,_⟩,true => binMoment9C5P1S0K1True.val
  | ⟨1,_⟩,false => binMoment9C5P1S0K2False.val
  | ⟨1,_⟩,true => binMoment9C5P1S0K2True.val
  | ⟨2,_⟩,false => binMoment9C5P1S0K3False.val
  | ⟨2,_⟩,true => binMoment9C5P1S0K3True.val
  | ⟨3,_⟩,false => binMoment9C5P1S0K4False.val
  | ⟨3,_⟩,true => binMoment9C5P1S0K4True.val
  | ⟨4,_⟩,false => binMoment9C5P1S0K5False.val
  | ⟨4,_⟩,true => binMoment9C5P1S0K5True.val
  | ⟨5,_⟩,false => binMoment9C5P1S0K6False.val
  | ⟨5,_⟩,true => binMoment9C5P1S0K6True.val
  | ⟨6,_⟩,false => binMoment9C5P1S0K7False.val
  | ⟨6,_⟩,true => binMoment9C5P1S0K7True.val
  | ⟨i+7,h⟩,_ => False.elim (by omega)

private theorem SourceBinMomentCase9C5P1S0Details.agrees (m : Fin 7) (v : Bool) : binValues9C5P1S0 m v=binSample9 (verifiedFamily9.rows m) 5 1 0 v := by
  match m,v with
  | ⟨0,_⟩,false => exact binMoment9C5P1S0K1False.property
  | ⟨0,_⟩,true => exact binMoment9C5P1S0K1True.property
  | ⟨1,_⟩,false => exact binMoment9C5P1S0K2False.property
  | ⟨1,_⟩,true => exact binMoment9C5P1S0K2True.property
  | ⟨2,_⟩,false => exact binMoment9C5P1S0K3False.property
  | ⟨2,_⟩,true => exact binMoment9C5P1S0K3True.property
  | ⟨3,_⟩,false => exact binMoment9C5P1S0K4False.property
  | ⟨3,_⟩,true => exact binMoment9C5P1S0K4True.property
  | ⟨4,_⟩,false => exact binMoment9C5P1S0K5False.property
  | ⟨4,_⟩,true => exact binMoment9C5P1S0K5True.property
  | ⟨5,_⟩,false => exact binMoment9C5P1S0K6False.property
  | ⟨5,_⟩,true => exact binMoment9C5P1S0K6True.property
  | ⟨6,_⟩,false => exact binMoment9C5P1S0K7False.property
  | ⟨6,_⟩,true => exact binMoment9C5P1S0K7True.property
  | ⟨i+7,h⟩,_ => exact False.elim (by omega)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem binMomentCase9C5P1S0 (u : Bool) : BinCheck9 (binBatches9 verifiedFamily9 5) 1 0 u := by
  apply binCheckOfSamples9 verifiedFamily9 5 1 0 u (binWindowTarget9P1S0 u) binValues9C5P1S0 agrees
  cases u <;> decide +kernel

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceBinMomentCase9C5P1S1Details
end SourceBinMomentCase9C5P1S1Details
open SourceBinMomentCase9C5P1S1Details

private noncomputable def SourceBinMomentCase9C5P1S1Details.binValues9C5P1S1 : Fin 7 → Bool → ℕ
  | ⟨0,_⟩,false => binMoment9C5P1S1K1False.val
  | ⟨0,_⟩,true => binMoment9C5P1S1K1True.val
  | ⟨1,_⟩,false => binMoment9C5P1S1K2False.val
  | ⟨1,_⟩,true => binMoment9C5P1S1K2True.val
  | ⟨2,_⟩,false => binMoment9C5P1S1K3False.val
  | ⟨2,_⟩,true => binMoment9C5P1S1K3True.val
  | ⟨3,_⟩,false => binMoment9C5P1S1K4False.val
  | ⟨3,_⟩,true => binMoment9C5P1S1K4True.val
  | ⟨4,_⟩,false => binMoment9C5P1S1K5False.val
  | ⟨4,_⟩,true => binMoment9C5P1S1K5True.val
  | ⟨5,_⟩,false => binMoment9C5P1S1K6False.val
  | ⟨5,_⟩,true => binMoment9C5P1S1K6True.val
  | ⟨6,_⟩,false => binMoment9C5P1S1K7False.val
  | ⟨6,_⟩,true => binMoment9C5P1S1K7True.val
  | ⟨i+7,h⟩,_ => False.elim (by omega)

private theorem SourceBinMomentCase9C5P1S1Details.agrees (m : Fin 7) (v : Bool) : binValues9C5P1S1 m v=binSample9 (verifiedFamily9.rows m) 5 1 1 v := by
  match m,v with
  | ⟨0,_⟩,false => exact binMoment9C5P1S1K1False.property
  | ⟨0,_⟩,true => exact binMoment9C5P1S1K1True.property
  | ⟨1,_⟩,false => exact binMoment9C5P1S1K2False.property
  | ⟨1,_⟩,true => exact binMoment9C5P1S1K2True.property
  | ⟨2,_⟩,false => exact binMoment9C5P1S1K3False.property
  | ⟨2,_⟩,true => exact binMoment9C5P1S1K3True.property
  | ⟨3,_⟩,false => exact binMoment9C5P1S1K4False.property
  | ⟨3,_⟩,true => exact binMoment9C5P1S1K4True.property
  | ⟨4,_⟩,false => exact binMoment9C5P1S1K5False.property
  | ⟨4,_⟩,true => exact binMoment9C5P1S1K5True.property
  | ⟨5,_⟩,false => exact binMoment9C5P1S1K6False.property
  | ⟨5,_⟩,true => exact binMoment9C5P1S1K6True.property
  | ⟨6,_⟩,false => exact binMoment9C5P1S1K7False.property
  | ⟨6,_⟩,true => exact binMoment9C5P1S1K7True.property
  | ⟨i+7,h⟩,_ => exact False.elim (by omega)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem binMomentCase9C5P1S1 (u : Bool) : BinCheck9 (binBatches9 verifiedFamily9 5) 1 1 u := by
  apply binCheckOfSamples9 verifiedFamily9 5 1 1 u (binWindowTarget9P1S1 u) binValues9C5P1S1 agrees
  cases u <;> decide +kernel

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceBinMomentCase9C5P2S0Details
end SourceBinMomentCase9C5P2S0Details
open SourceBinMomentCase9C5P2S0Details

private noncomputable def SourceBinMomentCase9C5P2S0Details.binValues9C5P2S0 : Fin 7 → Bool → ℕ
  | ⟨0,_⟩,false => binMoment9C5P2S0K1False.val
  | ⟨0,_⟩,true => binMoment9C5P2S0K1True.val
  | ⟨1,_⟩,false => binMoment9C5P2S0K2False.val
  | ⟨1,_⟩,true => binMoment9C5P2S0K2True.val
  | ⟨2,_⟩,false => binMoment9C5P2S0K3False.val
  | ⟨2,_⟩,true => binMoment9C5P2S0K3True.val
  | ⟨3,_⟩,false => binMoment9C5P2S0K4False.val
  | ⟨3,_⟩,true => binMoment9C5P2S0K4True.val
  | ⟨4,_⟩,false => binMoment9C5P2S0K5False.val
  | ⟨4,_⟩,true => binMoment9C5P2S0K5True.val
  | ⟨5,_⟩,false => binMoment9C5P2S0K6False.val
  | ⟨5,_⟩,true => binMoment9C5P2S0K6True.val
  | ⟨6,_⟩,false => binMoment9C5P2S0K7False.val
  | ⟨6,_⟩,true => binMoment9C5P2S0K7True.val
  | ⟨i+7,h⟩,_ => False.elim (by omega)

private theorem SourceBinMomentCase9C5P2S0Details.agrees (m : Fin 7) (v : Bool) : binValues9C5P2S0 m v=binSample9 (verifiedFamily9.rows m) 5 2 0 v := by
  match m,v with
  | ⟨0,_⟩,false => exact binMoment9C5P2S0K1False.property
  | ⟨0,_⟩,true => exact binMoment9C5P2S0K1True.property
  | ⟨1,_⟩,false => exact binMoment9C5P2S0K2False.property
  | ⟨1,_⟩,true => exact binMoment9C5P2S0K2True.property
  | ⟨2,_⟩,false => exact binMoment9C5P2S0K3False.property
  | ⟨2,_⟩,true => exact binMoment9C5P2S0K3True.property
  | ⟨3,_⟩,false => exact binMoment9C5P2S0K4False.property
  | ⟨3,_⟩,true => exact binMoment9C5P2S0K4True.property
  | ⟨4,_⟩,false => exact binMoment9C5P2S0K5False.property
  | ⟨4,_⟩,true => exact binMoment9C5P2S0K5True.property
  | ⟨5,_⟩,false => exact binMoment9C5P2S0K6False.property
  | ⟨5,_⟩,true => exact binMoment9C5P2S0K6True.property
  | ⟨6,_⟩,false => exact binMoment9C5P2S0K7False.property
  | ⟨6,_⟩,true => exact binMoment9C5P2S0K7True.property
  | ⟨i+7,h⟩,_ => exact False.elim (by omega)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem binMomentCase9C5P2S0 (u : Bool) : BinCheck9 (binBatches9 verifiedFamily9 5) 2 0 u := by
  apply binCheckOfSamples9 verifiedFamily9 5 2 0 u (binWindowTarget9P2S0 u) binValues9C5P2S0 agrees
  cases u <;> decide +kernel

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceBinMomentCase9C5P2S1Details
end SourceBinMomentCase9C5P2S1Details
open SourceBinMomentCase9C5P2S1Details

private noncomputable def SourceBinMomentCase9C5P2S1Details.binValues9C5P2S1 : Fin 7 → Bool → ℕ
  | ⟨0,_⟩,false => binMoment9C5P2S1K1False.val
  | ⟨0,_⟩,true => binMoment9C5P2S1K1True.val
  | ⟨1,_⟩,false => binMoment9C5P2S1K2False.val
  | ⟨1,_⟩,true => binMoment9C5P2S1K2True.val
  | ⟨2,_⟩,false => binMoment9C5P2S1K3False.val
  | ⟨2,_⟩,true => binMoment9C5P2S1K3True.val
  | ⟨3,_⟩,false => binMoment9C5P2S1K4False.val
  | ⟨3,_⟩,true => binMoment9C5P2S1K4True.val
  | ⟨4,_⟩,false => binMoment9C5P2S1K5False.val
  | ⟨4,_⟩,true => binMoment9C5P2S1K5True.val
  | ⟨5,_⟩,false => binMoment9C5P2S1K6False.val
  | ⟨5,_⟩,true => binMoment9C5P2S1K6True.val
  | ⟨6,_⟩,false => binMoment9C5P2S1K7False.val
  | ⟨6,_⟩,true => binMoment9C5P2S1K7True.val
  | ⟨i+7,h⟩,_ => False.elim (by omega)

private theorem SourceBinMomentCase9C5P2S1Details.agrees (m : Fin 7) (v : Bool) : binValues9C5P2S1 m v=binSample9 (verifiedFamily9.rows m) 5 2 1 v := by
  match m,v with
  | ⟨0,_⟩,false => exact binMoment9C5P2S1K1False.property
  | ⟨0,_⟩,true => exact binMoment9C5P2S1K1True.property
  | ⟨1,_⟩,false => exact binMoment9C5P2S1K2False.property
  | ⟨1,_⟩,true => exact binMoment9C5P2S1K2True.property
  | ⟨2,_⟩,false => exact binMoment9C5P2S1K3False.property
  | ⟨2,_⟩,true => exact binMoment9C5P2S1K3True.property
  | ⟨3,_⟩,false => exact binMoment9C5P2S1K4False.property
  | ⟨3,_⟩,true => exact binMoment9C5P2S1K4True.property
  | ⟨4,_⟩,false => exact binMoment9C5P2S1K5False.property
  | ⟨4,_⟩,true => exact binMoment9C5P2S1K5True.property
  | ⟨5,_⟩,false => exact binMoment9C5P2S1K6False.property
  | ⟨5,_⟩,true => exact binMoment9C5P2S1K6True.property
  | ⟨6,_⟩,false => exact binMoment9C5P2S1K7False.property
  | ⟨6,_⟩,true => exact binMoment9C5P2S1K7True.property
  | ⟨i+7,h⟩,_ => exact False.elim (by omega)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem binMomentCase9C5P2S1 (u : Bool) : BinCheck9 (binBatches9 verifiedFamily9 5) 2 1 u := by
  apply binCheckOfSamples9 verifiedFamily9 5 2 1 u (binWindowTarget9P2S1 u) binValues9C5P2S1 agrees
  cases u <;> decide +kernel

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceBinMomentCase9C5P2S2Details
end SourceBinMomentCase9C5P2S2Details
open SourceBinMomentCase9C5P2S2Details

private noncomputable def SourceBinMomentCase9C5P2S2Details.binValues9C5P2S2 : Fin 7 → Bool → ℕ
  | ⟨0,_⟩,false => binMoment9C5P2S2K1False.val
  | ⟨0,_⟩,true => binMoment9C5P2S2K1True.val
  | ⟨1,_⟩,false => binMoment9C5P2S2K2False.val
  | ⟨1,_⟩,true => binMoment9C5P2S2K2True.val
  | ⟨2,_⟩,false => binMoment9C5P2S2K3False.val
  | ⟨2,_⟩,true => binMoment9C5P2S2K3True.val
  | ⟨3,_⟩,false => binMoment9C5P2S2K4False.val
  | ⟨3,_⟩,true => binMoment9C5P2S2K4True.val
  | ⟨4,_⟩,false => binMoment9C5P2S2K5False.val
  | ⟨4,_⟩,true => binMoment9C5P2S2K5True.val
  | ⟨5,_⟩,false => binMoment9C5P2S2K6False.val
  | ⟨5,_⟩,true => binMoment9C5P2S2K6True.val
  | ⟨6,_⟩,false => binMoment9C5P2S2K7False.val
  | ⟨6,_⟩,true => binMoment9C5P2S2K7True.val
  | ⟨i+7,h⟩,_ => False.elim (by omega)

private theorem SourceBinMomentCase9C5P2S2Details.agrees (m : Fin 7) (v : Bool) : binValues9C5P2S2 m v=binSample9 (verifiedFamily9.rows m) 5 2 2 v := by
  match m,v with
  | ⟨0,_⟩,false => exact binMoment9C5P2S2K1False.property
  | ⟨0,_⟩,true => exact binMoment9C5P2S2K1True.property
  | ⟨1,_⟩,false => exact binMoment9C5P2S2K2False.property
  | ⟨1,_⟩,true => exact binMoment9C5P2S2K2True.property
  | ⟨2,_⟩,false => exact binMoment9C5P2S2K3False.property
  | ⟨2,_⟩,true => exact binMoment9C5P2S2K3True.property
  | ⟨3,_⟩,false => exact binMoment9C5P2S2K4False.property
  | ⟨3,_⟩,true => exact binMoment9C5P2S2K4True.property
  | ⟨4,_⟩,false => exact binMoment9C5P2S2K5False.property
  | ⟨4,_⟩,true => exact binMoment9C5P2S2K5True.property
  | ⟨5,_⟩,false => exact binMoment9C5P2S2K6False.property
  | ⟨5,_⟩,true => exact binMoment9C5P2S2K6True.property
  | ⟨6,_⟩,false => exact binMoment9C5P2S2K7False.property
  | ⟨6,_⟩,true => exact binMoment9C5P2S2K7True.property
  | ⟨i+7,h⟩,_ => exact False.elim (by omega)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem binMomentCase9C5P2S2 (u : Bool) : BinCheck9 (binBatches9 verifiedFamily9 5) 2 2 u := by
  apply binCheckOfSamples9 verifiedFamily9 5 2 2 u (binWindowTarget9P2S2 u) binValues9C5P2S2 agrees
  cases u <;> decide +kernel

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceBinMomentCase9C5P3S1Details
end SourceBinMomentCase9C5P3S1Details
open SourceBinMomentCase9C5P3S1Details

private noncomputable def SourceBinMomentCase9C5P3S1Details.binValues9C5P3S1 : Fin 7 → Bool → ℕ
  | ⟨0,_⟩,false => binMoment9C5P3S1K1False.val
  | ⟨0,_⟩,true => binMoment9C5P3S1K1True.val
  | ⟨1,_⟩,false => binMoment9C5P3S1K2False.val
  | ⟨1,_⟩,true => binMoment9C5P3S1K2True.val
  | ⟨2,_⟩,false => binMoment9C5P3S1K3False.val
  | ⟨2,_⟩,true => binMoment9C5P3S1K3True.val
  | ⟨3,_⟩,false => binMoment9C5P3S1K4False.val
  | ⟨3,_⟩,true => binMoment9C5P3S1K4True.val
  | ⟨4,_⟩,false => binMoment9C5P3S1K5False.val
  | ⟨4,_⟩,true => binMoment9C5P3S1K5True.val
  | ⟨5,_⟩,false => binMoment9C5P3S1K6False.val
  | ⟨5,_⟩,true => binMoment9C5P3S1K6True.val
  | ⟨6,_⟩,false => binMoment9C5P3S1K7False.val
  | ⟨6,_⟩,true => binMoment9C5P3S1K7True.val
  | ⟨i+7,h⟩,_ => False.elim (by omega)

private theorem SourceBinMomentCase9C5P3S1Details.agrees (m : Fin 7) (v : Bool) : binValues9C5P3S1 m v=binSample9 (verifiedFamily9.rows m) 5 3 1 v := by
  match m,v with
  | ⟨0,_⟩,false => exact binMoment9C5P3S1K1False.property
  | ⟨0,_⟩,true => exact binMoment9C5P3S1K1True.property
  | ⟨1,_⟩,false => exact binMoment9C5P3S1K2False.property
  | ⟨1,_⟩,true => exact binMoment9C5P3S1K2True.property
  | ⟨2,_⟩,false => exact binMoment9C5P3S1K3False.property
  | ⟨2,_⟩,true => exact binMoment9C5P3S1K3True.property
  | ⟨3,_⟩,false => exact binMoment9C5P3S1K4False.property
  | ⟨3,_⟩,true => exact binMoment9C5P3S1K4True.property
  | ⟨4,_⟩,false => exact binMoment9C5P3S1K5False.property
  | ⟨4,_⟩,true => exact binMoment9C5P3S1K5True.property
  | ⟨5,_⟩,false => exact binMoment9C5P3S1K6False.property
  | ⟨5,_⟩,true => exact binMoment9C5P3S1K6True.property
  | ⟨6,_⟩,false => exact binMoment9C5P3S1K7False.property
  | ⟨6,_⟩,true => exact binMoment9C5P3S1K7True.property
  | ⟨i+7,h⟩,_ => exact False.elim (by omega)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem binMomentCase9C5P3S1 (u : Bool) : BinCheck9 (binBatches9 verifiedFamily9 5) 3 1 u := by
  apply binCheckOfSamples9 verifiedFamily9 5 3 1 u (binWindowTarget9P3S1 u) binValues9C5P3S1 agrees
  cases u <;> decide +kernel

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def binMoment9C1P2S0K2False :=
  binFromAdjacent9 savedRow9_2 (referenceScalar9 ⟨1,by decide⟩) (by decide) 1 0 2 0 0 0 false (by decide) (by decide) (by decide) binMoment9C1P0S0K2False (savedNatural (adjacentSample9 savedRow9_2 1 2 0 (refinedLayout9.firstBin 0 0+4*0) 0 false binMoment9C1P0S0K2False.val))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def binMoment9C1P2S0K2True :=
  binFromAdjacent9 savedRow9_2 (referenceScalar9 ⟨1,by decide⟩) (by decide) 1 0 2 0 0 0 true (by decide) (by decide) (by decide) binMoment9C1P0S0K2True (savedNatural (adjacentSample9 savedRow9_2 1 2 0 (refinedLayout9.firstBin 0 0+4*0) 0 true binMoment9C1P0S0K2True.val))

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def binMoment9C1P2S2K6False :=
  binFromAdjacent9 savedRow9_6 (referenceScalar9 ⟨5,by decide⟩) (by decide) 1 0 2 0 2 262131 false (by decide) (by decide) (by decide) binMoment9C1P0S0K6False (savedNatural (adjacentSample9 savedRow9_6 1 2 2 (refinedLayout9.firstBin 0 0+4*262131) 262131 false binMoment9C1P0S0K6False.val))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def binMoment9C1P2S2K6True :=
  binFromAdjacent9 savedRow9_6 (referenceScalar9 ⟨5,by decide⟩) (by decide) 1 0 2 0 2 262131 true (by decide) (by decide) (by decide) binMoment9C1P0S0K6True (savedNatural (adjacentSample9 savedRow9_6 1 2 2 (refinedLayout9.firstBin 0 0+4*262131) 262131 true binMoment9C1P0S0K6True.val))

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def binMoment9C1P3S0K3False :=
  binFromAdjacent9 savedRow9_3 (referenceScalar9 ⟨2,by decide⟩) (by decide) 1 0 3 0 0 0 false (by decide) (by decide) (by decide) binMoment9C1P0S0K3False (savedNatural (adjacentSample9 savedRow9_3 1 3 0 (refinedLayout9.firstBin 0 0+4*0) 0 false binMoment9C1P0S0K3False.val))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def binMoment9C1P3S0K3True :=
  binFromAdjacent9 savedRow9_3 (referenceScalar9 ⟨2,by decide⟩) (by decide) 1 0 3 0 0 0 true (by decide) (by decide) (by decide) binMoment9C1P0S0K3True (savedNatural (adjacentSample9 savedRow9_3 1 3 0 (refinedLayout9.firstBin 0 0+4*0) 0 true binMoment9C1P0S0K3True.val))

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def binMoment9C4P1S1K3False :=
  binFromAdjacent9 savedRow9_3 (referenceScalar9 ⟨2,by decide⟩) (by decide) 4 0 1 0 1 262131 false (by decide) (by decide) (by decide) binMoment9C4P0S0K3False (savedNatural (adjacentSample9 savedRow9_3 4 1 1 (refinedLayout9.firstBin 0 0+4*262131) 262131 false binMoment9C4P0S0K3False.val))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def binMoment9C4P1S1K3True :=
  binFromAdjacent9 savedRow9_3 (referenceScalar9 ⟨2,by decide⟩) (by decide) 4 0 1 0 1 262131 true (by decide) (by decide) (by decide) binMoment9C4P0S0K3True (savedNatural (adjacentSample9 savedRow9_3 4 1 1 (refinedLayout9.firstBin 0 0+4*262131) 262131 true binMoment9C4P0S0K3True.val))

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def binMoment9C4P3S2K4False :=
  binFromAdjacent9 savedRow9_4 (referenceScalar9 ⟨3,by decide⟩) (by decide) 4 0 3 0 2 262131 false (by decide) (by decide) (by decide) binMoment9C4P0S0K4False (savedNatural (adjacentSample9 savedRow9_4 4 3 2 (refinedLayout9.firstBin 0 0+4*262131) 262131 false binMoment9C4P0S0K4False.val))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def binMoment9C4P3S2K4True :=
  binFromAdjacent9 savedRow9_4 (referenceScalar9 ⟨3,by decide⟩) (by decide) 4 0 3 0 2 262131 true (by decide) (by decide) (by decide) binMoment9C4P0S0K4True (savedNatural (adjacentSample9 savedRow9_4 4 3 2 (refinedLayout9.firstBin 0 0+4*262131) 262131 true binMoment9C4P0S0K4True.val))

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.Edges PrimePowerAP.BinTransfer PrimePowerAP.Boxes

namespace SourceSortedClass27N12Details
end SourceSortedClass27N12Details
open SourceSortedClass27N12Details

private noncomputable def SourceSortedClass27N12Details.batches : LayoutBatches grid27 bandLayout524288 12 :=
  buildLayoutBatch shape27 family27 (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def SourceSortedClass27N12Details.signsCertificate : PLift (∀ p s u, FastGridCheck batches 18 341 uniformTable27.slope uniformTable27.budget uniformTable27.offset p s u) :=
  ⟨by
  intro p s u
  apply streamWindowWord (c:=12) shape27 family27 (by decide) p s u (savedPhase27 p s u)
  fin_cases p <;> fin_cases s <;> cases u <;> decide +kernel⟩

private theorem SourceSortedClass27N12Details.signs : ∀ p s u, FastGridCheck batches 18 341 uniformTable27.slope uniformTable27.budget uniformTable27.offset p s u := SourceSortedClass27N12Details.signsCertificate.down

theorem sorted_class27_12 {n : ℕ} (hl : 10^11 ≤ n) (hu : n ≤ 10^12) :
    |FiniteBand.psi 27 (grid27.group.residue 12) n-(n:ℝ)/(27:ℕ).totient|≤4*Real.sqrt n := by
  apply sorted_band_from_checks27 (by decide) (by decide) _ hl hu
  exact fast_grid_checks shape27 scanRoom27 batches (by decide) 18 341 _ _ _ signs

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP PrimePowerAP.Cyclic

namespace SourceBinClass9N0Details
end SourceBinClass9N0Details
open SourceBinClass9N0Details

private noncomputable def SourceBinClass9N0Details.batches := binBatches9 verifiedFamily9 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem SourceBinClass9N0Details.checks : ∀ p s u, BinCheck9 batches p s u := by
  intro p s u
  fin_cases p <;> fin_cases s
  · exact binMomentCase9C0P0S0 u
  · exact binMomentCase9C0P0S1 u
  · exact binMomentCase9C0P0S2 u
  · exact binMomentCase9C0P1S0 u
  · exact binMomentCase9C0P1S1 u
  · exact binMomentCase9C0P1S2 u
  · exact binMomentCase9C0P2S0 u
  · exact binMomentCase9C0P2S1 u
  · exact binMomentCase9C0P2S2 u
  · exact binMomentCase9C0P3S0 u
  · exact binMomentCase9C0P3S1 u
  · exact binMomentCase9C0P3S2 u

theorem affine_class9_0 {n : ℕ} (hl : 10^11 ≤ n) (hu : n ≤ 10^12) :
    |FiniteBand.psi 9 (res 9 0) n-(n:ℝ)/(9:ℕ).totient|≤4*Real.sqrt n :=
  fine_bins9_of_checks 0 batches checks hl hu

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP PrimePowerAP.Cyclic

namespace SourceBinClass9N2Details
end SourceBinClass9N2Details
open SourceBinClass9N2Details

private noncomputable def SourceBinClass9N2Details.batches := binBatches9 verifiedFamily9 2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem SourceBinClass9N2Details.checks : ∀ p s u, BinCheck9 batches p s u := by
  intro p s u
  fin_cases p <;> fin_cases s
  · exact binMomentCase9C2P0S0 u
  · exact binMomentCase9C2P0S1 u
  · exact binMomentCase9C2P0S2 u
  · exact binMomentCase9C2P1S0 u
  · exact binMomentCase9C2P1S1 u
  · exact binMomentCase9C2P1S2 u
  · exact binMomentCase9C2P2S0 u
  · exact binMomentCase9C2P2S1 u
  · exact binMomentCase9C2P2S2 u
  · exact binMomentCase9C2P3S0 u
  · exact binMomentCase9C2P3S1 u
  · exact binMomentCase9C2P3S2 u

theorem affine_class9_2 {n : ℕ} (hl : 10^11 ≤ n) (hu : n ≤ 10^12) :
    |FiniteBand.psi 9 (res 9 2) n-(n:ℝ)/(9:ℕ).totient|≤4*Real.sqrt n :=
  fine_bins9_of_checks 2 batches checks hl hu

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP PrimePowerAP.Cyclic

namespace SourceBinClass9N3Details
end SourceBinClass9N3Details
open SourceBinClass9N3Details

private noncomputable def SourceBinClass9N3Details.batches := binBatches9 verifiedFamily9 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem SourceBinClass9N3Details.checks : ∀ p s u, BinCheck9 batches p s u := by
  intro p s u
  fin_cases p <;> fin_cases s
  · exact binMomentCase9C3P0S0 u
  · exact binMomentCase9C3P0S1 u
  · exact binMomentCase9C3P0S2 u
  · exact binMomentCase9C3P1S0 u
  · exact binMomentCase9C3P1S1 u
  · exact binMomentCase9C3P1S2 u
  · exact binMomentCase9C3P2S0 u
  · exact binMomentCase9C3P2S1 u
  · exact binMomentCase9C3P2S2 u
  · exact binMomentCase9C3P3S0 u
  · exact binMomentCase9C3P3S1 u
  · exact binMomentCase9C3P3S2 u

theorem affine_class9_3 {n : ℕ} (hl : 10^11 ≤ n) (hu : n ≤ 10^12) :
    |FiniteBand.psi 9 (res 9 3) n-(n:ℝ)/(9:ℕ).totient|≤4*Real.sqrt n :=
  fine_bins9_of_checks 3 batches checks hl hu

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP PrimePowerAP.Cyclic

namespace SourceBinClass9N5Details
end SourceBinClass9N5Details
open SourceBinClass9N5Details

private noncomputable def SourceBinClass9N5Details.batches := binBatches9 verifiedFamily9 5

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem SourceBinClass9N5Details.checks : ∀ p s u, BinCheck9 batches p s u := by
  intro p s u
  fin_cases p <;> fin_cases s
  · exact binMomentCase9C5P0S0 u
  · exact binMomentCase9C5P0S1 u
  · exact binMomentCase9C5P0S2 u
  · exact binMomentCase9C5P1S0 u
  · exact binMomentCase9C5P1S1 u
  · exact binMomentCase9C5P1S2 u
  · exact binMomentCase9C5P2S0 u
  · exact binMomentCase9C5P2S1 u
  · exact binMomentCase9C5P2S2 u
  · exact binMomentCase9C5P3S0 u
  · exact binMomentCase9C5P3S1 u
  · exact binMomentCase9C5P3S2 u

theorem affine_class9_5 {n : ℕ} (hl : 10^11 ≤ n) (hu : n ≤ 10^12) :
    |FiniteBand.psi 9 (res 9 5) n-(n:ℝ)/(9:ℕ).totient|≤4*Real.sqrt n :=
  fine_bins9_of_checks 5 batches checks hl hu

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceBinMomentCase9C1P2S0Details
end SourceBinMomentCase9C1P2S0Details
open SourceBinMomentCase9C1P2S0Details

private noncomputable def SourceBinMomentCase9C1P2S0Details.binValues9C1P2S0 : Fin 7 → Bool → ℕ
  | ⟨0,_⟩,false => binMoment9C1P2S0K1False.val
  | ⟨0,_⟩,true => binMoment9C1P2S0K1True.val
  | ⟨1,_⟩,false => binMoment9C1P2S0K2False.val
  | ⟨1,_⟩,true => binMoment9C1P2S0K2True.val
  | ⟨2,_⟩,false => binMoment9C1P2S0K3False.val
  | ⟨2,_⟩,true => binMoment9C1P2S0K3True.val
  | ⟨3,_⟩,false => binMoment9C1P2S0K4False.val
  | ⟨3,_⟩,true => binMoment9C1P2S0K4True.val
  | ⟨4,_⟩,false => binMoment9C1P2S0K5False.val
  | ⟨4,_⟩,true => binMoment9C1P2S0K5True.val
  | ⟨5,_⟩,false => binMoment9C1P2S0K6False.val
  | ⟨5,_⟩,true => binMoment9C1P2S0K6True.val
  | ⟨6,_⟩,false => binMoment9C1P2S0K7False.val
  | ⟨6,_⟩,true => binMoment9C1P2S0K7True.val
  | ⟨i+7,h⟩,_ => False.elim (by omega)

private theorem SourceBinMomentCase9C1P2S0Details.agrees (m : Fin 7) (v : Bool) : binValues9C1P2S0 m v=binSample9 (verifiedFamily9.rows m) 1 2 0 v := by
  match m,v with
  | ⟨0,_⟩,false => exact binMoment9C1P2S0K1False.property
  | ⟨0,_⟩,true => exact binMoment9C1P2S0K1True.property
  | ⟨1,_⟩,false => exact binMoment9C1P2S0K2False.property
  | ⟨1,_⟩,true => exact binMoment9C1P2S0K2True.property
  | ⟨2,_⟩,false => exact binMoment9C1P2S0K3False.property
  | ⟨2,_⟩,true => exact binMoment9C1P2S0K3True.property
  | ⟨3,_⟩,false => exact binMoment9C1P2S0K4False.property
  | ⟨3,_⟩,true => exact binMoment9C1P2S0K4True.property
  | ⟨4,_⟩,false => exact binMoment9C1P2S0K5False.property
  | ⟨4,_⟩,true => exact binMoment9C1P2S0K5True.property
  | ⟨5,_⟩,false => exact binMoment9C1P2S0K6False.property
  | ⟨5,_⟩,true => exact binMoment9C1P2S0K6True.property
  | ⟨6,_⟩,false => exact binMoment9C1P2S0K7False.property
  | ⟨6,_⟩,true => exact binMoment9C1P2S0K7True.property
  | ⟨i+7,h⟩,_ => exact False.elim (by omega)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem binMomentCase9C1P2S0 (u : Bool) : BinCheck9 (binBatches9 verifiedFamily9 1) 2 0 u := by
  apply binCheckOfSamples9 verifiedFamily9 1 2 0 u (binWindowTarget9P2S0 u) binValues9C1P2S0 agrees
  cases u <;> decide +kernel

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceBinMomentCase9C1P2S2Details
end SourceBinMomentCase9C1P2S2Details
open SourceBinMomentCase9C1P2S2Details

private noncomputable def SourceBinMomentCase9C1P2S2Details.binValues9C1P2S2 : Fin 7 → Bool → ℕ
  | ⟨0,_⟩,false => binMoment9C1P2S2K1False.val
  | ⟨0,_⟩,true => binMoment9C1P2S2K1True.val
  | ⟨1,_⟩,false => binMoment9C1P2S2K2False.val
  | ⟨1,_⟩,true => binMoment9C1P2S2K2True.val
  | ⟨2,_⟩,false => binMoment9C1P2S2K3False.val
  | ⟨2,_⟩,true => binMoment9C1P2S2K3True.val
  | ⟨3,_⟩,false => binMoment9C1P2S2K4False.val
  | ⟨3,_⟩,true => binMoment9C1P2S2K4True.val
  | ⟨4,_⟩,false => binMoment9C1P2S2K5False.val
  | ⟨4,_⟩,true => binMoment9C1P2S2K5True.val
  | ⟨5,_⟩,false => binMoment9C1P2S2K6False.val
  | ⟨5,_⟩,true => binMoment9C1P2S2K6True.val
  | ⟨6,_⟩,false => binMoment9C1P2S2K7False.val
  | ⟨6,_⟩,true => binMoment9C1P2S2K7True.val
  | ⟨i+7,h⟩,_ => False.elim (by omega)

private theorem SourceBinMomentCase9C1P2S2Details.agrees (m : Fin 7) (v : Bool) : binValues9C1P2S2 m v=binSample9 (verifiedFamily9.rows m) 1 2 2 v := by
  match m,v with
  | ⟨0,_⟩,false => exact binMoment9C1P2S2K1False.property
  | ⟨0,_⟩,true => exact binMoment9C1P2S2K1True.property
  | ⟨1,_⟩,false => exact binMoment9C1P2S2K2False.property
  | ⟨1,_⟩,true => exact binMoment9C1P2S2K2True.property
  | ⟨2,_⟩,false => exact binMoment9C1P2S2K3False.property
  | ⟨2,_⟩,true => exact binMoment9C1P2S2K3True.property
  | ⟨3,_⟩,false => exact binMoment9C1P2S2K4False.property
  | ⟨3,_⟩,true => exact binMoment9C1P2S2K4True.property
  | ⟨4,_⟩,false => exact binMoment9C1P2S2K5False.property
  | ⟨4,_⟩,true => exact binMoment9C1P2S2K5True.property
  | ⟨5,_⟩,false => exact binMoment9C1P2S2K6False.property
  | ⟨5,_⟩,true => exact binMoment9C1P2S2K6True.property
  | ⟨6,_⟩,false => exact binMoment9C1P2S2K7False.property
  | ⟨6,_⟩,true => exact binMoment9C1P2S2K7True.property
  | ⟨i+7,h⟩,_ => exact False.elim (by omega)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem binMomentCase9C1P2S2 (u : Bool) : BinCheck9 (binBatches9 verifiedFamily9 1) 2 2 u := by
  apply binCheckOfSamples9 verifiedFamily9 1 2 2 u (binWindowTarget9P2S2 u) binValues9C1P2S2 agrees
  cases u <;> decide +kernel

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceBinMomentCase9C1P3S0Details
end SourceBinMomentCase9C1P3S0Details
open SourceBinMomentCase9C1P3S0Details

private noncomputable def SourceBinMomentCase9C1P3S0Details.binValues9C1P3S0 : Fin 7 → Bool → ℕ
  | ⟨0,_⟩,false => binMoment9C1P3S0K1False.val
  | ⟨0,_⟩,true => binMoment9C1P3S0K1True.val
  | ⟨1,_⟩,false => binMoment9C1P3S0K2False.val
  | ⟨1,_⟩,true => binMoment9C1P3S0K2True.val
  | ⟨2,_⟩,false => binMoment9C1P3S0K3False.val
  | ⟨2,_⟩,true => binMoment9C1P3S0K3True.val
  | ⟨3,_⟩,false => binMoment9C1P3S0K4False.val
  | ⟨3,_⟩,true => binMoment9C1P3S0K4True.val
  | ⟨4,_⟩,false => binMoment9C1P3S0K5False.val
  | ⟨4,_⟩,true => binMoment9C1P3S0K5True.val
  | ⟨5,_⟩,false => binMoment9C1P3S0K6False.val
  | ⟨5,_⟩,true => binMoment9C1P3S0K6True.val
  | ⟨6,_⟩,false => binMoment9C1P3S0K7False.val
  | ⟨6,_⟩,true => binMoment9C1P3S0K7True.val
  | ⟨i+7,h⟩,_ => False.elim (by omega)

private theorem SourceBinMomentCase9C1P3S0Details.agrees (m : Fin 7) (v : Bool) : binValues9C1P3S0 m v=binSample9 (verifiedFamily9.rows m) 1 3 0 v := by
  match m,v with
  | ⟨0,_⟩,false => exact binMoment9C1P3S0K1False.property
  | ⟨0,_⟩,true => exact binMoment9C1P3S0K1True.property
  | ⟨1,_⟩,false => exact binMoment9C1P3S0K2False.property
  | ⟨1,_⟩,true => exact binMoment9C1P3S0K2True.property
  | ⟨2,_⟩,false => exact binMoment9C1P3S0K3False.property
  | ⟨2,_⟩,true => exact binMoment9C1P3S0K3True.property
  | ⟨3,_⟩,false => exact binMoment9C1P3S0K4False.property
  | ⟨3,_⟩,true => exact binMoment9C1P3S0K4True.property
  | ⟨4,_⟩,false => exact binMoment9C1P3S0K5False.property
  | ⟨4,_⟩,true => exact binMoment9C1P3S0K5True.property
  | ⟨5,_⟩,false => exact binMoment9C1P3S0K6False.property
  | ⟨5,_⟩,true => exact binMoment9C1P3S0K6True.property
  | ⟨6,_⟩,false => exact binMoment9C1P3S0K7False.property
  | ⟨6,_⟩,true => exact binMoment9C1P3S0K7True.property
  | ⟨i+7,h⟩,_ => exact False.elim (by omega)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem binMomentCase9C1P3S0 (u : Bool) : BinCheck9 (binBatches9 verifiedFamily9 1) 3 0 u := by
  apply binCheckOfSamples9 verifiedFamily9 1 3 0 u (binWindowTarget9P3S0 u) binValues9C1P3S0 agrees
  cases u <;> decide +kernel

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceBinMomentCase9C4P1S1Details
end SourceBinMomentCase9C4P1S1Details
open SourceBinMomentCase9C4P1S1Details

private noncomputable def SourceBinMomentCase9C4P1S1Details.binValues9C4P1S1 : Fin 7 → Bool → ℕ
  | ⟨0,_⟩,false => binMoment9C4P1S1K1False.val
  | ⟨0,_⟩,true => binMoment9C4P1S1K1True.val
  | ⟨1,_⟩,false => binMoment9C4P1S1K2False.val
  | ⟨1,_⟩,true => binMoment9C4P1S1K2True.val
  | ⟨2,_⟩,false => binMoment9C4P1S1K3False.val
  | ⟨2,_⟩,true => binMoment9C4P1S1K3True.val
  | ⟨3,_⟩,false => binMoment9C4P1S1K4False.val
  | ⟨3,_⟩,true => binMoment9C4P1S1K4True.val
  | ⟨4,_⟩,false => binMoment9C4P1S1K5False.val
  | ⟨4,_⟩,true => binMoment9C4P1S1K5True.val
  | ⟨5,_⟩,false => binMoment9C4P1S1K6False.val
  | ⟨5,_⟩,true => binMoment9C4P1S1K6True.val
  | ⟨6,_⟩,false => binMoment9C4P1S1K7False.val
  | ⟨6,_⟩,true => binMoment9C4P1S1K7True.val
  | ⟨i+7,h⟩,_ => False.elim (by omega)

private theorem SourceBinMomentCase9C4P1S1Details.agrees (m : Fin 7) (v : Bool) : binValues9C4P1S1 m v=binSample9 (verifiedFamily9.rows m) 4 1 1 v := by
  match m,v with
  | ⟨0,_⟩,false => exact binMoment9C4P1S1K1False.property
  | ⟨0,_⟩,true => exact binMoment9C4P1S1K1True.property
  | ⟨1,_⟩,false => exact binMoment9C4P1S1K2False.property
  | ⟨1,_⟩,true => exact binMoment9C4P1S1K2True.property
  | ⟨2,_⟩,false => exact binMoment9C4P1S1K3False.property
  | ⟨2,_⟩,true => exact binMoment9C4P1S1K3True.property
  | ⟨3,_⟩,false => exact binMoment9C4P1S1K4False.property
  | ⟨3,_⟩,true => exact binMoment9C4P1S1K4True.property
  | ⟨4,_⟩,false => exact binMoment9C4P1S1K5False.property
  | ⟨4,_⟩,true => exact binMoment9C4P1S1K5True.property
  | ⟨5,_⟩,false => exact binMoment9C4P1S1K6False.property
  | ⟨5,_⟩,true => exact binMoment9C4P1S1K6True.property
  | ⟨6,_⟩,false => exact binMoment9C4P1S1K7False.property
  | ⟨6,_⟩,true => exact binMoment9C4P1S1K7True.property
  | ⟨i+7,h⟩,_ => exact False.elim (by omega)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem binMomentCase9C4P1S1 (u : Bool) : BinCheck9 (binBatches9 verifiedFamily9 4) 1 1 u := by
  apply binCheckOfSamples9 verifiedFamily9 4 1 1 u (binWindowTarget9P1S1 u) binValues9C4P1S1 agrees
  cases u <;> decide +kernel

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

namespace SourceBinMomentCase9C4P3S2Details
end SourceBinMomentCase9C4P3S2Details
open SourceBinMomentCase9C4P3S2Details

private noncomputable def SourceBinMomentCase9C4P3S2Details.binValues9C4P3S2 : Fin 7 → Bool → ℕ
  | ⟨0,_⟩,false => binMoment9C4P3S2K1False.val
  | ⟨0,_⟩,true => binMoment9C4P3S2K1True.val
  | ⟨1,_⟩,false => binMoment9C4P3S2K2False.val
  | ⟨1,_⟩,true => binMoment9C4P3S2K2True.val
  | ⟨2,_⟩,false => binMoment9C4P3S2K3False.val
  | ⟨2,_⟩,true => binMoment9C4P3S2K3True.val
  | ⟨3,_⟩,false => binMoment9C4P3S2K4False.val
  | ⟨3,_⟩,true => binMoment9C4P3S2K4True.val
  | ⟨4,_⟩,false => binMoment9C4P3S2K5False.val
  | ⟨4,_⟩,true => binMoment9C4P3S2K5True.val
  | ⟨5,_⟩,false => binMoment9C4P3S2K6False.val
  | ⟨5,_⟩,true => binMoment9C4P3S2K6True.val
  | ⟨6,_⟩,false => binMoment9C4P3S2K7False.val
  | ⟨6,_⟩,true => binMoment9C4P3S2K7True.val
  | ⟨i+7,h⟩,_ => False.elim (by omega)

private theorem SourceBinMomentCase9C4P3S2Details.agrees (m : Fin 7) (v : Bool) : binValues9C4P3S2 m v=binSample9 (verifiedFamily9.rows m) 4 3 2 v := by
  match m,v with
  | ⟨0,_⟩,false => exact binMoment9C4P3S2K1False.property
  | ⟨0,_⟩,true => exact binMoment9C4P3S2K1True.property
  | ⟨1,_⟩,false => exact binMoment9C4P3S2K2False.property
  | ⟨1,_⟩,true => exact binMoment9C4P3S2K2True.property
  | ⟨2,_⟩,false => exact binMoment9C4P3S2K3False.property
  | ⟨2,_⟩,true => exact binMoment9C4P3S2K3True.property
  | ⟨3,_⟩,false => exact binMoment9C4P3S2K4False.property
  | ⟨3,_⟩,true => exact binMoment9C4P3S2K4True.property
  | ⟨4,_⟩,false => exact binMoment9C4P3S2K5False.property
  | ⟨4,_⟩,true => exact binMoment9C4P3S2K5True.property
  | ⟨5,_⟩,false => exact binMoment9C4P3S2K6False.property
  | ⟨5,_⟩,true => exact binMoment9C4P3S2K6True.property
  | ⟨6,_⟩,false => exact binMoment9C4P3S2K7False.property
  | ⟨6,_⟩,true => exact binMoment9C4P3S2K7True.property
  | ⟨i+7,h⟩,_ => exact False.elim (by omega)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem binMomentCase9C4P3S2 (u : Bool) : BinCheck9 (binBatches9 verifiedFamily9 4) 3 2 u := by
  apply binCheckOfSamples9 verifiedFamily9 4 3 2 u (binWindowTarget9P3S2 u) binValues9C4P3S2 agrees
  cases u <;> decide +kernel

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP.SortedRows

open PrimePowerAP PrimePowerAP.Edges PrimePowerAP.BinTransfer PrimePowerAP.Boxes

namespace SourceSortedBand27Details
end SourceSortedBand27Details
open SourceSortedBand27Details

private theorem SourceSortedBand27Details.fullBandForIndex27 {n : ℕ} (hl : 10^11 ≤ n) (hu : n ≤ 10^12) :
    ∀ i : ℕ, i < 18 → |FiniteBand.psi 27 (grid27.group.residue i) n - (n : ℝ)/(27 : ℕ).totient| ≤ 4*Real.sqrt n
  | 0, _ => sorted_class27_0 hl hu
  | 1, _ => sorted_class27_1 hl hu
  | 2, _ => sorted_class27_2 hl hu
  | 3, _ => sorted_class27_3 hl hu
  | 4, _ => sorted_class27_4 hl hu
  | 5, _ => sorted_class27_5 hl hu
  | 6, _ => sorted_class27_6 hl hu
  | 7, _ => sorted_class27_7 hl hu
  | 8, _ => sorted_class27_8 hl hu
  | 9, _ => sorted_class27_9 hl hu
  | 10, _ => sorted_class27_10 hl hu
  | 11, _ => sorted_class27_11 hl hu
  | 12, _ => sorted_class27_12 hl hu
  | 13, _ => sorted_class27_13 hl hu
  | 14, _ => sorted_class27_14 hl hu
  | 15, _ => sorted_class27_15 hl hu
  | 16, _ => sorted_class27_16 hl hu
  | 17, _ => sorted_class27_17 hl hu
  | i+18, h => False.elim (by omega)

theorem band27 {a n : ℕ} (ha : a < 27) (hc : a.Coprime 27) (hl : 10^11 ≤ n) (hu : n ≤ 10^12) :
    |FiniteBand.psi 27 a n-(n:ℝ)/(27:ℕ).totient|≤4*Real.sqrt n := by
  obtain ⟨fits,unique,_⟩ := residueMap27_valid ⟨a,ha⟩ hc
  let c : Fin 18 := ⟨residueMap27.lookup a,fits⟩
  have key : a=grid27.group.residue c.val := (unique c).mpr rfl
  rw [key]
  exact fullBandForIndex27 hl hu c.val c.isLt

end Goldbach.SmallCompositeAP.SortedRows
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP PrimePowerAP.Cyclic

namespace SourceBinClass9N1Details
end SourceBinClass9N1Details
open SourceBinClass9N1Details

private noncomputable def SourceBinClass9N1Details.batches := binBatches9 verifiedFamily9 1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem SourceBinClass9N1Details.checks : ∀ p s u, BinCheck9 batches p s u := by
  intro p s u
  fin_cases p <;> fin_cases s
  · exact binMomentCase9C1P0S0 u
  · exact binMomentCase9C1P0S1 u
  · exact binMomentCase9C1P0S2 u
  · exact binMomentCase9C1P1S0 u
  · exact binMomentCase9C1P1S1 u
  · exact binMomentCase9C1P1S2 u
  · exact binMomentCase9C1P2S0 u
  · exact binMomentCase9C1P2S1 u
  · exact binMomentCase9C1P2S2 u
  · exact binMomentCase9C1P3S0 u
  · exact binMomentCase9C1P3S1 u
  · exact binMomentCase9C1P3S2 u

theorem affine_class9_1 {n : ℕ} (hl : 10^11 ≤ n) (hu : n ≤ 10^12) :
    |FiniteBand.psi 9 (res 9 1) n-(n:ℝ)/(9:ℕ).totient|≤4*Real.sqrt n :=
  fine_bins9_of_checks 1 batches checks hl hu

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP PrimePowerAP.Cyclic

namespace SourceBinClass9N4Details
end SourceBinClass9N4Details
open SourceBinClass9N4Details

private noncomputable def SourceBinClass9N4Details.batches := binBatches9 verifiedFamily9 4

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem SourceBinClass9N4Details.checks : ∀ p s u, BinCheck9 batches p s u := by
  intro p s u
  fin_cases p <;> fin_cases s
  · exact binMomentCase9C4P0S0 u
  · exact binMomentCase9C4P0S1 u
  · exact binMomentCase9C4P0S2 u
  · exact binMomentCase9C4P1S0 u
  · exact binMomentCase9C4P1S1 u
  · exact binMomentCase9C4P1S2 u
  · exact binMomentCase9C4P2S0 u
  · exact binMomentCase9C4P2S1 u
  · exact binMomentCase9C4P2S2 u
  · exact binMomentCase9C4P3S0 u
  · exact binMomentCase9C4P3S1 u
  · exact binMomentCase9C4P3S2 u

theorem affine_class9_4 {n : ℕ} (hl : 10^11 ≤ n) (hu : n ≤ 10^12) :
    |FiniteBand.psi 9 (res 9 4) n-(n:ℝ)/(9:ℕ).totient|≤4*Real.sqrt n :=
  fine_bins9_of_checks 4 batches checks hl hu

end Goldbach.SmallCompositeAP
end

section
namespace Goldbach.SmallCompositeAP

open PrimePowerAP PrimePowerAP.Cyclic PrimePowerAP.Boxes

theorem affine_band9 {a n : ℕ} (ha : a < 9) (hc : a.Coprime 9) (hl : 10^11 ≤ n) (hu : n ≤ 10^12) :
    |FiniteBand.psi 9 a n-(n:ℝ)/(9:ℕ).totient| ≤ 4*Real.sqrt n := by
  have classes : ∀ a : Fin 9, a.val.Coprime 9 → ∃ c : Fin 6, res 9 c.val=a.val := by decide +kernel
  obtain ⟨c,key⟩ := classes ⟨a,ha⟩ hc
  change res 9 c.val=a at key
  subst a
  fin_cases c
  · exact affine_class9_0 hl hu
  · exact affine_class9_1 hl hu
  · exact affine_class9_2 hl hu
  · exact affine_class9_3 hl hu
  · exact affine_class9_4 hl hu
  · exact affine_class9_5 hl hu

end Goldbach.SmallCompositeAP
end
