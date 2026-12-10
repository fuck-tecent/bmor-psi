import Mathlib
import Conjectures.Cuts.Taskd7633dd858178f9bdbc49612
import Conjectures.Goldbach.Type2SixCellLossTail.Deviation.Core.WeightedRow

/-
Isolated core candidate v2. Original goldbach-frontier b9a1090c996159da138958e0939535a836e49d63 authors/contributors; Apache-2.0.
Exact original declaration ranges and unchanged proof bodies are bound by candidate-v2-manifest.json. Not compiled.
-/

namespace Goldbach
open Finset
open scoped Classical

def tripleQuot (t : (ℤ × ℤ) × ℕ) : ℤ := (t.1.1 - t.1.2) / (t.2 : ℤ)

end Goldbach
