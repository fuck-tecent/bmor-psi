import Mathlib.Tactic.IntervalCases
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.UpToFour
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.Layer5
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.Layer6
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.Layer7
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.Layer8
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.Layer9
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.Layer10
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.Layer11
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.Layer12
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.Layer13
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.LongLayers

namespace RadicalSieve.Mesh

def allocation (m : ℕ) : ℕ :=
  match m with
  | 1 => 0
  | 2 => 0
  | 3 => 34681525781
  | 4 => 0
  | 5 => 4810971810
  | 6 => 1822206997
  | 7 => 343424691
  | 8 => 294892817
  | 9 => 38648124
  | 10 => 24156325
  | 11 => 11695028
  | 12 => 4542749
  | 13 => 3253938
  | 14 => 77408293
  | 15 => 1637772
  | 16 => 18205
  | 17 => 91
  | 18 => 1
  | 19 => 1
  | 20 => 1
  | 21 => 1
  | 22 => 1
  | _ => 0

theorem allocation_sum : addN 22 (fun i => allocation (i+1)) = 42114382626 := by decide +kernel

theorem all_layers (m : ℕ) (hm : 0<m) (hu : m ≤ 22) : covers m (initial m) 1 0 (allocation m) := by
  interval_cases m
  · exact at1
  · exact at2
  · exact at3
  · exact at4
  · exact at5
  · exact at6
  · exact at7
  · exact at8
  · exact at9
  · exact at10
  · exact at11
  · exact at12
  · exact at13
  · exact at14
  · exact at15
  · exact at16
  · exact at17
  · exact at18
  · exact at19
  · exact at20
  · exact at21
  · exact at22

end RadicalSieve.Mesh
