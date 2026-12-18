import Conjectures.Cuts.Refute6f3ceaea66519c168e6f2865.Kourovka2052Spec
import Conjectures.Cuts.Refute6f3ceaea66519c168e6f2865.Kourovka2052SolvabilityBridge
import Conjectures.Cuts.Refute6f3ceaea66519c168e6f2865.Kourovka2052Residuals5Bridge
import Conjectures.Cuts.Refute6f3ceaea66519c168e6f2865.Kourovka2052Residuals6

/-
MIT License

Copyright (c) 2026 Sohaib Ali

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the “Software”), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED “AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.

来源 https://github.com/SohaibAli9/math-research
改动：证明分片、导入重定位、冻结声明桥接。
-/
section
namespace Kourovka2052

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem no_odd_group_diff_262144
    (G : Type) [Group G] [Finite G]
    (hodd : Odd (Nat.card G)) :
    Nat.card G ≠ Nat.card (ConjClasses G) + 262144 := by
  intro hdiff
  have : Group.IsSolvable G := isSolvable_of_odd_diff_262144 G hodd hdiff
  have hmem := order_mem_eight_residuals G hodd hdiff
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h | h | h | h | h | h | h
  · exact exclude_order_263169 G h (by change Nat.card (ConjClasses G) = 1025; omega)
  · exact exclude_order_263655 G h (by change Nat.card (ConjClasses G) = 1511; omega)
  · exact exclude_order_264627 G h (by change Nat.card (ConjClasses G) = 2483; omega)
  · exact exclude_order_266625 G h (by change Nat.card (ConjClasses G) = 4481; omega)
  · exact exclude_order_268119 G h (by change Nat.card (ConjClasses G) = 5975; omega)
  · exact exclude_order_269325 G h (by change Nat.card (ConjClasses G) = 7181; omega)
  · exact exclude_order_273375 G h (by change Nat.card (ConjClasses G) = 11231; omega)
  · exact exclude_order_299475 G h (by change Nat.card (ConjClasses G) = 37331; omega)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem kourovka_20_52_false : ¬ Kourovka2052Statement :=
  kourovka_20_52_false_of_excluded no_odd_group_diff_262144

end Kourovka2052
