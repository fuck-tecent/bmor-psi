import Mathlib.GroupTheory.ClassEquation
import Mathlib.Algebra.Ring.Parity
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.NormNum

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
def Kourovka2052Statement : Prop :=
  ∀ m > 0, ∃ (G : Type) (_ : Group G), Finite G ∧ (∃ a b : G, a * b ≠ b * a) ∧
    Odd (Nat.card G) ∧ Nat.card G = Nat.card (ConjClasses G) + 16 * m

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
noncomputable abbrev classNum (G : Type*) [Group G] : ℕ :=
  Nat.card (ConjClasses G)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
noncomputable def commPairs (G : Type*) [Group G] : ℕ :=
  Nat.card { p : G × G // p.1 * p.2 = p.2 * p.1 }

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem kourovka_20_52_false_of_excluded
    (h : ∀ (G : Type) [Group G] [Finite G],
      Odd (Nat.card G) → Nat.card G ≠ Nat.card (ConjClasses G) + 262144) :
    ¬ Kourovka2052Statement := by
  intro hstmt
  obtain ⟨G, hG, hfin, _, hodd, heq⟩ := hstmt 16384 (by norm_num)
  exact @h G hG hfin hodd (by simpa using heq)

end Kourovka2052
