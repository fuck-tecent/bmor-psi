import Conjectures.Cuts.Refute6f3ceaea66519c168e6f2865.Kourovka2052Main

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
theorem Conjectures.Cuts.Refute6f3ceaea66519c168e6f2865 : ¬ (by
  classical
  exact
    ∀ m : ℕ, 0 < m →
      ∃ (G : Type) (_ : Group G), Finite G ∧ Odd (Nat.card G) ∧
        (∃ x y : G, x*y ≠ y*x) ∧ Nat.card G = 16*m + Nat.card (ConjClasses G)) := by
  classical
  intro h
  obtain ⟨G, inst, hfinite, hodd, hnoncomm, hcard⟩ := h 16384 (by decide)
  letI := inst
  letI := hfinite
  exact Kourovka2052.no_odd_group_diff_262144 G hodd (by simpa [Nat.add_comm] using hcard)
