import Conjectures.ArxivProblems.KalaiTriangulations.Bridge

/-
迁移来源：truth-mines/kalai-meagher-conjecture，固定提交
59e221e8e987003a574d21d8950acedd262cac89。保留原数学定义与证明，适配Lean4.36模块导入。

MIT License

Copyright (c) 2026 Anonymous contributor and Toru Tanaka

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

-/

theorem Conjectures.ArxivProblems.KalaiTriangulations : (by
  classical
  exact
    ∀ n : ℕ, 4 ≤ n → ∀ F : Finset (Finset (ℕ × ℕ)),
    (∀ T ∈ F, (∀ c ∈ T, c.1+2 ≤ c.2 ∧ c.2 < n ∧ ¬ (c.1 = 0 ∧ c.2 = n-1)) ∧
    (∀ c ∈ T, ∀ d ∈ T, ¬ ((c.1 < d.1 ∧ d.1 < c.2 ∧ c.2 < d.2) ∨ (d.1 < c.1 ∧ c.1 < d.2 ∧ d.2 < c.2))) ∧ T.card = n-3) →
    (∀ T ∈ F, ∀ S ∈ F, (T ∩ S).Nonempty) → F.card ≤ catalan (n-3)) := by
  exact KalaiBridge.frozen (fun n hn F hF => KalaiMeagher.intersecting_card_le hn hF)
