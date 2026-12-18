import Mathlib
import Conjectures.Cuts.Refute2df98673f895514fec792d42.Sec56.Sec6

/-
Adapted from Qiyuan Gu and contributors, A counterexample to Graham's pebbling conjecture.
Source, copyright notices and Apache-2.0 license:
https://github.com/FireflySentinel/wp-open-math-problem-llm-experiment/tree/f12e980c1fd85628549db6f8c2ff60e0f7a36424/graham-pebbling/lean
The original model-assisted construction and bounds are credited to the authors.
The platform integration changes module dependencies, explicit arguments and the reachability interface.
-/

noncomputable section

section

/-! # 第 5、6 节的总结论

第 4.2 节未处理的情形（max(X, V) ≥ 10⁴ y 或 Z₀ ≥ 5y）下，存在符合门的定义且满足 (5) 的选择。 -/

namespace Pebbling.Sec56.Data

theorem exists_good {α β : Type*} [DecidableEq α] [DecidableEq β] (D : Data α β)
    (hcase : 10 ^ 4 * y ≤ D.Xs.card ∨ 10 ^ 4 * y ≤ D.Vs.card ∨ 5 * y ≤ D.Z0) :
    ∃ A I Don DR, D.Good A I Don DR :=
  D.exists_good_of_sec56 hcase

end Pebbling.Sec56.Data
