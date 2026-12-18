import Mathlib

/-
Adapted from Qiyuan Gu and contributors, A counterexample to Graham's pebbling conjecture.
Source, copyright notices and Apache-2.0 license:
https://github.com/FireflySentinel/wp-open-math-problem-llm-experiment/tree/f12e980c1fd85628549db6f8c2ff60e0f7a36424/graham-pebbling/lean
The original model-assisted construction and bounds are credited to the authors.
The platform integration changes module dependencies, explicit arguments and the reachability interface.
-/

noncomputable section

section

/-!
# Constants of the construction (COUNTEREXAMPLE.md §1)

Names use doubled letters so that they do not clash with binders.
-/

namespace Sec4

def mm : ℕ := 20
def tt : ℕ := 10
private theorem yy_has_value : ∃ n : ℕ, n = 10 ^ 20 := ⟨_, rfl⟩
noncomputable def yy : ℕ := Classical.choose yy_has_value
theorem yy_def : yy = 10 ^ 20 := Classical.choose_spec yy_has_value
private theorem nn_has_value : ∃ n : ℕ, n = 10 ^ 9 * yy := ⟨_, rfl⟩
noncomputable def nn : ℕ := Classical.choose nn_has_value
theorem nn_def : nn = 10 ^ 9 * yy := Classical.choose_spec nn_has_value
private theorem zz_has_value : ∃ n : ℕ, n = nn - 2 * mm := ⟨_, rfl⟩
noncomputable def zz : ℕ := Classical.choose zz_has_value
theorem zz_def : zz = nn - 2 * mm := Classical.choose_spec zz_has_value
def bb : ℕ := yy - mm
def rr : ℕ := nn + bb
/-- `c = 0.36 y` -/
def cc : ℕ := 36 * 10 ^ 18
/-- `c' = b - 1 - c` -/
def cc' : ℕ := bb - 1 - cc
private theorem LL_has_value : ∃ n : ℕ, n = 100 * nn := ⟨_, rfl⟩
noncomputable def LL : ℕ := Classical.choose LL_has_value
theorem LL_def : LL = 100 * nn := Classical.choose_spec LL_has_value
private theorem DD_has_value : ∃ n : ℕ, n = 10 * LL := ⟨_, rfl⟩
noncomputable def DD : ℕ := Classical.choose DD_has_value
theorem DD_def : DD = 10 * LL := Classical.choose_spec DD_has_value

theorem nn_pos : 0 < nn := by rw [nn_def, yy_def]; norm_num
theorem yy_pos : 0 < yy := by rw [yy_def]; norm_num
theorem zz_pos : 0 < zz := by rw [zz_def, nn_def, yy_def]; norm_num [mm]

instance : NeZero nn := ⟨nn_pos.ne'⟩
instance : NeZero yy := ⟨yy_pos.ne'⟩
instance : NeZero zz := ⟨zz_pos.ne'⟩

/-- the fixed element `p_* ∈ P` -/
def pstar : Fin nn := ⟨0, nn_pos⟩

/-- the two classes of gates (with `a ≥ 1`, `a + i + t ≤ n` is `a ≤ n - i - t`) -/
def GateClass (a i : ℕ) : Prop :=
  (i ≤ cc ∧ a + i + tt ≤ nn) ∨ (a ≤ (nn - mm - 1) / 2 ∧ (i ≤ cc' ∨ a + i ≤ bb + tt))

/-- a gate `(A, I, B)`: condition (1) and one of the two classes -/
def ValidGate (A : Finset (Fin nn)) (I : Finset (Fin yy)) (B : Finset (Fin zz)) : Prop :=
  pstar ∈ A ∧ A.card + 3 * I.card + 2 * B.card ≤ rr - 1 ∧ GateClass A.card I.card

end Sec4
