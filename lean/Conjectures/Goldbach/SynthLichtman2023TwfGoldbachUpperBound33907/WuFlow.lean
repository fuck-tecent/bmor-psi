import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuTreeCore
import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuTailStepTransfer

/-!
SPDX-License-Identifier: Apache-2.0

Distribution of remaining levels on the tree. A layer of length j
enters the kernel with index j + 1. The extra predicate selects
the priceable parent ratios in the last transition.
-/

noncomputable section
namespace WuChen.Flow
open WuChen.Tree Mesh Pack
open scoped Classical

def err (n : ℕ) := Mesh.step n / h

def mult (n r : ℕ) (xs : List ℕ) : ℝ :=
  if r = 0 then D / left n xs else 1

def allPaths (_xs : List ℕ) : Prop := True

def backed (n : ℕ) (xs : List ℕ) : Prop :=
  ∀ ys i, xs = ys ++ [i] → 3065/1000 ≤ left n ys / top n i

def slice (n r : ℕ) (q : List ℕ → Prop) (xs : List ℕ) (u : ℝ) : ℝ :=
  if q xs ∧ left n xs / cut n xs ≤ u then mult n r xs else 0

def dist (n r j : ℕ) (q : List ℕ → Prop) (u : ℝ) : ℝ :=
  layer n (wt n) j fun xs => slice n r q xs u

def major (n j : ℕ) (f : ℝ → ℝ) (u : ℝ) : ℝ :=
  (1 + err n) ^ (j ^ 2) * f (u + j * err n)

theorem err_pos (n : ℕ) : 0 < err n := div_pos (step_pos n) h_pos

theorem err_zero : Filter.Tendsto err Filter.atTop (nhds 0) := by
  unfold err
  simpa only [zero_div] using step_zero.div_const h

end WuChen.Flow
end
