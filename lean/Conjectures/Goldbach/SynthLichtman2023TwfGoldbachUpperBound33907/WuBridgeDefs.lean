import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuMesh
import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuPackCost

/-!
SPDX-License-Identifier: Apache-2.0
The two logarithmically weighted sums use the upper end of each mesh cell.
-/

noncomputable section

namespace WuChen.Pack.Grid

open WuChen.Mesh

def sum_three (n : ℕ) : ℝ :=
  ∑ x ∈ cells n h a, wt n x * (firstWeight (top n x) *
    ∑ y ∈ cells n h (min b (bot n x)), wt n y *
      ∑ z ∈ cells n h (min (bot n y) ((WuChen.D - top n x - top n y)/3)), wt n z *
        cost_three (top n x) (top n y) (top n z))

def sum_four (n : ℕ) : ℝ :=
  ∑ x ∈ cells n h a, wt n x * (firstWeight (top n x) *
    ∑ y ∈ cells n h (min b (bot n x)), wt n y *
      ∑ z ∈ cells n h (min (bot n y) ((WuChen.D - top n x - top n y)/3)), wt n z *
        ∑ t ∈ cells n h (bot n z), wt n t *
          cost_four (top n x) (top n y) (top n z) (top n t))

end WuChen.Pack.Grid

end
