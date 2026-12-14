import Mathlib

theorem Conjectures.Goldbach.SynthSumProductExponentHierarchyElekesSolymosiRudnev : (letI := Classical.propDecidable;
∀ M : ℝ, 2 ≤ M → M ^ ((5 : ℝ) / 4) < M ^ ((4 : ℝ) / 3) ∧ M ^ ((4 : ℝ) / 3) < M ^ ((1558 : ℝ) / 1167) ∧ M ^ ((1558 : ℝ) / 1167) < M ^ (2 : ℝ) ∧ ((4 : ℝ) / 3 - 5 / 4 = 1 / 12 ∧ (1558 : ℝ) / 1167 - 4 / 3 = 2 / 1167 ∧ (2 : ℝ) - 1558 / 1167 = 776 / 1167)) := by
  intro M h1
  have zM : (0:ℝ) < M := by linarith
  have oM : (1:ℝ) < M := by linarith
  have wM : (1:ℝ) ≤ M := by linarith
  constructor
  first
    | (ring; done)
    | (ring_nf; done)
    | (norm_num1; done)
    | (norm_num; done)
    | (norm_num [h1]; done)
    | exact Real.rpow_lt_rpow_of_exponent_lt oM (by norm_num)
  constructor
  first
    | (ring; done)
    | (ring_nf; done)
    | (norm_num1; done)
    | (norm_num; done)
    | (norm_num [h1]; done)
    | exact Real.rpow_lt_rpow_of_exponent_lt oM (by norm_num)
  constructor
  first
    | (ring; done)
    | (ring_nf; done)
    | (norm_num1; done)
    | (norm_num; done)
    | (norm_num [h1]; done)
    | exact Real.rpow_lt_rpow_of_exponent_lt oM (by norm_num)
  first
    | (ring; done)
    | (ring_nf; done)
    | (norm_num1; done)
    | (norm_num; done)
