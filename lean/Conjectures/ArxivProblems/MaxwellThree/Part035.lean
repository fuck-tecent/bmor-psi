import Conjectures.ArxivProblems.MaxwellThree.Part034

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem OMA.closed_H1 : OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_three_charges_R1.H1 := by
  intro q a ha hq hnd
  have extrema := MaxwellCausticExtremum.at_most_one_extremum q a ha hq hnd
  exact (MaxwellIndexCount.index_count_bound q a ha hq hnd).trans (calc
    _ ≤ 2*(1:ℕ∞)+2 := add_le_add (mul_le_mul_of_nonneg_left extrema (by norm_num)) le_rfl
    _ = 4 := by norm_num)

