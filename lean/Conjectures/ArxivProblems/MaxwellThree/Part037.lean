import Conjectures.ArxivProblems.MaxwellThree.Part036

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem OMA.solution : MaxwellThreeData.threeChargesGoal :=
  OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_three_charges_R1.main OMA.closed_H1 OMA.closed_H2

