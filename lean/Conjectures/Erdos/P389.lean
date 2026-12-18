import Conjectures.Erdos.P389.Part052

/-
Erdős 389 and 396, mathematical proof and original code by Elias.
Public accepted result: https://conjectures.io/results/fcadfefc-1bc3-42d7-8ef2-a8f94fdc6cd5
Original source SHA256: 33ab0e42f8b6c69eff4de5337dcc9f0dbdd788a731b67a079d7568e7b03a464c
Original source has no explicit license statement; no new license is asserted.
-/

theorem Conjectures.Erdos.P389 : (letI := Classical.propDecidable;
∀ n ≥ 1, ∃ k ≥ 1, ∏ i ∈ Finset.range k, (n + i) ∣ ∏ i ∈ Finset.range k, (n + k + i)) := by
  exact carry389_of_input e396_carry_all
