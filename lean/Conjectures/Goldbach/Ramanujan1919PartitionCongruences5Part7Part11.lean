import Conjectures.Goldbach.Ramanujan1919PartitionCongruences5Part7Part11.Eleven

theorem Conjectures.Goldbach.Ramanujan1919PartitionCongruences5Part7Part11 : (letI := Classical.propDecidable;
∀ (n : ℕ),
  5 ∣ Fintype.card (Nat.Partition (5 * n + 4)) ∧
  7 ∣ Fintype.card (Nat.Partition (7 * n + 5)) ∧
  11 ∣ Fintype.card (Nat.Partition (11 * n + 6))) := by
  intro n
  exact ⟨Nat.modEq_zero_iff_dvd.mp (MetaMathlibExt.ramanujan_partition_congruence_mod_five n),
    Nat.modEq_zero_iff_dvd.mp (MetaMathlibExt.ramanujan_partition_congruence_mod_seven n),
    Nat.modEq_zero_iff_dvd.mp (MetaMathlibExt.ramanujan_partition_congruence_mod_eleven n)⟩
