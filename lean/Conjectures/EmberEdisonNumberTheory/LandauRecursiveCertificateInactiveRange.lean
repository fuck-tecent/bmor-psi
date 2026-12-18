import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRounding.RecursiveCertificate

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateInactiveRange :
    ∀ n b steps start count : Nat, 16 * n ≤ 25 * start →
  Landau.recursiveCertificateDataRange n b steps start count = ⟨0, 0, 0, 0⟩ := by
  intro n b steps start count hstart
  have hcell (j : Nat) : Landau.recursiveCellData n b steps (start + j) = ⟨0, 0, 0⟩ := by
    have hcut : 122 * 12 * n ≤ 100 * (14 * n + (start + j)) := by omega
    unfold Landau.recursiveCellData
    simp only [hcut, true_or, if_true]
  unfold Landau.recursiveCertificateDataRange
  generalize List.range count = indices
  induction indices with
  | nil => rfl
  | cons j indices ih =>
    simpa only [List.foldl_cons, hcell, Nat.zero_add, Nat.lt_irrefl, if_false] using ih
