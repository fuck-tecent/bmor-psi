import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Set.Card
import Conjectures.Cuts.Refuteca528c7d7310f475d6e84917.OuterMain
import Conjectures.Cuts.Refuteca528c7d7310f475d6e84917.InnerMain

-- SPDX-License-Identifier: Apache-2.0

theorem Conjectures.Cuts.Refuteca528c7d7310f475d6e84917 : ¬ (letI := Classical.propDecidable;
open Nat in
∀ t ≥ 1, ∃ a : ℕ,
      {n : ℕ | ∃ k ≥ 1, 2 * k ≤ n ∧ choose n k = a}.ncard = t) := by
  intro hall
  obtain ⟨bound, hbound⟩ := Singmaster.singmaster_of_inner Singmaster.mrstt
  obtain ⟨value, hcount⟩ := hall (bound + 1) (Nat.succ_pos _)
  let rows := {row : ℕ | ∃ col ≥ 1, 2 * col ≤ row ∧ row.choose col = value}
  change rows.ncard = bound + 1 at hcount
  have hpos : 0 < rows.ncard := hcount.symm ▸ Nat.succ_pos bound
  obtain ⟨row, col, hcol, hhalf, heq⟩ :=
    (Set.ncard_pos (Set.finite_of_ncard_pos hpos)).mp hpos
  have hrow := Singmaster.row_le_choose hcol hhalf
  obtain ⟨hfin, hle⟩ := hbound value (by omega)
  have hsub : rows ⊆ Prod.fst '' Singmaster.solutions value := by
    rintro index ⟨rank, hlow, hhigh, hchoose⟩
    exact ⟨(index, rank), ⟨hlow, show rank < index by omega, hchoose⟩, rfl⟩
  have hcard := (Set.ncard_le_ncard hsub (hfin.image _)).trans (Set.ncard_image_le hfin)
  omega
