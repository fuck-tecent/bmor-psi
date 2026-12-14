import Conjectures.Vizing.ThirteenVertexFourAllPartners.Special0
import Conjectures.Vizing.ThirteenVertexFourAllPartners.Special1
import Conjectures.Vizing.ThirteenVertexFourAllPartners.Special2
import Conjectures.Vizing.ThirteenVertexFourAllPartners.Special3

section

namespace Vizing13

def specialRows : Array (List ℕ) :=
  (special0_rows ++ special1_rows ++ special2_rows ++ special3_rows).toArray

private theorem special0_len : special0_rows.length = 125 := rfl
private theorem special1_len : special1_rows.length = 78 := rfl
private theorem special2_len : special2_rows.length = 40 := rfl
private theorem special3_len : special3_rows.length = 5 := rfl

theorem specialRows_transfer {idx : ℕ} {H : SimpleGraph V}
    (hidx : idx < 248)
    (hH : EncodesRows H (fun i => (specialRows[idx]?.getD [])[i]?.getD 0)) : Transfer H := by
  have hget : specialRows[idx]? = (special0_rows ++ special1_rows ++ special2_rows ++ special3_rows)[idx]? := by
    simp [specialRows]
  rw [hget] at hH
  by_cases h0 : idx < 125
  · have hlen0 : idx < special0_rows.length := by rw [special0_len]; exact h0
    have heq : (special0_rows ++ special1_rows ++ special2_rows ++ special3_rows)[idx]? = special0_rows[idx]? := by
      simp only [List.append_assoc, List.getElem?_append_left hlen0]
    rw [heq] at hH
    exact special0_transfer h0 hH
  · by_cases h1 : idx < 203
    · have heq : (special0_rows ++ special1_rows ++ special2_rows ++ special3_rows)[idx]? = special1_rows[idx - 125]? := by
        simp only [List.append_assoc]
        rw [List.getElem?_append_right (by rw [special0_len]; omega), special0_len]
        rw [List.getElem?_append_left (by rw [special1_len]; omega)]
      rw [heq] at hH
      exact special1_transfer (by omega) hH
    · by_cases h2 : idx < 243
      · have heq : (special0_rows ++ special1_rows ++ special2_rows ++ special3_rows)[idx]? = special2_rows[idx - 203]? := by
          simp only [List.append_assoc]
          rw [List.getElem?_append_right (by rw [special0_len]; omega), special0_len]
          rw [List.getElem?_append_right (by rw [special1_len]; omega), special1_len]
          rw [List.getElem?_append_left (by rw [special2_len]; omega)]
          have : idx - 125 - 78 = idx - 203 := by omega
          rw [this]
        rw [heq] at hH
        exact special2_transfer (by omega) hH
      · have heq : (special0_rows ++ special1_rows ++ special2_rows ++ special3_rows)[idx]? = special3_rows[idx - 243]? := by
          simp only [List.append_assoc]
          rw [List.getElem?_append_right (by rw [special0_len]; omega), special0_len]
          rw [List.getElem?_append_right (by rw [special1_len]; omega), special1_len]
          rw [List.getElem?_append_right (by rw [special2_len]; omega), special2_len]
          have : idx - 125 - 78 - 40 = idx - 243 := by omega
          rw [this]
        rw [heq] at hH
        exact special3_transfer (by omega) hH

end Vizing13

end
