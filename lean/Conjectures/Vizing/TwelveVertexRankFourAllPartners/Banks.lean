import Conjectures.Vizing.TwelveVertexRankFourAllPartners.Transfer
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.BankData4Line0
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.BankData4Line1
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.BankData4Line2
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.BankData4Line3
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.BankData4Line4
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.BankData4Line5
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.BankData4Line6
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.BankData4Line7
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.BankDataShort
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.BankData5Line0
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.BankData5Line1
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.BankData5Line2
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.BankData5Line3
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.BankData5Line4
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.BankData5Line5
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.BankData5Line6
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.BankData5Line7
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.BankData5Line8
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.BankData6Line0
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.BankData6Line1
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.BankData6Line2
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.Search

section

namespace Vizing12

def bank4Deck : Deck :=
  ⟨15776, fun i j => bankColumn [(1900, bank4_0G), (1900, bank4_1G), (1900, bank4_2G), (1900, bank4_3G), (1900, bank4_4G), (1900, bank4_5G), (1900, bank4_6G), (1900, bank4_7G), (576, bank4_8G)] (edgePos i j)⟩

def bank4Witness : Matrix :=
  fun i j => bankColumn [(1900, bank4_0W), (1900, bank4_1W), (1900, bank4_2W), (1900, bank4_3W), (1900, bank4_4W), (1900, bank4_5W), (1900, bank4_6W), (1900, bank4_7W), (576, bank4_8W)] (12*i+j)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem bank4_check : bankCheck 4 bank4Deck bank4Witness = true := by
  decide +kernel

theorem bank4_valid : BankValid 4 bank4Deck := bank_valid_of_check bank4_check

end Vizing12

end

section

namespace Vizing12

def bank5Deck : Deck :=
  ⟨17186, fun i j => bankColumn [(1900, bank5_0G), (1900, bank5_1G), (1900, bank5_2G), (1900, bank5_3G), (1900, bank5_4G), (1900, bank5_5G), (1900, bank5_6G), (1900, bank5_7G), (1900, bank5_8G), (86, bank5_9G)] (edgePos i j)⟩

def bank5Witness : Matrix :=
  fun i j => bankColumn [(1900, bank5_0W), (1900, bank5_1W), (1900, bank5_2W), (1900, bank5_3W), (1900, bank5_4W), (1900, bank5_5W), (1900, bank5_6W), (1900, bank5_7W), (1900, bank5_8W), (86, bank5_9W)] (12*i+j)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem bank5_check : bankCheck 5 bank5Deck bank5Witness = true := by
  decide +kernel

theorem bank5_valid : BankValid 5 bank5Deck := bank_valid_of_check bank5_check

end Vizing12

end

section

namespace Vizing12

def bank6Deck : Deck :=
  ⟨6218, fun i j => bankColumn [(1900, bank6_0G), (1900, bank6_1G), (1900, bank6_2G), (518, bank6_3G)] (edgePos i j)⟩

def bank6Witness : Matrix :=
  fun i j => bankColumn [(1900, bank6_0W), (1900, bank6_1W), (1900, bank6_2W), (518, bank6_3W)] (12*i+j)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem bank6_check : bankCheck 6 bank6Deck bank6Witness = true := by
  decide +kernel

theorem bank6_valid : BankValid 6 bank6Deck := bank_valid_of_check bank6_check

end Vizing12

end

section

namespace Vizing12

def bank7Deck : Deck :=
  ⟨678, fun i j => bankColumn [(678, bank7_0G)] (edgePos i j)⟩

def bank7Witness : Matrix :=
  fun i j => bankColumn [(678, bank7_0W)] (12*i+j)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem bank7_check : bankCheck 7 bank7Deck bank7Witness = true := by
  decide +kernel

theorem bank7_valid : BankValid 7 bank7Deck := bank_valid_of_check bank7_check

end Vizing12

end

section

namespace Vizing12

def bank8Deck : Deck := ⟨0, fun _ _ => 0⟩

theorem bank8_valid : BankValid 8 bank8Deck := by
  intro G _ hp
  obtain ⟨i,hi,_⟩ := hp
  change (ones 0).testBit i = true at hi
  exact (Nat.not_lt_zero i (ones_bit.mp hi)).elim

end Vizing12

end

section

namespace Vizing12

def bank : ℕ → Deck
  | 4 => bank4Deck
  | 5 => bank5Deck
  | 6 => bank6Deck
  | 7 => bank7Deck
  | 8 => bank8Deck
  | _ => ⟨0, fun _ _ => 0⟩

theorem bank_valid (m : ℕ) : BankValid m (bank m) := by
  by_cases h4 : m = 4
  · subst m
    exact bank4_valid
  by_cases h5 : m = 5
  · subst m
    exact bank5_valid
  by_cases h6 : m = 6
  · subst m
    exact bank6_valid
  by_cases h7 : m = 7
  · subst m
    exact bank7_valid
  by_cases h8 : m = 8
  · subst m
    exact bank8_valid
  intro G _ hp
  obtain ⟨i,hi,_⟩ := hp
  have hw : (bank m).width = 0 := by simp [bank]
  change (ones (bank m).width).testBit i = true at hi
  rw [hw] at hi
  exact (Nat.not_lt_zero i (ones_bit.mp hi)).elim

end Vizing12

end
