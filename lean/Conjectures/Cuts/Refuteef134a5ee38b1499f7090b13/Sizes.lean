import Conjectures.Cuts.Refuteef134a5ee38b1499f7090b13.Facts
import Conjectures.Cuts.Refuteef134a5ee38b1499f7090b13.Slices
namespace Rev23
open Finset
def left (S : Finset ℕ) (i : ℕ) := (S.filter (rowA i)).card
def right (S : Finset ℕ) (j : ℕ) := (S.filter (rowB j)).card
def both (S : Finset ℕ) (i j : ℕ) :=
  (S.filter (fun p => rowA i p ∧ rowB j p)).card

theorem tab_both {i j : ℕ} (hi : i ≤ 46) (hj : j ≤ 46) :
    tab i j = both points i j := by
  rw [entries hi hj]
  apply count_of
  intro t
  rw [Nat.testBit_and,Bool.and_eq_true,bit_A hi,bit_B hj]
  exact ⟨fun e => ⟨e.1.1,e.1.2,e.2.2⟩,fun e => ⟨⟨e.1,e.2.1⟩,e.1,e.2.2⟩⟩

theorem tab_left {i : ℕ} (hi : i ≤ 46) : tab i 0 = left points i := by
  rw [tab_both hi (by decide)]
  simp only [both,left,rowB,true_or,and_true]

theorem tab_right {j : ℕ} (hj : j ≤ 46) : tab 0 j = right points j := by
  rw [tab_both (by decide) hj]
  simp only [both,right,rowA,true_or,true_and]

theorem tab_card : tab 0 0 = points.card := by
  rw [tab_left (by decide)]
  unfold left
  have e : points.filter (rowA 0) = points := by ext p; simp [rowA]
  rw [e]

theorem half_card {m : ℕ} (hm : 4 ≤ m) (c : ℕ) :
    pc (U m c) = (half m c).card := by
  apply count_of
  intro t
  rw [bit_U hm,half,mem_filter]

theorem half_left {m i : ℕ} (hm : 4 ≤ m) (c : ℕ) (hi : i ≤ 46) :
    pc (U m c &&& A i) = left (half m c) i := by
  rw [left,half,filter_filter]
  apply count_of
  intro t
  rw [Nat.testBit_and,Bool.and_eq_true,bit_U hm,bit_A hi,half,mem_filter]
  exact ⟨fun e => ⟨e.1.1,e.1.2,e.2.2⟩,fun e => ⟨⟨e.1,e.2.1⟩,e.1,e.2.2⟩⟩

theorem half_right {m j : ℕ} (hm : 4 ≤ m) (c : ℕ) (hj : j ≤ 46) :
    pc (U m c &&& B j) = right (half m c) j := by
  rw [right,half,filter_filter]
  apply count_of
  intro t
  rw [Nat.testBit_and,Bool.and_eq_true,bit_U hm,bit_B hj,half,mem_filter]
  exact ⟨fun e => ⟨e.1.1,e.1.2,e.2.2⟩,fun e => ⟨⟨e.1,e.2.1⟩,e.1,e.2.2⟩⟩

theorem half_both {m i j : ℕ} (hm : 4 ≤ m) (c : ℕ) (hi : i ≤ 46) (hj : j ≤ 46) :
    pc (U m c &&& A i &&& B j) = both (half m c) i j := by
  rw [both,half,filter_filter]
  apply count_of
  intro t
  rw [Nat.testBit_and,Nat.testBit_and,Bool.and_eq_true,Bool.and_eq_true,
    bit_U hm,bit_A hi,bit_B hj,half,mem_filter]
  exact ⟨fun e => ⟨e.1.1.1,e.1.1.2,e.1.2.2,e.2.2⟩,
    fun e => ⟨⟨⟨e.1,e.2.1⟩,e.1,e.2.2.1⟩,e.1,e.2.2.2⟩⟩
end Rev23
