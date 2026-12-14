import Conjectures.Legendre.RichertWeightFloor.GridFinal
import Conjectures.Legendre.RichertWeightFloor.GridIndex
import Conjectures.Legendre.RichertWeightFloor.GridSlope

open Finset

namespace LegendreFloor.Grid
open Sieve

private theorem first_row {i : ℕ} (hi : i < K/2) :
    i < N ∧ col i = i ∧ row i = 0 := by
  have h : inside i 0 := ⟨hi,by omega,Or.inl rfl⟩
  simpa only [slot,zero_mul,add_zero] using And.intro h.slot_lt (And.intro h.col_slot h.row_slot)

private theorem empty_cell : AtCell K (col 0) (row 0) (fun _ : Empty => (0:ℝ)) := by
  obtain ⟨_,hc,hr⟩ := first_row (i := 0) (by decide)
  rw [hc,hr]
  refine ⟨(fun i => nomatch i), ∅, ?_⟩
  norm_num [InColumnBox,K]

private theorem marked_cell {i : ℕ} (hi : i ∈ Ico (K/8) (K/2)) {v : ℝ}
    (hv : v ∈ Set.Ico ((i:ℝ)/K) (((i:ℝ)+1)/K)) :
    AtCell K (col i) (row i) (fun _ : Unit => v) := by
  obtain ⟨_,hc,hr⟩ := first_row (mem_Ico.mp hi).2
  rw [hc,hr]
  have h := (grid_segment (K := K) (by decide) (by decide) hi).2.1
  refine ⟨fun _ => by linarith only [h,hv.1],univ,?_⟩
  simp only [InColumnBox,Fintype.sum_unique,Finset.compl_univ,Finset.sum_empty,Nat.zero_sub,
    Nat.cast_zero,mul_zero,zero_div]
  exact ⟨hv.1,hv.2,le_rfl,le_rfl⟩

theorem grid_main {U V : Vec}
    (h : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {P : ι → ℝ} {d : ℕ}, d < N →
      AtCell K (col d) (row d) P →
        (U d < top K → E P (1/8) 1 (U d)) ∧ E P (1/8) (-1) (V d))
    (hc : gridCheck K S U (V 0) = true ∧ ∀ i ∈ Ico (K/8) (K/2), U i < top K) :
    ∃ m : ℕ, 3 ≤ m ∧ ∀ n ≥ m, (4/3:ℝ)*n/Real.log n ≤ weight n := by
  refine grid_final (K := K) (S := S) (U := U) (l := V 0)
    (by decide) (by decide) (by decide) ?_ (h (d := 0) (by decide) empty_cell).2 hc.1
  intro i hi v hv
  exact (h (first_row (mem_Ico.mp hi).2).1 (marked_cell hi hv)).1 (hc.2 i hi)

end LegendreFloor.Grid
