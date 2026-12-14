import Conjectures.Legendre.RichertWeightFloor.GridKernel

open Finset

namespace LegendreFloor.Grid
open Pack Sieve

private theorem digit_roots {u : ℕ} {U : Vec} (hu : Holds 64 N u U) {i : ℕ} (hi : i < K/2) :
    digit 64 (roots u) i = U i := by
  have hr : roots u = sectionBits 64 0 H u := by
    simp [roots, maskLo, sectionBits]
  rw [hr, (hu.slice 0 H (by decide)).digit_eq hi, zero_add]

private theorem grid_total_congr {U V : Vec} (h : ∀ i < K/2, U i = V i) :
    gridTotal K S U = gridTotal K S V := by
  have he (n : ℕ) (hn : n ≤ K/2-K/8) : gridFold K S U n = gridFold K S V n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [gridFold, ih (by omega), h _ (show K/8+n < K/2 by omega)]
  exact he _ le_rfl

private theorem finished_lt {u n : ℕ} (h : finished u n = true) :
    ∀ i ∈ Ico (K/8) (K/8+n), digit 64 u i < top K := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [finished, Bool.and_eq_true] at h
    intro i hi
    obtain ⟨hl,hu⟩ := mem_Ico.mp hi
    by_cases hlast : i = K/8+n
    · subst i
      exact of_decide_eq_true h.2
    exact ih h.1 i (mem_Ico.mpr ⟨hl,by omega⟩)

theorem read_testRun {a : ℕ × ℕ} {U V : Vec}
    (hu : Holds 64 N a.1 U) (hv : Holds 64 N a.2 V)
    (h : testRun a = true) :
    gridCheck K S U (V 0) = true ∧ ∀ i ∈ Ico (K/8) (K/2), U i < top K := by
  simp only [testRun, Bool.and_eq_true] at h
  have he : ∀ i < K/2, digit 64 (roots a.1) i = U i := fun i h => digit_roots hu h
  constructor
  · have hg := h.1
    unfold gridCheck at hg ⊢
    rw [hv.digit_eq (by decide : 0 < N), grid_total_congr he] at hg
    exact hg
  · intro i hi
    rw [← he i (mem_Ico.mp hi).2]
    exact finished_lt h.2 i hi

end LegendreFloor.Grid
