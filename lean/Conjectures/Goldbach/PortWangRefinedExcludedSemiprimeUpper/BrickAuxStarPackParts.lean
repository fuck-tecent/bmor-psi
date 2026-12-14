import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxStar

/- BrickAuxStarPackParts -/
section

/-! Odd initial segments, zero padding, and capacity of the remaining
labels. The room argument adapts the Goldbach-Proofs contributors'
PortWangSieveSbbSameBandPairLowerPremise/AllocProfile.lean, Apache-2.0. -/

open Finset
open WangS1.Split (acc term initial initial_succ mem_initial acc_fin term_fin Room)
open scoped Classical
noncomputable section
namespace EXBrick.Star

variable {r i : ℕ} {v : Fin r → ℝ}

def part (v : Fin r → ℝ) (n : ℕ) : Multiset ℝ := (initial r n).val.map v

theorem part_all (v : Fin r → ℝ) (hi : r ≤ i) : part v i = univ.val.map v := by
  have h : initial r i = univ := by ext t; simp [mem_initial,t.isLt.trans_le hi]
  rw [part,h]

theorem part_next (v : Fin r → ℝ) (hi : i < r) :
    part v (i+1) = v ⟨i,hi⟩ ::ₘ part v i := by
  rw [part,part,initial_succ hi,insert_val_of_notMem (by simp [mem_initial]),Multiset.map_cons]

theorem part_sum (v : Fin r → ℝ) (hi : i ≤ r) :
    (part v i).sum = acc v (List.finRange r) i := by
  rw [part,← sum_eq_multiset_sum,acc_fin hi]

theorem part_take (v : Fin r → ℝ) (hi : i ≤ r) :
    part v i = ↑(((List.finRange r).take i).map v) := by
  induction i with
  | zero => simp [part,initial]
  | succ i ih =>
    rw [part_next v (show i < r by omega),ih (by omega),
      List.take_succ_eq_append_getElem (by simpa),List.getElem_finRange,
      List.map_append,List.map_singleton,← Multiset.coe_add,add_comm]
    rfl

theorem part_end (v : Fin r → ℝ) :
    univ.val.map v = (↑((List.finRange r).map v) : Multiset ℝ) := by
  rw [← part_all v (le_refl r),part_take v (le_refl r),List.take_of_length_le (by simp)]

theorem part_Iic (v : Fin r → ℝ) (hi : i < r) :
    part v (i+1) = (Iic (⟨i,hi⟩ : Fin r)).val.map v := by
  have h : initial r (i+1) = Iic (⟨i,hi⟩ : Fin r) := by
    ext x
    rw [mem_initial,mem_Iic,Fin.le_def]
    exact Nat.lt_succ_iff
  rw [part,h]

theorem part_cube (p : Wang2.Sort.Profile v 0.5949 true) (hi : i < r)
    (ho : Odd (i+1)) : (part v i).sum + 3*v ⟨i,hi⟩ ≤ 0.5949 := by
  rw [part_sum v hi.le]
  exact p.cube ⟨i,hi⟩ (by
    change JointTenth.Sort.marked true i
    simp [JointTenth.Sort.marked,Nat.not_even_iff_odd,ho])

private theorem room_bound {α : Type*} {v : α → ℝ} {xs : List α} {A : ℝ}
    (h : ∀ i, i < xs.length → acc v xs i + 2 * term v xs i ≤ A) : Room v A xs := by
  induction xs generalizing A with
  | nil => trivial
  | cons x xs ih =>
    rw [Room]
    refine ⟨by simpa [term] using h 0 (by simp), ih ?_⟩
    intro i hi
    have hs := h (i+1) (by simpa)
    have he : term v (x::xs) (i+1) = term v xs i := by simp [term]
    rw [he, acc, List.take_succ_cons, WangS1.Split.mass_cons] at hs
    unfold acc
    linarith

private theorem room_labels {xs : List (Fin r)} {A : ℝ}
    (h : Room v A xs) : Room id A (xs.map v) := by
  induction xs generalizing A with
  | nil => trivial
  | cons x xs ih =>
    rw [Room] at h
    rw [List.map_cons,Room]
    exact ⟨h.1,ih h.2⟩

theorem part_tail (p : Wang2.Sort.Profile v 0.5949 true) (hi : i < r) :
    ∃ xs : List ℝ, univ.val.map v = part v i + ↑xs ∧
      Room id (0.5949 - (part v i).sum) xs ∧
      (∀ x ∈ xs, 0 ≤ x) ∧ (∀ x ∈ xs, x ≤ v ⟨i,hi⟩) := by
  have hroom : Room v 0.5949 (List.finRange r) := by
    apply room_bound
    intro j hj
    have hj' : j < r := by simpa using hj
    rw [term_fin hj']
    exact p.square ⟨j,hj'⟩
  refine ⟨((List.finRange r).drop i).map v,?_,?_,?_,?_⟩
  · rw [part_end,part_take v hi.le,Multiset.coe_add,← List.map_append,List.take_append_drop]
  · rw [part_sum v hi.le]
    apply room_labels
    apply Room.tail
    rw [List.take_append_drop]
    exact hroom
  · intro x hx
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
    exact p.pos j
  · intro x hx
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
    obtain ⟨a,ha,he⟩ := List.mem_iff_getElem.mp hj
    rw [List.getElem_drop,List.getElem_finRange] at he
    apply p.mono
    rw [← he,Fin.le_def]
    exact Nat.le_add_right _ _

end EXBrick.Star
end

end
