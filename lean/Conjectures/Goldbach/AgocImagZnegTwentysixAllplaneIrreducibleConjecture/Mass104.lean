import Mathlib
import Conjectures.Goldbach.AgocImagZnegTwentysixAllplaneIrreducibleConjecture.Pieces104

open Finset Filter Topology
noncomputable section
namespace Disc104.Fine

open NumberField Mine41 Real FineCert
open scoped Classical nonZeroDivisors

variable {B L M : ℝ} {p I J : Idl} {j : ℕ}

variable {a : Bool} {C : Cl} {r : ℕ}

theorem proper_classes (hl : 0 < L) {q : Atom}
    (hq : q ∈ sliceQ L r) (hr : r < j) (hi : I ∈ pieces a L j C (value q)) :
    cl (value q) ∈ possible a C := by
  obtain ⟨ht,he,hc⟩ := mem_pile.mp (mem_filter.mp hi).1
  obtain ⟨hq₁,hq₂⟩ := mem_filter.mp hq
  have hmin := atom_rank_min hl hq₁
  have hx : value q ≠ 1 := by intro h; rw [h,rank_one] at hmin;omega
  have hy : value q ≠ I := by intro h; rw [h,he] at hq₂;omega
  rw [mem_possible]
  refine ⟨ht.minimal _ (mem_filter.mp hi).2 hx hy,?_⟩
  obtain ⟨A,hA,hh⟩ := (piece_factor hi).2
  obtain ⟨_,ha,hb⟩ := mem_pile.mp hA
  rw [← hb]
  refine ht.minimal A ⟨value q,hh.trans (mul_comm _ _)⟩ ?_ ?_
  · intro hf; rw [hf,rank_one] at ha; omega
  intro hf; rw [hf,he] at ha;omega

theorem atom_endpoint (h : Sparse L) (C : Cl) (hj : j ∈ Ico 250 1326) (a : Bool) :
    (∑ q ∈ sliceQ L j, contribution a L j C q) ≤ density := by
  apply le_trans _ (h.2 j hj C)
  rw [loadOf,sum_filter]
  refine sum_le_sum fun q hq => ?_
  have he := (mem_filter.mp hq).2
  rw [contribution,he]
  refine le_trans (mul_le_mul_of_nonneg_left (pieces_cut a h.1 he C) (by positivity)) ?_
  rw [mul_ite,mul_zero]

theorem neutral_endpoint (hl : 0 < L) (hc : C ∈ neutral a) (j : ℕ) :
    (∑ q ∈ sliceQ L j, contribution a L j C q) ≤ squareLoad L j := by
  rw [squareLoad,sum_filter]
  refine sum_le_sum fun q hq => ?_
  obtain ⟨h₀,h₁⟩ := mem_filter.mp hq
  rw [contribution,h₁]
  split
  · refine mul_le_mul_of_nonneg_left ((pieces_cut a hl h₁ C).trans ?_) (by positivity)
    split
    · exact le_rfl
    exact invN_nonneg _
  next he =>
    have hx : pieces a L j C (value q) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro I hi
      have hm := (mem_pile.mp (mem_filter.mp hi).1).1
      have hd := (mem_filter.mp hi).2
      have hh := (pieces_end hl h₁ hi).2
      have hq' : value q = q.1 := by rw [value,not_not.mp he,pow_one]
      rw [hq'] at hd hh
      exact (hm.allowed _ (mem_product.mp h₀).1 hd).2 (hh.symm ▸ hc)
    rw [hx,sum_empty,mul_zero]

theorem per_atom (h : Sparse L) {q : Atom} (hq : q ∈ sliceQ L r) (hr : r < j)
    (ih : ∀ t < j, 0 < t → ∀ D, D ∉ neutral a → massSum a L t D ≤ stepR a t) :
    contribution a L j C q ≤
      if cl (value q) ∈ possible a C then
        (q.2:ℝ) * r * invN (value q) * stepR a (j-r) else 0 := by
  obtain ⟨h₀,h₁⟩ := mem_filter.mp hq
  have hx := atom_rank_min h.1 h₀
  rw [contribution,h₁]
  split
  next hq' =>
    have hm := ih (j-r) (by omega) (by omega) _ ((mem_possible _ _ _).mp hq').2
    have hu := pieces_le (a := a) (L := L) (j := j) (C := C) (atom_nz h₀)
    rw [h₁] at hu
    rw [mul_assoc ((q.2:ℝ)*r)]
    exact mul_le_mul_of_nonneg_left
      (hu.trans (mul_le_mul_of_nonneg_left hm (invN_nonneg _))) (by positivity)
  next he =>
    have hp : pieces a L j C (value q) = ∅ := by
      exact eq_empty_iff_forall_notMem.mpr fun I hi => he (proper_classes h.1 hq hr hi)
    rw [hp,sum_empty,mul_zero]

end Disc104.Fine
end
