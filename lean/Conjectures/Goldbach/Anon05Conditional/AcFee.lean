import Conjectures.Goldbach.Anon05Sign.AsPBound
import Conjectures.Goldbach.Anon05Sign.AsAReduce
open Finset Real Filter GaussianChen GaussDisk
open scoped Classical ComplexConjugate
noncomputable section
open As05
namespace Ac05


lemma disk_fee {X : ℝ} (hx : 0 ≤ X) (p : G) (hp : p ≠ 0) :
    ((((disk (X / (N p)^2)).erase 0).card : ℝ)) ≤
      π*X*(1/(N p)^2) + 43*√X*(1/N p) := by
  let Y := X/(N p)^2
  have hn := N_pos hp
  have h0 : 0 ≤ Y := by unfold Y; positivity
  have he : √Y = √X / N p := by unfold Y; rw [Real.sqrt_div hx,Real.sqrt_sq hn.le]
  by_cases hY : 1 ≤ Y
  · have hc := (abs_le.mp (disk_count h0)).2
    have hs := Real.one_le_sqrt.mpr hY
    have hu : (((disk Y).erase 0).card:ℝ) ≤ (disk Y).card :=
      Nat.cast_le.mpr (card_le_card (erase_subset _ _))
    refine le_trans (b := π*Y+43*√Y) (by linarith) ?_
    rw [he]
    unfold Y
    exact le_of_eq (by ring)
  · have hnil : (disk Y).erase 0 = ∅ := by
      apply eq_empty_of_forall_notMem
      intro z hz
      obtain ⟨hz,hz'⟩ := mem_erase.mp hz
      exact hY ((N_ge hz).trans (mem_disk.mp hz'))
    change (((disk Y).erase 0).card:ℝ) ≤ _
    rw [hnil,card_empty,Nat.cast_zero]
    positivity

def bad (X : ℝ) := (disk X).filter fun z => z ≠ 0 ∧ ¬ Squarefree z
def badNext (X : ℝ) := (disk X).filter fun z => z+1 ≠ 0 ∧ ¬ Squarefree (z+1)
def T (X : ℕ) := (S X).filter fun w => Squarefree (Z w) ∧ Squarefree (Z w + 1)

lemma cover (X : ℕ) :
    ((disk X).card : ℝ) ≤ (T X).card + ((bad X).card : ℝ) + (badNext X).card + 2 := by
  have hs : disk X ⊆ (((T X).image Z ∪ bad X) ∪ badNext X) ∪ {0,-1} := by
    intro z hz
    by_cases h : z = 0 ∨ z = -1
    · exact mem_union_right _ (by simpa using h)
    obtain ⟨h0,h1⟩ := not_or.mp h
    have hn : z+1 ≠ 0 := mt add_eq_zero_iff_eq_neg.mp h1
    apply mem_union_left
    by_cases h' : Squarefree (z+1)
    · apply mem_union_left
      by_cases h'' : Squarefree z
      · apply mem_union_left
        exact mem_image.mpr ⟨(z.re,z.im), mem_filter.mpr
          ⟨in_S.mpr ⟨hz,h0,hn⟩,h'',h'⟩,rfl⟩
      · exact mem_union_right _ (mem_filter.mpr ⟨hz,h0,h''⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hz,hn,h'⟩)
  have hc : (disk X).card ≤ (T X).card + (bad X).card + (badNext X).card + 2 := by
    refine (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add ?_ (by simp)))
    refine (card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
    exact (card_union_le _ _).trans (Nat.add_le_add_right card_image_le _)
  exact_mod_cast hc

end Ac05
