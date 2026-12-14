import Conjectures.Goldbach.Ogp14SecondUnion14.Borel

open OAI.NumberTheory.Transcendence Arith.Prime.PIT Finset ArtinTwo
open scoped Classical
noncomputable section

namespace Conjectures.Goldbach.Ogp14SecondUnion14_aux

variable {ell : ℕ} [Fact ell.Prime]

def rowStab (ell : ℕ) [Fact ell.Prime] : Subgroup (GLQ ell) where
  carrier := {elem | bottomFix elem}
  one_mem' := (bottom_iff _).mpr rfl
  mul_mem' := by
    intro left right hl hr
    rw [Set.mem_ofPred_eq,bottom_iff,rowMul ((bottom_iff _).mp hl),one_mul]
    exact (bottom_iff _).mp hr
  inv_mem' := by
    intro elem mem
    apply (fixed_iff _).mpr
    intro vec
    rw [← (fixed_iff _).mp mem ((elem⁻¹).val.mulVec vec),matCancel']

lemma rowStab_card : Nat.card (rowStab ell) = (ell-1)*ell := by
  rw [← subgroup_card,← axis_size]
  rfl

lemma rowStab_index : (rowStab ell).index = ell^2 - 1 := by
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := rowStab ell))
  rw [Subgroup.index_mul_card,linear_card,rowStab_card,Nat.sub_mul ell 1 ell,one_mul,pow_two]

lemma linear_dim : Nat.card (GLQ ell) ≤ ell^4 := by
  rw [linear_card,show ell^4 = ell^2 * ell^2 by ring]
  exact Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)

def fixedRows (elem : GLQ ell) : ℝ := ((good ((elem,0) : Space ell 0)).card : ℝ)

lemma rowStab_mass (elem : GLQ ell) :
    ((conjugators (rowStab ell) elem).card : ℝ) = Nat.card (rowStab ell) * fixedRows elem := by
  let triv := fun mat : GLQ ell => ((mat,0) : Space ell 0)
  have eq : (conjugators (rowStab ell) elem).card =
      (univ.filter fun val => shift val (triv elem) ∈ normal ell 0).card := by
    refine card_bij' (fun mat _ => triv mat) (fun val _ => val.1) ?_ ?_ (fun _ _ => rfl) ?_
    · intro mat mem
      refine mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,?_,fun idx => Fin.elim0 idx⟩⟩
      exact (mem_filter.mp mem).2
    · intro val mem
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp (mem_filter.mp mem).2).2.1⟩
    · intro val _
      exact Prod.ext rfl (Subsingleton.elim _ _)
  rw [eq,count_conjugators,normal_size,pow_zero,mul_one,zero_add,pow_one,rowStab_card,
    mul_comm ell (ell-1),Nat.cast_mul]
  rfl

lemma row_pair_mass (elem : GLQ ell) :
    ((conjugators ⊥ elem).card : ℝ) =
      (Nat.card (⊥ : Subgroup (GLQ ell)) : ℝ) * (fixedRows elem * (fixedRows elem - (ell-1 : ℝ))) := by
  have low := prime_lb ell
  rw [Subgroup.card_bot,Nat.cast_one,one_mul]
  by_cases unit : elem = 1
  · subst elem
    have all : conjugators (⊥ : Subgroup (GLQ ell)) 1 = univ := by
      ext mat
      simp [conjugators]
    rw [all,card_univ,← Nat.card_eq_fintype_card,linear_card,fixedRows,full_good,
      card_erase_of_mem (mem_univ _),card_univ,vec_card,Nat.cast_mul,
      Nat.cast_sub (by nlinarith : ell ≤ ell^2),Nat.cast_sub (by nlinarith : 1 ≤ ell^2)]
    push_cast
    ring
  · have none : conjugators ⊥ elem = ∅ := by
      apply eq_empty_of_forall_notMem
      intro mat mem
      have eq := Subgroup.mem_bot.mp (mem_filter.mp mem).2
      exact unit (by simpa [mul_assoc] using congrArg (fun val => mat * val * mat⁻¹) eq)
    have ne : ((elem,0) : Space ell 0) ≠ (1,0) := fun eq => unit (congrArg Prod.fst eq)
    rw [none,card_empty,Nat.cast_zero,fixedRows,good_count,ite_eq_right ne,add_zero]
    split
    · rw [mul_one,Nat.cast_sub (by omega : 1 ≤ ell),Nat.cast_one,sub_self,mul_zero]
    · rw [mul_zero,Nat.cast_zero,zero_mul]

variable {left right : Type} [Group left] [Group right] [Fintype left] [Fintype right]

lemma pair_mass (first : Subgroup left) (second : Subgroup right) (elem : left × right)
    {val weight : ℝ}
    (hl : ((conjugators first elem.1).card : ℝ) = Nat.card first * val)
    (hr : ((conjugators second elem.2).card : ℝ) = Nat.card second * weight) :
    ((conjugators (first.prod second) elem).card : ℝ) =
      Nat.card (first.prod second) * (val * weight) := by
  have eq : conjugators (first.prod second) elem =
      conjugators first elem.1 ×ˢ conjugators second elem.2 := by
    ext pair
    simp only [conjugators,mem_product,mem_filter,mem_univ,true_and,Subgroup.mem_prod,
      Prod.fst_mul,Prod.snd_mul,Prod.fst_inv,Prod.snd_inv]
  have card : Nat.card (first.prod second) = Nat.card first * Nat.card second := by
    rw [← subgroup_card,← subgroup_card,← subgroup_card,← card_product]
    congr 1
    ext pair
    simp only [mem_product,mem_filter,mem_univ,true_and,Subgroup.mem_prod]
  rw [eq,card,card_product,Nat.cast_mul,Nat.cast_mul,hl,hr]
  ring

omit [Fintype left] [Fintype right] in
lemma clean_prod {first : GQ →* left} {second : GQ →* right} {bad more : Finset ℕ}
    (hl : CleanQuotient first bad) (hr : CleanQuotient second more)
    (sur : Function.Surjective (first.prod second)) :
    CleanQuotient (first.prod second) (bad ∪ more) where
  onto := sur
  localConst := hl.localConst.prodMk hr.localConst
  clean prime out emb elem mem := Prod.ext
    (hl.clean prime (fun h => out (mem_union_left _ h)) emb elem mem)
    (hr.clean prime (fun h => out (mem_union_right _ h)) emb elem mem)

end Conjectures.Goldbach.Ogp14SecondUnion14_aux
