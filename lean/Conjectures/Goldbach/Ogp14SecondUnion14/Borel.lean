import Conjectures.Goldbach.Ogp14SecondUnion14.Fixed
import Conjectures.Erdos.EllipticArtinSl2PerfectnessAndBorelCharacter

open OAI.NumberTheory.Transcendence Arith.Prime.PIT NumberField Module Finset ArtinTwo
open scoped Classical NumberField
noncomputable section

namespace Conjectures.Goldbach.Ogp14SecondUnion14_aux

structure Aff (ell : ℕ) where
  val : Space ell 1

def spaceEquiv (ell : ℕ) : Aff ell ≃ Space ell 1 :=
  ⟨Aff.val,Aff.mk,fun _ => rfl,fun _ => rfl⟩

lemma Aff.ext {ell : ℕ} {left right : Aff ell} (eq : left.val = right.val) : left = right :=
  (spaceEquiv ell).injective eq

variable {ell : ℕ} [Fact ell.Prime]

instance : Fintype (Aff ell) := Fintype.ofEquiv _ (spaceEquiv ell).symm

instance : Group (Aff ell) where
  one := ⟨1,0⟩
  mul left right := ⟨affine left.val right.val⟩
  inv elem := ⟨rev elem.val⟩
  one_mul elem := by
    apply Aff.ext
    change affine (1,0) elem.val = elem.val
    simp [affine]
  mul_one elem := by
    apply Aff.ext
    change affine elem.val (1,0) = elem.val
    simp [affine]
  mul_assoc left mid right := by
    apply Aff.ext
    change affine (affine left.val mid.val) right.val = affine left.val (affine mid.val right.val)
    simp only [affine,mul_assoc,Matrix.mulVec_add,Matrix.mulVec_mulVec,add_assoc,Units.val_mul]
  inv_mul_cancel elem := by
    apply Aff.ext
    change affine (rev elem.val) elem.val = (1,0)
    simp only [affine,rev,inv_mul_cancel,neg_add_cancel]
    rfl

def borel (ell : ℕ) [Fact ell.Prime] : Subgroup (Aff ell) where
  carrier := {elem | subN elem.val}
  one_mem' := by
    change subN ((1,0) : Space ell 1)
    simp [subN,bottom_iff]
  mul_mem' := by
    intro left right hl hr
    change subN left.val at hl
    change subN right.val at hr
    change subN (affine left.val right.val)
    refine ⟨(bottom_iff _).mpr ?_,fun idx => ?_⟩
    · rw [affine,rowMul ((bottom_iff _).mp hl.1),one_mul]
      exact (bottom_iff _).mp hr.1
    · simp only [affine,Pi.add_apply,(fixed_iff _).mp hl.1,hl.2,hr.2,zero_add]
  inv_mem' := by
    intro elem mem
    change subN elem.val at mem
    have invRow : bottomFix elem.val.1⁻¹ := by
      apply (fixed_iff _).mpr
      intro vec
      rw [← (fixed_iff _).mp mem.1 ((elem.val.1⁻¹).val.mulVec vec),matCancel']
    change subN (rev elem.val)
    exact ⟨invRow,fun idx => by simp only [rev,Pi.neg_apply,(fixed_iff _).mp invRow,mem.2,neg_zero]⟩

lemma borel_mem (elem : Aff ell) : elem ∈ borel ell ↔ elem.val ∈ normal ell 1 := by
  simp only [normal,mem_filter,mem_univ,true_and]
  rfl

lemma borel_card : Nat.card (borel ell) = (normal ell 1).card := by
  rw [← subgroup_card]
  exact card_bij' (fun elem _ => elem.val) (fun val _ => Aff.mk val)
    (fun elem mem => (borel_mem elem).mp (mem_filter.mp mem).2)
    (fun val mem => mem_filter.mpr ⟨mem_univ _,(borel_mem _).mpr mem⟩)
    (fun _ _ => rfl) (fun _ _ => rfl)

lemma borel_count (elem : Aff ell) :
    (conjugators (borel ell) elem).card = Nat.card (borel ell) * ell * (good elem.val).card := by
  rw [borel_card]
  refine Eq.trans ?_ (by simpa only [pow_one] using count_conjugators elem.val :
    (univ.filter fun val => shift val elem.val ∈ normal ell 1).card = _)
  exact card_bij' (fun conj _ => conj.val) (fun val _ => Aff.mk val)
    (fun conj mem => mem_filter.mpr ⟨mem_univ _,(borel_mem _).mp (mem_filter.mp mem).2⟩)
    (fun val mem => mem_filter.mpr ⟨mem_univ _,(borel_mem _).mpr (mem_filter.mp mem).2⟩)
    (fun _ _ => rfl) (fun _ _ => rfl)

lemma linear_card : Nat.card (GLQ ell) = (ell^2-1)*(ell^2-ell) := by
  rw [Matrix.card_GL_field (𝔽 := ZMod ell), Fin.prod_univ_two,ZMod.card]
  simp

lemma aff_card : Nat.card (Aff ell) = (ell^2-1)*(ell^2-ell)*ell^2 := by
  rw [Nat.card_congr (spaceEquiv ell),Nat.card_prod,linear_card,Nat.card_fun,
    Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,vec_card,Fintype.card_fin,pow_one]

lemma borel_index : (borel ell).index = (ell^2 - 1) * ell := by
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := borel ell))
  rw [Subgroup.index_mul_card,aff_card,borel_card,normal_size]
  rw [show ell^2-ell = ell*(ell-1) by rw [Nat.mul_sub,mul_one,pow_two]]
  ring

lemma bad_mass {elem : Aff ell} (bad : elem.val ∈ ArtinTwo.special ell 1) :
    (ell-1) * ell * Nat.card (borel ell) ≤ (conjugators (borel ell) elem).card := by
  rw [borel_count,mul_comm (ell-1),mul_comm _ (Nat.card (borel ell)),← mul_assoc]
  exact Nat.mul_le_mul_left _ (good_lower bad)

lemma bad_ratio : (ArtinTwo.special ell 1).card * ((ell-1)*ell) ≤ Nat.card (Aff ell) := by
  rw [aff_card,special_size,pow_one]
  refine le_trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) ?_
  rw [show ell^3-ell = (ell^2-1)*ell by rw [Nat.sub_mul,one_mul,pow_succ],
    show ell^2-ell = ell*(ell-1) by rw [Nat.mul_sub,mul_one,pow_two]]
  exact le_of_eq (by ring)

end Conjectures.Goldbach.Ogp14SecondUnion14_aux
