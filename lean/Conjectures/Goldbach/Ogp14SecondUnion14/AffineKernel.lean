import Conjectures.Goldbach.Ogp14SecondUnion14.Fibers

open OAI.NumberTheory.Transcendence Arith.Prime.PIT FiniteLevel ArtinTwo Matrix AddSubgroup
open scoped Classical Matrix
noncomputable section

namespace Conjectures.Goldbach.Ogp14SecondUnion14_aux

variable {ell : ℕ} [he : Fact ell.Prime]

def obstructionMap (val : Aff ell) : (ZMod ell × Vec ell) →ₗ[ZMod ell] Vec ell :=
  ((linearPart ell val).val - 1).mulVecLin.comp (LinearMap.snd _ _ _) -
    (LinearMap.fst _ _ _).smulRight (column val)

lemma obstruction_eval (val : Aff ell) (pair : ZMod ell × Vec ell) :
    obstructionMap val pair = ((linearPart ell val).val - 1).mulVec pair.2 - pair.1 • column val := rfl

lemma row_rep (func : Vec ell →ₗ[ZMod ell] ZMod ell) (vec : Vec ell) :
    func vec = dotProduct (fun idx => func (Pi.single idx 1)) vec := by
  have expand : ∑ idx, vec idx • (Pi.single idx 1 : Vec ell) = vec := by
    ext idx
    simp only [Finset.sum_apply,Pi.smul_apply,Pi.single_apply,smul_eq_mul,mul_ite,mul_one,mul_zero]
    simp
  conv_lhs => rw [← expand]
  rw [map_sum]
  exact Finset.sum_congr rfl fun idx _ => by rw [map_smul,smul_eq_mul,mul_comm]

lemma obstructed_range (val : Aff ell) : obstructed val ↔ ¬ Function.Surjective (obstructionMap val) := by
  rw [obstructed,ArtinTwo.special,Finset.mem_filter, and_iff_right (Finset.mem_univ _)]
  constructor
  · rintro ⟨row,nz,cond,col⟩ sur
    apply nz
    funext idx
    obtain ⟨pair,eq⟩ := sur (Pi.single idx 1)
    have zero := congrArg (dotProduct row) eq
    rw [obstruction_eval,dotProduct_sub,dotProduct_smul,dotProduct_single_one] at zero
    change dotProduct row ((val.val.1.val - 1).mulVec pair.2) - pair.1 • dotProduct row (val.val.2 0) = _ at zero
    rw [cond,col,smul_zero,sub_zero] at zero
    exact zero.symm
  · intro fail
    have proper : LinearMap.range (obstructionMap val) < ⊤ :=
      lt_top_iff_ne_top.mpr (mt LinearMap.range_eq_top.mp fail)
    obtain ⟨func,nz,sub⟩ := Submodule.exists_le_ker_of_lt_top _ proper
    have zero (pair : ZMod ell × Vec ell) : func (obstructionMap val pair) = 0 :=
      sub (LinearMap.mem_range_self _ pair)
    refine ⟨fun idx => func (Pi.single idx 1),?_,?_,?_⟩
    · intro eq
      apply nz
      exact LinearMap.ext fun vec => by rw [row_rep func,eq,zero_dotProduct]; rfl
    · intro vec
      rw [← row_rep]
      have eq := zero (0,vec)
      simp only [obstruction_eval,zero_smul,sub_zero] at eq
      exact eq
    · intro idx
      rw [← row_rep,Subsingleton.elim idx 0]
      have eq := zero (1,0)
      simp only [obstruction_eval,Matrix.mulVec_zero,one_smul,zero_sub,map_neg,neg_eq_zero] at eq
      exact eq

lemma kernel_size (val : Aff ell) : obstructed val ↔ ell < Nat.card (obstructionMap val).ker := by
  let hom := (obstructionMap val).toAddMonoidHom
  have size : ell * Nat.card (Vec ell) = Nat.card hom.range * Nat.card hom.ker := by
    have eq := card_eq_card_quotient_mul_card_addSubgroup hom.ker
    rw [Nat.card_prod,Nat.card_zmod,Nat.card_congr (QuotientAddGroup.quotientKerEquivRange hom).toEquiv] at eq
    exact eq
  have pos : 0 < Nat.card hom.range := Nat.card_pos
  have nz : 0 < Nat.card (Vec ell) := Nat.card_pos
  rw [obstructed_range]
  change ¬ Function.Surjective hom ↔ ell < Nat.card hom.ker
  constructor
  · intro fail
    have lt : Nat.card hom.range < Nat.card (Vec ell) := by
      let _ := Fintype.ofFinite hom.range
      rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
      apply Fintype.card_lt_of_injective_not_surjective (fun elem : hom.range => elem.val) Subtype.val_injective
      intro sur
      apply fail
      intro elem
      obtain ⟨pre,rfl⟩ := sur elem
      exact pre.property
    exact lt_of_mul_lt_mul_left (by rw [← size,mul_comm _ ell]; exact Nat.mul_lt_mul_of_pos_left lt he.out.pos :
      Nat.card hom.range * ell < Nat.card hom.range * Nat.card hom.ker) pos.le
  · intro big sur
    have eq : Nat.card hom.range = Nat.card (Vec ell) := Nat.card_congr (Equiv.ofBijective
      (fun elem : hom.range => elem.val) ⟨Subtype.val_injective,fun vec => ⟨⟨vec,sur vec⟩,rfl⟩⟩)
    rw [eq,mul_comm ell] at size
    exact big.ne (Nat.eq_of_mul_eq_mul_left nz size)

end Conjectures.Goldbach.Ogp14SecondUnion14_aux
