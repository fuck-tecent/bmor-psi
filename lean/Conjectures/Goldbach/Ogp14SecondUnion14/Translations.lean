import Conjectures.Goldbach.Ogp14SecondUnion14.Borel

open ArtinTwo Matrix
open scoped Classical Matrix
noncomputable section

namespace Conjectures.Goldbach.Ogp14SecondUnion14_aux

variable {ell : ℕ} [Fact ell.Prime]

def linearPart (ell : ℕ) [Fact ell.Prime] : Aff ell →* GLQ ell where
  toFun elem := elem.val.1
  map_one' := rfl
  map_mul' _ _ := rfl

def column (elem : Aff ell) : Vec ell := elem.val.2 0

lemma aff_ext {left right : Aff ell} (mat : linearPart ell left = linearPart ell right)
    (vec : column left = column right) : left = right := by
  apply Aff.ext
  refine Prod.ext mat (funext fun idx => ?_)
  rw [Subsingleton.elim idx 0]
  exact vec

lemma column_mul (left right : Aff ell) :
    column (left*right) = column left + (linearPart ell left).val.mulVec (column right) := rfl

def translation (vec : Vec ell) : Aff ell := ⟨1,fun _ => vec⟩

lemma translate_zero : translation (0 : Vec ell) = 1 := rfl

lemma translate_conj (elem : Aff ell) (vec : Vec ell) :
    elem * translation vec * elem⁻¹ = translation ((linearPart ell elem).val.mulVec vec) := by
  rw [mul_inv_eq_iff_eq_mul]
  apply aff_ext
  · simp only [map_mul,show ∀ val : Vec ell, linearPart ell (translation val) = 1 from fun _ => rfl,
      mul_one,one_mul]
  · rw [column_mul,column_mul]
    change column elem + (linearPart ell elem).val.mulVec vec =
      (linearPart ell elem).val.mulVec vec + (1 : Mat ell).mulVec (column elem)
    rw [one_mulVec,add_comm]

lemma column_realize {vec : Vec ell} (nz : vec ≠ 0) :
    ∃ mat : GLQ ell, mat.val.mulVec (Pi.single 1 1) = vec := by
  obtain ⟨mat,eq⟩ := realize nz
  let transpose : GLQ ell := ⟨mat.valᵀ,mat.invᵀ,
    by rw [← transpose_mul,mat.inv_val,transpose_one],
    by rw [← transpose_mul,mat.val_inv,transpose_one]⟩
  refine ⟨transpose,?_⟩
  rw [mulVec_single_one]
  exact eq

lemma vec_transitive {first last : Vec ell} (hn : first ≠ 0) (hm : last ≠ 0) :
    ∃ mat : GLQ ell, mat.val.mulVec first = last := by
  obtain ⟨left,hl⟩ := column_realize hn
  obtain ⟨right,hr⟩ := column_realize hm
  refine ⟨right * left⁻¹,?_⟩
  rw [← hl,Units.val_mul,← mulVec_mulVec,matCancel,hr]

variable {grp : Type} [Group grp] {rep : grp →* Aff ell}

def Moves (rep : grp →* Aff ell) : Prop :=
  ∀ vec : Vec ell, ∃ elem, column (rep elem) + (linearPart ell (rep elem)).val.mulVec vec ≠ vec

lemma translation_exists (large : 5 ≤ ell)
    (sur : Function.Surjective ((linearPart ell).comp rep)) (noFixed : Moves rep) :
    ∃ vec : Vec ell, vec ≠ 0 ∧ translation vec ∈ rep.range := by
  by_contra! none
  have inj {left right : grp} (eq : linearPart ell (rep left) = linearPart ell (rep right)) :
      rep left = rep right := by
    let diff := rep left * (rep right)⁻¹
    have same : translation (column diff) = diff := by
      refine aff_ext ?_ rfl
      change 1 = linearPart ell (rep left * (rep right)⁻¹)
      rw [map_mul,map_inv,eq,mul_inv_cancel]
    have zero : column diff = 0 := by
      by_contra nz
      exact none (column diff) nz ⟨left * right⁻¹,by rw [same,map_mul,map_inv]⟩
    rw [zero,translate_zero] at same
    exact mul_inv_eq_one.mp same.symm
  obtain ⟨neg,hn⟩ := sur (-1)
  change linearPart ell (rep neg) = -1 at hn
  let half := (2 : ZMod ell)⁻¹
  obtain ⟨elem,move⟩ := noFixed (half • column (rep neg))
  have commute : rep (neg*elem) = rep (elem*neg) := by
    apply inj
    rw [map_mul,map_mul,map_mul,map_mul,hn]
    apply Units.ext
    change (-1 : Mat ell) * (linearPart ell (rep elem)).val = (linearPart ell (rep elem)).val * -1
    rw [neg_mul,mul_neg,one_mul,mul_one]
  have eq := congrArg column commute
  rw [map_mul,map_mul,column_mul,column_mul,hn] at eq
  change column (rep neg) + (-1 : Mat ell).mulVec (column (rep elem)) = _ at eq
  rw [neg_mulVec,one_mulVec] at eq
  apply move
  rw [mulVec_smul]
  have twice : (2 : ZMod ell) • column (rep elem) +
      (linearPart ell (rep elem)).val.mulVec (column (rep neg)) = column (rep neg) := by
    rw [two_smul]
    linear_combination (norm := abel) -eq
  have halfEq := congrArg (fun val : Vec ell => half • val) twice
  simpa only [smul_add,smul_smul,half,inv_mul_cancel₀ (twoFacts large).1,one_smul] using halfEq

lemma affine_surjective (large : 5 ≤ ell)
    (sur : Function.Surjective ((linearPart ell).comp rep)) (noFixed : Moves rep) :
    Function.Surjective rep := by
  obtain ⟨vec,nz,mem⟩ := translation_exists large sur noFixed
  have translations (val : Vec ell) : translation val ∈ rep.range := by
    by_cases zero : val = 0
    · rw [zero,translate_zero]; exact rep.range.one_mem
    obtain ⟨mat,eq⟩ := vec_transitive nz zero
    obtain ⟨elem,he⟩ := sur mat
    change linearPart ell (rep elem) = mat at he
    rw [← eq,← he,← translate_conj]
    have inSet : rep elem ∈ rep.range := ⟨elem,rfl⟩
    exact rep.range.mul_mem (rep.range.mul_mem inSet mem) (rep.range.inv_mem inSet)
  intro target
  obtain ⟨elem,he⟩ := sur (linearPart ell target)
  change linearPart ell (rep elem) = linearPart ell target at he
  obtain ⟨shift,hs⟩ := translations (column target - column (rep elem))
  refine ⟨shift * elem,?_⟩
  rw [map_mul,hs]
  apply aff_ext
  · rw [map_mul,he,show ∀ val : Vec ell, linearPart ell (translation val) = 1 from fun _ => rfl,one_mul]
  · rw [column_mul]
    change column target - column (rep elem) + (1 : Mat ell).mulVec (column (rep elem)) = _
    rw [one_mulVec,sub_add_cancel]

end Conjectures.Goldbach.Ogp14SecondUnion14_aux
