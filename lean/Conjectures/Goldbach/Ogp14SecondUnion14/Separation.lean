import Conjectures.Goldbach.Ogp14SecondUnion14.Arithmetic

open OAI.NumberTheory.Transcendence Arith Local ArtinTwo Matrix
open scoped Classical
noncomputable section

namespace Conjectures.Goldbach.Ogp14SecondUnion14_aux

def InertialDet (ell : ℕ) [Fact ell.Prime] : Prop :=
  ∀ unit : (ZMod ell)ˣ, ∃ (emb : qbar →+* Qpbar ell) (elem : GQp ell), elem ∈ inertia ell ∧
    GeneralLinearGroup.det (linearRep ell (resQ emb elem)) = unit

lemma coprime_linear {ell other : ℕ} [he : Fact ell.Prime] [ho : Fact other.Prime]
    (lt : ell < other) (far : 3 < other) : Nat.Coprime (Fintype.card (GLQ ell)) other := by
  have gap : ell + 1 < other := by
    by_cases eq : ell = 2
    · omega
    have odd := he.out.odd_of_ne_two eq
    have odd' := ho.out.odd_of_ne_two (by omega)
    obtain ⟨half,eq⟩ := odd
    obtain ⟨half',eq'⟩ := odd'
    omega
  have small (num : ℕ) (low : 0 < num) (high : num < other) : Nat.Coprime num other :=
    (ho.out.coprime_iff_not_dvd.mpr (fun hd => high.not_ge (Nat.le_of_dvd low hd))).symm
  have low := he.out.two_le
  rw [← Nat.card_eq_fintype_card,linear_card,show ell^2-1 = (ell-1)*(ell+1) by
    rw [Nat.sub_mul,one_mul,Nat.mul_add,mul_one,pow_two,Nat.add_comm ell 1,Nat.add_sub_add_right],
    show ell^2-ell = (ell-1)*ell by rw [Nat.sub_mul,one_mul,pow_two]]
  have prev := small (ell-1) (by omega) (by omega)
  exact (prev.mul_left (small (ell+1) (by omega) gap)).mul_left (prev.mul_left (small ell he.out.pos lt))

variable {grp : Type} [Group grp] [Fintype grp] {ell : ℕ} [he : Fact ell.Prime]

lemma linear_separate {old : GQ →* grp} (onto : Function.Surjective old)
    (cop : Nat.Coprime (Fintype.card grp) ell) (unram : CleanAt old ⟨ell,he.out⟩)
    (full : Function.Surjective (linearRep ell)) (det : InertialDet ell) :
    Function.Surjective (old.prod (linearRep ell)) := by
  let both := old.prod (linearRep ell)
  have lift (mat : GLQ ell) : (1,mat) ∈ both.range := by
    obtain ⟨emb,elem,mem,eq⟩ := det (GeneralLinearGroup.det mat)
    let base := resQ emb elem
    have inSet : (1,linearRep ell base) ∈ both.range :=
      ⟨base,Prod.ext (unram emb elem mem) rfl⟩
    have one : (linearRep ell base)⁻¹ * mat ∈ (SpecialLinearGroup.toGL : SLQ ell →* GLQ ell).range := by
      rw [SpecialLinearGroup.range_toGL_eq_ker_det,MonoidHom.mem_ker,map_mul,map_inv,
        show GeneralLinearGroup.det (linearRep ell base) = _ from eq,inv_mul_cancel]
    obtain ⟨special,same⟩ := one
    have proj : Function.Surjective ((MonoidHom.snd grp (GLQ ell)).comp both.range.subtype) := by
      intro val
      obtain ⟨pre,image⟩ := full val
      exact ⟨⟨both pre,⟨pre,rfl⟩⟩,image⟩
    have lifted := both.range.mul_mem inSet (ArtinTwo.vertical both.range cop proj special)
    rw [same,Prod.mk_mul_mk,one_mul,mul_inv_cancel_left] at lifted
    exact lifted
  rintro ⟨target,mat⟩
  obtain ⟨pre,image⟩ := onto target
  have mem : (target,linearRep ell pre) ∈ both.range := ⟨pre,Prod.ext image rfl⟩
  have lifted := both.range.mul_mem mem (lift ((linearRep ell pre)⁻¹ * mat))
  rw [Prod.mk_mul_mk,mul_one,mul_inv_cancel_left] at lifted
  exact lifted

structure SerreImage : Prop where
  full : ∀ ell : ℕ, ∀ [Fact ell.Prime], Function.Surjective (linearRep ell)
  det : ∀ ell : ℕ, ∀ [Fact ell.Prime], model.Δ.natAbs < ell → InertialDet ell

theorem large_of_serre (reduction : GoodReduction) (images : SerreImage) : LargeImage := by
  refine ⟨images.full,?_⟩
  have ordered (small big : ℕ) [hs : Fact small.Prime] [hb : Fact big.Prime]
      (high : model.Δ.natAbs < big) (lt : small < big) :
      Function.Surjective ((linearRep small).prod (linearRep big)) := by
    have far : 3 < big := lt_trans (by rw [discriminant]; norm_num) high
    refine linear_separate (images.full small) (coprime_linear lt far)
      (linear_clean reduction small ⟨big,hb.out⟩ ?_) (images.full big) (images.det big high)
    intro mem
    rcases Finset.mem_insert.mp mem with eq | bad
    · exact lt.ne eq.symm
    · exact high.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_primeFactors.mp bad).2.2)
        (Nat.dvd_of_mem_primeFactors bad))
  intro left right hl hr first second ne
  rcases ne.lt_or_gt with lt | gt
  · exact ordered left right second lt
  · rintro ⟨mat,other⟩
    obtain ⟨elem,eq⟩ := ordered right left first gt (other,mat)
    exact ⟨elem,congrArg Prod.swap eq⟩

end Conjectures.Goldbach.Ogp14SecondUnion14_aux
