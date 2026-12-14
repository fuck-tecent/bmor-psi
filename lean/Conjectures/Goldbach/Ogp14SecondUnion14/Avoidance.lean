import Conjectures.Goldbach.Ogp14SecondUnion14.Disjoint

open OAI.NumberTheory.Transcendence Arith.Prime.PIT ArtinTwo Matrix FiniteLevel Finset
open scoped Classical Matrix
noncomputable section

namespace Conjectures.Goldbach.Ogp14SecondUnion14_aux

variable {ell : ℕ} [he : Fact ell.Prime]

lemma bad_singular {cols : ℕ} (val : Space ell cols) (bad : (good val).Nonempty) :
    (val.1.val - 1).det = 0 := by
  obtain ⟨row,mem⟩ := bad
  obtain ⟨_,nz,cond,_⟩ := mem_filter.mp mem
  refine Matrix.exists_vecMul_eq_zero_iff.mp ⟨row,nz,?_⟩
  funext idx
  have eq := cond (Pi.single idx 1)
  rwa [dotProduct_mulVec,dotProduct_single_one] at eq

lemma invertible_clear {val : GLQ ell} (away : (val.val - 1).det ≠ 0) : fixedRows val = 0 := by
  have empty : good ((val,0) : Space ell 0) = ∅ :=
    eq_empty_of_forall_notMem fun row mem => away (bad_singular _ ⟨row,mem⟩)
  rw [fixedRows,empty,card_empty,Nat.cast_zero]

lemma clear_affine {val : Aff ell} (clear : fixedRows (linearPart ell val) = 0) : ¬ obstructed val := by
  intro bad
  obtain ⟨row,mem⟩ := (in_special _).mp bad
  obtain ⟨_,nz,cond,_⟩ := mem_filter.mp mem
  have existsRow : (good ((linearPart ell val,0) : Space ell 0)).Nonempty :=
    ⟨row,mem_filter.mpr ⟨mem_univ _,nz,cond,fun idx => Fin.elim0 idx⟩⟩
  exact (Nat.cast_pos.mpr (card_pos.mpr existsRow) : (0 : ℝ) < _).ne' clear

lemma adjust_det (val : GLQ ell) :
    ∃ special : SLQ ell, fixedRows (val * SpecialLinearGroup.toGL special) = 0 := by
  let coeff := GeneralLinearGroup.det val
  let target : Mat ell := !![0, -coeff.val; 1, coeff.val]
  have eq : target.det = coeff.val := by simp [target,det_fin_two_of]
  let mat : GLQ ell := GeneralLinearGroup.mkOfDetNeZero target (eq.symm ▸ coeff.ne_zero)
  have same : GeneralLinearGroup.det mat = GeneralLinearGroup.det val := Units.ext eq
  have mem : val⁻¹ * mat ∈ (SpecialLinearGroup.toGL : SLQ ell →* GLQ ell).range := by
    rw [SpecialLinearGroup.range_toGL_eq_ker_det,MonoidHom.mem_ker,map_mul,map_inv,same,inv_mul_cancel]
  obtain ⟨special,hs⟩ := mem
  refine ⟨special,?_⟩
  rw [hs,mul_inv_cancel_left]
  apply invertible_clear
  change (target - 1).det ≠ 0
  have one : (target - 1).det = 1 := by
    simp [target,det_fin_two]
  rw [one]
  exact one_ne_zero

def clears (level : ℕ) (elem : GQ) := ∀ prime : SmallPrime level, fixedRows (linearRep prime.val elem) = 0

lemma extend_clear (image : SerreImage) {level : ℕ} (large : 3 ≤ level) {elem : GQ}
    (clear : clears level elem) : ∃ next, clears (level+1) next := by
  by_cases hp : (level+1).Prime
  · let _ : Fact (level+1).Prime := ⟨hp⟩
    let prior := (linProjection level).rangeRestrict
    let both := prior.prod (linearRep (level+1))
    have onto : Function.Surjective ((MonoidHom.snd _ _).comp both.range.subtype) := by
      intro mat
      obtain ⟨pre,eq⟩ := image.full (level+1) mat
      exact ⟨⟨both pre,⟨pre,rfl⟩⟩,eq⟩
    obtain ⟨special,adjust⟩ := adjust_det (linearRep (level+1) elem)
    obtain ⟨lift,eq⟩ := ArtinTwo.vertical both.range (coprime_linBlock (by omega) (by omega)) onto special
    refine ⟨elem*lift,?_⟩
    rintro ⟨num,mem⟩
    let _ : Fact num.Prime := ⟨(mem_filter.mp mem).2⟩
    have le := (mem_Icc.mp (mem_filter.mp mem).1).2
    change fixedRows (linearRep num (elem*lift)) = 0
    rw [map_mul]
    rcases le.eq_or_lt with rfl | lt
    · rw [show linearRep (level+1) lift = SpecialLinearGroup.toGL special from congrArg Prod.snd eq]
      exact adjust
    · let small : SmallPrime level := ⟨num,mem_filter.mpr ⟨mem_Icc.mpr
        ⟨(mem_filter.mp mem).2.two_le,by omega⟩,(mem_filter.mp mem).2⟩⟩
      have one : linearRep num lift = 1 := congrFun (congrArg Subtype.val (congrArg Prod.fst eq)) small
      rw [one,mul_one]
      exact clear small
  · refine ⟨elem,?_⟩
    rintro ⟨num,mem⟩
    obtain ⟨range,hp'⟩ := mem_filter.mp mem
    have ne : num ≠ level+1 := fun eq => hp (eq ▸ hp')
    have le := mem_Icc.mp range
    exact clear ⟨num,mem_filter.mpr ⟨mem_Icc.mpr (by omega),hp'⟩⟩

open WeierstrassCurve Affine

def coordsEquiv (prime : ℕ) [Fact prime.Prime] : Pt model prime ≃
    Option {pair : ZMod prime × ZMod prime // (red model prime).Nonsingular pair.1 pair.2} where
  toFun
    | .zero => none
    | .some absc ord proof => some ⟨(absc,ord),proof⟩
  invFun
    | none => 0
    | some pair => Point.some _ _ pair.property
  left_inv pt := by cases pt <;> rfl
  right_inv opt := by cases opt <;> rfl

local instance : Fact (Nat.Prime 11) := ⟨Nat.prime_eleven⟩

lemma count_eleven : Nat.card (Pt model 11) = 17 := by
  let pts := fun pair : ZMod 11 × ZMod 11 => pair.2^2 + pair.2 = pair.1^3 - pair.1
  have count : (univ.filter pts).card = 16 := by decide +kernel
  have disc : (red model 11).Δ ≠ 0 := by
    rw [red,toAffine,map_Δ,discriminant]
    norm_num
    decide +kernel
  have eq : (fun pair : ZMod 11 × ZMod 11 => (red model 11).Nonsingular pair.1 pair.2) = pts := by
    funext pair
    apply propext
    rw [← equation_iff_nonsingular_of_Δ_ne_zero disc,equation_iff]
    norm_num [red,model,toAffine,WeierstrassCurve.map,pts]
    rw [show (68046 : ZMod 11) = 0 by decide +kernel,
      show (1387 : ZMod 11) = 1 by decide +kernel]
    ring_nf
  rw [Nat.card_congr (coordsEquiv 11),eq,Nat.card_eq_fintype_card,Fintype.card_option,
    Fintype.card_subtype,count]

theorem simultaneous_clear (reduction : GoodReduction) (images : SerreImage) (level : ℕ)
    (high : 3 ≤ level) : ∃ elem, clears level elem := by
  induction level,high using Nat.le_induction with
  | base =>
    let place : Nat.Primes := ⟨11,Nat.prime_eleven⟩
    refine ⟨Cyclic.F place,fun prime => ?_⟩
    obtain ⟨bounds,primeNum⟩ := mem_filter.mp prime.property
    have range := mem_Icc.mp bounds
    have out : place.val ∉ badSet prime.val := by
      intro inside
      rcases mem_insert.mp inside with eq | bad
      · change 11 = _ at eq
        omega
      · have hd := Nat.dvd_of_mem_primeFactors bad
        rw [discriminant] at hd
        exact (by decide : ¬ 11 ∣ (-3527 * 518717629 : ℤ).natAbs) hd
    apply not_not.mp
    intro ne
    have hd : prime.val ∣ Nat.card (Pt model 11) := (reduction.linear prime.val place out).mpr ne
    rw [count_eleven] at hd
    have choice : prime.val = 2 ∨ prime.val = 3 := by omega
    rcases choice with eq | eq <;> rw [eq] at hd <;> norm_num at hd
  | succ level low ih =>
    obtain ⟨elem,ok⟩ := ih
    exact extend_clear images low ok

end Conjectures.Goldbach.Ogp14SecondUnion14_aux
