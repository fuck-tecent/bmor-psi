import Conjectures.Goldbach.Ogp14SecondUnion14.Separation

open OAI.NumberTheory.Transcendence Arith Local ArtinTwo Matrix Filter Topology FiniteLevel Finset
open scoped Classical
noncomputable section

namespace Conjectures.Goldbach.Ogp14SecondUnion14_aux

variable {ell : ℕ} [he : Fact ell.Prime]

lemma translation_pow (vec : Vec ell) (num : ℕ) : (translation vec)^num = translation (num • vec) := by
  induction num with
  | zero => rw [pow_zero,zero_smul,translate_zero]
  | succ num ih =>
    rw [pow_succ,ih,succ_nsmul]
    apply aff_ext
    · rw [map_mul]
      exact one_mul _
    · rw [column_mul]
      change num • vec + (1 : Mat ell).mulVec vec = num • vec + vec
      rw [one_mulVec]

lemma affine_separate {grp : Type} [Group grp] [Fintype grp] {old : GQ →* grp}
    (pt : curve.Point) (onto : Function.Surjective old)
    (cop : Nat.Coprime (Fintype.card grp) ell) (unram : CleanAt old ⟨ell,he.out⟩)
    (full : Function.Surjective (linearRep ell)) (det : InertialDet ell)
    (sur : Function.Surjective (affineRep ell pt)) : Function.Surjective (old.prod (affineRep ell pt)) := by
  let both := old.prod (affineRep ell pt)
  have isolate (vec : Vec ell) : (1,translation vec) ∈ both.range := by
    obtain ⟨elem,image⟩ := sur (translation vec)
    let num := (Fintype.card grp)^ell.totient
    have modEq : Nat.ModEq ell num 1 := Nat.ModEq.pow_totient cop
    have scalar : (num : ZMod ell) = 1 := by
      simpa using (ZMod.natCast_eq_natCast_iff num 1 ell).mpr modEq
    have eq : num • vec = vec := by
      ext idx
      rw [Pi.smul_apply,nsmul_eq_mul,scalar,one_mul]
    have div : Fintype.card grp ∣ num := dvd_pow_self _ (Nat.totient_pos.mpr he.out.pos).ne'
    refine ⟨elem^num,Prod.ext ?_ ?_⟩
    · change old (elem^num) = 1
      rw [map_pow]
      obtain ⟨coeff,hc⟩ := div
      rw [hc,pow_mul,pow_card_eq_one,one_pow]
    · change affineRep ell pt (elem^num) = translation vec
      rw [map_pow,image,translation_pow,eq]
  rintro ⟨prior,target⟩
  obtain ⟨elem,eq⟩ := linear_separate onto cop unram full det (prior,linearPart ell target)
  let vec := column target - column (affineRep ell pt elem)
  obtain ⟨adjust,ha⟩ := isolate vec
  refine ⟨adjust*elem,?_⟩
  change both (adjust*elem) = _
  rw [map_mul,ha]
  refine Prod.ext ?_ (aff_ext ?_ ?_)
  · change 1 * old elem = prior
    rw [one_mul]
    exact congrArg Prod.fst eq
  · change linearPart ell (translation vec * affineRep ell pt elem) = _
    rw [map_mul]
    exact (one_mul (linearRep ell elem)).trans (congrArg Prod.snd eq)
  · change column (translation vec * affineRep ell pt elem) = _
    rw [column_mul]
    change vec + (1 : Mat ell).mulVec (column (affineRep ell pt elem)) = column target
    rw [one_mulVec]
    exact sub_add_cancel _ _

abbrev SmallPrime (level : ℕ) := ↥(primesTo level)

instance smallFact {level : ℕ} (prime : SmallPrime level) : Fact prime.val.Prime :=
  ⟨(mem_filter.mp prime.property).2⟩

abbrev LinBlock (level : ℕ) := (prime : SmallPrime level) → GLQ prime.val

def linProjection (level : ℕ) : GQ →* LinBlock level :=
  MonoidHom.pi fun prime => linearRep prime.val

abbrev AffBlock (params : Finset ℤ) (level : ℕ) :=
  (prime : SmallPrime level) → (param : params) → Aff prime.val

def affProjection (pts : Points) (params : Finset ℤ) (level : ℕ) : GQ →* AffBlock params level :=
  MonoidHom.pi fun prime => MonoidHom.pi fun param => affineRep prime.val (parameter pts param.val)

omit he in
lemma small_lt {level : ℕ} (prime : SmallPrime level) (high : level < ell) : prime.val < ell :=
  lt_of_le_of_lt (mem_Icc.mp (mem_filter.mp prime.property).1).2 high

lemma coprime_linBlock {level : ℕ} (lt : level < ell) (far : 3 < ell) :
    Nat.Coprime (Fintype.card (linProjection level).range) ell := by
  rw [← Nat.card_eq_fintype_card]
  refine Nat.Coprime.of_dvd_left (Subgroup.card_subgroup_dvd_card _) ?_
  rw [Nat.card_pi]
  refine Nat.Coprime.prod_left fun prime _ => ?_
  rw [Nat.card_eq_fintype_card]
  exact coprime_linear (small_lt prime lt) far

lemma coprime_affBlock (pts : Points) (params : Finset ℤ) {level : ℕ} (lt : level < ell) (far : 3 < ell) :
    Nat.Coprime (Fintype.card (affProjection pts params level).range) ell := by
  rw [← Nat.card_eq_fintype_card]
  refine Nat.Coprime.of_dvd_left (Subgroup.card_subgroup_dvd_card _) ?_
  rw [Nat.card_pi]
  refine Nat.Coprime.prod_left fun prime _ => ?_
  rw [Nat.card_pi]
  refine Nat.Coprime.prod_left fun param _ => ?_
  rw [aff_card,← linear_card, Nat.card_eq_fintype_card]
  have smaller := small_lt prime lt
  have pos := (smallFact prime).out.pos
  exact (coprime_linear smaller far).mul_left (Nat.Coprime.pow_left 2
    (he.out.coprime_iff_not_dvd.mpr (fun hd => smaller.not_ge (Nat.le_of_dvd pos hd))).symm)

theorem old_clean (reduction : GoodReduction) (pts : Points) (params : Finset ℤ)
    {level : ℕ} (lt : level < ell) (far : model.Δ.natAbs < ell) :
    CleanAt (affProjection pts params level).rangeRestrict ⟨ell,he.out⟩ := by
  intro emb elem mem
  apply Subtype.ext
  funext prime param
  have out : ell ∉ badSet prime.val := by
    intro inside
    rcases mem_insert.mp inside with eq | bad
    · exact (small_lt prime lt).ne eq.symm
    · exact far.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_primeFactors.mp bad).2.2)
        (Nat.dvd_of_mem_primeFactors bad))
  exact reduction.unramified prime.val ⟨ell,he.out⟩ out (parameter pts param.val) emb elem mem

theorem old_lc (pts : Points) (params : Finset ℤ) (level : ℕ) :
    IsLocallyConstant (affProjection pts params level).rangeRestrict := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro elem
  have ev : ∀ᶠ other in 𝓝 elem, ∀ prime : SmallPrime level, ∀ param : params,
      affineRep prime.val (parameter pts param.val) other = affineRep prime.val (parameter pts param.val) elem :=
    Filter.eventually_all.mpr fun _ => Filter.eventually_all.mpr fun _ =>
      (IsLocallyConstant.iff_eventually_eq _).mp (affine_lc _ _) _
  filter_upwards [ev] with other eq
  exact Subtype.ext (funext fun prime => funext (eq prime))

end Conjectures.Goldbach.Ogp14SecondUnion14_aux
