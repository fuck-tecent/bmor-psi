import Conjectures.Goldbach.Ogp14SecondUnion14.Avoidance

open OAI.NumberTheory.Transcendence Arith.Prime.PIT ArtinTwo FiniteLevel Finset Filter
open scoped Classical
noncomputable section

namespace Conjectures.Goldbach.Ogp14SecondUnion14_aux

variable {pts : Points} {params : Finset ℤ} {level : ℕ}

abbrev oldGroup (pts : Points) (params : Finset ℤ) (level : ℕ) := (affProjection pts params level).range

def coordinate (prime : SmallPrime level) (param : params) : oldGroup pts params level →* Aff prime.val where
  toFun elem := elem.val prime param
  map_one' := rfl
  map_mul' _ _ := rfl

def priorTest (elem : oldGroup pts params level) : Prop :=
  ∀ prime : SmallPrime level, ∀ param : params, ¬ obstructed (coordinate prime param elem)

lemma prior_stable : ClassTest (priorTest (pts := pts) (params := params) (level := level)) where
  conj elem conj := by
    unfold priorTest
    apply forall_congr'
    intro prime
    apply forall_congr'
    intro param
    rw [map_mul,map_mul,map_inv,obstructed_test.conj]
  powers left right exp rev hl hr := by
    unfold priorTest
    apply forall_congr'
    intro prime
    apply forall_congr'
    intro param
    exact not_congr (obstructed_test.powers _ _ exp rev (by rw [hl,map_pow]) (by rw [hr,map_pow]))

lemma away_eventually (bad : Finset ℕ) : ∀ᶠ prime : Nat.Primes in cofinite, prime.val ∉ bad :=
  (bad.finite_toSet.preimage (f := fun prime : Nat.Primes => prime.val)
    (fun _ _ _ _ eq => Subtype.ext eq)).compl_mem_cofinite

lemma valid_everywhere (prime : Nat.Primes) (out : prime.val ∉ model.Δ.natAbs.primeFactors) :
    (red model prime.val).Δ ≠ 0 ∧ ∀ pt : curve.Point, valid (W := model) prime.val pt := by
  have disc : (red model prime.val).Δ ≠ 0 := by
    rw [red,WeierstrassCurve.toAffine,WeierstrassCurve.map_Δ,Int.coe_castRingHom]
    intro eq
    have dvd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp eq
    exact out (Nat.mem_primeFactors.mpr ⟨prime.property,Int.natCast_dvd_natCast.mp
      (Int.dvd_natAbs.mpr dvd),by rw [discriminant]; norm_num⟩)
  refine ⟨disc,fun pt => ?_⟩
  cases pt with
  | zero => trivial
  | some absc ord proof =>
    by_cases div : prime.val ∣ absc.den
    · exact Or.inl div
    · exact Or.inr ⟨integral_y proof div,reduced_good disc proof div⟩

theorem prior_agrees (reduction : GoodReduction) (pts : Points) (params : Finset ℤ) (level : ℕ) :
    ∀ᶠ prime : Nat.Primes in cofinite, joint pts params level prime.val ↔
      priorTest ((affProjection pts params level).rangeRestrict (Cyclic.F prime)) := by
  filter_upwards [away_eventually (primesTo level ∪ model.Δ.natAbs.primeFactors)] with prime out
  obtain ⟨disc,valid⟩ := valid_everywhere prime (fun mem => out (mem_union_right _ mem))
  have clean (small : SmallPrime level) : prime.val ∉ badSet small.val := by
    intro mem
    rcases mem_insert.mp mem with eq | bad
    · exact out (mem_union_left _ (eq.symm ▸ small.property))
    · exact out (mem_union_right _ bad)
  constructor
  · intro passed small param bad
    have tests := ((pass_iff (W := model) _ _ _).mp (passed param.val param.property)).2.2
    exact (reduction.affine small.val prime (clean small) (parameter pts param.val)).mpr bad
      (tests small.val (smallFact small).out (mem_Icc.mp (mem_filter.mp small.property).1).2)
  · intro passed param mem
    refine (pass_iff (W := model) _ _ _).mpr ⟨disc,fun _ => valid _,?_⟩
    intro ell hp le
    let small : SmallPrime level := ⟨ell,mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.two_le,le⟩,hp⟩⟩
    let _ : Fact small.val.Prime := smallFact small
    by_contra fail
    exact passed small ⟨param,mem⟩ ((reduction.affine small.val prime (clean small) (parameter pts param)).mp fail)

theorem initial_of_inputs (reduction : GoodReduction) (images : SerreImage) (pts : Points)
    (hp : GivenPoints pts) (params : Finset ℤ) : InitialBlock pts params := by
  obtain ⟨base,large⟩ := eventually_atTop.mp (parameter_full hp)
  let start := base + params.card + model.Δ.natAbs + 4
  obtain ⟨elem,clear⟩ := simultaneous_clear reduction images start (by unfold start; omega)
  let old := (affProjection pts params start).rangeRestrict
  refine ⟨start,oldGroup pts params start,inferInstance,inferInstance,old,priorTest,by unfold start; omega,
    MonoidHom.rangeRestrict_surjective _,old_lc _ _ _,prior_stable,⟨old elem,?_⟩,
    prior_agrees reduction pts params start,?_⟩
  · intro prime param
    exact clear_affine (clear prime)
  · intro idx high fact param _
    let pt := parameter pts param
    have far : model.Δ.natAbs < idx+1 := by unfold start at high; omega
    have gt : 3 < idx+1 := by unfold start at high; omega
    have sur := large (idx+1) (by unfold start at high; omega) (images.full _) param
    refine ⟨affineRep (idx+1) pt,affine_separate pt (MonoidHom.rangeRestrict_surjective _)
      (coprime_affBlock _ _ (by omega) gt) (old_clean reduction _ _ (by omega) far)
      (images.full _) (images.det _ far) sur,affine_lc _ _,?_⟩
    filter_upwards [away_eventually (badSet (idx+1))] with prime out
    intro drop
    exact (reduction.affine _ prime out pt).mp (failed_next drop.2.1 drop.2.2)

end Conjectures.Goldbach.Ogp14SecondUnion14_aux
