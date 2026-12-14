import Conjectures.Goldbach.Ogp14SecondUnion14.OrbitFields

open OAI.NumberTheory.Transcendence Arith Local NumberField Module Finset
open scoped Classical NumberField
noncomputable section

namespace Conjectures.Goldbach.Ogp14SecondUnion14_aux

variable {field : Type} [Field field] [NumberField field]

abbrev codifferent (field : Type) [Field field] [NumberField field] : FracIdeal field :=
  FractionalIdeal.dual ℤ ℚ 1

lemma trace_integral {val : field} (mem : val ∈ codifferent field) (prime : ℕ) [Fact prime.Prime] :
    ‖∑ emb : field →ₐ[ℚ] Qpbar prime, emb val‖ ≤ 1 := by
  have hz := (FractionalIdeal.mem_dual (by exact one_ne_zero)).mp mem 1 (by simp)
  rw [Algebra.traceForm_apply,mul_one] at hz
  obtain ⟨integer,eq⟩ := hz
  rw [← trace_eq_sum_embeddings,← eq,← IsScalarTower.algebraMap_apply,eq_intCast]
  exact IsUltrametricDist.norm_intCast_le_one _ _

set_option maxHeartbeats 800000 in
lemma codifferent_local {val : field} (mem : val ∈ codifferent field)
    (place : FinPlace field) {power : ℕ} (large : finrank ℚ field < place.resPrime.val ^ power) :
    place.abv val < (place.resPrime.val : ℝ) ^ power := by
  by_contra! big
  let prime := place.resPrime.val
  have hp : prime.Prime := place.resPrime.property
  let _ : Fact prime.Prime := ⟨hp⟩
  let atPlace := fun emb : field →ₐ[ℚ] Qpbar prime => (PPlace.ofHom prime emb.toRingHom).val
  let target := fun other : FinPlace field => if other = place then ((prime : field)^power)⁻¹ else 0
  have eligible (other : FinPlace field) :
      ‖algebraMap field other.place.Completion (target other)‖ ≤ other.radius (codifferent field) := by
    rw [Place.norm_algebraMap]
    change other.abv (target other) ≤ _
    unfold target
    split
    · subst other
      refine le_trans ?_ (place.abv_le_radius mem)
      rw [map_inv₀,map_pow,show prime = place.resPrime.val from rfl,place.abv_resPrime,inv_pow,inv_inv]
      exact big
    · rw [map_zero]; exact other.radius_nonneg _
  obtain ⟨approx,ha,close⟩ := FinPlace.approx_fracIdeal
    (by exact FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero) _ eligible (Set.finite_range atPlace)
      (fun _ _ => zero_lt_one)
  have norm : ‖∑ emb : field →ₐ[ℚ] Qpbar prime, emb (target (atPlace emb))‖ ≤ 1 := by
    let tr := ∑ emb : field →ₐ[ℚ] Qpbar prime, emb approx
    rw [← sub_add_cancel (∑ emb : field →ₐ[ℚ] Qpbar prime, emb (target (atPlace emb))) tr]
    refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le ?_ (trace_integral ha prime))
    unfold tr
    rw [norm_sub_rev,← sum_sub_distrib]
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
    intro emb _
    rw [← map_sub]
    have near := (close (atPlace emb) (Set.mem_range_self emb)).le
    rw [← map_sub,Place.norm_algebraMap] at near
    simpa [atPlace] using near
  let count := (univ.filter fun emb => atPlace emb = place).card
  let here : PPlace field prime := ⟨place,rfl⟩
  have positive : 0 < count := by
    refine card_pos.mpr ⟨here.embedding.toRatAlgHom,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    change (PPlace.ofHom prime here.embedding).val = here.val
    simp
  have size : count ≤ finrank ℚ field := (card_le_univ _).trans (AlgHom.card ..).le
  simp only [target,apply_ite,map_inv₀,map_pow,map_natCast,map_zero,← sum_filter,
    sum_const,nsmul_eq_mul] at norm
  have pos : 0 < (prime : ℝ) := by exact_mod_cast hp.pos
  apply (size.trans_lt large).not_ge
  apply Nat.le_of_dvd positive
  change prime^power ∣ count
  rw [← Int.natCast_dvd_natCast,Nat.cast_pow,← Padic.norm_int_le_pow_iff_dvd,
    ← norm_algebraMap' (Qpbar prime),Int.cast_natCast,map_natCast,zpow_neg,zpow_natCast]
  rw [← div_eq_mul_inv,norm_div,norm_pow,norm_p prime,inv_pow,div_le_one (by positivity)] at norm
  exact norm

lemma different_natCast (num : ℕ) : (num : 𝓞 field) ∈ differentIdeal ℤ (𝓞 field) ↔
    ∀ val ∈ codifferent field, IsIntegral ℤ ((num : field) * val) := by
  have test : (num : 𝓞 field) ∈ differentIdeal ℤ (𝓞 field) ↔
      (num : field) ∈ (differentIdeal ℤ (𝓞 field) : FracIdeal field) := by
    rw [FractionalIdeal.mem_coeIdeal]
    refine ⟨fun mem => ⟨num,mem,map_natCast _ _⟩,?_⟩
    rintro ⟨elem,mem,eq⟩
    have same : elem = num := Subtype.ext (eq.trans (map_natCast (algebraMap (𝓞 field) field) num).symm)
    exact same ▸ mem
  rw [test,coeIdeal_differentIdeal ℤ ℚ,FractionalIdeal.mem_inv_iff
    (FractionalIdeal.dual_ne_zero ℤ ℚ (show (1 : FracIdeal field) ≠ 0 from one_ne_zero))]
  apply forall_congr'
  intro val
  apply forall_congr'
  intro _
  rw [FractionalIdeal.mem_one_iff]
  refine ⟨?_,fun h => ⟨⟨_,h⟩,rfl⟩⟩
  rintro ⟨elem,eq⟩
  exact eq ▸ RingOfIntegers.isIntegral_coe elem

def conductorBound (field : Type) [Field field] [NumberField field] :=
  ∏ prime ∈ (discr field).natAbs.primeFactors, prime ^ (Nat.log prime (finrank ℚ field) + 1)

theorem discriminant_dvd (field : Type) [Field field] [NumberField field] :
    (discr field).natAbs ∣ conductorBound field ^ finrank ℚ field := by
  have main : (conductorBound field : 𝓞 field) ∈ differentIdeal ℤ (𝓞 field) := by
    apply (different_natCast _).mpr
    intro val mem
    rw [FinPlace.isIntegral_iff]
    intro place
    rw [map_mul]
    let prime := place.resPrime.val
    have hp : prime.Prime := place.resPrime.property
    let _ : Fact prime.Prime := ⟨hp⟩
    have one (num : ℕ) : place.abv num ≤ 1 := by simpa using place.abv_le_one (num : 𝓞 field)
    by_cases hd : prime ∣ (discr field).natAbs
    · have inSet := Nat.mem_primeFactors.mpr ⟨hp,hd,Int.natAbs_ne_zero.mpr (discr_ne_zero field)⟩
      let power := Nat.log prime (finrank ℚ field) + 1
      have div : prime^power ∣ conductorBound field := dvd_prod_of_mem _ inSet
      have low := codifferent_local mem place (Nat.lt_pow_succ_log_self hp.one_lt (finrank ℚ field))
      obtain ⟨mult,eq⟩ := div
      rw [eq,Nat.cast_mul,Nat.cast_pow,map_mul,map_pow,show prime = place.resPrime.val from rfl,
        place.abv_resPrime,inv_pow]
      have pos : 0 < (place.resPrime.val : ℝ) := by exact_mod_cast hp.pos
      calc
        _ ≤ ((place.resPrime.val : ℝ)^power)⁻¹ * 1 * (place.resPrime.val : ℝ)^power := by
          apply mul_le_mul _ low.le (AbsoluteValue.nonneg _ _) (by positivity)
          exact mul_le_mul_of_nonneg_left (one mult) (by positivity)
        _ = _ := by field_simp
    · have hdif := (differentIdeal ℤ (𝓞 field)).absNorm_mem
      rw [absNorm_differentIdeal field,different_natCast] at hdif
      have here := (FinPlace.isIntegral_iff _).mp (hdif val mem) place
      let spot : PPlace field prime := ⟨place,rfl⟩
      have unit : place.abv (discr field).natAbs = 1 := by
        have aux := spot.abv_ratCast ((discr field).natAbs : ℚ)
        rw [Rat.cast_natCast,Rat.cast_natCast,Padic.norm_natCast_eq_one_iff.mpr
          (hp.coprime_iff_not_dvd.mpr hd)] at aux
        exact aux
      rw [map_mul,unit,one_mul] at here
      exact (mul_le_of_le_one_left (AbsoluteValue.nonneg _ _) (one _)).trans here
  have hd := Ideal.absNorm_dvd_norm_of_mem main
  rwa [absNorm_differentIdeal field,Algebra.norm_natCast,RingOfIntegers.rank,
    ← Nat.cast_pow,Int.natCast_dvd_natCast] at hd

theorem log_discriminant (field : Type) [Field field] [NumberField field]
    {size cnt : ℕ} (hs : 1 ≤ size) (dim : finrank ℚ field ≤ size^4)
    (few : (discr field).natAbs.primeFactors.card ≤ cnt)
    (small : ∀ prime ∈ (discr field).natAbs.primeFactors, prime ≤ size) :
    Real.log |(discr field : ℝ)| ≤ 5 * (cnt : ℝ) * finrank ℚ field * Real.log size := by
  have positive : 0 < conductorBound field := prod_pos fun prime mem =>
    pow_pos (Nat.prime_of_mem_primeFactors mem).pos _
  have hi : conductorBound field ≤ (size^5)^cnt := by
    refine le_trans ?_ (Nat.pow_le_pow_right (by positivity) few)
    rw [← prod_const]
    apply prod_le_prod
    intro prime mem
    rw [pow_succ,pow_succ size 4]
    exact Nat.mul_le_mul ((Nat.pow_log_le_self prime finrank_pos.ne').trans dim) (small prime mem)
  have le := (Nat.le_of_dvd (pow_pos positive _) (discriminant_dvd field)).trans
    (Nat.pow_le_pow_left hi _)
  rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
  have nz : 0 < (discr field).natAbs := Int.natAbs_pos.mpr (discr_ne_zero field)
  have bound := Real.log_le_log (show (0 : ℝ) < (discr field).natAbs by exact_mod_cast nz)
    (Nat.cast_le.mpr le)
  refine bound.trans_eq ?_
  simp only [Nat.cast_pow,Real.log_pow]
  push_cast
  ring

end Conjectures.Goldbach.Ogp14SecondUnion14_aux
