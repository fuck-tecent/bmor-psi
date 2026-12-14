import Conjectures.Goldbach.Ogp14SecondUnion14.Fields

open Finset Filter FiniteLevel NumberField Module
open scoped Classical NumberField
noncomputable section

namespace Conjectures.Goldbach.Ogp14SecondUnion14_aux

lemma orbit_mass (field : Type) [Field field] [NumberField field] (bound : ℕ) :
    ∑ prime ∈ primesTo bound, EAOne.a field prime = ((EAOne.one field bound).card : ℝ) := by
  rw [← EAOne.sum_one]
  apply sum_subset (filter_subset _ _)
  intro val mem out
  have ne : ¬ val.Prime := fun prime => out (mem_filter.mpr ⟨mem,prime⟩)
  have empty : EAOne.bucket field val = ∅ := by
    apply eq_empty_of_forall_notMem
    intro ideal hi
    obtain ⟨good,eq⟩ := mem_filter.mp hi
    exact ne (eq ▸ (EAOne.mem_one.mp good).2.2.2)
  simp [EAOne.a,empty]

lemma rational_lower (bound : ℕ) : ((primesTo bound).card : ℝ) ≤ (EAOne.one ℚ bound).card := by
  rw [← orbit_mass]
  have one (prime : ℕ) (hp : prime ∈ primesTo bound) : 1 ≤ EAOne.a ℚ prime := by
    let ideal : Ideal (𝓞 ℚ) := Ideal.span {(prime : 𝓞 ℚ)}
    have eq : ideal.absNorm = prime := by
      rw [show ideal = Ideal.span {(prime : 𝓞 ℚ)} from rfl,Ideal.absNorm_span_natCast,
        RingOfIntegers.rank,finrank_self,pow_one]
    have pi : ideal.absNorm.Prime := eq.symm ▸ (mem_filter.mp hp).2
    have nonzero : ideal ≠ ⊥ := by
      intro zero
      rw [zero,Ideal.absNorm_bot] at pi
      exact Nat.not_prime_zero pi
    have inSet : ideal ∈ EAOne.bucket ℚ prime := mem_filter.mpr
      ⟨EAOne.mem_one.mpr ⟨eq.le,nonzero,Ideal.isPrime_of_irreducible_absNorm
        (Nat.prime_iff.mp pi).irreducible,pi⟩,eq⟩
    unfold EAOne.a
    exact_mod_cast (card_pos.mpr ⟨ideal,inSet⟩ : 1 ≤ (EAOne.bucket ℚ prime).card)
  simpa using sum_le_sum one

lemma field_lower : ∃ cost : ℝ, 0 < cost ∧ ∀ (field : Type) [Field field] [NumberField field]
    (bound : ℕ), 3 ≤ bound → ((primesTo bound).card : ℝ) ≤ (EAOne.one field bound).card +
      cost * Real.sqrt bound * (Real.log |(discr field : ℝ)| +
        ((finrank ℚ field : ℝ) + 1) * Real.log (2 * bound)) := by
  obtain ⟨cost,hc,estimate⟩ := Conjectures.Erdos.Ea14DegreeOneCount
  refine ⟨cost,hc,?_⟩
  intro field _ _ bound large
  have main (ext : Type) [Field ext] [NumberField ext] :
      |((EAOne.one ext bound).card : ℝ) - ∫ arg in (2 : ℝ)..bound, (Real.log arg)⁻¹| ≤
        cost * Real.sqrt bound * (Real.log |(discr ext : ℝ)| +
          (finrank ℚ ext : ℝ) * Real.log (2 * bound)) := by
    simpa only [Nat.floor_natCast,EAOne.one,EAOne.pool] using estimate ext bound (by exact_mod_cast large)
  have rat := (abs_le.mp (main ℚ)).2
  rw [discr_rat, finrank_self, Int.cast_one, abs_one, Real.log_one, Nat.cast_one, one_mul, zero_add] at rat
  linarith [(abs_le.mp (main field)).1,rational_lower bound]

def orbit (cost : ℝ) (size : ℕ) (score : ℕ → ℝ) : Prop :=
  ∃ (field : Type) (_ : Field field) (_ : NumberField field),
    finrank ℚ field ≤ size^4 ∧
    Real.log |(discr field : ℝ)| ≤ cost * (size : ℝ)^4 * Real.log (2*size) ∧
    ∃ excluded : Finset ℕ, (excluded.card : ℝ) ≤ cost ∧
      ∀ prime : ℕ, prime.Prime → 0 ≤ score prime ∧ score prime ≤ EAOne.a field prime ∧
        (prime ∉ excluded → score prime = EAOne.a field prime)

def discrepancy (score : ℕ → ℝ) (bound : ℕ) :=
  (∑ prime ∈ primesTo bound, score prime) - (primesTo bound).card

set_option maxHeartbeats 600000 in
theorem orbit_estimate {cost : ℝ} (hc : 0 < cost) :
    ∃ coef : ℝ, 0 < coef ∧ ∀ (size : ℕ) (score : ℕ → ℝ), orbit cost size score →
      ∀ bound : ℕ, 1 ≤ size → size ≤ bound → 3 ≤ bound →
        |discrepancy score bound| ≤ coef * (size : ℝ)^4 * errorScale bound := by
  obtain ⟨up,hu,upper⟩ := field_upper
  obtain ⟨low,hl,lower⟩ := field_lower
  refine ⟨(up+low)*(cost+2)+cost,by positivity,?_⟩
  rintro size score ⟨field,instField,instNum,dim,disc,excluded,few,pointwise⟩ bound hs le hb
  have sizeR : (1 : ℝ) ≤ size := by exact_mod_cast hs
  have powR : (1 : ℝ) ≤ (size : ℝ)^4 := one_le_pow₀ sizeR
  have logpos : 0 ≤ Real.log (2*bound) := Real.log_nonneg (by
    have hd : (3 : ℝ) ≤ bound := by exact_mod_cast hb
    linarith)
  have cap : (finrank ℚ field : ℝ) ≤ (size : ℝ)^4 := by exact_mod_cast dim
  have pay : Real.log |(discr field : ℝ)| + ((finrank ℚ field : ℝ) + 1) * Real.log (2*bound) ≤
      (cost+2) * (size : ℝ)^4 * Real.log (2*bound) := by
    have main : Real.log |(discr field : ℝ)| ≤ cost * (size : ℝ)^4 * Real.log (2*bound) := by
      apply disc.trans
      gcongr
    linarith [mul_le_mul_of_nonneg_right (show (finrank ℚ field : ℝ) + 1 ≤ 2 * (size : ℝ)^4 by
      linarith) logpos]
  have maj := sum_le_sum (s := primesTo bound) (fun prime mem =>
    (pointwise prime (mem_filter.mp mem).2).2.1)
  rw [orbit_mass] at maj
  have loss : ((EAOne.one field bound).card : ℝ) - (∑ prime ∈ primesTo bound, score prime) ≤
      cost * (size : ℝ)^4 := by
    rw [← orbit_mass,← sum_sub_distrib]
    calc
      _ ≤ ∑ prime ∈ primesTo bound, if prime ∈ excluded then (size : ℝ)^4 else 0 := by
        apply sum_le_sum
        intro prime mem
        obtain ⟨nonneg,_,eq⟩ := pointwise prime (mem_filter.mp mem).2
        split
        · exact (sub_le_self _ nonneg).trans ((EAOne.bucket_le field prime).2.trans cap)
        · rename_i out; rw [eq out,sub_self]
      _ ≤ _ := by
        rw [← sum_filter,sum_const,nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact (Nat.cast_le.mpr (card_le_card fun _ mem => (mem_filter.mp mem).2)).trans few
  have both := add_le_add (mul_le_mul_of_nonneg_left pay (show 0 ≤ up * Real.sqrt bound by positivity))
    (mul_le_mul_of_nonneg_left pay (show 0 ≤ low * Real.sqrt bound by positivity))
  have plus := mul_le_mul_of_nonneg_left (errorScale_ge hb) (show 0 ≤ cost * (size : ℝ)^4 by positivity)
  have nonneg := add_nonneg (EAOne.disc_nonneg field)
    (mul_nonneg (show 0 ≤ (finrank ℚ field : ℝ) + 1 by positivity) logpos)
  have nonnegUp := mul_nonneg (show 0 ≤ up * Real.sqrt bound by positivity) nonneg
  have nonnegLow := mul_nonneg (show 0 ≤ low * Real.sqrt bound by positivity) nonneg
  unfold discrepancy
  unfold errorScale at plus ⊢
  rw [abs_le]
  constructor <;> linarith only [nonnegUp,nonnegLow,both,maj,loss,plus,upper field bound hb,
    lower field bound hb,show 0 ≤ cost * (size : ℝ)^4 by positivity]

end Conjectures.Goldbach.Ogp14SecondUnion14_aux
