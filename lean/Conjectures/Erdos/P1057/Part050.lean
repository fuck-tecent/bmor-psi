import Conjectures.Erdos.P1057.Part049

universe u uA uE uF uG uJ uK uP uX uY v w z

section
section
open Finset MeasureTheory
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_allocation_integrand_separated (c L : ℝ) (r jStar : ℕ) (R : ℝ)
    (take : Fin ((candidateQIndices c L).card*r) → Bool)
    (x : ∀ slot, candidateQSlotChoices c L r jStar slot)
    (ξ : ActiveAllocationIndex (candidateAllocationActive c L r jStar) → ℝ) :
    activeAllocationFourierIntegrand (candidateAllocationRadius r) R
      (fun i => Real.log (candidateAllocationValue c L r jStar x i))
      (fun i => c*L/2^(candidateAllocationOrder c L r i).1.val)
      (candidateAllocationActive c L r jStar) take ξ =
      (candidateAllocationFourierScalar c L r jStar R ξ *
        ∏ slot, candidateAllocationFourierTwist c L r jStar take ξ slot (x slot).val) *
          activeAllocationFourierWeight (candidateAllocationRadius r)
            (candidateAllocationActive c L r jStar) take ξ := by
  rw [active_allocation_prime_powers_separated (candidateAllocationRadius r) R
    (fun i => (candidateAllocationValue c L r jStar x i : ℝ)) _
    (fun i => by exact_mod_cast candidate_allocation_value_pos c L r jStar x i)]
  congr 2
  apply Fintype.prod_equiv (candidateAllocationOrder c L r)
  intro i
  simp only [candidateAllocationFourierTwist, Equiv.symm_apply_apply, candidateAllocationValue]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_separated_allocation_integrand_eq (c L : ℝ) (r jStar : ℕ) (R : ℝ)
    (take : Fin ((candidateQIndices c L).card*r) → Bool) (F : ℕ → ℕ → ℂ)
    (ξ : ActiveAllocationIndex (candidateAllocationActive c L r jStar) → ℝ) :
    (∑ x : ∀ slot, candidateQSlotChoices c L r jStar slot,
      activeAllocationFourierIntegrand (candidateAllocationRadius r) R
        (fun i => Real.log (candidateAllocationValue c L r jStar x i))
        (fun i => c*L/2^(candidateAllocationOrder c L r i).1.val)
        (candidateAllocationActive c L r jStar) take ξ *
        F (candidateAllocatedFactor c L r jStar x take)
          (candidateRetainedFactor c L r jStar 1 x take)) /
        (((r.factorial : ℝ)^(candidateQIndices c L).card : ℝ) : ℂ) =
      candidateSeparatedAllocationIntegrand c L r jStar R take F ξ := by
  simp_rw [candidate_allocation_integrand_separated]
  unfold candidateSeparatedAllocationIntegrand
  rw [← candidate_slot_twisted_split_bivariate_test]
  simp only [sum_div, mul_sum, sum_mul]
  apply sum_congr rfl
  intro x hx
  ring
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section Arithmetic
variable {S G : Type*} [Fintype S] {Ps : S → Finset ℕ} {P : G → Finset ℕ}
  (hPs : ∀ s p, p ∈ Ps s → Nat.Prime p)
  (hP : ∀ g p, p ∈ P g → Nat.Prime p)
  (hdis : ∀ s g, Disjoint (Ps s) (P g))
  {J : ℕ} (d : PhysicalSharedLists Ps J)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
include hPs hP hdis in
theorem physical_big_prime_not_dvd_small_shared (g : G) (p : ↥(P g)) :
    ¬p.val ∣ physicalSharedProduct d := by
  intro hd
  have hp := hP g p.val p.property
  obtain ⟨s, _, hs⟩ := (hp.prime.dvd_finsetProd_iff _).mp hd
  obtain ⟨j, _, hj⟩ := (hp.prime.dvd_finsetProd_iff _).mp hs
  have he : p.val = (d s j).val :=
    ((Nat.dvd_prime (hPs s _ (d s j).property)).mp hj).resolve_left hp.ne_one
  exact disjoint_left.mp (hdis s g) (d s j).property (he ▸ p.property)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
include hPs hP hdis in
theorem physical_big_prime_dvd_small_mul_iff (g : G) (p : ↥(P g)) (D : ℕ) :
    ((p.val : ℤ) ∣ ((physicalSharedProduct d * D : ℕ) : ℤ)) ↔ (p.val : ℤ) ∣ (D : ℤ) := by
  have hn := physical_big_prime_not_dvd_small_shared hPs hP hdis d g p
  have hh : p.val ∣ physicalSharedProduct d * D ↔ p.val ∣ D := by
    rw [(hP g p.val p.property).dvd_mul]
    exact or_iff_right hn
  exact_mod_cast hh
end Arithmetic
section Mixed
variable {S : Type*} [Fintype S] {N J ell : ℕ}
  {Ps : S → Finset ℕ} {P : Fin N → Finset ℕ}
  (hPs : ∀ s p, p ∈ Ps s → Nat.Prime p)
  (hP : ∀ g p, p ∈ P g → Nat.Prime p)
  (hdis : ∀ s g, Disjoint (Ps s) (P g))
  (C : Fin N → Finset (Fin J)) (d : PhysicalSharedLists Ps J)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
include hPs hP hdis in
theorem physical_mixed_dilation_divisibility
    (c : SharedActiveLabels (fun g => ↥(P g))
      (fun g => physicalFullSharedIndices (ell := ell) (C g)))
    (aux : PhysicalAuxLabels P C) (g : Fin N) (p : ↥(P g)) :
    (p.val : ℤ) ∣ physicalMixedEdgeD C d c aux g ↔
      (p.val : ℤ) ∣ physicalFullEdgeD C c aux g := by
  exact physical_big_prime_dvd_small_mul_iff hPs hP hdis d g p (physicalFullSharedD C c aux)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mixed_delta_effective_big_step (k : ℤ)
    (c : SharedActiveLabels (fun g => ↥(P g))
      (fun g => physicalFullSharedIndices (ell := ell) (C g)))
    (aux : PhysicalAuxLabels P C) (g : Fin N) :
    physicalMixedEdgeDelta C k d c aux g =
      physicalFullEdgeDelta C (k * (physicalSharedProduct d : ℕ)) c aux g := by
  unfold physicalMixedEdgeDelta physicalMixedEdgeD physicalMixedSharedD
    physicalFullEdgeDelta physicalFullEdgeD
  push_cast
  ring
end Mixed
end Bounty
end
section
open Finset Filter Real
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_candidate_compact_rough_test_reduction {c b q : ℝ}
    (hc : 0 < c) (hb : 0 < b) (hq0 : 0 ≤ q) (hq1 : q < 1)
    {r : ℕ} (hr : 6 ≤ r) :
    ∃ J : ℕ, ∀ jStar : ℕ, J < jStar → ∀ A D : ℝ,
      ∀ᶠ L : ℝ in atTop, ∀ (E : ℝ) (F : ℕ → ℕ → ℂ),
        1 ≤ E → log E ≤ (1-b)*L →
        (∀ u ∈ arithmeticProductWindow 1 (exp L),
          ∀ m ∈ roughDivisors (exp (sqrt L)) (2*u+1), ‖F u m‖ ≤ L^A) →
        ‖(∑ u ∈ arithmeticProductWindow 1 (exp L),
            (candidateCoefficient c L q r jStar u : ℂ)*
              ∑ m ∈ roughDivisors (exp (sqrt L)) (2*u+1), F u m) -
          ∑ u ∈ arithmeticProductWindow 1 (exp L),
            (candidateCompactRangeCoefficient c L q r jStar E u : ℂ)*
              ∑ m ∈ roughDivisors (exp (sqrt L)) (2*u+1), F u m‖ ≤ exp L*L^(-D) := by
  obtain ⟨J,hJ⟩ := exists_candidate_rough_slot_scale (c := c) hb
  refine ⟨J,?_⟩
  intro jStar hj A D
  filter_upwards [eventually_candidate_compact_range_exact hc hb hr jStar (hJ jStar hj),
    eventually_candidate_large_P_rough_power_saving hc hq0 hq1
      (show 0 < b/4 by positivity) r jStar (D+A), eventually_gt_atTop (0 : ℝ)]
    with L hgood htail hL
  intro E F hE hlogE hF
  have hbound := norm_weighted_fiber_deficit_le (arithmeticProductWindow 1 (exp L))
    (fun u => roughDivisors (exp (sqrt L)) (2*u+1))
    (fun u => exp (b/4*L) < (primePoolPart
      ((candidatePIndices c L).biUnion (candidatePBand (c*L))) u : ℝ))
    (candidateCoefficient c L q r jStar)
    (candidateCompactRangeCoefficient c L q r jStar E) F (L^A) (rpow_nonneg hL.le _)
    (fun u hu => (candidate_compact_range_coefficient_bounds c L hq0 r jStar E u).1)
    (fun u hu => (candidate_compact_range_coefficient_bounds c L hq0 r jStar E u).2)
    (fun u hu hnot => hgood E q hE hlogE u hu (le_of_not_gt hnot)) hF
  calc
    _ ≤ L^A*candidateLargePRoughDivisorMass c L q r jStar (exp (b/4*L)) := hbound
    _ ≤ L^A*(exp L*L^(-(D+A))) := mul_le_mul_of_nonneg_left htail (rpow_nonneg hL.le _)
    _ = exp L*L^(-D) := by
      rw [mul_left_comm, ← rpow_add hL]
      congr 2
      ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_candidate_compact_divisor_test_reduction {c b q : ℝ}
    (hc : 0 < c) (hb : 0 < b) (hq0 : 0 ≤ q) (hq1 : q < 1)
    {r : ℕ} (hr : 6 ≤ r) :
    ∃ J : ℕ, ∀ jStar : ℕ, J < jStar → ∀ A D : ℝ,
      ∀ᶠ L : ℝ in atTop, ∀ (E : ℝ) (F : ℕ → ℕ → ℂ),
        1 ≤ E → log E ≤ (1-b)*L →
        (∀ u ∈ arithmeticProductWindow 1 (exp L), ∀ m ∈ (2*u+1).divisors, ‖F u m‖ ≤ L^A) →
        (∀ u ∈ arithmeticProductWindow 1 (exp L), ∀ m ∈ (2*u+1).divisors,
          ¬(∀ p ∈ m.primeFactors, exp (sqrt L) ≤ (p : ℝ)) → F u m = 0) →
        ‖(∑ u ∈ arithmeticProductWindow 1 (exp L),
            (candidateCoefficient c L q r jStar u : ℂ)*∑ m ∈ (2*u+1).divisors, F u m) -
          ∑ u ∈ arithmeticProductWindow 1 (exp L),
            (candidateCompactRangeCoefficient c L q r jStar E u : ℂ)*
              ∑ m ∈ (2*u+1).divisors, F u m‖ ≤ exp L*L^(-D) := by
  obtain ⟨J,hJ⟩ := exists_candidate_compact_rough_test_reduction hc hb hq0 hq1 hr
  refine ⟨J,fun jStar hj A D => ?_⟩
  filter_upwards [hJ jStar hj A D] with L hL
  intro E F hE hlogE hF hsupp
  have heq (a : ℕ → ℂ) :
      (∑ u ∈ arithmeticProductWindow 1 (exp L), a u*∑ m ∈ (2*u+1).divisors, F u m) =
        ∑ u ∈ arithmeticProductWindow 1 (exp L), a u*
          ∑ m ∈ roughDivisors (exp (sqrt L)) (2*u+1), F u m := by
    apply sum_congr rfl
    intro u hu
    rw [rough_supported_divisor_test_eq _ _ _ (hsupp u hu)]
  rw [heq, heq]
  exact hL E F hE hlogE (fun u hu m hm => hF u hu m (mem_filter.mp hm).1)
end Bounty
end
section
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_recovered_e_real_of_congruence {y : TypeIIShiftIndex}
    (hmod : Int.ModEq (2 * |y.1.1|) (y.2.1.1 : ℤ) (y.2.2.1 : ℤ)) :
    (typeIIRecoveredE y : ℝ) = typeIIRealE y := by
  have hd := (typeII_signed_modulus_dvd y.1.1 _).mp (Int.modEq_iff_dvd.mp hmod)
  unfold typeIIRecoveredE typeIIRealE
  rw [Int.cast_div_charZero hd]
  push_cast
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_positive_real_reconstruction {y : TypeIIShiftIndex}
    (hm : 0 < y.2.1.1) (hm' : 0 < y.2.2.1) (hk : y.1.1 ≠ 0)
    (hz : y.1.2 = y.2.2.1 * y.2.1.2)
    (hcross : (y.1.2 : ℤ) + y.1.1 = (y.2.1.1 : ℤ) * y.2.2.2)
    (hc : IsCoprime (y.2.1.1 : ℤ) y.1.1)
    (hmod : Int.ModEq (2 * |y.1.1|) (y.2.1.1 : ℤ) (y.2.2.1 : ℤ))
    (he : 0 < typeIIRealE y) :
    0 < typeIIRecoveredE y ∧ 0 < typeIIRecoveredN y ∧
      ((typeIIRecoveredE y).toNat : ℝ) = typeIIRealE y ∧
      ((typeIIRecoveredN y).toNat : ℝ) = typeIIRealN y := by
  have hEr := typeII_recovered_e_real_of_congruence hmod
  have hE : 0 < typeIIRecoveredE y := by
    have : (0 : ℝ) < typeIIRecoveredE y := hEr ▸ he
    exact_mod_cast this
  have hd : (y.2.1.1 : ℤ) * y.2.2.2 - (y.2.2.1 : ℤ) * y.2.1.2 = y.1.1 := by
    rw [hz, Nat.cast_mul] at hcross
    linarith
  obtain ⟨en, hen, _⟩ := typeII_determinant_from_congruence
    (by exact_mod_cast hm) (by positivity : (0 : ℤ) ≤ y.2.1.2) hk hc hd hmod hE
  have hEq : typeIIRecoveredE y = en.1 := typeII_determinant_e_quotient hk hen.2.2.2.2.1
  have hNq : typeIIRecoveredN y = en.2 := by
    unfold typeIIRecoveredN
    rw [hEq]
    exact typeII_determinant_n_quotient (by exact_mod_cast hm.ne') hen.2.2.1
  have hEc : ((typeIIRecoveredE y).toNat : ℤ) = en.1 := by
    rw [hEq]
    exact Int.toNat_of_nonneg hen.1.le
  have hNc : ((typeIIRecoveredN y).toNat : ℤ) = en.2 := by
    rw [hNq]
    exact Int.toNat_of_nonneg hen.2.1.le
  have hEreal : ((typeIIRecoveredE y).toNat : ℝ) = (en.1 : ℝ) := by exact_mod_cast hEc
  have hNreal : ((typeIIRecoveredN y).toNat : ℝ) = (en.2 : ℝ) := by exact_mod_cast hNc
  have hdet : (y.2.2.1 : ℝ) - y.2.1.1 = 2 * (en.1 : ℝ) * y.1.1 := by
    exact_mod_cast hen.2.2.2.2.1
  have heq : (y.2.1.1 : ℝ) * en.2 = 2 * (en.1 : ℝ) * y.2.1.2 + 1 := by
    exact_mod_cast hen.2.2.1
  have hzr : (y.1.2 : ℝ) = (y.2.2.1 : ℝ) * y.2.1.2 := by exact_mod_cast hz
  have hr := typeII_real_coordinate_algebra
    (by exact_mod_cast hm.ne') (by exact_mod_cast hm'.ne')
    (by exact_mod_cast hk) hdet heq hzr
  exact ⟨hE, hNq ▸ hen.2.1, hEreal.trans hr.1, hNreal.trans hr.2⟩
end Bounty
end
section
open Finset MeasureTheory
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def candidateBoxRangeAllocationMass (c L : ℝ) (r jStar : ℕ)
    (x : ∀ slot, candidateQSlotChoices c L r jStar slot) (E R : ℝ) : ℂ :=
  ∑ take : Fin ((candidateQIndices c L).card*r) → Bool,
    if (∀ i, candidateAllocationActive c L r jStar i = false → take i = false) ∧
      (E/L^88 ≤ (candidateAllocatedFactor c L r jStar x take : ℝ) ∧
        (candidateAllocatedFactor c L r jStar x take : ℝ) ≤ E)
    then ∫ ξ, activeAllocationFourierIntegrand (candidateAllocationRadius r) (Real.log E)
      (fun i => Real.log (candidateAllocationValue c L r jStar x i))
      (fun i => c*L/2^(candidateAllocationOrder c L r i).1.val)
      (candidateAllocationActive c L r jStar) take ξ
        ∂activeAllocationBoxMeasure (candidateAllocationActive c L r jStar) R
    else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_compact_allocation_invalid_zero (c L : ℝ) (r jStar : ℕ)
    (x : ∀ slot, candidateQSlotChoices c L r jStar slot) (E : ℝ)
    (take : Fin ((candidateQIndices c L).card*r) → Bool)
    (hbad : ¬∀ i, candidateAllocationActive c L r jStar i = false → take i = false) :
    candidateCompactAllocationWeight c L r jStar x (Real.log E) take = 0 := by
  have hb := candidate_compact_allocation_bounds c L r jStar x (Real.log E) take
  apply le_antisymm ?_ hb.1
  by_contra h
  have hp : 0 < candidateAllocationWeight c L r jStar x (Real.log E) take :=
    lt_of_lt_of_le (lt_of_not_ge h) hb.2
  apply hbad
  intro i hi
  exact smooth_allocation_inactive_not_taken _ _ _ _ _ _ hp i hi
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_range_box_error (c L : ℝ) (r jStar : ℕ)
    (x : ∀ slot, candidateQSlotChoices c L r jStar slot) (E R : ℝ) {err : ℝ}
    (herr : 0 ≤ err)
    (htrunc : ∀ take : Fin ((candidateQIndices c L).card*r) → Bool,
      (∀ i, candidateAllocationActive c L r jStar i = false → take i = false) →
      ‖(candidateCompactAllocationWeight c L r jStar x (Real.log E) take : ℂ) -
        ∫ ξ, activeAllocationFourierIntegrand (candidateAllocationRadius r) (Real.log E)
          (fun i => Real.log (candidateAllocationValue c L r jStar x i))
          (fun i => c*L/2^(candidateAllocationOrder c L r i).1.val)
          (candidateAllocationActive c L r jStar) take ξ
            ∂activeAllocationBoxMeasure (candidateAllocationActive c L r jStar) R‖ ≤ err) :
    ‖(candidateRangeAllocationMass c L r jStar x E : ℂ) -
      candidateBoxRangeAllocationMass c L r jStar x E R‖ ≤
        (2 : ℝ)^((candidateQIndices c L).card*r)*err := by
  classical
  unfold candidateRangeAllocationMass candidateBoxRangeAllocationMass
  rw [Complex.ofReal_sum, ← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _take : Fin ((candidateQIndices c L).card*r) → Bool, err := by
      apply sum_le_sum
      intro take ht
      by_cases hk : ∀ i, candidateAllocationActive c L r jStar i = false → take i = false
      · by_cases he : E/L^88 ≤ (candidateAllocatedFactor c L r jStar x take : ℝ) ∧
            (candidateAllocatedFactor c L r jStar x take : ℝ) ≤ E
        · simpa only [he, and_true, if_pos hk, if_true] using htrunc take hk
        · simpa only [he, and_false, if_false, Complex.ofReal_zero, sub_self, norm_zero] using herr
      · have hz := candidate_compact_allocation_invalid_zero c L r jStar x E take hk
        simp only [hk, false_and, if_false, hz, ite_self, Complex.ofReal_zero, sub_self, norm_zero]
        exact herr
    _ = _ := by simp
end Bounty
end
section
open Finset MeasureTheory
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem active_allocation_box_weight_integrable {N : ℕ} (A R : ℝ)
    (active take : Fin N → Bool) :
    Integrable (activeAllocationFourierWeight A active take) (activeAllocationBoxMeasure active R) :=
  Integrable.fintype_prod (fun i => (typeII_cutoff_fourier_integrable A (take i.val)).integrableOn)
section
variable
  {N : ℕ}
  (A C R : ℝ)
  (hC1 : 1 ≤ C)
  (hC : ∀ take : Bool, (∫ ξ : ℝ, ‖typeIICutoffFourier A take ξ‖) ≤ C)
include N A C R hC1 hC
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem active_allocation_box_l1_le
    (active take : Fin N → Bool) :
    (∫ ξ, ‖activeAllocationFourierWeight A active take ξ‖
      ∂activeAllocationBoxMeasure active R) ≤ C^N := by
  simp only [activeAllocationFourierWeight, activeAllocationBoxMeasure, norm_prod]
  rw [integral_fintype_prod_eq_prod (fun (i : ActiveAllocationIndex active) (ξ : ℝ) =>
    ‖typeIICutoffFourier A (take i.val) ξ‖)]
  calc
    _ ≤ ∏ _i : ActiveAllocationIndex active, C := by
      apply prod_le_prod₀
      · intro i hi
        exact integral_nonneg (fun ξ => norm_nonneg _)
      · intro i hi
        exact (setIntegral_le_integral (typeII_cutoff_fourier_integrable A (take i.val)).norm
          (Filter.Eventually.of_forall (fun ξ => norm_nonneg _))).trans (hC (take i.val))
    _ = C^Fintype.card (ActiveAllocationIndex active) := by simp
    _ ≤ C^N := pow_le_pow_right₀ hC1 (by
      simpa only [Fintype.card_fin] using Fintype.card_subtype_le (fun i => active i = true))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem active_allocation_all_patterns_variation
    (active : Fin N → Bool) :
    (∑ take ∈ (univ : Finset (Fin N → Bool)).filter
      (fun take => ∀ i, active i = false → take i = false),
      ∫ ξ, ‖activeAllocationFourierWeight A active take ξ‖
        ∂activeAllocationBoxMeasure active R) ≤ (2*C)^N := by
  calc
    _ ≤ ∑ take : Fin N → Bool,
        ∫ ξ, ‖activeAllocationFourierWeight A active take ξ‖
          ∂activeAllocationBoxMeasure active R := by
      apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      intro take ht hnot
      exact integral_nonneg (fun ξ => norm_nonneg _)
    _ ≤ ∑ _take : Fin N → Bool, C^N := sum_le_sum (fun take _ =>
      active_allocation_box_l1_le A C R hC1 hC active take)
    _ = (2*C)^N := by simp [mul_pow]
end
end Bounty
end
section
open Classical
namespace Bounty
section History
variable {J K : Type*} {N : ℕ} {P : Fin N → Type*} {M : Fin N → ℕ}
    (n : ∀ g, P g → ℕ) (S : K → ∀ g, Finset (Fin (M g))) (B : ℕ)
    (A : ∀ k, SharedActiveLabels P (S k) → Type*)
    (Δ D : ∀ k c, A k c → Fin N → ℤ) (steps : List (Option (J ⊕ K)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def fullMixedCommonStepHistoryUpdate (t : ℕ) (tag : Option (J ⊕ K))
    (s : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (e : FullPermutationMixedEvent n S B A Δ D tag s)
    (history : Fin (Fintype.card (FullMixedCommonBirthAddress M B steps)) → Option (Sigma P)) :
    Fin (Fintype.card (FullMixedCommonBirthAddress M B steps)) → Option (Sigma P) :=
  if ht : t < steps.length then
    if htag : steps.get ⟨t, ht⟩ = tag then
      fullMixedCommonHistoryWrite n S B A Δ D steps ⟨t, ht⟩ s
        (fullMixedTaggedOwnerEvent n S B A Δ D steps ⟨t, ht⟩ tag htag s e) history
    else history
  else history
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_common_step_history_update_owner (u : Fin steps.length)
    (s : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (e : FullPermutationMixedEvent n S B A Δ D (steps.get u) s)
    (history : Fin (Fintype.card (FullMixedCommonBirthAddress M B steps)) → Option (Sigma P)) :
    fullMixedCommonStepHistoryUpdate n S B A Δ D steps u.val (steps.get u) s e history =
      fullMixedCommonHistoryWrite n S B A Δ D steps u s e history := by
  unfold fullMixedCommonStepHistoryUpdate
  rw [dif_pos u.isLt, dif_pos rfl]
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_common_path_history_at
    (s : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (p : FullPermutationMixedPath n S B A Δ D steps s)
    (history : Fin (Fintype.card (FullMixedCommonBirthAddress M B steps)) → Option (Sigma P))
    (t : ℕ) (ht : t ≤ steps.length) :
    finiteEventPathHistoryAt (FullPermutationMixedEvent n S B A Δ D)
      (fullPermutationMixedEventTarget n S B A Δ D)
      (fullMixedCommonStepHistoryUpdate n S B A Δ D steps) 0 steps s p
      (fullMixedCommonHistorySeed n B steps s history) t =
      fullMixedCommonPathHistory n S B A Δ D steps s p history t := by
  induction t with
  | zero =>
    rw [finite_event_path_history_at_zero, full_mixed_common_path_history_zero]
  | succ t ih =>
    have hlt : t < steps.length := Nat.lt_of_succ_le ht
    have h := finite_event_path_history_at_succ (FullPermutationMixedEvent n S B A Δ D)
      (fullPermutationMixedEventTarget n S B A Δ D)
      (fullMixedCommonStepHistoryUpdate n S B A Δ D steps) 0 steps s p
      (fullMixedCommonHistorySeed n B steps s history) ⟨t, hlt⟩
    simp only [Nat.zero_add] at h
    rw [h, ih (Nat.le_of_lt hlt)]
    exact (full_mixed_common_step_history_update_owner n S B A Δ D steps ⟨t, hlt⟩ _ _ _).trans
      (full_mixed_common_path_history_write n S B A Δ D steps s p history ⟨t, hlt⟩)
end History
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem logarithmic_sparse_gram_kernel (a b : ℕ) (U Y t : ℝ)
    (hU : 1 ≤ U) (ha : U ≤ (a : ℝ)) (hb : (b : ℝ) ≤ 2*U) (htY : |t| ≤ Y) :
    ‖∑ n ∈ Icc a b, Complex.exp ((t*Real.log (n : ℝ) : ℝ)*Complex.I)‖ ≤
      24*Real.pi*U/(1+|t|)+216*Real.sqrt Y := by
  by_cases hab : a ≤ b
  · by_cases htU : |t| ≤ U
    · have h := logarithmic_low_frequency_kernel a b U t hU ha hab hb htU
      have hy : 0 ≤ 216*Real.sqrt Y := by positivity
      linarith
    · have h := logarithmic_second_derivative_large t U Y hU hab ha hb
        (le_of_lt (lt_of_not_ge htU)) htY
      have hc : 0 ≤ 24*Real.pi*U/(1+|t|) := by positivity
      linarith
  · rw [Icc_eq_empty_of_lt (lt_of_not_ge hab),sum_empty,norm_zero]
    positivity
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_uniform_affine_logarithmic_phase_bound (K : ℕ) (C : ℝ)
    (hK : 2 ≤ K) (hC : 1 ≤ C) :
    ∃ D : ℝ, 0 < D ∧ ∀ (N ε q c u : ℝ) (a b : ℤ),
      1 < N → 0 < ε → ε ≤ 1/2 → (K : ℝ)^2 ≤ N →
      2 ≤ N^(ε/(2*(K : ℝ))) → 0 < q → u ≠ 0 → |u| ≤ N^((K : ℝ)-ε) →
      N ≤ (a : ℝ)+c/q → (b : ℝ)+1+c/q ≤ C*N →
      ‖∑ n ∈ Icc a b, Complex.exp (((u*Real.log (q*(n : ℝ)+c) : ℝ) : ℂ)*Complex.I)‖ ≤
        D*N*(1/|u|+N^(-(ε/((K : ℝ)*(2:ℝ)^(K-1))))) := by
  classical
  let d : ℕ → ℝ := fun k => if hk : 2 ≤ k then
    Classical.choose (exists_affine_logarithmic_derivative_band_bound k C hk hC) else 1
  have hdpos (k : ℕ) : 0 < d k := by
    by_cases hk : 2 ≤ k
    · simpa only [d,dif_pos hk] using
        (Classical.choose_spec (exists_affine_logarithmic_derivative_band_bound k C hk hC)).1
    · simp only [d,dif_neg hk]
      norm_num
  let D := 4*Real.pi*C+∑ k ∈ range (K+1), d k
  have hsum : 0 ≤ ∑ k ∈ range (K+1), d k := sum_nonneg (fun k _ => (hdpos k).le)
  have hCp : 0 < C := by linarith
  have hDpos : 0 < D := by dsimp [D]; positivity
  have hfirst : 4*Real.pi*C ≤ D := by dsimp [D]; linarith
  have hdD (k : ℕ) (hk : k ≤ K) : d k ≤ D := by
    have hh := single_le_sum (fun j (_ : j ∈ range (K+1)) => (hdpos j).le)
      (show k ∈ range (K+1) by simpa using Nat.lt_succ_of_le hk)
    dsimp [D]
    have hp : 0 < 4*Real.pi*C := by positivity
    linarith
  refine ⟨D,hDpos,?_⟩
  intro N ε q c u a b hN hε hεhalf hKN hpow hq hu huK ha hb
  have hNp : 0 < N := by linarith
  have huabs : 0 < |u| := abs_pos.mpr hu
  have hDN : 0 ≤ D*N := by positivity
  by_cases hlow : |u| ≤ Real.pi*N
  · have hlo : q*N ≤ q*(a : ℝ)+c := by
      have hh := mul_le_mul_of_nonneg_left ha hq.le
      field_simp at hh
      nlinarith
    have hhi : q*((b : ℝ)+1)+c ≤ C*q*N := by
      have hh := mul_le_mul_of_nonneg_left hb hq.le
      field_simp at hh
      nlinarith
    have hh := affine_logarithmic_first_bound a b q c N C u hq hNp hC hlo hhi hu hlow
    calc
      _ ≤ 4*Real.pi*C*N/|u| := hh
      _ ≤ D*N/|u| := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hfirst hNp.le) huabs.le
      _ = D*N*(1/|u|) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hDN
  · have hNu : N ≤ |u| := by
      have hp : N ≤ Real.pi*N := by nlinarith [Real.pi_gt_three]
      exact hp.trans (le_of_lt (lt_of_not_ge hlow))
    obtain ⟨k,hk,hkK,hulo,huhi⟩ := exists_derivative_order_power_band K N |u| ε hN hε hεhalf hNu huK
    have hkspec := (Classical.choose_spec (exists_affine_logarithmic_derivative_band_bound k C hk hC)).2
    have hdk : d k = Classical.choose (exists_affine_logarithmic_derivative_band_bound k C hk hC) := by
      simp only [d,dif_pos hk]
    rw [← hdk] at hkspec
    have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have hkKR : (k : ℝ) ≤ K := by exact_mod_cast hkK
    have hkN : (k : ℝ)^2 ≤ N := by nlinarith
    have hθ : ε/(2*(K : ℝ)) ≤ ε/(2*(k : ℝ)) :=
      div_le_div_of_nonneg_left hε.le (by positivity) (by linarith)
    have hpowk : 2 ≤ N^(ε/(2*(k : ℝ))) :=
      hpow.trans (Real.rpow_le_rpow_of_exponent_le hN.le hθ)
    have hh := hkspec N ε q c u a b hN.le hε.le (by linarith) hkN hpowk hq hulo huhi ha hb
    have hexp := derivative_decay_exponent_antitone hε.le hk hkK
    have hpowers : N^(-(ε/((k : ℝ)*(2:ℝ)^(k-1)))) ≤
        N^(-(ε/((K : ℝ)*(2:ℝ)^(K-1)))) :=
      Real.rpow_le_rpow_of_exponent_le hN.le (neg_le_neg hexp)
    calc
      _ ≤ d k*N*N^(-(ε/((k : ℝ)*(2:ℝ)^(k-1)))) := hh
      _ ≤ D*N*N^(-(ε/((K : ℝ)*(2:ℝ)^(K-1)))) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (hdD k hkK) hNp.le) hpowers (by positivity) hDN
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) hDN
end Bounty
end
section
open Finset Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_finite_pair_five_dyad_data {c E : ℝ} (hc : 0 ≤ c) :
    ∀ᶠ L : ℝ in atTop, ∀ (A B : Finset ℕ) (α β : ℕ → ℂ) (UA UB A0 B0 : ℝ),
      0 < UA → 0 < UB → 0 ≤ A0 → 0 ≤ B0 → A0*B0 ≤ L^E →
      (∀ n ∈ A, ‖α n‖ ≤ A0) → (∀ n ∈ B, ‖β n‖ ≤ B0) →
      (∀ n ∈ A, UA ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2*UA) →
      (∀ n ∈ B, UB ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2*UB) →
      1 ≤ UA*UB/2 → Real.log (8*(UA*UB)) ≤ c*L →
      ∃ (lo hi : Fin 5 → ℕ) (w : Fin 5 → ℕ → ℂ) (U : Fin 5 → ℝ),
        (∀ j, UA*UB/2 ≤ U j ∧ 1 ≤ U j ∧ Real.log (U j) ≤ c*L ∧
          U j ≤ (lo j : ℝ) ∧ (hi j : ℝ) ≤ 2*U j ∧
          (∑ n ∈ Icc (lo j) (hi j), ‖w j n‖^2) ≤ L^(2*E+16)/U j) ∧
        ∀ t : ℝ, (∑ a ∈ A, α a*harmonicMellinWeight t a)*
          (∑ b ∈ B, β b*harmonicMellinWeight t b) =
          ∑ j : Fin 5, ∑ n ∈ Icc (lo j) (hi j),
            w j n*Complex.exp (((Real.log (n : ℝ)*t : ℝ) : ℂ)*Complex.I) := by
  classical
  filter_upwards [eventually_pair_convolution_reciprocal_power_energy (E := E) hc] with L henergy
  intro A B α β UA UB A0 B0 hUA hUB hA0 hB0 hprod hα hβ hA hB hV hlog
  let V := UA*UB
  let α' := fun n => if n ∈ A then α n else 0
  let β' := fun n => if n ∈ B then β n else 0
  have hα' : ∀ n, ‖α' n‖ ≤ A0 := by
    intro n
    dsimp [α']
    split_ifs with hn
    · exact hα n hn
    · simpa only [norm_zero] using hA0
  have hβ' : ∀ n, ‖β' n‖ ≤ B0 := by
    intro n
    dsimp [β']
    split_ifs with hn
    · exact hβ n hn
    · simpa only [norm_zero] using hB0
  refine ⟨(fun j => ⌊(2 : ℝ)^j.val*(V/2)⌋₊+1),
    (fun j => ⌊(2 : ℝ)^(j.val+1)*(V/2)⌋₊),
    (fun _ n => if n ∈ Icc 1 ⌊16*V⌋₊ then
      (∑ d ∈ n.divisors, α' d*β' (n/d))/(n : ℂ) else 0),
    (fun j => (2 : ℝ)^j.val*(V/2)),?_,?_⟩
  · intro j
    have hg := five_dyad_full_geometry hV hlog j
    refine ⟨hg.1,hg.2.1,hg.2.2.1,hg.2.2.2.1,hg.2.2.2.2,?_⟩
    refine (finite_masked_energy_le _ _ _).trans ?_
    apply henergy α' β' A0 B0 _ hA0 hB0 hg.2.1 hg.2.2.1 hprod hα' hβ'
    intro n hn
    obtain ⟨hnlo,hnhi⟩ := mem_Icc.mp hn
    exact ⟨hg.2.2.2.1.trans (Nat.cast_le.mpr hnlo),
      (Nat.cast_le.mpr hnhi).trans hg.2.2.2.2⟩
  · intro t
    exact (by
      classical
      dsimp only
      have hApos : ∀ a ∈ A, 0 < a := fun a ha => Nat.cast_pos.mp (hUA.trans_le (hA a ha).1)
      have hBpos : ∀ b ∈ B, 0 < b := fun b hb => Nat.cast_pos.mp (hUB.trans_le (hB b hb).1)
      have hprod : ∀ a ∈ A, ∀ b ∈ B, UA*UB ≤ (a*b : ℕ) ∧ (a*b : ℕ) ≤ 16*(UA*UB) := by
        intro a ha b hb
        simpa only [one_mul,Nat.one_mul] using four_dyadic_factor_product_bounds
          (UD := 1) (UA := 1) (UB := UA) (UC := UB) (d := 1) (a := 1) (b := a) (c := b)
          (by norm_num) (by norm_num) hUA hUB (by norm_num) (by norm_num) (hA a ha) (hB b hb)
      have hs : ∀ a ∈ A, ∀ b ∈ B, a*b ∈ Icc 1 ⌊16*(UA*UB)⌋₊ := by
        intro a ha b hb
        exact mem_Icc.mpr ⟨Nat.mul_pos (hApos a ha) (hBpos b hb),Nat.le_floor (hprod a ha b hb).2⟩
      have hsize : ∀ a ∈ A, ∀ b ∈ B,
          UA*UB/2 < (a*b : ℕ) ∧ (a*b : ℕ) ≤ (2 : ℝ)^5*(UA*UB/2) := by
        intro a ha b hb
        have hp := hprod a ha b hb
        have hV : 0 < UA*UB := mul_pos hUA hUB
        constructor
        · linarith
        · norm_num at hp ⊢
          linarith
      have hr := divisor_pair_dyadic_representation (Icc 1 ⌊16*(UA*UB)⌋₊) A B
        (fun n => if n ∈ A then α n else 0) (fun n => if n ∈ B then β n else 0)
        hApos hBpos (by intro n hn; exact if_neg hn) (by intro n hn; exact if_neg hn)
        hs (UA*UB/2) (by positivity) 5 hsize t
      simpa only [finite_support_weighted_sum] using hr
    )
end Bounty
end
section
open Finset Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_finite_triple_five_dyad_data {c E : ℝ} (hc : 0 ≤ c) :
    ∀ᶠ L : ℝ in atTop, ∀ (A B C : Finset ℕ) (α β γ : ℕ → ℂ) (UA UB UC A0 B0 C0 : ℝ),
      0 < UA → 0 < UB → 0 < UC → 0 ≤ A0 → 0 ≤ B0 → 0 ≤ C0 → A0*B0*C0 ≤ L^E →
      (∀ n ∈ A, ‖α n‖ ≤ A0) → (∀ n ∈ B, ‖β n‖ ≤ B0) → (∀ n ∈ C, ‖γ n‖ ≤ C0) →
      (∀ n ∈ A, UA ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2*UA) →
      (∀ n ∈ B, UB ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2*UB) →
      (∀ n ∈ C, UC ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2*UC) →
      1 ≤ UA*UB*UC/2 → Real.log (8*(UA*UB*UC)) ≤ c*L →
      ∃ (lo hi : Fin 5 → ℕ) (w : Fin 5 → ℕ → ℂ) (U : Fin 5 → ℝ),
        (∀ j, UA*UB*UC/2 ≤ U j ∧ 1 ≤ U j ∧ Real.log (U j) ≤ c*L ∧
          U j ≤ (lo j : ℝ) ∧ (hi j : ℝ) ≤ 2*U j ∧
          (∑ n ∈ Icc (lo j) (hi j), ‖w j n‖^2) ≤ L^(2*E+16)/U j) ∧
        ∀ t : ℝ, (∑ a ∈ A, α a*harmonicMellinWeight t a)*
          (∑ b ∈ B, β b*harmonicMellinWeight t b)*(∑ d ∈ C, γ d*harmonicMellinWeight t d) =
          ∑ j : Fin 5, ∑ n ∈ Icc (lo j) (hi j),
            w j n*Complex.exp (((Real.log (n : ℝ)*t : ℝ) : ℂ)*Complex.I) := by
  classical
  filter_upwards [eventually_triple_convolution_reciprocal_power_energy (E := E) hc] with L henergy
  intro A B C α β γ UA UB UC A0 B0 C0 hUA hUB hUC hA0 hB0 hC0 hprod hα hβ hγ hA hB hC hV hlog
  let V := UA*UB*UC
  let α' := fun n => if n ∈ A then α n else 0
  let β' := fun n => if n ∈ B then β n else 0
  let γ' := fun n => if n ∈ C then γ n else 0
  have hα' : ∀ n, ‖α' n‖ ≤ A0 := by
    intro n
    dsimp [α']
    split_ifs with hn
    · exact hα n hn
    · simpa only [norm_zero] using hA0
  have hβ' : ∀ n, ‖β' n‖ ≤ B0 := by
    intro n
    dsimp [β']
    split_ifs with hn
    · exact hβ n hn
    · simpa only [norm_zero] using hB0
  have hγ' : ∀ n, ‖γ' n‖ ≤ C0 := by
    intro n
    dsimp [γ']
    split_ifs with hn
    · exact hγ n hn
    · simpa only [norm_zero] using hC0
  refine ⟨(fun j => ⌊(2 : ℝ)^j.val*(V/2)⌋₊+1),
    (fun j => ⌊(2 : ℝ)^(j.val+1)*(V/2)⌋₊),
    (fun _ n => if n ∈ Icc 1 ⌊16*V⌋₊ then endpointTripleConvolution α' β' γ' n/(n : ℂ) else 0),
    (fun j => (2 : ℝ)^j.val*(V/2)),?_,?_⟩
  · intro j
    have hg := five_dyad_full_geometry hV hlog j
    refine ⟨hg.1,hg.2.1,hg.2.2.1,hg.2.2.2.1,hg.2.2.2.2,?_⟩
    refine (finite_masked_energy_le _ _ _).trans ?_
    apply henergy α' β' γ' A0 B0 C0 _ hA0 hB0 hC0 hg.2.1 hg.2.2.1 hprod hα' hβ' hγ'
    intro n hn
    obtain ⟨hnlo,hnhi⟩ := mem_Icc.mp hn
    exact ⟨hg.2.2.2.1.trans (Nat.cast_le.mpr hnlo),
      (Nat.cast_le.mpr hnhi).trans hg.2.2.2.2⟩
  · intro t
    exact (by
      classical
      dsimp only
      have hApos : ∀ a ∈ A, 0 < a := fun a ha => Nat.cast_pos.mp (hUA.trans_le (hA a ha).1)
      have hBpos : ∀ b ∈ B, 0 < b := fun b hb => Nat.cast_pos.mp (hUB.trans_le (hB b hb).1)
      have hCpos : ∀ c ∈ C, 0 < c := fun c hc => Nat.cast_pos.mp (hUC.trans_le (hC c hc).1)
      have hprod : ∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ C,
          UA*UB*UC ≤ (a*b*c : ℕ) ∧ (a*b*c : ℕ) ≤ 16*(UA*UB*UC) := by
        intro a ha b hb c hc
        simpa only [one_mul,Nat.one_mul] using four_dyadic_factor_product_bounds
          (UD := 1) (UA := UA) (UB := UB) (UC := UC) (d := 1) (a := a) (b := b) (c := c)
          (by norm_num) hUA hUB hUC (by norm_num) (hA a ha) (hB b hb) (hC c hc)
      have hs : ∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ C, a*b*c ∈ Icc 1 ⌊16*(UA*UB*UC)⌋₊ := by
        intro a ha b hb c hc
        exact mem_Icc.mpr ⟨Nat.mul_pos (Nat.mul_pos (hApos a ha) (hBpos b hb)) (hCpos c hc),
          Nat.le_floor (hprod a ha b hb c hc).2⟩
      have hsize : ∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ C,
          UA*UB*UC/2 < (a*b*c : ℕ) ∧ (a*b*c : ℕ) ≤ (2 : ℝ)^5*(UA*UB*UC/2) := by
        intro a ha b hb c hc
        have hp := hprod a ha b hb c hc
        have hV : 0 < UA*UB*UC := by positivity
        constructor
        · linarith
        · norm_num at hp ⊢
          linarith
      have hr := endpoint_triple_dyadic_representation (Icc 1 ⌊16*(UA*UB*UC)⌋₊) A B C
        (fun n => if n ∈ A then α n else 0) (fun n => if n ∈ B then β n else 0)
        (fun n => if n ∈ C then γ n else 0) hApos hBpos hCpos
        (by intro n hn; exact if_neg hn) (by intro n hn; exact if_neg hn) (by intro n hn; exact if_neg hn)
        hs (UA*UB*UC/2) (by positivity) 5 hsize t
      simpa only [finite_support_weighted_sum] using hr
    )
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section
variable
  {G : Type*}
  [sharedInstance1 : Fintype G]
  {P : G → Finset ℕ}
  {J ell : ℕ}
  (C : G → Finset (Fin J))
  (hprime : ∀ g p, p ∈ P g → p.Prime)
  (u v : GroupMarkedLists P (fun g => ell + (C g).card))
  (aux : PhysicalAuxLabels P C)
  {w z : ℕ}
  (hw : 0 < w)
  (hz : 0 < z)
  (hu : ∀ g i, (u g i).val ∣ w)
  (hv : ∀ g i, (v g i).val ∣ z)
include G sharedInstance1 P J ell C hprime u v aux w z hw hz hu hv
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_shared_good_implies_cut_good
    (s : PhysicalAuxLabels P (fun g => univ \ C g))
    (hs : physicalSharedDrawGood C (fun g => physicalSharedForbidden C aux g w z) s) :
    physicalRawCutGood C u v s := by
  refine ⟨fun g => (hs g).2, fun g => ⟨?_, ?_⟩⟩
  · apply Set.disjoint_left.mpr
    rintro p ⟨j, rfl⟩ ⟨i, hi⟩
    apply (hs g).1 j
    apply (physical_mem_shared_forbidden_iff C aux g (hprime g) hw hz (s g j)).mpr
    left
    rw [← hi]
    exact hu g i
  · apply Set.disjoint_left.mpr
    rintro p ⟨j, rfl⟩ ⟨i, hi⟩
    apply (hs g).1 j
    apply (physical_mem_shared_forbidden_iff C aux g (hprime g) hw hz (s g j)).mpr
    right
    left
    rw [← hi]
    exact hv g i
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_shared_good_iff_cut_avoiding
    (s : PhysicalAuxLabels P (fun g => univ \ C g)) :
    physicalSharedDrawGood C (fun g => physicalSharedForbidden C aux g w z) s ↔
      physicalRawCutGood C u v s ∧
        ∀ g j, s g j ∉ physicalSharedForbidden C aux g w z := by
  constructor
  · intro hs
    exact ⟨physical_shared_good_implies_cut_good C hprime u v aux hw hz hu hv s hs,
      fun g => (hs g).1⟩
  · rintro ⟨hcut, havoid⟩ g
    exact ⟨havoid g, hcut.1 g⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_cut_avoiding_mean_eq_shared_good_mean
    (F : PhysicalAuxLabels P (fun g => univ \ C g) → ℂ) :
    (∑ s : PhysicalAuxLabels P (fun g => univ \ C g),
      if physicalRawCutGood C u v s then
        if ∀ g j, s g j ∉ physicalSharedForbidden C aux g w z then F s else 0
      else 0) =
      ∑ s : PhysicalAuxLabels P (fun g => univ \ C g),
        if physicalSharedDrawGood C (fun g => physicalSharedForbidden C aux g w z) s
          then F s else 0 := by
  apply sum_congr rfl
  intro s _
  rw [physical_shared_good_iff_cut_avoiding C hprime u v aux hw hz hu hv s]
  by_cases hc : physicalRawCutGood C u v s
  · simp only [hc, true_and, if_true]
  · simp only [hc, false_and, if_false]
end
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_bad_shared_mean_norm_le {G : Type*} [Fintype G]
    {P : G → Finset ℕ} {J : ℕ} (V : G → ℝ) (C : G → Finset (Fin J))
    (hV : ∀ g, 0 < V g) (hMass : ∀ g, ∑ p ∈ P g, 1 / (p : ℝ) = V g)
    (aux : PhysicalAuxLabels P C) {w z : ℕ} (hw : 0 < w) (hz : 0 < z)
    {Pmin : ℝ} (hPmin : 0 < Pmin) (hp : ∀ g (p : P g), Pmin ≤ (p.val : ℝ))
    (A : PhysicalAuxLabels P (fun g => univ \ C g) → Prop) [DecidablePred A]
    (hbad : ∀ s, A s → ¬physicalSharedDrawGood C (fun g => physicalSharedForbidden C aux g w z) s)
    (F : PhysicalAuxLabels P (fun g => univ \ C g) → ℂ)
    {B : ℝ} (hB : 0 ≤ B) (hF : ∀ s, A s → ‖F s‖ ≤ B) :
    ‖∑ s : PhysicalAuxLabels P (fun g => univ \ C g),
      if A s then (physicalAuxMass V (fun g => univ \ C g) s : ℂ) * F s else 0‖ ≤
      (∑ g, (J - (C g).card : ℕ) *
        (Real.log w / Real.log 2 + Real.log z / Real.log 2 + J) / (V g * Pmin)) * B := by
  calc
    _ ≤ ∑ s : PhysicalAuxLabels P (fun g => univ \ C g),
        ‖if A s then (physicalAuxMass V (fun g => univ \ C g) s : ℂ) * F s else 0‖ :=
      norm_sum_le _ _
    _ ≤ (∑ s : PhysicalAuxLabels P (fun g => univ \ C g),
        physicalAuxMass V (fun g => univ \ C g) s *
          (if ¬physicalSharedDrawGood C (fun g => physicalSharedForbidden C aux g w z) s
            then 1 else 0)) * B := by
      rw [sum_mul]
      apply sum_le_sum
      intro s _
      have hm := physical_aux_mass_nonneg V (fun g => univ \ C g) (fun g => (hV g).le) s
      by_cases hs : A s
      · rw [if_pos hs, if_pos (hbad s hs), mul_one, norm_mul,
          Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hm]
        exact mul_le_mul_of_nonneg_left (hF s hs) hm
      · rw [if_neg hs, norm_zero]
        exact mul_nonneg (mul_nonneg hm (by split_ifs <;> norm_num)) hB
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (physical_shared_draw_endpoint_bad_mass V C hV hMass aux hw hz hPmin hp) hB
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_bad_cut_mean_norm_le {G : Type*} [Fintype G]
    {P : G → Finset ℕ} {J ell : ℕ} (V : G → ℝ) (C : G → Finset (Fin J))
    (hV : ∀ g, 0 < V g) (hMass : ∀ g, ∑ p ∈ P g, 1 / (p : ℝ) = V g)
    (u v : GroupMarkedLists P (fun g => ell + (C g).card))
    (aux : PhysicalAuxLabels P C) {w z : ℕ} (hw : 0 < w) (hz : 0 < z)
    {Pmin : ℝ} (hPmin : 0 < Pmin) (hp : ∀ g (p : P g), Pmin ≤ (p.val : ℝ))
    (F : PhysicalAuxLabels P (fun g => univ \ C g) → ℂ)
    {B : ℝ} (hB : 0 ≤ B)
    (hF : ∀ s, physicalRawCutGood C u v s → ‖F s‖ ≤ B) :
    ‖∑ s : PhysicalAuxLabels P (fun g => univ \ C g),
      if physicalRawCutGood C u v s ∧
        ¬(∀ g j, s g j ∉ physicalSharedForbidden C aux g w z)
      then (physicalAuxMass V (fun g => univ \ C g) s : ℂ) * F s else 0‖ ≤
      (∑ g, (J - (C g).card : ℕ) *
        (Real.log w / Real.log 2 + Real.log z / Real.log 2 + J) / (V g * Pmin)) * B := by
  apply physical_bad_shared_mean_norm_le V C hV hMass aux hw hz hPmin hp
    (fun s => physicalRawCutGood C u v s ∧
      ¬(∀ g j, s g j ∉ physicalSharedForbidden C aux g w z)) _ F hB
  · intro s hs
    exact hF s hs.1
  · intro s hs hg
    exact hs.2 (fun g => (hg g).1)
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem selected_harmonic_peel_replacement
    {G : Type*} [Fintype G] [DecidableEq G]
    (P : G → Finset ℕ) {q v : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (hv : 0 < v)
    (V : G → ℝ) (t : G → ℕ) (T : ℕ)
    (hV : ∀ g, v ≤ V g) (ht : ∀ g, t g ≤ T)
    (hprime : ∀ g, ∀ p ∈ P g, p.Prime)
    (hdis : Pairwise (fun g h => Disjoint (P g) (P h)))
    (g : G) (k : ℕ) (htg : t g = k + 1) (big : Finset G) (hsmall : g ∉ big)
    (b₀ b₁ : GroupMarkedLists (fun h : big => P h.val) (fun h : big => t h.val) → ℂ)
    {H : ℝ} (hH : 0 ≤ H) (hb₀ : ∀ l, ‖b₀ l‖ ≤ H) (hb₁ : ∀ l, ‖b₁ l‖ ≤ H)
    (Q : Finset ℕ) (hQ : ∀ g, P g ⊆ Q) (α₀ β₀ γ₀ α₁ β₁ γ₁ : ℕ → ℂ)
    (hα₀free : ∀ d, ¬ Disjoint d.primeFactors Q → α₀ d = 0)
    (hβ₀free : ∀ d, ¬ Disjoint d.primeFactors Q → β₀ d = 0)
    (hα₁free : ∀ d, ¬ Disjoint d.primeFactors Q → α₁ d = 0)
    (hβ₁free : ∀ d, ¬ Disjoint d.primeFactors Q → β₁ d = 0)
    {A B C : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hα₀ : ∀ m, ‖α₀ m‖ ≤ A) (hβ₀ : ∀ p, ‖β₀ p‖ ≤ B) (hγ₀ : ∀ r, ‖γ₀ r‖ ≤ C)
    (hα₁ : ∀ m, ‖α₁ m‖ ≤ A) (hβ₁ : ∀ p, ‖β₁ p‖ ≤ B) (hγ₁ : ∀ r, ‖γ₁ r‖ ≤ C)
    (S : Finset ℤ) (δ : ℤ) (N : ℕ) (θ : ℤ → ℂ)
    {Y K : ℝ} (hY : 0 < Y) (hK : 0 ≤ K)
    (hS : ∀ n ∈ S, 0 < n ∧ n ≤ (N : ℤ))
    (hshift : ∀ n ∈ S, 0 < n+δ ∧ n+δ ≤ (N : ℤ))
    (hYlow : ∀ n ∈ S, Y ≤ (n : ℝ)) (hθ : ∀ n ∈ S, ‖θ n‖ ≤ K) :
    let E := ((markedDivisorBound q v T) ^ Fintype.card G * H) ^ 2 *
      ((A * B * C) ^ 2 * (N : ℝ) * (1 + Real.log N) ^ 15)
    let D := H ^ 2 *
      (((markedDivisorBound q v T) ^ Fintype.card G * (1 + 2 * Real.log N / v)) ^ 2 *
        (((A * B * C) ^ 2 * (N : ℝ) * (1 + Real.log N) ^ 15) *
          ∑ p ∈ P g, 1 / (p : ℝ) ^ 2))
    ‖(∑ n ∈ S, (θ n / (n : ℂ)) *
        (starRingEnd ℂ) (selectedMarkedEndpoint P q V t big b₀ Q α₀ β₀ γ₀ n.natAbs) *
        selectedMarkedEndpoint P q V t big b₁ Q α₁ β₁ γ₁ (n+δ).natAbs) -
      (∑ n ∈ S, (θ n / (n : ℂ)) *
        (starRingEnd ℂ) (selectedPeeledEndpoint P q V t g k big b₀ Q α₀ β₀ γ₀ n.natAbs) *
        selectedPeeledEndpoint P q V t g k big b₁ Q α₁ β₁ γ₁ (n+δ).natAbs)‖ ≤
      (K/Y) * (Real.sqrt D * Real.sqrt E + Real.sqrt (2*(E+D)) * Real.sqrt D) := by
  dsimp only
  apply finite_harmonic_replacement_energy_bound S θ _ _ _ _ hY hK hYlow hθ
  · simpa only [add_zero] using selected_shifted_endpoint_energy P hq0 hq1 hv V t T hV ht
      big b₀ hH hb₀ Q α₀ β₀ γ₀ hA hB hC hα₀ hβ₀ hγ₀ S 0 N
        (by simpa only [add_zero] using hS)
  · exact selected_shifted_endpoint_energy P hq0 hq1 hv V t T hV ht
      big b₁ hH hb₁ Q α₁ β₁ γ₁ hA hB hC hα₁ hβ₁ hγ₁ S δ N hshift
  · simpa only [add_zero] using selected_shifted_peel_error_energy P hq0 hq1 hv V t T hV ht
      hprime hdis g k htg big hsmall b₀ hH hb₀ Q hQ α₀ β₀ γ₀ hα₀free hβ₀free
      hA hB hC hα₀ hβ₀ hγ₀ S 0 N (by simpa only [add_zero] using hS)
  · exact selected_shifted_peel_error_energy P hq0 hq1 hv V t T hV ht
      hprime hdis g k htg big hsmall b₁ hH hb₁ Q hQ α₁ β₁ γ₁ hα₁free hβ₁free
      hA hB hC hα₁ hβ₁ hγ₁ S δ N hshift
end Bounty
end
section
open Finset MeasureTheory
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_wide_local_fourier_mellin_energy_constants {j : ℕ} (hj : 2 ≤ j) :
    ∃ Cj Cerr : ℝ, 0 < Cj ∧ 0 < Cerr ∧
      ∀ (S : Finset ℕ) (a : ℕ → ℂ) (Y H : ℝ),
      0 < Y → 1 ≤ H → H ≤ Y/64 →
      (∀ n ∈ S, Y/8 ≤ (n:ℝ) ∧ (n:ℝ) ≤ 64*Y) →
      (∫ β in {β : ℝ | |β| ≤ 1/H}, ‖localAdditivePolynomial S a β‖^2) ≤
        (Cj/Y) * (∫ t : ℝ, (1+|(H/Y)*t|)^(-(j:ℝ))*‖localMellinPolynomial S a t‖^2) +
          Cerr * (H/Y)^2 * (∑ n ∈ S, ‖a n‖^2) := by
  obtain ⟨Cj,Cerr,hCj,hCerr,hinterval⟩ := exists_local_additive_mellin_interval_constants hj
  refine ⟨72*Cj*(32:ℝ)^j,576*Cerr,by positivity,by positivity,?_⟩
  intro S a Y H hY hH hsmall hS
  have hHp : 0 < H := lt_of_lt_of_le zero_lt_one hH
  have hSpos : ∀ n ∈ S, 0 < n := by
    intro n hn
    have hp : 0 < (n:ℝ) := (by positivity : 0 < Y/8).trans_le (hS n hn).1
    exact_mod_cast hp
  let I : ℝ := ∫ t : ℝ, (1+|(H/Y)*t|)^(-(j:ℝ))*‖localMellinPolynomial S a t‖^2
  let E : ℝ := ∑ n ∈ S, ‖a n‖^2
  have hI : 0 ≤ I := integral_nonneg (fun t => by positivity)
  have hE : 0 ≤ E := sum_nonneg (fun n _ => sq_nonneg _)
  have hlocal (i : ℕ) (hi : i ∈ range 9) :
      (4/H^2) * (∫ v in Set.Icc (((Y/8)*(2:ℝ)^i)/2) (3*((Y/8)*(2:ℝ)^i)),
        ‖localAdditiveConvolution S a H v‖^2) ≤
        (8*Cj*(32:ℝ)^j/Y)*I + 64*Cerr*(H/Y)^2*E := by
    let Z : ℝ := (Y/8)*(2:ℝ)^i
    have hZ : 0 < Z := by dsimp [Z]; positivity
    obtain ⟨hZlo,hZhi⟩ := wide_mellin_scale_bounds hY hi
    have hHZ : H ≤ Z/8 := by dsimp [Z]; linarith
    have hbound := hinterval S a hSpos Z H hZ hH hHZ
    have hscale := local_mellin_energy_scale_le hj S a hY hZ hHp hZhi
    have hIz : 0 ≤ ∫ t : ℝ, (1+|(H/Z)*t|)^(-(j:ℝ))*‖localMellinPolynomial S a t‖^2 :=
      integral_nonneg (fun t => by positivity)
    have hdiv : Cj/Z ≤ 8*Cj/Y := by
      apply (div_le_div_iff₀ hZ hY).mpr
      dsimp [Z]
      nlinarith [mul_le_mul_of_nonneg_left hZlo hCj.le]
    have hm : (Cj/Z) * (∫ t : ℝ, (1+|(H/Z)*t|)^(-(j:ℝ))*‖localMellinPolynomial S a t‖^2) ≤
        (8*Cj*(32:ℝ)^j/Y)*I := by
      calc
        _ ≤ (8*Cj/Y)*((32:ℝ)^j*I) :=
          mul_le_mul hdiv hscale hIz (by positivity)
        _ = _ := by ring
    have hratio : H/Z ≤ 8*(H/Y) := by
      calc
        _ ≤ H/(Y/8) := div_le_div_of_nonneg_left hHp.le (by positivity) hZlo
        _ = _ := by ring
    have he : Cerr*(H/Z)^2*E ≤ 64*Cerr*(H/Y)^2*E := by
      have hs := pow_le_pow_left₀ (by positivity : 0 ≤ H/Z) hratio 2
      have he' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs hCerr.le) hE
      calc
        _ ≤ Cerr*(8*(H/Y))^2*E := he'
        _ = _ := by ring
    exact hbound.trans (add_le_add hm he)
  have hcont := (local_additive_convolution_contDiff S a H).continuous
  have hcover := finite_cover_integral_le volume (range 9) (Set.Icc (Y/16) (65*Y))
    (fun i => Set.Icc (((Y/8)*(2:ℝ)^i)/2) (3*((Y/8)*(2:ℝ)^i)))
    (fun v => ‖localAdditiveConvolution S a H v‖^2) measurableSet_Icc
    (fun _ _ => measurableSet_Icc) (fun _ => sq_nonneg _)
    (hcont.norm.pow 2).integrableOn_Icc
    (fun _ _ => (hcont.norm.pow 2).integrableOn_Icc)
    (fun v hv => wide_mellin_interval_cover hY hv)
  have heq : (∫ v : ℝ, ‖localAdditiveConvolution S a H v‖^2) =
      ∫ v in Set.Icc (Y/16) (65*Y), ‖localAdditiveConvolution S a H v‖^2 := by
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro v hv
    rw [local_additive_convolution_wide_support S a hY hHp hsmall hS hv,
      norm_zero, zero_pow (by decide)]
  apply (local_fourier_energy_le_convolution S a hHp).trans
  rw [heq]
  calc
    _ ≤ (4/H^2) * (∑ i ∈ range 9,
        ∫ v in Set.Icc (((Y/8)*(2:ℝ)^i)/2) (3*((Y/8)*(2:ℝ)^i)),
          ‖localAdditiveConvolution S a H v‖^2) :=
      mul_le_mul_of_nonneg_left hcover (by positivity)
    _ = ∑ i ∈ range 9, (4/H^2) *
        (∫ v in Set.Icc (((Y/8)*(2:ℝ)^i)/2) (3*((Y/8)*(2:ℝ)^i)),
          ‖localAdditiveConvolution S a H v‖^2) := mul_sum _ _ _
    _ ≤ ∑ _i ∈ range 9, ((8*Cj*(32:ℝ)^j/Y)*I + 64*Cerr*(H/Y)^2*E) :=
      sum_le_sum hlocal
    _ = _ := by
      simp only [sum_const,card_range,nsmul_eq_mul]
      dsimp only [I,E]
      ring
end Bounty
end
section
open Finset MeasureTheory
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_fourier_modulated_energy (S : Finset ℤ) (f : ℤ → ℂ)
    (hS : ∀ n ∈ S, 0 ≤ n) (c : ℝ) :
    (∑ n ∈ S.image Int.natAbs,
      ‖f n * fourier (n : ℤ) (c : AddCircle (1 : ℝ))‖^2) =
      ∑ n ∈ S, ‖f n‖^2 := by
  rw [sum_image]
  · apply sum_congr rfl
    intro n hn
    rw [Int.natAbs_of_nonneg (hS n hn), norm_mul, fourier_apply, Circle.norm_coe, mul_one]
  · intro a ha b hb hab
    have he := congrArg (fun n : ℕ => (n : ℤ)) hab
    simpa only [Int.natAbs_of_nonneg (hS a ha), Int.natAbs_of_nonneg (hS b hb)] using he
end Bounty
end
section
open Finset MeasureTheory
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def retainedFourDyadicBox (S : Finset ℕ) (N i j k l : ℕ) : Prop :=
  ∃ d ∈ dyadicNatBucket (Icc 1 N) i, ∃ a ∈ dyadicNatBucket (Icc 1 N) j,
    ∃ b ∈ dyadicNatBucket (Icc 1 N) k, ∃ c ∈ dyadicNatBucket (Icc 1 N) l,
      d*a*b*c ∈ S
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def fourDyadicBoxSum (N : ℕ) (δ α β γ F : ℕ → ℂ)
    (i j k l : ℕ) : ℂ :=
  ∑ d ∈ dyadicNatBucket (Icc 1 N) i, ∑ a ∈ dyadicNatBucket (Icc 1 N) j,
    ∑ b ∈ dyadicNatBucket (Icc 1 N) k, ∑ c ∈ dyadicNatBucket (Icc 1 N) l,
      δ d*α a*β b*γ c*F (d*a*b*c)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem endpoint_four_dyadic_energy {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (S : Finset ℕ) (N : ℕ) (hS : ∀ n ∈ S, n ≤ N)
    (δ α β γ : ℕ → ℂ) (F : Ω → ℕ → ℂ) (hF : ∀ s n, n ∉ S → F s n = 0)
    (E : ℝ) (hE0 : 0 ≤ E)
    (hf : ∀ i ∈ dyadicNatIndices (Icc 1 N), ∀ j ∈ dyadicNatIndices (Icc 1 N),
      ∀ k ∈ dyadicNatIndices (Icc 1 N), ∀ l ∈ dyadicNatIndices (Icc 1 N),
      retainedFourDyadicBox S N i j k l →
      Integrable (fun s => ‖fourDyadicBoxSum N δ α β γ (F s) i j k l‖ ^ 2) μ)
    (hE : ∀ i ∈ dyadicNatIndices (Icc 1 N), ∀ j ∈ dyadicNatIndices (Icc 1 N),
      ∀ k ∈ dyadicNatIndices (Icc 1 N), ∀ l ∈ dyadicNatIndices (Icc 1 N),
      retainedFourDyadicBox S N i j k l →
      (∫ s, ‖fourDyadicBoxSum N δ α β γ (F s) i j k l‖ ^ 2 ∂μ) ≤ E) :
    (∫ s, ‖∑ n ∈ S, endpointFourConvolution δ α β γ n * F s n‖ ^ 2 ∂μ)
      ≤ ((dyadicNatIndices (Icc 1 N)).card : ℝ) ^ 8 * E := by
  classical
  let f : ℕ → ℕ → ℕ → ℕ → Ω → ℂ := fun i j k l s =>
    if retainedFourDyadicBox S N i j k l then fourDyadicBoxSum N δ α β γ (F s) i j k l else 0
  have heq (s : Ω) : (∑ n ∈ S, endpointFourConvolution δ α β γ n * F s n) =
      ∑ i ∈ dyadicNatIndices (Icc 1 N), ∑ j ∈ dyadicNatIndices (Icc 1 N),
        ∑ k ∈ dyadicNatIndices (Icc 1 N), ∑ l ∈ dyadicNatIndices (Icc 1 N), f i j k l s := by
    rw [endpoint_four_supported_dyadic_boxes S N hS δ α β γ (F s) (hF s)]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro k _
    apply sum_congr rfl
    intro l _
    by_cases h : retainedFourDyadicBox S N i j k l
    · have h' : ∃ d ∈ dyadicNatBucket (Icc 1 N) i, ∃ a ∈ dyadicNatBucket (Icc 1 N) j,
          ∃ b ∈ dyadicNatBucket (Icc 1 N) k, ∃ c ∈ dyadicNatBucket (Icc 1 N) l,
            d*a*b*c ∈ S := h
      simp only [f, if_pos h, if_pos h', fourDyadicBoxSum]
    · have h' : ¬∃ d ∈ dyadicNatBucket (Icc 1 N) i, ∃ a ∈ dyadicNatBucket (Icc 1 N) j,
          ∃ b ∈ dyadicNatBucket (Icc 1 N) k, ∃ c ∈ dyadicNatBucket (Icc 1 N) l,
            d*a*b*c ∈ S := h
      simp only [f, if_neg h, if_neg h']
  simp_rw [heq]
  apply four_integrated_energy_le_card_eight μ _ f E
  · intro i hi j hj k hk l hl
    by_cases h : retainedFourDyadicBox S N i j k l
    · simpa only [f, if_pos h] using hf i hi j hj k hk l hl h
    · simp only [f, if_neg h, norm_zero, zero_pow (by omega : 2 ≠ 0)]
      exact integrable_zero _ _ _
  · intro i hi j hj k hk l hl
    by_cases h : retainedFourDyadicBox S N i j k l
    · simpa only [f, if_pos h] using hE i hi j hj k hk l hl h
    · simpa only [f, if_neg h, norm_zero, zero_pow (by omega : 2 ≠ 0), integral_zero] using hE0
end Bounty
end
section
namespace Bounty
section Physical
variable {I K : Type*} {N J ell B : ℕ} {P : Fin N → Finset ℕ}
  [∀ g, ∀ p : ↥(P g), NeZero p.val]
  (C : K → Fin N → Finset (Fin J)) (k : K → ℤ)
  (ω : ∀ j, SharedActiveLabels (fun g => ↥(P g))
    (fun g => physicalFullSharedIndices (ell := ell) (C j g)) → PhysicalAuxLabels P (C j) → ℝ)
  (β : (g : Fin N) → ↥(P g) → ℝ) (retention : I → ℝ) (ρ : ℝ) (V : Fin N → ℝ)
end Physical
end Bounty
end
section
open Finset Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_primitive_typeI_relative_bound_of_split
    (c L q C D : ℝ) (r jStar N R : ℕ) (hL : 2 ≤ L)
    (hmass : Real.exp L * L^(-C) ≤ candidateCoefficientWindowMass c L q r jStar)
    (hsmall : candidateSmallPrimitiveTypeIMass c L q r jStar N R ≤
      candidateCoefficientWindowMass c L q r jStar * L^(-(D + 1)))
    (hlarge : candidateLargePrimitiveTypeIMass c L q r jStar N R ≤
      Real.exp L * L^(-(C + D + 1))) :
    candidatePrimitiveTypeIMass c L q r jStar N ≤
      candidateCoefficientWindowMass c L q r jStar * L^(-D) := by
  have hLpos : 0 < L := by linarith
  have hmass0 : 0 ≤ candidateCoefficientWindowMass c L q r jStar :=
    (mul_pos (Real.exp_pos L) (Real.rpow_pos_of_pos hLpos (-C))).le.trans hmass
  have hpow : L^(-C) * L^(-(D + 1)) = L^(-(C + D + 1)) := by
    rw [← Real.rpow_add hLpos]
    congr 1
    ring
  have hpow' : L * L^(-(D + 1)) = L^(-D) := by
    calc
      _ = L^(1 : ℝ) * L^(-(D + 1)) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hLpos]; congr 1; ring
  have hl : candidateLargePrimitiveTypeIMass c L q r jStar N R ≤
      candidateCoefficientWindowMass c L q r jStar * L^(-(D + 1)) := by
    calc
      _ ≤ Real.exp L * L^(-(C + D + 1)) := hlarge
      _ = (Real.exp L * L^(-C)) * L^(-(D + 1)) := by rw [mul_assoc, hpow]
      _ ≤ _ := mul_le_mul_of_nonneg_right hmass (Real.rpow_nonneg hLpos.le _)
  rw [candidate_primitive_typeI_mass_split c L q r jStar N R]
  calc
    _ ≤ candidateCoefficientWindowMass c L q r jStar * L^(-(D + 1)) +
        candidateCoefficientWindowMass c L q r jStar * L^(-(D + 1)) := add_le_add hsmall hl
    _ = candidateCoefficientWindowMass c L q r jStar * (2 * L^(-(D + 1))) := by ring
    _ ≤ candidateCoefficientWindowMass c L q r jStar * (L * L^(-(D + 1))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hL (Real.rpow_nonneg hLpos.le _)) hmass0
    _ = _ := by rw [hpow']
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_candidate_relative_typeI_remainder_bound_of_large
    (hZ : PrimitiveZeroFreeHalfPlane) {c q θ : ℝ} {r : ℕ}
    (hc : 0 < c) (hr : 0 < r) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hcenter : (11/5 : ℝ) * (r : ℝ) * c = 1) (hθ : θ ≤ 1)
    (hlarge : ∀ B : ℝ, ∀ᶠ L : ℝ in atTop, ∀ jStar : ℕ, 0 < jStar →
      ∀ N : ℕ, (N : ℝ) ≤ Real.exp (θ * L) →
        candidateLargePrimitiveTypeIMass c L q r jStar N ⌊Real.exp ((c/512)*L)⌋₊ ≤
          Real.exp L * L^(-B)) (D : ℝ) :
    ∃ J : ℕ, ∀ jStar : ℕ, J < jStar → ∀ᶠ L : ℝ in atTop,
      ∀ N : ℕ, (N : ℝ) ≤ Real.exp (θ * L) →
        (∑ d ∈ oddSquarefreeModuli N,
          |shiftedTotientSieveRemainder (arithmeticProductWindow 1 (Real.exp L))
            (candidateCoefficient c L q r jStar) d|) ≤
          candidateCoefficientWindowMass c L q r jStar *
            (L^(-D) + (16 * primeEulerProductUpperConstant) * L^(-18 : ℝ)) := by
  obtain ⟨C, _, Jmass, hmass⟩ :=
    exists_candidate_coefficient_mass_polynomial_lower hc hr hq0 hq1 hcenter
  obtain ⟨Jsmall, hsmall⟩ :=
    exists_candidate_exponential_conductor_range_power_bound hZ hc hr hq0 hq1 hcenter (D + 1)
  refine ⟨max Jmass Jsmall, ?_⟩
  intro jStar hj
  have hjmass : Jmass < jStar := lt_of_le_of_lt (le_max_left _ _) hj
  have hjsmall : Jsmall < jStar := lt_of_le_of_lt (le_max_right _ _) hj
  have hjpos : 0 < jStar := lt_of_le_of_lt (Nat.zero_le _) hj
  filter_upwards [hmass jStar hjmass, hsmall, hlarge (C + D + 1),
    eventually_candidate_typeI_remainder_le_primitive hc,
    eventually_ge_atTop (2 : ℝ)] with L hm hs hl hrem hL
  intro N hN
  have hL0 : 0 ≤ L := by linarith
  have hN' : (N : ℝ) ≤ Real.exp L := hN.trans
    (Real.exp_le_exp.mpr (by nlinarith only [hθ, hL0]))
  have hR : (⌊Real.exp ((c/512)*L)⌋₊ : ℝ) ≤ Real.exp ((c/512)*L) :=
    Nat.floor_le (Real.exp_pos _).le
  have hprim := candidate_primitive_typeI_relative_bound_of_split c L q C D
    r jStar N ⌊Real.exp ((c/512)*L)⌋₊ hL hm
    (hs jStar hjsmall N _ hN' hR) (hl jStar hjpos N hN)
  calc
    _ ≤ candidatePrimitiveTypeIMass c L q r jStar N +
        candidateCoefficientWindowMass c L q r jStar *
          ((16 * primeEulerProductUpperConstant) * L^(-18 : ℝ)) := hrem q hq0 r jStar N hN'
    _ ≤ candidateCoefficientWindowMass c L q r jStar * L^(-D) +
        candidateCoefficientWindowMass c L q r jStar *
          ((16 * primeEulerProductUpperConstant) * L^(-18 : ℝ)) := add_le_add hprim le_rfl
    _ = _ := (mul_add _ _ _).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_candidate_relative_typeI_remainder_power_bound
    (hZ : PrimitiveZeroFreeHalfPlane) {c q θ : ℝ} {r : ℕ}
    (hc : 0 < c) (hr : 0 < r) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hcenter : (11/5 : ℝ) * (r : ℝ) * c = 1) (hθ : θ < 1/2) (D : ℝ) :
    ∃ J : ℕ, ∀ jStar : ℕ, J < jStar → ∀ᶠ L : ℝ in atTop,
      ∀ N : ℕ, (N : ℝ) ≤ Real.exp (θ * L) →
        (∑ d ∈ oddSquarefreeModuli N,
          |shiftedTotientSieveRemainder (arithmeticProductWindow 1 (Real.exp L))
            (candidateCoefficient c L q r jStar) d|) ≤
          candidateCoefficientWindowMass c L q r jStar *
            (L^(-D) + (16 * primeEulerProductUpperConstant) * L^(-18 : ℝ)) := by
  apply exists_candidate_relative_typeI_remainder_bound_of_large hZ hc hr hq0 hq1 hcenter
    (by linarith : θ ≤ 1) ?_ D
  intro B
  exact eventually_candidate_large_primitive_power_saving hc hr hcenter hq0 hq1 hθ B
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section ResiduePath
variable {N J ell n : ℕ} {P : Fin N → Finset ℕ}
  (C : Fin n → Fin N → Finset (Fin J)) (aux : ∀ j, PhysicalAuxLabels P (C j))
  (k : Fin n → ℤ) (L : Fin (n + 1) → PhysicalMarkLists P J ell)
  (a : Fin (n + 1) → ℤ) (σ τ : Fin n → PhysicalPermutations (Fin N) J ell)
  (hstep : ∀ j : Fin n, a j.succ = a j.castSucc +
    k j * (physicalD (C j) (physicalPermuteLabels (σ j) (L j.castSucc)) (aux j) : ℤ))
  (ζ : ∀ p : PhysicalPrime P, ZMod p.2.val)
  (hmarks : ∀ j : Fin (n + 1), ∀ p ∈ physicalMarkedPrimes (L j),
    ζ p = -(a j : ZMod p.2.val))
  (hlist : ∀ j : Fin n, physicalListAdmissible (C j) (aux j)
    (physicalPermuteLabels (σ j) (L j.castSucc))
    (physicalPermuteLabels (τ j) (L j.succ)))
  (hP : ∀ g p, p ∈ P g → Nat.Prime p)
  (hdis : Pairwise (fun g h => Disjoint (P g) (P h)))
  (hk : ∀ j : Fin n, ∀ g s, ¬ ((L j.castSucc g s).val : ℤ) ∣ k j)
  (β : (g : Fin N) → ↥(P g) → ℝ) (η : Fin N → Fin (n + 1) → ℝ)
  (V : Fin N → ℝ) (ρ : ℝ) (hV : ∀ g, V g ≠ 0) (B : ℕ)
variable
  (ω : ∀ j, SharedActiveLabels (fun g => ↥(P g))
    (fun g => physicalFullSharedIndices (ell := ell) (C j g)) → PhysicalAuxLabels P (C j) → ℝ)
  (retention : Fin (n + 1) → ℝ)
end ResiduePath
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def maskedPairRoughFlag (W : ℝ) (p : ℕ) : Bool := by
  classical
  exact decide ((p : ℝ) ≤ W)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def maskedPairBannedFlag (A : Finset ℕ) (p : ℕ) : Bool := decide (p ∉ A)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def maskedPairBox (a b c d m : ℕ) (W z : ℝ) (A : Finset ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact (pairSieveBaseBox a b c d m).filter (fun v =>
    (∀ p ∈ primeBand 0 W, ¬p ∣ v.1*v.2) ∧
    (∀ p ∈ primeBand 0 z, ¬p ∣ m → p ∉ A → (v.1*v.2) % p ≠ 1 % p))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem masked_pair_box_subset (a b c d m : ℕ) (W z : ℝ)
    (hW : 0 ≤ W) (hWz : W ≤ z) (A : Finset ℕ) :
    maskedPairBox a b c d m W z A ⊆
      pairSieveAvoidance a b c d m (maskedPairPrimes m z)
        (maskedPairRoughFlag W) (maskedPairBannedFlag A) := by
  classical
  have hz := hW.trans hWz
  intro v hv
  obtain ⟨hvbase, hvrough, hvban⟩ := mem_filter.mp hv
  apply mem_filter.mpr
  refine ⟨hvbase, ?_⟩
  intro p hp hbad
  obtain ⟨hprime, hpz, _, hpm⟩ := (mem_masked_pair_primes hz).mp hp
  rcases hbad with ⟨hr, hzero⟩ | ⟨hb, hone⟩
  · have hpW : (p : ℝ) ≤ W := by simpa [maskedPairRoughFlag] using hr
    exact hvrough p ((mem_primeBand_iff le_rfl hW p).mpr
      ⟨hprime, Nat.cast_pos.mpr hprime.pos, hpW⟩) (Nat.dvd_of_mod_eq_zero hzero)
  · have hpA : p ∉ A := by simpa [maskedPairBannedFlag] using hb
    exact hvban p ((mem_primeBand_iff le_rfl hz p).mpr
      ⟨hprime, Nat.cast_pos.mpr hprime.pos, hpz⟩) hpm hpA hone
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_masked_pair_box_upper :
    ∃ K : ℝ, 0 < K ∧ ∀ (L : ℝ) (a b c d m : ℕ) [NeZero m]
      (W z : ℝ) (A : Finset ℕ),
      1 ≤ L → (m : ℝ) ≤ Real.exp L →
      (∀ p ∈ m.primeFactors, L^2 ≤ (p : ℝ)) →
      a ≤ b → c ≤ d → 0 ≤ W → W ≤ z → 1 < z →
      (∀ p ∈ A, 2 ≤ p) →
      ((maskedPairBox a b c d m W z A).card : ℝ) ≤
        K * (((b : ℝ)-a)*((d : ℝ)-c)/(m : ℝ)) *
          (∏ p ∈ primeBand 0 W, (1 - 1/(p : ℝ)))^2 *
          (∏ p ∈ primeBand 0 z, (1 - 1/(p : ℝ))) *
          (∏ p ∈ A, (1 - 1/(p : ℝ))⁻¹) +
        ((m : ℝ)*(z^(10 : ℝ))^3 + (((b : ℝ)-a)+((d : ℝ)-c))*(z^(10 : ℝ))^2) := by
  classical
  obtain ⟨K, hK, hb⟩ := exists_finite_pair_sieve_product_upper
  refine ⟨K*(8*Real.exp 12), by positivity, ?_⟩
  intro L a b c d m hm W z A hL hmL hmin hab hcd hW hWz hz hA
  have hprop := fun (p : ℕ) (hp : p ∈ maskedPairPrimes m z) =>
    (mem_masked_pair_primes (zero_lt_one.trans hz).le).mp hp
  have hprime : ∀ p ∈ maskedPairPrimes m z, p.Prime := fun p hp => (hprop p hp).1
  have h3 : ∀ p ∈ maskedPairPrimes m z, 3 ≤ p := by
    intro p hp
    have h2 := (hprime p hp).two_le
    have hn := (hprop p hp).2.2.1
    omega
  have h := hb a b c d m (maskedPairPrimes m z) (maskedPairRoughFlag W) (maskedPairBannedFlag A)
    hab hcd hz hprime h3 (fun p hp => (hprop p hp).2.2.2) (fun p hp => (hprop p hp).2.1)
  have hrf : (maskedPairPrimes m z).filter (fun p => maskedPairRoughFlag W p = true) =
      maskedPairRoughPrimes m W z := by ext p; simp [maskedPairRoughPrimes, maskedPairRoughFlag]
  have hbf : (maskedPairPrimes m z).filter (fun p => maskedPairBannedFlag A p = true) =
      maskedPairBannedPrimes m z A := by ext p; simp [maskedPairBannedPrimes, maskedPairBannedFlag]
  rw [hrf, hbf] at h
  have hcard : ((maskedPairBox a b c d m W z A).card : ℝ) ≤
      ((pairSieveAvoidance a b c d m (maskedPairPrimes m z)
        (maskedPairRoughFlag W) (maskedPairBannedFlag A)).card : ℝ) :=
    Nat.cast_le.mpr (card_le_card (masked_pair_box_subset a b c d m W z hW hWz A))
  have hX : 0 ≤ (b : ℝ)-a := sub_nonneg.mpr (Nat.cast_le.mpr hab)
  have hY : 0 ≤ (d : ℝ)-c := sub_nonneg.mpr (Nat.cast_le.mpr hcd)
  have hc : 0 ≤ K * (((b : ℝ)-a)*((d : ℝ)-c)/(m : ℝ)) := by positivity
  have he := mul_le_mul_of_nonneg_left
    (masked_pair_euler_uniform_bound hL m (NeZero.ne m) hmL hmin W z hW hWz A hA) hc
  apply (hcard.trans h).trans
  apply add_le_add _ le_rfl
  convert he using 1 <;> ring
end Bounty
end
section
open Finset Filter
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def repeatedBigPrimeDifferenceKernel
    {G : Type*} [Fintype G] [DecidableEq G] {J ell : ℕ}
    (P : G → Finset ℕ) (V : G → ℝ) (probes : G → Finset (Fin J))
    (r t : Finset G) (Q : ℕ) (h : ℝ)
    (kept : Finset (RepeatedBigFlatIndex G J ell) → Finset ℤ) (ζ Θ : ℝ) :
    RepeatedBigLists P J ell → RepeatedBigLists P J ell → ℂ :=
  let slots := fun g => (probes g).map (Function.Embedding.inl (β := Fin ell))
  repeatedBigPrimeRawRow P V ζ Θ -
    ∑ A ∈ cleanNonemptySubsets (r.sigma slots), ∑ B ∈ cleanNonemptySubsets (t.sigma slots),
      (-1 : ℂ) ^ (A.card + B.card) • repeatedBigPrimeComparisonRow P V A B Q h kept kept ζ Θ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem repeated_big_prime_difference_pairing
    {G : Type*} [Fintype G] [DecidableEq G] {J ell : ℕ}
    (P : G → Finset ℕ) (V : G → ℝ) (probes : G → Finset (Fin J))
    (r t : Finset G) (Q : ℕ) (h : ℝ)
    (kept : Finset (RepeatedBigFlatIndex G J ell) → Finset ℤ) (ζ Θ : ℝ)
    (f g : RepeatedBigLists P J ell → ℂ) :
    cleanKernelPairing (repeatedBigActiveMass V (fun _ _ => 1))
      (repeatedBigPrimeDifferenceKernel P V probes r t Q h kept ζ Θ) f g =
      let slots := fun a => (probes a).map (Function.Embedding.inl (β := Fin ell))
      cleanKernelPairing (repeatedBigActiveMass V (fun _ _ => 1))
          (repeatedBigPrimeRawRow P V ζ Θ) f g -
        ∑ A ∈ cleanNonemptySubsets (r.sigma slots), ∑ B ∈ cleanNonemptySubsets (t.sigma slots),
          (-1 : ℂ) ^ (A.card + B.card) *
            cleanKernelPairing (repeatedBigActiveMass V (fun _ _ => 1))
              (repeatedBigPrimeComparisonRow P V A B Q h kept kept ζ Θ) f g := by
  simp only [repeatedBigPrimeDifferenceKernel, clean_kernel_pairing_sub_kernel,
    clean_kernel_pairing_sum_kernel, clean_kernel_pairing_smul_kernel]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_repeated_big_prime_projected_norm_le
    (hZ : PrimitiveZeroFreeHalfPlane) (c s z a v D ε : ℝ) (m : ℕ)
    (hc : 0 < c) (hs : 0 ≤ s) (hz : 0 ≤ z) (ha : 0 ≤ a)
    (hv : 0 < v) (hD : 0 ≤ D) (hε : 0 < ε) (hm : 0 < m) :
    let κ := a * Real.log (primeFiberFactorBound v m)
    let s' := s + ε
    let A₀ := D + 2 * (s' + 1)
    let q := 2 * κ + (s' + 1) + 2 * A₀ + 3
    let w := 4 * q + max z q + A₀ + 2
    let x := (s' + w + 2) + 2 * A₀ + 2
    ∀ᶠ L : ℝ in atTop,
    let Q := ⌊L ^ q⌋₊
    let h := L ^ (-w)
    let ξ := L ^ (-x)
    ∀ {G : Type} [Fintype G] [DecidableEq G] (J ell : ℕ),
    ∀ (P : G → Finset ℕ) (V : G → ℝ),
    Pairwise (fun g h => Disjoint (P g) (P h)) →
    (∀ g p, p ∈ P g → p.Prime ∧ Q < p) →
    (∀ g, ∑ p ∈ P g, 1 / (p : ℝ) = V g) →
    (∀ g, v ≤ V g) →
    (∀ g p, p ∈ P g → Real.log p ≤ L ^ s) →
    (Fintype.card G : ℝ) ≤ a * Real.log L →
    (∀ g, ∃ a b : ℝ, P g = primeBand a b ∧ Real.exp (L ^ c) ≤ a ∧ 0 ≤ b) →
    ∀ probes : G → Finset (Fin J), (∀ g, (probes g).card = m) →
    ∀ r t : Finset G, Disjoint r t →
    ∀ ζ Θ : ℝ, |ζ| ≤ L ^ z →
    ∀ u : RepeatedBigLists P J ell → ℂ, u ∈ repeatedBigSymmetricSubspace →
    let slots := fun g => (probes g).map (Function.Embedding.inl (β := Fin ell))
    let kept := fun U : Finset (RepeatedBigFlatIndex G J ell) => primeProductRetainedCells
      (fun i : U => P i.1.1) (fun i => V i.1.1) h ξ
    cleanActiveNorm (repeatedBigActiveMass V (fun _ _ => 1))
      (repeatedBigSymmetrizeLinear (fun source => ∑ target,
        repeatedBigPrimeDifferenceKernel P V probes r t Q h kept ζ Θ source target * u target)) ≤
      (Real.sqrt (((ell : ℝ) ^ ell / (m : ℝ) ^ ell) ^ r.card) +
        Real.sqrt (((ell : ℝ) ^ ell / (m : ℝ) ^ ell) ^ t.card) +
        (3 : ℝ) ^ ((r.sigma slots).card + (t.sigma slots).card) * L ^ (-D)) *
        cleanActiveNorm (repeatedBigActiveMass V (fun _ _ => 1)) u := by
  intro κ s' A₀ q w x
  filter_upwards [eventually_repeated_big_prime_disjoint_pool_comparison
    hZ c s z a v D ε m hc hs hz ha hv hD hε hm, eventually_gt_atTop (0 : ℝ)] with L hcomp hL
  intro Q h ξ G _ _ J ell P V hdisj hP hmass hV hlog hcard hband
    probes hp r t hrt ζ Θ hζ u hu slots kept
  apply repeated_big_kernel_norm_le_of_bilinear V (fun j => (hv.trans_le (hV j)).le)
    (repeatedBigPrimeDifferenceKernel P V probes r t Q h kept ζ Θ) (by positivity) _ u hu
  intro f g hf hg
  rw [repeated_big_prime_difference_pairing]
  exact hcomp J ell P V hdisj hP hmass hV hlog hcard hband probes hp r t hrt ζ Θ hζ f g hf hg
end Bounty
end
section
open scoped Classical
namespace Bounty
section Full
variable {J K : Type*} {N : ℕ} {P : Fin N → Type*} [∀ g, DecidableEq (P g)]
  (n : (g : Fin N) → P g → ℕ) {M : Fin N → ℕ}
  (S : K → (g : Fin N) → Finset (Fin (M g))) (B : ℕ)
  (A : ∀ k, SharedActiveLabels P (S k) → Type*)
  (Δ D : ∀ k c, A k c → Fin N → ℤ)
  (edgePhase : ∀ k, ((g : Fin N) → Finset (P g)) →
    (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B) →
    FullActiveEdgeEvent n (S k) B (A k) (Δ k) (D k) x → ℂ)
  (hedge : ∀ k H x e,
    edgePhase k H x e =
      (if FullMixedLocalBirthAvoids (J := J) n S B A Δ D H (some (.inr k)) x e ∧
          FullMixedLocalBirthDistinct (J := J) n S B A Δ D (some (.inr k)) x e then 1 else 0) *
        edgePhase k (fun _ => ∅) x e)
  (ω : ∀ k c, A k c → ℝ) (μ : (g : Fin N) → P g → ℝ)
  (q : J → ℝ) (ρ : ℝ) (V : Fin N → ℝ)
  (steps : List (Option (J ⊕ K)))
  (initial : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B →
    (g : Fin N) → Finset (P g))
  (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
  (p : FullPermutationMixedPath n S B A Δ D steps x)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
include hedge in
theorem full_mixed_physical_path_phase_factor
    (hx : FullMixedLedgerCovers n B (initial x, x))
    (hp : finiteEventPathWeight (FullPermutationMixedEvent n S B A Δ D)
      (fullPermutationMixedEventTarget n S B A Δ D)
      (fullPermutationMixedEventWeight n S B A Δ D ω μ q ρ V) steps x p ≠ 0) :
    fullMixedLedgerInducedPhase n S B A Δ D steps initial
      (finiteEventLocalPhase
        (fun tag (s : FullMixedLedgerState n (M := M) B) =>
          FullPermutationMixedEvent n S B A Δ D tag s.2)
        (fullMixedLedgerTarget n S B A Δ D) (fullMixedLedgerPhase n S B A Δ D edgePhase) steps) x p =
    (if ∀ (a : FullMixedBirthAddress S B steps) (z : (g : Fin N) × P g),
        fullMixedPathBirthLabel n S B A Δ D steps x p a = some z → z.2 ∉ initial x z.1
      then 1 else 0) *
    (if ∀ (a b : FullMixedBirthAddress S B steps) z,
        fullMixedPathBirthLabel n S B A Δ D steps x p a = some z →
        fullMixedPathBirthLabel n S B A Δ D steps x p b = some z → a = b
      then 1 else 0) *
    finiteEventLocalPhase (FullPermutationMixedEvent n S B A Δ D)
      (fullPermutationMixedEventTarget n S B A Δ D)
      (fullMixedBirthResidualPhase n S B A Δ D edgePhase) steps x p := by
  let lift : FullMixedLedgerPath n S B A Δ D steps (initial x, x) :=
    (finiteLedgerEventPathEquiv (FullPermutationMixedEvent n S B A Δ D)
    (fullPermutationMixedEventTarget n S B A Δ D) (fullMixedLedgerUpdate n S B A Δ D)
    steps (initial x) x).symm p
  have hw := finite_ledger_event_path_weight (FullPermutationMixedEvent n S B A Δ D)
    (fullPermutationMixedEventTarget n S B A Δ D) (fullMixedLedgerUpdate n S B A Δ D)
    (fullPermutationMixedEventWeight n S B A Δ D ω μ q ρ V) steps (initial x) x lift
  have hlift : finiteEventPathWeight
      (fun tag (s : FullMixedLedgerState n (M := M) B) =>
        FullPermutationMixedEvent n S B A Δ D tag s.2)
      (fullMixedLedgerTarget n S B A Δ D)
      (fun tag s => fullPermutationMixedEventWeight n S B A Δ D ω μ q ρ V tag s.2)
      steps (initial x, x) lift ≠ 0 := by
    intro hz
    apply hp
    simpa only [lift, Equiv.apply_symm_apply] using hw.symm.trans hz
  have h := full_mixed_ledger_path_phase_factor n S B A Δ D edgePhase hedge
    ω μ q ρ V steps (initial x, x) lift hx hlift
  have hr := finite_ledger_event_local_phase (FullPermutationMixedEvent n S B A Δ D)
    (fullPermutationMixedEventTarget n S B A Δ D) (fullMixedLedgerUpdate n S B A Δ D)
    (fullMixedBirthResidualPhase n S B A Δ D edgePhase) steps (initial x) x lift
  change finiteEventLocalPhase
    (fun tag (s : FullMixedLedgerState n (M := M) B) =>
      FullPermutationMixedEvent n S B A Δ D tag s.2)
    (fullMixedLedgerTarget n S B A Δ D)
    (fun tag s => fullMixedBirthResidualPhase n S B A Δ D edgePhase tag s.2)
    steps (initial x, x) lift = _ at hr
  rw [hr] at h
  have hb (a : FullMixedBirthAddress S B steps) :
      fullMixedLedgerPathBirthLabel n S B A Δ D steps (initial x, x) lift a =
        fullMixedPathBirthLabel n S B A Δ D steps x p a := by
    simpa only [lift, Equiv.apply_symm_apply] using
      full_mixed_ledger_birth_label_projection n S B A Δ D steps (initial x) x lift a
  change finiteEventLocalPhase _ _ _ steps (initial x, x) lift = _
  simpa only [hb, lift, Equiv.apply_symm_apply] using h
end Full
end Bounty
end
section
open scoped Classical
namespace Bounty
section Physical
variable {I K : Type*} {N J ell B : ℕ} {P : Fin N → Finset ℕ}
  (C : K → Fin N → Finset (Fin J)) (k : K → ℤ)
  (ω : ∀ j, SharedActiveLabels (fun g => ↥(P g))
    (fun g => physicalFullSharedIndices (ell := ell) (C j g)) → PhysicalAuxLabels P (C j) → ℝ)
  (β : (g : Fin N) → ↥(P g) → ℝ) (ρ : ℝ) (V : Fin N → ℝ)
variable (tags : ℕ → Option (I ⊕ K)) (cut : ℕ → Fin N → Finset (Fin J)) (steps : ℕ)
  (initialTrace : FullMixedLedgerState (fun g (p : {p // p ∈ P g}) => Subtype.val p) (M := fun _ => J + ell) B →
    List (PhysicalFullTraceEntry (P := P) (ell := ell) (B := B) C))
  (Φ : List (PhysicalFullTraceEntry (P := P) (ell := ell) (B := B) C) →
    FullMixedLedgerState (fun g (p : {p // p ∈ P g}) => Subtype.val p) (M := fun _ => J + ell) B → ℂ)
end Physical
end Bounty
end
section
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalSupportedMarkDecode
    {N J ell B : ℕ} {P : Fin N → Finset ℕ}
    (C : Fin N → Finset (Fin J))
    (s : FullMixedLedgerState (fun g (p : ↥(P g)) => p.val) (M := fun _ => J + ell) B)
    (hs : FullActiveInjective s.2) : PhysicalBoundedMarkState P J ell B :=
  (physicalFullStateLabels C s.2 hs, s.1, fun g => (s.2 g).2)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_supported_mark_encode
    {N J ell B : ℕ} {P : Fin N → Finset ℕ}
    (C : Fin N → Finset (Fin J))
    (s : FullMixedLedgerState (fun g (p : ↥(P g)) => p.val) (M := fun _ => J + ell) B)
    (hs : FullActiveInjective s.2) :
    physicalBoundedMarkEncode C (physicalSupportedMarkDecode C s hs) = s :=
  Prod.ext rfl (physical_full_state_encode_labels C s.2 hs)
section Physical
variable {I K : Type*} {N J ell B : ℕ} {P : Fin N → Finset ℕ}
  (C : K → Fin N → Finset (Fin J)) (k : K → ℤ)
  (s : FullMixedLedgerState (fun g (p : ↥(P g)) => p.val) (M := fun _ => J + ell) B)
  (hs : FullActiveInjective s.2)
end Physical
end Bounty
end
section
open Finset Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_prime_proxy_mellin_difference_bound {a S T Bsave : ℝ}
    (ha : 0 < a) (hS : 0 ≤ S) (hT : 0 ≤ T) (hprecision : T+Bsave+2 ≤ S) :
    ∀ᶠ L : ℝ in atTop, ∀ Y : ℝ, Real.exp (a*L) ≤ Y →
      ∀ v : ℝ, |v| ≤ L^T → ∀ m n : ℕ, m ≤ n → Y ≤ (m+1 : ℕ) → (n : ℝ) ≤ 2*Y →
        ‖∑ i ∈ Ioc m n,
          (((if i.Prime then 1 else 0 : ℝ)-primeLogarithmicProxy L S i : ℝ) : ℂ)*
            harmonicMellinWeight v i‖ ≤ L^(-Bsave) := by
  filter_upwards [eventually_prime_logarithmic_proxy_prefix_bound ha hS,
    eventually_linear_exponential_profile_le_rpow ha ha 20 0 (Bsave+T),
    eventually_ge_atTop (10 : ℝ)] with L hpref hprofile hL10
  have hL : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  intro Y hY v hv m n hmn hYm hn
  have hY0 : 0 < Y := (Real.exp_pos _).trans_le hY
  by_cases heq : m = n
  · subst n
    simp only [Ioc_self, sum_empty, norm_zero]
    positivity
  have hmn' : m < n := lt_of_le_of_ne hmn heq
  let g := fun i : ℕ => (((if i.Prime then 1 else 0 : ℝ)-primeLogarithmicProxy L S i : ℝ) : ℂ)
  have hh := norm_harmonic_mellin_interval_sum_le g hY0 hmn' hYm hn
    (v := v) (B := 8*L^(-S)*Y+2) (by positivity)
    (fun i hi => hpref Y hY m i hYm ((Nat.cast_le.mpr (mem_Icc.mp hi).2).trans hn))
  have hpow : 1 ≤ L^T := Real.one_le_rpow hL1 hT
  have hgain : 3+2*|v| ≤ 5*L^T := by nlinarith
  have hfirst : 40*L^T*L^(-S) ≤ L^(-Bsave)/2 := by
    have hcomp : L^(T-S) ≤ L^(-Bsave)/L^2 := by
      rw [show L^(-Bsave)/L^2 = L^(-Bsave+(-2)) by
        rw [Real.rpow_add hL, Real.rpow_neg hL.le]
        norm_num
        ring]
      apply Real.rpow_le_rpow_of_exponent_le hL1
      linarith
    calc
      _ = 40*L^(T-S) := by rw [sub_eq_add_neg, Real.rpow_add hL]; ring
      _ ≤ 40*(L^(-Bsave)/L^2) := mul_le_mul_of_nonneg_left hcomp (by norm_num)
      _ ≤ L^(-Bsave)/2 := by
        have hC : (40 : ℝ)/L^2 ≤ 1/2 := by
          apply (div_le_iff₀ (by positivity : (0 : ℝ) < L^2)).mpr
          nlinarith
        calc
          _ = (40/L^2)*L^(-Bsave) := by ring
          _ ≤ (1/2)*L^(-Bsave) := mul_le_mul_of_nonneg_right hC (by positivity)
          _ = _ := by ring
  have hsecond : 10*L^T/Y ≤ L^(-Bsave)/2 := by
    simp only [zero_mul, add_zero] at hprofile
    have hrecip : 1/Y ≤ Real.exp (-a*L) := by
      have hh := one_div_le_one_div_of_le (Real.exp_pos (a*L)) hY
      simpa only [one_div, Real.exp_neg, neg_mul] using hh
    calc
      _ = (L^T/2)*(20*(1/Y)) := by ring
      _ ≤ (L^T/2)*(20*Real.exp (-a*L)) := by gcongr
      _ ≤ (L^T/2)*L^(-(Bsave+T)) := mul_le_mul_of_nonneg_left hprofile (by positivity)
      _ = L^(-Bsave)/2 := by
        rw [div_mul_eq_mul_div, ← Real.rpow_add hL]
        congr 2
        ring
  calc
    _ = ‖∑ i ∈ Ioc m n, harmonicMellinWeight v i*g i‖ := by
      congr 1
      apply sum_congr rfl
      intro i _
      exact mul_comm _ _
    _ ≤ ((3+2*|v|)/Y)*(8*L^(-S)*Y+2) := hh
    _ ≤ ((5*L^T)/Y)*(8*L^(-S)*Y+2) := by gcongr
    _ = 40*L^T*L^(-S)+10*L^T/Y := by field_simp; ring
    _ ≤ L^(-Bsave)/2+L^(-Bsave)/2 := add_le_add hfirst hsecond
    _ = L^(-Bsave) := by ring
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section ResiduePath
variable {N J ell n : ℕ} {P : Fin N → Finset ℕ}
  (C : Fin n → Fin N → Finset (Fin J)) (aux : ∀ j, PhysicalAuxLabels P (C j))
  (k : Fin n → ℤ) (L : Fin (n + 1) → PhysicalMarkLists P J ell)
  (a : Fin (n + 1) → ℤ) (σ τ : Fin n → PhysicalPermutations (Fin N) J ell)
  (hstep : ∀ j : Fin n, a j.succ = a j.castSucc +
    k j * (physicalD (C j) (physicalPermuteLabels (σ j) (L j.castSucc)) (aux j) : ℤ))
  (hcompat : ∀ j : Fin n, ∀ g s t,
    ((physicalPermuteLabels (σ j) (L j.castSucc)) g s).val =
      ((physicalPermuteLabels (τ j) (L j.succ)) g t).val →
    (((physicalPermuteLabels (σ j) (L j.castSucc)) g s).val : ℤ) ∣
      k j * (physicalD (C j) (physicalPermuteLabels (σ j) (L j.castSucc)) (aux j) : ℤ))
  (hlist : ∀ j : Fin n, physicalListAdmissible (C j) (aux j)
    (physicalPermuteLabels (σ j) (L j.castSucc))
    (physicalPermuteLabels (τ j) (L j.succ)))
  (hP : ∀ g p, p ∈ P g → Nat.Prime p)
  (hdis : Pairwise (fun g h => Disjoint (P g) (P h)))
  (hk : ∀ j : Fin n, ∀ g s, ¬ ((L j.castSucc g s).val : ℤ) ∣ k j)
  (β : (g : Fin N) → ↥(P g) → ℝ) (η : Fin N → Fin (n + 1) → ℝ)
  (V : Fin N → ℝ) (ρ : ℝ) (hV : ∀ g, V g ≠ 0) (B : ℕ)
variable
  (ω : ∀ j, SharedActiveLabels (fun g => ↥(P g))
    (fun g => physicalFullSharedIndices (ell := ell) (C j g)) → PhysicalAuxLabels P (C j) → ℝ)
  (retention : Fin (n + 1) → ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
include hstep in
theorem physical_selected_adjacent_edge_block (j : Fin n)
    (F : GlobalBirthJointState (fun g (p : ↥(P g)) => ZMod p.val) → ℂ)
    (s : PhysicalBoundedMarkState P J ell B) (hs : s.1 = L j.castSucc) :
    physicalSelectedEdgeBlock C k ω β retention ρ V hV j (aux j) (σ j) (τ j) (L j.succ) F s =
      (((Fintype.card (PhysicalPermutations (Fin N) J ell) : ℝ)⁻¹ : ℂ) ^ 2) *
        (ω j (productActiveMemorySplit (fun g => physicalFullSharedIndices (C j g)) B
          (physicalFullMemoryState (C j) (physicalPermuteLabels (σ j) (L j.castSucc)) s.2.2)).1
          (aux j) : ℂ) *
      globalBirthJointCutRawRow
        (physicalJointAdjacentStep C aux k L a σ τ hcompat hlist hP hdis hk β η V
          (fun _ => ρ) hV B (2 * j.val + 1)) B B F (physicalMarkRawReadout s) := by
  rw [physical_selected_edge_block_eq, hs, if_pos (hlist j)]
  rw [physical_joint_adjacent_edge_literal_tensor C aux k L a σ τ hstep hcompat hlist hP hdis hk β η V ρ hV B]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
include hstep in
theorem physical_selected_adjacent_state_edge_block (j : Fin n)
    (F : PhysicalBoundedMarkState P J ell B → ℂ)
    (s : PhysicalBoundedMarkState P J ell B) (hs : s.1 = L j.castSucc) :
    physicalSelectedStateEdgeBlock C k ω β retention ρ V hV j (aux j) (σ j) (τ j) (L j.succ) F s =
      (((Fintype.card (PhysicalPermutations (Fin N) J ell) : ℝ)⁻¹ : ℂ) ^ 2) *
        (ω j (productActiveMemorySplit (fun g => physicalFullSharedIndices (C j g)) B
          (physicalFullMemoryState (C j) (physicalPermuteLabels (σ j) (L j.castSucc)) s.2.2)).1
          (aux j) : ℂ) *
      globalBirthJointCutRawRow
        (physicalJointAdjacentStep C aux k L a σ τ hcompat hlist hP hdis hk β η V
          (fun _ => ρ) hV B (2 * j.val + 1)) B B
        (physicalMarkRawExtension F (L j.succ)) (physicalMarkRawReadout s) := by
  rw [physical_selected_state_edge_block_readout]
  exact physical_selected_adjacent_edge_block C aux k L a σ τ hstep hcompat hlist hP hdis hk
    β η V ρ hV B ω retention j (physicalMarkRawExtension F (L j.succ)) s hs
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_selected_adjacent_state_visit (j : Fin (n + 1))
    (F : PhysicalBoundedMarkState P J ell B → ℂ)
    (s : PhysicalBoundedMarkState P J ell B) :
    physicalObservedMarkRow C k ω β retention ρ V hV (some (.inl j))
      (fun o t => if o = .inr none ∧ t.1 = L j then F t else 0) (L j, s.2) =
      globalBirthJointCutRawRow
        (physicalJointAdjacentStep C aux k L a σ τ hcompat hlist hP hdis hk β
          (fun _ i => 1 - retention i) V (fun _ => ρ) hV B (2 * j.val))
        B B (physicalMarkRawExtension F (L j)) (physicalMarkRawReadout s) := by
  have hv := physical_observed_selected_state_visit C k ω β retention ρ V hV j F (L j, s.2)
  have hr := physical_joint_adjacent_visit_literal_tensor C aux k L a σ τ hcompat hlist
    hP hdis hk β (fun _ i => 1 - retention i) V ρ hV B j
    (fun g => physicalGroupPhaseActivity (L j) g)
    (physicalMarkRawExtension F (L j)) (physicalMarkRawReadout s)
  convert hv.trans hr.symm using 1
  congr 1
  funext o t
  split_ifs <;> rfl
end ResiduePath
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def PhysicalMarkCoherent {N J ell B : ℕ} {P : Fin N → Finset ℕ}
    (L : PhysicalMarkLists P J ell) (s : PhysicalBoundedMarkState P J ell B) : Prop :=
  s.1 = L ∧ GlobalBirthJointCoherent (fun g => physicalGroupPhaseActivity L g) (physicalMarkRawReadout s)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mark_raw_extension_coherent_congr {N J ell B : ℕ} {P : Fin N → Finset ℕ}
    (L : PhysicalMarkLists P J ell) (F G : PhysicalBoundedMarkState P J ell B → ℂ)
    (hFG : ∀ t, PhysicalMarkCoherent L t → F t = G t)
    (u : GlobalBirthJointState (fun g (p : ↥(P g)) => ZMod p.val))
    (hu : GlobalBirthJointCoherent (fun g => physicalGroupPhaseActivity L g) u) :
    physicalMarkRawExtension F L u = physicalMarkRawExtension G L u := by
  unfold physicalMarkRawExtension
  split_ifs with hc
  · exact hFG _ ⟨rfl, hu⟩
  · rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mark_raw_extension_zero {N J ell B : ℕ} {P : Fin N → Finset ℕ}
    (L : PhysicalMarkLists P J ell) :
    physicalMarkRawExtension (fun _ : PhysicalBoundedMarkState P J ell B => 0) L = fun _ => 0 := by
  funext u
  unfold physicalMarkRawExtension
  split_ifs <;> rfl
section Rows
variable {I K : Type*} {N J ell B : ℕ} {P : Fin N → Finset ℕ}
  (C : K → Fin N → Finset (Fin J)) (k : K → ℤ)
  (ω : ∀ j, SharedActiveLabels (fun g => ↥(P g))
    (fun g => physicalFullSharedIndices (ell := ell) (C j g)) → PhysicalAuxLabels P (C j) → ℝ)
  (β : (g : Fin N) → ↥(P g) → ℝ) (retention : I → ℝ)
  (ρ : ℝ) (V : Fin N → ℝ) (hV : ∀ g, V g ≠ 0)
variable [∀ g, ∀ p : ↥(P g), NeZero p.val]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_selected_visit_coherent_congr (j : I)
    (L : PhysicalMarkLists P J ell) (F G : PhysicalBoundedMarkState P J ell B → ℂ)
    (hFG : ∀ t, PhysicalMarkCoherent L t → F t = G t)
    (s : PhysicalBoundedMarkState P J ell B) (hs : PhysicalMarkCoherent L s) :
    physicalObservedMarkRow C k ω β retention ρ V hV (some (.inl j))
      (fun o t => if o = .inr none ∧ t.1 = L then F t else 0) s =
    physicalObservedMarkRow C k ω β retention ρ V hV (some (.inl j))
      (fun o t => if o = .inr none ∧ t.1 = L then G t else 0) s := by
  rw [← hs.1, physical_observed_selected_state_visit, physical_observed_selected_state_visit]
  apply global_birth_joint_cut_raw_row_congr
  · intro u hu
    apply physical_mark_raw_extension_coherent_congr
    · intro t ht
      apply hFG
      simpa only [hs.1] using ht
    · exact hu
  · simpa only [hs.1] using hs.2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
omit [∀ g, ∀ p : ↥(P g), NeZero p.val] in
theorem physical_selected_visit_zero (j : I) (L : PhysicalMarkLists P J ell)
    (s : PhysicalBoundedMarkState P J ell B) (hs : s.1 = L) :
    physicalObservedMarkRow C k ω β retention ρ V hV (some (.inl j))
      (fun o t => if o = .inr none ∧ t.1 = L then 0 else 0) s = 0 := by
  rw [← hs, physical_observed_selected_state_visit, physical_mark_raw_extension_zero]
  simpa only [zero_mul] using global_birth_joint_cut_raw_row_mul
    (fun g => GlobalBirthRawStep.visit (a := physicalGroupPhaseActivity s.1 g)
      (fun _ => 0) (β g) (1 - retention j) (V g) ρ (hV g) B) B B 0
    (fun _ => 0) (physicalMarkRawReadout s)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_selected_edge_coherent_congr (j : K)
    (aux : PhysicalAuxLabels P (C j)) (σ τ : PhysicalPermutations (Fin N) J ell)
    (L R : PhysicalMarkLists P J ell)
    (hlist : physicalListAdmissible (C j) aux (physicalPermuteLabels σ L) (physicalPermuteLabels τ R))
    (hP : ∀ g p, p ∈ P g → Nat.Prime p)
    (hdis : Pairwise (fun g h => Disjoint (P g) (P h)))
    (hk : ∀ g s, ¬ ((L g s).val : ℤ) ∣ k j)
    (F G : PhysicalBoundedMarkState P J ell B → ℂ)
    (hFG : ∀ t, PhysicalMarkCoherent R t → F t = G t)
    (s : PhysicalBoundedMarkState P J ell B) (hs : PhysicalMarkCoherent L s) :
    physicalSelectedStateEdgeBlock C k ω β retention ρ V hV j aux σ τ R F s =
      physicalSelectedStateEdgeBlock C k ω β retention ρ V hV j aux σ τ R G s := by
  simp only [physical_selected_state_edge_block_eq, hs.1, if_pos hlist]
  congr 1
  apply physical_raw_tensor_coherent_congr (C j) aux (k j)
    (physicalPermuteLabels σ L) (physicalPermuteLabels τ R) hlist hP hdis
    (fun g i => hk g (σ g i)) β ρ V
  · intro u hu
    apply physical_mark_raw_extension_coherent_congr R F G hFG
    simpa only [physical_group_phase_activity_permute] using hu
  · simpa only [physical_group_phase_activity_permute] using hs.2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
omit [∀ g, ∀ p : ↥(P g), NeZero p.val] in
theorem physical_selected_edge_zero (j : K)
    (aux : PhysicalAuxLabels P (C j)) (σ τ : PhysicalPermutations (Fin N) J ell)
    (R : PhysicalMarkLists P J ell) (s : PhysicalBoundedMarkState P J ell B) :
    physicalSelectedStateEdgeBlock C k ω β retention ρ V hV j aux σ τ R (fun _ => 0) s = 0 := by
  rw [physical_selected_state_edge_block_eq, physical_mark_raw_extension_zero]
  split_ifs
  · rw [physical_full_edge_tensor_zero, mul_zero]
  · exact mul_zero _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
omit [∀ g, ∀ p : ↥(P g), NeZero p.val] in
omit [∀ g, ∀ p : ↥(P g), NeZero p.val] in
theorem physical_selected_edge_zero_of_bad (j : K)
    (aux : PhysicalAuxLabels P (C j)) (σ τ : PhysicalPermutations (Fin N) J ell)
    (L R : PhysicalMarkLists P J ell)
    (hlist : physicalListAdmissible (C j) aux (physicalPermuteLabels σ L) (physicalPermuteLabels τ R))
    (hbad : ¬ ∀ g a b,
      ((physicalPermuteLabels σ L) g a).val = ((physicalPermuteLabels τ R) g b).val →
      (((physicalPermuteLabels σ L) g a).val : ℤ) ∣
        k j * (physicalD (C j) (physicalPermuteLabels σ L) aux : ℤ))
    (F : PhysicalBoundedMarkState P J ell B → ℂ)
    (s : PhysicalBoundedMarkState P J ell B) (hs : PhysicalMarkCoherent L s) :
    physicalSelectedStateEdgeBlock C k ω β retention ρ V hV j aux σ τ R F s = 0 := by
  rw [physical_selected_state_edge_block_eq, hs.1, if_pos hlist]
  rw [physical_raw_tensor_zero_of_bad_edge (C j) aux (k j)
    (physicalPermuteLabels σ L) (physicalPermuteLabels τ R) hlist β ρ V hbad]
  · exact mul_zero _
  · simpa only [physical_group_phase_activity_permute] using hs.2
end Rows
end Bounty
end
section
open Finset Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_rough_test_logarithmic_proxy_mellin_power_bound {a S T γ : ℝ}
    (ha : 0 < a) (hγ : 0 < γ) (hS : 0 ≤ S) (hT : 0 ≤ T) (Bsave : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ Y : ℝ, Real.exp (a*L) ≤ Y →
      ∀ (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r), χ ≠ 1 → (r : ℝ) ≤ L^T →
      ∀ v : ℝ, |v| ≤ L^T → ∀ m n : ℕ, m ≤ n → Y ≤ (m+1 : ℕ) → (n : ℝ) ≤ 2*Y →
        ‖∑ i ∈ Ioc m n, (roughTestLogarithmicProxy γ L S i : ℂ)*
            harmonicMellinWeight v i*χ (i : ZMod r)‖ ≤ L^(-Bsave) := by
  classical
  have ha2 : 0 < a/2 := by positivity
  filter_upwards [eventually_logarithmic_cell_dyad_bounds ha hS,
    eventually_rough_test_proxy_cell_mellin_power_bound ha2 hγ hT S (Bsave+S+1)]
    with L hcells hlocal
  have hL := hcells.1
  have hδ : 0 < L^(-S) := Real.rpow_pos_of_pos hL _
  intro Y hY r hr χ hχ hrT v hv m n _hmn hYm hn
  let F := Ioc m n
  let f := fun i : ℕ => (roughTestLogarithmicProxy γ L S i : ℂ)*
    harmonicMellinWeight v i*χ (i : ZMod r)
  have hF : ∀ i ∈ F, Y ≤ (i : ℝ) ∧ (i : ℝ) ≤ 2*Y := by
    intro i hi
    exact ⟨hYm.trans (Nat.cast_le.mpr (mem_Ioc.mp hi).1),
      (Nat.cast_le.mpr (mem_Ioc.mp hi).2).trans hn⟩
  obtain ⟨hcount, hbases⟩ := hcells.2 Y hY F hF
  have hYsmall : Real.exp ((a/2)*L) ≤ Y := by
    apply le_trans _ hY
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hfiber : ∀ k ∈ logarithmicCellIndices (L^(-S)) F,
      ‖∑ i ∈ F.filter (fun i => logarithmicCellIndex (L^(-S)) i = k), f i‖ ≤
        L^(-(Bsave+S+1)) := by
    intro k hk
    let Z := logarithmicCellBase (L^(-S)) k
    let lo := max m ⌊Z⌋₊
    let hi := min n ⌊Real.exp (L^(-S))*Z⌋₊
    have heq : (∑ i ∈ F.filter (fun i => logarithmicCellIndex (L^(-S)) i = k), f i) =
        ∑ i ∈ Ioc lo hi, (roughTestCellProxy γ L S Z i : ℂ)*harmonicMellinWeight v i*χ (i : ZMod r) := by
      change (∑ i ∈ (Ioc m n).filter (fun i => logarithmicCellIndex (L^(-S)) i = k), f i) = _
      rw [logarithmic_interval_fiber hδ]
      apply sum_congr rfl
      intro i hiI
      have hiC : i ∈ logarithmicCellSet (L^(-S)) k := mem_Ioc.mpr
        ⟨(le_max_right _ _).trans_lt (mem_Ioc.mp hiI).1,
          (mem_Ioc.mp hiI).2.trans (min_le_right _ _)⟩
      dsimp [f]
      rw [rough_test_logarithmic_proxy_eq_on_cell hL hiC]
    rw [heq]
    by_cases hlohi : lo ≤ hi
    · apply hlocal Y Z hYsmall (hbases k hk) r χ hχ hrT v hv lo hi hlohi
      · exact hYm.trans (Nat.cast_le.mpr (Nat.add_le_add_right (le_max_left _ _) 1))
      · exact (Nat.cast_le.mpr (min_le_left _ _)).trans hn
      · exact le_max_right _ _
      · exact min_le_right _ _
    · rw [Ioc_eq_empty_of_le (by omega : hi ≤ lo), sum_empty, norm_zero]
      positivity
  change ‖∑ i ∈ F, f i‖ ≤ _
  rw [← sum_logarithmic_cell_fibers (L^(-S)) F f]
  calc
    _ ≤ ∑ k ∈ logarithmicCellIndices (L^(-S)) F,
        ‖∑ i ∈ F.filter (fun i => logarithmicCellIndex (L^(-S)) i = k), f i‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ logarithmicCellIndices (L^(-S)) F, L^(-(Bsave+S+1)) := sum_le_sum hfiber
    _ = ((logarithmicCellIndices (L^(-S)) F).card : ℝ)*L^(-(Bsave+S+1)) := by
      simp only [sum_const, nsmul_eq_mul]
    _ ≤ L^(S+1)*L^(-(Bsave+S+1)) := mul_le_mul_of_nonneg_right hcount (by positivity)
    _ = L^(-Bsave) := by rw [← Real.rpow_add hL]; congr 1; ring
end Bounty
end
section
open Finset Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_rough_test_proxy_mellin_difference_bound {a S T Bsave γ : ℝ}
    (ha : 0 < a) (hγ : 0 < γ) (hS : 0 ≤ S) (hT : 0 ≤ T) (hprecision : T+Bsave+2 ≤ S) :
    ∀ᶠ L : ℝ in atTop, ∀ Y : ℝ, Real.exp (a*L) ≤ Y →
      ∀ v : ℝ, |v| ≤ L^T → ∀ m n : ℕ, m ≤ n → Y ≤ (m+1 : ℕ) → (n : ℝ) ≤ 2*Y →
        ‖∑ i ∈ Ioc m n,
          ((roughTestIndicator γ L i-roughTestLogarithmicProxy γ L S i : ℝ) : ℂ)*
            harmonicMellinWeight v i‖ ≤ L^(-Bsave) := by
  filter_upwards [eventually_rough_test_logarithmic_proxy_prefix_bound ha hγ hS,
    eventually_linear_exponential_profile_le_rpow ha ha 20 0 (Bsave+T),
    eventually_ge_atTop (10 : ℝ)] with L hpref hprofile hL10
  have hL : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  intro Y hY v hv m n hmn hYm hn
  have hY0 : 0 < Y := (Real.exp_pos _).trans_le hY
  by_cases heq : m = n
  · subst n
    simp only [Ioc_self, sum_empty, norm_zero]
    positivity
  have hmn' : m < n := lt_of_le_of_ne hmn heq
  let g := fun i : ℕ => ((roughTestIndicator γ L i-roughTestLogarithmicProxy γ L S i : ℝ) : ℂ)
  have hh := norm_harmonic_mellin_interval_sum_le g hY0 hmn' hYm hn
    (v := v) (B := 8*L^(-S)*Y+2) (by positivity)
    (fun i hi => hpref Y hY m i hYm ((Nat.cast_le.mpr (mem_Icc.mp hi).2).trans hn))
  have hpow : 1 ≤ L^T := Real.one_le_rpow hL1 hT
  have hgain : 3+2*|v| ≤ 5*L^T := by nlinarith
  have hfirst : 40*L^T*L^(-S) ≤ L^(-Bsave)/2 := by
    have hcomp : L^(T-S) ≤ L^(-Bsave)/L^2 := by
      rw [show L^(-Bsave)/L^2 = L^(-Bsave+(-2)) by
        rw [Real.rpow_add hL, Real.rpow_neg hL.le]
        norm_num
        ring]
      apply Real.rpow_le_rpow_of_exponent_le hL1
      linarith
    calc
      _ = 40*L^(T-S) := by rw [sub_eq_add_neg, Real.rpow_add hL]; ring
      _ ≤ 40*(L^(-Bsave)/L^2) := mul_le_mul_of_nonneg_left hcomp (by norm_num)
      _ ≤ L^(-Bsave)/2 := by
        have hC : (40 : ℝ)/L^2 ≤ 1/2 := by
          apply (div_le_iff₀ (by positivity : (0 : ℝ) < L^2)).mpr
          nlinarith
        calc
          _ = (40/L^2)*L^(-Bsave) := by ring
          _ ≤ (1/2)*L^(-Bsave) := mul_le_mul_of_nonneg_right hC (by positivity)
          _ = _ := by ring
  have hsecond : 10*L^T/Y ≤ L^(-Bsave)/2 := by
    simp only [zero_mul, add_zero] at hprofile
    have hrecip : 1/Y ≤ Real.exp (-a*L) := by
      have hh := one_div_le_one_div_of_le (Real.exp_pos (a*L)) hY
      simpa only [one_div, Real.exp_neg, neg_mul] using hh
    calc
      _ = (L^T/2)*(20*(1/Y)) := by ring
      _ ≤ (L^T/2)*(20*Real.exp (-a*L)) := by gcongr
      _ ≤ (L^T/2)*L^(-(Bsave+T)) := mul_le_mul_of_nonneg_left hprofile (by positivity)
      _ = L^(-Bsave)/2 := by
        rw [div_mul_eq_mul_div, ← Real.rpow_add hL]
        congr 2
        ring
  calc
    _ = ‖∑ i ∈ Ioc m n, harmonicMellinWeight v i*g i‖ := by
      congr 1
      apply sum_congr rfl
      intro i _
      exact mul_comm _ _
    _ ≤ ((3+2*|v|)/Y)*(8*L^(-S)*Y+2) := hh
    _ ≤ ((5*L^T)/Y)*(8*L^(-S)*Y+2) := by gcongr
    _ = 40*L^T*L^(-S)+10*L^T/Y := by field_simp; ring
    _ ≤ L^(-Bsave)/2+L^(-Bsave)/2 := add_le_add hfirst hsecond
    _ = L^(-Bsave) := by ring
end Bounty
end
section
open Finset Classical
namespace Bounty
section Full
variable {J K : Type*} {N : ℕ} {P : Fin N → Type*} {M : Fin N → ℕ}
    (n : ∀ g, P g → ℕ) (S : K → ∀ g, Finset (Fin (M g))) (B : ℕ)
    (A : ∀ k, SharedActiveLabels P (S k) → Type*)
    (Δ D : ∀ k c, A k c → Fin N → ℤ)
    (steps : List (Option (J ⊕ K))) (u : Fin steps.length)
    (x s : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (p : FullPermutationMixedPath n S B A Δ D steps x)
section Ghost
variable (j : J) (htag : steps.get u = some (.inl j))
    (sk : CoupledGhostSkeleton M B s) (births : CoupledGhostSamples M B s sk)
    (code : BirthForestCode (Fintype.card (FullMixedBirthAddress S B steps)))
end Ghost
section Edge
variable (k : K) (htag : steps.get u = some (.inr k))
    (sk : FullActiveEdgeSkeleton n (S k) B (A k) (Δ k) (D k) s) (fresh : FullActiveEdgeSamples n (S k) B (A k) (Δ k) (D k) s sk)
    (code : BirthForestCode (Fintype.card (FullMixedBirthAddress S B steps)))
end Edge
end Full
end Bounty
end
section
open Finset Classical
namespace Bounty
section Factor
variable {J K : Type*} {N : ℕ} {P : Fin N → Type*} {M : Fin N → ℕ}
    (n : ∀ g, P g → ℕ) (S : K → ∀ g, Finset (Fin (M g))) (B : ℕ)
    (A : ∀ k, SharedActiveLabels P (S k) → Type*)
    (Δ D : ∀ k c, A k c → Fin N → ℤ)
    (steps : List (Option (J ⊕ K)))
    (code : BirthForestCode (Fintype.card (FullMixedBirthAddress S B steps)))
end Factor
end Bounty
end
section
open Finset Classical
namespace Bounty
section Full
variable {J K : Type*} {N : ℕ} {P : Fin N → Type*} [∀ g, Fintype (P g)] {M : Fin N → ℕ}
    (n : ∀ g, P g → ℕ) (S : K → ∀ g, Finset (Fin (M g))) (B : ℕ)
    (A : ∀ k, SharedActiveLabels P (S k) → Type*)
    (Δ D : ∀ k c, A k c → Fin N → ℤ)
    (steps : List (Option (J ⊕ K))) (u : Fin steps.length)
    (s : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (history : Fin (Fintype.card (FullMixedBirthAddress S B steps)) → Option (Sigma P))
    (code : BirthForestCode (Fintype.card (FullMixedBirthAddress S B steps)))
section Ghost
variable [∀ g p, NeZero (n g p)] (j : J) (htag : steps.get u = some (.inl j)) (sk : CoupledGhostSkeleton M B s)
end Ghost
section Edge
variable (k : K) (htag : steps.get u = some (.inr k)) (sk : FullActiveEdgeSkeleton n (S k) B (A k) (Δ k) (D k) s)
end Edge
end Full
end Bounty
end
section
namespace Bounty
open Finset Filter Real MeasureTheory
open scoped Topology
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_normalized_rough_cell_bound {a γ₀ : ℝ}
    (ha : 0 < a) (hγ₀ : 0 < γ₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ S : ℝ, ∀ᶠ L : ℝ in atTop,
      ∀ γ w : ℝ, γ₀ ≤ γ → a ≤ w →
        0 ≤ normalizedRoughCellCount L S (exp (w*L)) (exp (γ*L)) ∧
        normalizedRoughCellCount L S (exp (w*L)) (exp (γ*L)) ≤ C := by
  obtain ⟨C, hC, hbound⟩ := exists_exponential_rough_logarithmic_cell_upper ha hγ₀
  refine ⟨C, hC, fun S => ?_⟩
  filter_upwards [hbound S, eventually_gt_atTop (0 : ℝ)] with L hboundL hL
  intro γ w hγ hw
  refine ⟨normalized_rough_cell_count_nonneg hL (exp_pos _), ?_⟩
  unfold normalizedRoughCellCount
  apply (div_le_iff₀ (logarithmic_cell_count_scale_pos hL (exp_pos _))).mpr
  have hb := hboundL γ hγ (exp (w*L))
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hw hL.le))
  simpa only [logarithmicCellCountScale, mul_div_assoc] using hb
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_band_reciprocal_weight_error (f g : ℕ → ℝ)
    {A B δ : ℝ} (hfg : ∀ p ∈ primeBand A B, |f p-g p| ≤ δ) :
    |(∑ p ∈ primeBand A B, f p/(p : ℝ)) -
      (∑ p ∈ primeBand A B, g p/(p : ℝ))| ≤ δ*primeBandHarmonic A B := by
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ p ∈ primeBand A B, |f p/(p : ℝ)-g p/(p : ℝ)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ primeBand A B, δ*(1/(p : ℝ)) := by
      apply sum_le_sum
      intro p hp
      rw [← sub_div, abs_div, abs_of_nonneg (show (0 : ℝ) ≤ (p : ℝ) from Nat.cast_nonneg p)]
      convert div_le_div_of_nonneg_right (hfg p hp) (Nat.cast_nonneg p) using 1; ring
    _ = _ := by unfold primeBandHarmonic; rw [mul_sum]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_band_reciprocal_weight_bound (f : ℕ → ℝ)
    {A B C : ℝ} (hf : ∀ p ∈ primeBand A B, |f p| ≤ C) :
    |∑ p ∈ primeBand A B, f p/(p : ℝ)| ≤ C*primeBandHarmonic A B := by
  simpa only [sub_zero, zero_div, sum_const_zero] using
    prime_band_reciprocal_weight_error f (fun _ => 0) (by simpa only [sub_zero] using hf)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def UniformRoughDepthApprox (n : ℕ) (S : ℝ) : Prop :=
  ∀ a b γ₀ gap : ℝ, 0 < a → 0 < γ₀ → 0 < gap →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℝ in atTop,
      ∀ w γ : ℝ, a ≤ w → w ≤ b → γ₀ ≤ γ → gap ≤ w-γ →
        w+L^(-S)/L ≤ ((n : ℝ)+2)*γ →
        |normalizedRoughCellCount L S (exp (w*L)) (exp (γ*L))-
          buchstabDepthDensity n γ w| ≤ ε
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem uniform_rough_depth_cofactor_pointwise {n : ℕ} {S : ℝ}
    (hprev : UniformRoughDepthApprox n S)
    {a b γ₀ η τ : ℝ} (ha : 0 < a) (hγ₀ : 0 < γ₀) (hη : 0 < η) (hτ : 0 < τ) :
    ∀ᶠ L : ℝ in atTop, ∀ w γ α : ℝ,
      a ≤ w → w ≤ b → γ₀ ≤ γ → γ ≤ α → α ≤ w/2-η →
      w+L^(-S)/L ≤ ((n : ℝ)+3)*γ →
      |normalizedRoughCellCount L S (exp ((w-α)*L)) (exp (α*L))-
        buchstabDepthExtendedKernel n w α| ≤ τ := by
  filter_upwards [hprev (a/2) b γ₀ (2*η) (half_pos ha) hγ₀ (by positivity) τ hτ]
    with L hL
  intro w γ α haw hwb hγ hγα hα htop
  obtain ⟨hwlo,hwhi,hαlo,hgap,hdepth⟩ :=
    buchstab_good_cofactor_domain n hη.le haw hwb hγ hγα hα htop
  rw [buchstab_depth_extended_kernel_eq n (by linarith)]
  exact hL (w-α) α hwlo (by linarith) hαlo hgap hdepth
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_band_reciprocal_split_error (f g : ℕ → ℝ)
    {A B C D τ U V : ℝ} (hAB : A ≤ B) (hBC : B ≤ C) (hCD : C ≤ D)
    (hgood : ∀ p ∈ primeBand A B, |f p-g p| ≤ τ)
    (hf : ∀ p ∈ primeBand B D, |f p| ≤ U)
    (hg : ∀ p ∈ primeBand B C, |g p| ≤ V) :
    |(∑ p ∈ primeBand A D, f p/(p : ℝ)) -
      (∑ p ∈ primeBand A C, g p/(p : ℝ))| ≤
      τ*primeBandHarmonic A B+U*primeBandHarmonic B D+V*primeBandHarmonic B C := by
  have heqf := prime_band_sum_add_adjacent (fun p => f p/(p : ℝ)) hAB (hBC.trans hCD)
  have heqg := prime_band_sum_add_adjacent (fun p => g p/(p : ℝ)) hAB hBC
  have hmain := prime_band_reciprocal_weight_error f g hgood
  have htailf := prime_band_reciprocal_weight_bound f hf
  have htailg := prime_band_reciprocal_weight_bound g hg
  rw [← heqf, ← heqg]
  have htri := abs_add_le
    ((∑ p ∈ primeBand A B, f p/(p : ℝ))-(∑ p ∈ primeBand A B, g p/(p : ℝ)))
    ((∑ p ∈ primeBand B D, f p/(p : ℝ))-(∑ p ∈ primeBand B C, g p/(p : ℝ)))
  have htri' := abs_sub (∑ p ∈ primeBand B D, f p/(p : ℝ))
    (∑ p ∈ primeBand B C, g p/(p : ℝ))
  have heq : (∑ p ∈ primeBand A B, f p/(p : ℝ))+
      (∑ p ∈ primeBand B D, f p/(p : ℝ))-
      ((∑ p ∈ primeBand A B, g p/(p : ℝ))+(∑ p ∈ primeBand B C, g p/(p : ℝ))) =
      ((∑ p ∈ primeBand A B, f p/(p : ℝ))-(∑ p ∈ primeBand A B, g p/(p : ℝ)))+
      ((∑ p ∈ primeBand B D, f p/(p : ℝ))-(∑ p ∈ primeBand B C, g p/(p : ℝ))) := by ring
  rw [heq]
  linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_band_eq_empty_of_upper_le {A B : ℝ} (hBA : B ≤ A) :
    primeBand A B = ∅ := by
  simp only [primeBand, Ioc_eq_empty_of_le (Nat.floor_mono hBA), filter_empty]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem logarithmic_cell_sqrt_exp (w S : ℝ) {L : ℝ} (hL : L ≠ 0) :
    sqrt (exp (L^(-S))*exp (w*L)) = exp (((w+L^(-S)/L)/2)*L) := by
  have heq : exp (L^(-S))*exp (w*L) = (exp (((w+L^(-S)/L)/2)*L))^2 := by
    rw [pow_two, ← exp_add, ← exp_add]
    congr 1
    field_simp
    ring
  rw [heq, sqrt_sq (exp_pos _).le]
end Bounty
end
section
open Finset Filter
open scoped Classical Topology
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem uniform_indicator_probability_fintype_eq {T : Type*}
    (fa fb : Fintype T) (P : T → Prop) :
    (∑ t ∈ fa.elems, if P t then 1 / (@Fintype.card T fa : ℝ) else 0) =
      ∑ t ∈ fb.elems, if P t then 1 / (@Fintype.card T fb : ℝ) else 0 := by
  cases Subsingleton.elim fa fb
  rfl
end Bounty
end
section
open scoped Classical
namespace Bounty
section ReindexShared
variable {G H : Type*} [Fintype G] [Fintype H] {P : G → Finset ℕ} {J ell : ℕ}
  (e : G ≃ H) (C : G → Finset (Fin J))
end ReindexShared
section Encoded
variable {G H : Type*} [Fintype G] [Fintype H]
  {P : G → Finset ℕ} {J ell B : ℕ}
  (small : G → Prop) (e : {g : G // ¬small g} ≃ H)
  (C : G → Finset (Fin J)) (hC : ∀ g, small g → C g = ∅)
  (aux : PhysicalAuxLabels P C) (L : PhysicalMarkLists P J ell)
  {Z : H → Type*} (q : ∀ h, BoundedOrderedTuple (Z h) B)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
include hC in
theorem physical_mixed_shared_D_reindexed :
    physicalMixedSharedD (fun h => C (e.symm h).val)
      (physicalSharedPrefix (fun g : {g // small g} => L g.val))
      (productActiveMemorySplit (fun h => physicalFullSharedIndices (C (e.symm h).val)) B
        (physicalFullMemoryState (fun h => C (e.symm h).val)
          (physicalMarkGroupReindex e (fun g => P g.val) J ell (fun g => L g.val)) q)).1
      (physicalAuxGroupReindex e (fun g => P g.val) J (fun g => C g.val) (fun g => aux g.val)) =
      physicalD C L aux := by
  rw [physical_mixed_shared_D_at_state]
  rw [physical_D_group_reindex e (fun g : {g // ¬small g} => C g.val)
    (fun g => aux g.val) (fun g => L g.val)]
  symm
  rw [physical_D_group_split small C aux L,
    physical_D_empty_cut (fun g : {g // small g} => C g.val)
      (fun g => hC g.val g.property)]
end Encoded
end Bounty
end
section
open Finset Real
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem weighted_subset_le_test_sum {α : Type*} [DecidableEq α]
    {A B : Finset α} (hAB : A ⊆ B) (w t : α → ℝ)
    (hw : ∀ x ∈ B, 0 ≤ w x) (ht : ∀ x ∈ B, 0 ≤ t x)
    (hAt : ∀ x ∈ A, t x = 1) :
    (∑ x ∈ A, w x) ≤ ∑ x ∈ B, w x*t x := by
  calc
    _ = ∑ x ∈ A, w x*t x := by
      apply sum_congr rfl
      intro x hx
      rw [hAt x hx, mul_one]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hAB
      (fun x hx _ => mul_nonneg (hw x hx) (ht x hx))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem shifted_buchstab_mesh_bin_rough_test {T : Finset ℕ}
    (hT : ∀ u ∈ T, 0 < u) {b q L : ℝ} {N i : ℕ} {v : ℕ × ℕ}
    (hv : v ∈ shiftedBuchstabMeshBin T b q L N i) :
    exponentialRoughTest (reciprocalGrid b q N i) L v.2 := by
  have hmem := mem_shifted_buchstab_mesh_bin.mp hv
  have hp := shifted_buchstab_pair_properties T (exp (b*L)) hT
    (mem_shifted_buchstab_unbalanced_pairs.mp hmem.1).1
  have hlo := ((mem_primeBand_iff (exp_pos _).le (exp_pos _).le v.1).mp hmem.2).2.1
  intro p hpf
  exact hlo.trans_le (Nat.cast_le.mpr (hp.2.2.2.2.2 p hpf))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem shifted_buchstab_mesh_bin_rough_indicator {T : Finset ℕ}
    (hT : ∀ u ∈ T, 0 < u) {b q L : ℝ} {N i : ℕ} {v : ℕ × ℕ}
    (hv : v ∈ shiftedBuchstabMeshBin T b q L N i) :
    roughTestIndicator (reciprocalGrid b q N i) L v.2 = 1 := by
  simp only [roughTestIndicator, if_pos (shifted_buchstab_mesh_bin_rough_test hT hv)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem shifted_buchstab_mesh_bin_le_ambient_rough_test
    {T : Finset ℕ} (hT : ∀ u ∈ T, 0 < u) {b q L : ℝ} {N i : ℕ}
    (A : Finset (ℕ × ℕ)) (μ : ℕ → ℝ)
    (hsub : shiftedBuchstabMeshBin T b q L N i ⊆ A)
    (hμ : ∀ v ∈ A, 0 ≤ μ (shiftedPairIndex v)) :
    (∑ v ∈ shiftedBuchstabMeshBin T b q L N i, μ (shiftedPairIndex v)) ≤
      ∑ v ∈ A, μ (shiftedPairIndex v)*roughTestIndicator (reciprocalGrid b q N i) L v.2 := by
  apply weighted_subset_le_test_sum hsub _ _ hμ
  · intro v hv
    unfold roughTestIndicator
    split <;> norm_num
  · intro v hv
    exact shifted_buchstab_mesh_bin_rough_indicator hT hv
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem shifted_buchstab_balanced_le_ambient_prime_test
    {T : Finset ℕ} (hT : ∀ u ∈ T, 0 < u) {b q L : ℝ}
    (A : Finset (ℕ × ℕ)) (μ : ℕ → ℝ)
    (hsub : shiftedBuchstabBalancedPairs T b q L ⊆ A)
    (hμ : ∀ v ∈ A, 0 ≤ μ (shiftedPairIndex v))
    (hprime : ∀ v ∈ shiftedBuchstabBalancedPairs T b q L, v.2.Prime) :
    (∑ v ∈ shiftedBuchstabBalancedPairs T b q L, μ (shiftedPairIndex v)) ≤
      ∑ v ∈ A, μ (shiftedPairIndex v)*
        ((if v.1.Prime then 1 else 0)*(if v.2.Prime then 1 else 0)) := by
  apply weighted_subset_le_test_sum hsub _ _ hμ
  · intro v hv
    positivity
  · intro v hv
    have hp := shifted_buchstab_pair_properties T (exp (b*L)) hT
      (mem_shifted_buchstab_balanced_pairs.mp hv).1
    simp only [if_pos hp.1, if_pos (hprime v hv), mul_one]
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mixed_clean_event_sum_reencode {S G : Type*} [Fintype S] [Fintype G]
    [dG : DecidableEq G] {Ps : S → Finset ℕ} {J ell B : ℕ} {P : G → Finset ℕ}
    [∀ g (p : P g), NeZero p.val]
    (C : G → Finset (Fin J)) (k : ℤ) (d : PhysicalSharedLists Ps J)
    (ω : PhysicalAuxLabels P C → ℝ) (μ : ∀ g, P g → ℝ) (ρ : ℝ) (V : G → ℝ)
    (Θ : PhysicalAuxLabels P C → (∀ g, Fin (cleanFullSharedSlots (ell := ell) C g)ᶜ.card → P g) → ℂ)
    (f : PhysicalAuxLabels P C → CleanFullMemoryState P J ell B → ℂ)
    (hf : ∀ aux, ProductMemorySymmetric (f aux))
    (x : CleanFullMemoryState P J ell B) :
    let τ := fullActivePermutation (cleanPhysicalSlotChange C)
    let y := τ x
    let Sp := fun g => physicalFullSharedIndices (ell := ell) (C g)
    let Sc := cleanFullSharedSlots (ell := ell) C
    let cp := (productActiveMemorySplit Sp B y).1
    let sp := (productActiveMemorySplit Sp B y).2
    let cc := (productActiveMemorySplit Sc B x).1
    let sc := (productActiveMemorySplit Sc B x).2
    (∑ e : FullActiveEdgeEvent (fun g (p : P g) => p.val) Sp B
        (fun _ => PhysicalAuxLabels P C) (physicalMixedEdgeDelta C k d) (physicalMixedEdgeD C d) y,
      (fullActiveEdgeEventWeight (fun g (p : P g) => p.val) Sp B
        (fun _ => PhysicalAuxLabels P C) (physicalMixedEdgeDelta C k d) (physicalMixedEdgeD C d)
        (fun _ => ω) μ ρ V y e : ℂ) *
      (if ∀ g, (e.2 g).1 = ∅ ∧ (e.2 g).2.1 = ∅ then
        Θ e.1 (physicalCleanFreshEquiv (fun g => ↥(P g)) C (fun g =>
          (unrestrictedJointEventTarget (fun g (p : P g) => p.val)
            (physicalMixedEdgeDelta C k d cp e.1) (physicalMixedEdgeD C d cp e.1)
            (fun g => (Sp g)ᶜ.card) B sp e.2 g).1)) else 0) *
      f e.1 (τ.symm (fullActiveEdgeEventTarget (fun g (p : P g) => p.val) Sp B
        (fun _ => PhysicalAuxLabels P C) (physicalMixedEdgeDelta C k d) (physicalMixedEdgeD C d) y e))) =
    ∑ e : FullActiveEdgeEvent (fun g (p : P g) => p.val) Sc B
        (fun _ => PhysicalAuxLabels P C) (canonicalMixedEdgeDelta C k d) (canonicalMixedEdgeD C d) x,
      (fullActiveEdgeEventWeight (fun g (p : P g) => p.val) Sc B
        (fun _ => PhysicalAuxLabels P C) (canonicalMixedEdgeDelta C k d) (canonicalMixedEdgeD C d)
        (fun _ => ω) μ ρ V x e : ℂ) *
      (if ∀ g, (e.2 g).1 = ∅ ∧ (e.2 g).2.1 = ∅ then
        Θ e.1 (fun g => (unrestrictedJointEventTarget (fun g (p : P g) => p.val)
          (canonicalMixedEdgeDelta C k d cc e.1) (canonicalMixedEdgeD C d cc e.1)
          (fun g => (Sc g)ᶜ.card) B sc e.2 g).1) else 0) *
      f e.1 (fullActiveEdgeEventTarget (fun g (p : P g) => p.val) Sc B
        (fun _ => PhysicalAuxLabels P C) (canonicalMixedEdgeDelta C k d) (canonicalMixedEdgeD C d) x e) := by
  cases Subsingleton.elim dG (Classical.typeDecidableEq G)
  intro τ y Sp Sc cp sp cc sc
  have hsym (a : PhysicalAuxLabels P C) : ProductMemorySymmetric (fun z => f a (τ.symm z)) :=
    fullActivePermutation_symmetric (fun g => (cleanPhysicalSlotChange C g).symm) (f a) (hf a)
  have hp := full_active_clean_event_sum (fun g (p : P g) => p.val) Sp B
    (fun _ => PhysicalAuxLabels P C) (physicalMixedEdgeDelta C k d) (physicalMixedEdgeD C d)
    (fun _ => ω) μ ρ V (fun _ a fresh => Θ a (physicalCleanFreshEquiv (fun g => ↥(P g)) C fresh))
    (fun _ a z => f a (τ.symm z)) (fun _ a => hsym a) y
  have hc := full_active_clean_event_sum (fun g (p : P g) => p.val) Sc B
    (fun _ => PhysicalAuxLabels P C) (canonicalMixedEdgeDelta C k d) (canonicalMixedEdgeD C d)
    (fun _ => ω) μ ρ V (fun _ a fresh => Θ a fresh) (fun _ => f) (fun _ => hf) x
  dsimp only at hp hc
  refine Eq.trans ?_ (hp.trans (Eq.trans ?_ (hc.symm.trans ?_)))
  · apply sum_congr
    · exact congrArg (fun i : Fintype _ => @Finset.univ _ i) (Subsingleton.elim _ _)
    · intro e _
      split_ifs <;> rfl
  ·
    rw [show productTotalMemory y = productTotalMemory x from rfl]
    split_ifs
    · apply sum_congr rfl
      intro a _
      have hd : physicalMixedEdgeDelta C k d cp a = canonicalMixedEdgeDelta C k d cc a :=
        physical_mixed_clean_delta_reencode C d x a k
      change (ω a : ℂ) * (∏ g, (unrestrictedBoundedCleanFactor _ (physicalMixedEdgeDelta C k d cp a g) ρ (sp g) : ℂ)) * _ =
        (ω a : ℂ) * (∏ g, (unrestrictedBoundedCleanFactor _ (canonicalMixedEdgeDelta C k d cc a g) ρ (sc g) : ℂ)) * _
      rw [hd]
      have hfactor : (∏ g, (unrestrictedBoundedCleanFactor (fun p : P g => p.val)
          (canonicalMixedEdgeDelta C k d cc a g) ρ (sp g) : ℂ)) =
        ∏ g, (unrestrictedBoundedCleanFactor (fun p : P g => p.val)
          (canonicalMixedEdgeDelta C k d cc a g) ρ (sc g) : ℂ) := by
        apply prod_congr rfl
        intro g _
        rfl
      rw [hfactor]
      congr 1
      let F := fun fresh : (∀ g, Fin (Sc g)ᶜ.card → P g) => Θ a fresh *
        f a ((productActiveMemorySplit Sc B).symm (cc, fun g =>
          unrestrictedBoundedCleanTarget (fun p : P g => p.val)
            (canonicalMixedEdgeDelta C k d cc a g) (sc g) (fresh g)))
      have hsum := physical_clean_fresh_weighted_sum (fun g => ↥(P g)) C μ F
      simp only [F, ← mul_assoc] at hsum
      refine Eq.trans ?_ hsum
      apply sum_congr rfl
      intro fresh _
      congr 1
      have hr := physical_clean_reassemble_fresh C x
        (fun g => (unrestrictedBoundedCleanTarget (fun p : P g => p.val)
          (canonicalMixedEdgeDelta C k d cc a g) (sc g) ((physicalCleanFreshEquiv (fun g => ↥(P g)) C fresh) g)).2) fresh
      change _ = τ _ at hr
      rw [show (productActiveMemorySplit Sp B).symm (_, fun g =>
          unrestrictedBoundedCleanTarget (fun p : P g => p.val)
            (canonicalMixedEdgeDelta C k d cc a g) (sp g) (fresh g)) = _ from hr]
      rw [Equiv.symm_apply_apply]
      rfl
    · rfl
  · apply sum_congr
    · exact congrArg (fun i : Fintype _ => @Finset.univ _ i) (Subsingleton.elim _ _)
    · intro e _
      split_ifs <;> rfl
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mixed_clean_fixed_aux_pairing {S G : Type*}
    [Fintype S] [Fintype G] [DecidableEq S] [DecidableEq G]
    {Ps : S → Finset ℕ} {P : G → Finset ℕ} {J ell B : ℕ}
    [∀ p : PhysicalPrime Ps, NeZero p.2.val] [∀ g (p : P g), NeZero p.val]
    (C : G → Finset (Fin J)) (k : ℤ) (a : PhysicalAuxLabels P C)
    (μ : ∀ g, P g → ℝ) (ρ : ℝ) (V : G → ℝ)
    (Vs : S → ℝ) (hVs : ∀ s, 0 < Vs s) (q : ℝ)
    (W : CleanFullMemoryState P J ell B → ℝ)
    (smallAux : PhysicalAuxLabels Ps (fun _ => (∅ : Finset (Fin J))))
    (initial : ∀ g, Finset (P g))
    (Ψ : ∀ d x, PhysicalResidues Ps →
      PhysicalSmallBigFullEvent (fun g (p : P g) => p.val)
        (fun g => physicalFullSharedIndices (ell := ell) (C g)) B
        (fun d c => physicalMixedEdgeDelta C k d c a)
        (fun d c => physicalMixedEdgeD C d c a) d x → ℂ)
    (sourceGate targetGate u F : PhysicalSmallBigState Ps J ell
      (CleanFullMemoryState P J ell B) → ℂ) :
    let n := fun g (p : P g) => p.val
    let shared := fun g => physicalFullSharedIndices (ell := ell) (C g)
    let Δ := fun d c => physicalMixedEdgeDelta C k d c a
    let D := fun d c => physicalMixedEdgeD C d c a
    let kbig := fun c => physicalMixedBigStep C k c a
    (∑ s, (physicalSmallBigMeasure Vs W s : ℂ) * (starRingEnd ℂ) (u s) *
      physicalSmallBigFullPhasedAction n shared B Δ D μ ρ V kbig Vs q
        (physicalSmallBigEndpointPhase (PhysicalSmallBigFullEvent n shared B Δ D)
          (physicalSmallBigFullTarget n shared B Δ D)
          (fun r d x e => physicalSmallBigCleanInitialPhase n shared B Δ D initial Ψ d x r e)
          (fun x => kbig (productActiveMemorySplit shared B x).1) sourceGate targetGate) F s) =
      ∑ d, ∑ r, ∑ x, (W x : ℂ) *
        (starRingEnd ℂ) (physicalSmallBigCondition Vs q (fun s => sourceGate s * u s) d x r) *
        fullActiveExternalCoefficientAction n shared B (fun _ => Unit)
          (fun c _ => Δ d c) (fun c _ => D d c) (fun _ _ => 1) μ ρ V
          (fun c _ => physicalResidueTranslationEquiv (P := Ps)
            (kbig c * (physicalSharedProduct d : ℕ)))
          (physicalSmallBigCleanInitialPhase n shared B Δ D initial Ψ d)
          (physicalSmallBigCondition Vs q (fun s => targetGate s * F s) d) x r := by
  exact physical_small_big_clean_initial_pairing (fun g (p : P g) => p.val)
    (fun g => physicalFullSharedIndices (ell := ell) (C g)) B
    (fun d c => physicalMixedEdgeDelta C k d c a) (fun d c => physicalMixedEdgeD C d c a)
    μ ρ V (fun c => physicalMixedBigStep C k c a) Vs hVs q W smallAux initial Ψ sourceGate targetGate u F
end Bounty
end
section
open Finset
open scoped ComplexConjugate
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def TypeIIFreeShiftConditions (E N : Finset ℕ) (y : TypeIIShiftIndex) : Prop :=
  0 < y.2.1.1 ∧ y.1.1 ≠ 0 ∧ y.1.2 = y.2.2.1 * y.2.1.2 ∧
  (y.1.2 : ℤ) + y.1.1 = (y.2.1.1 : ℤ) * y.2.2.2 ∧
  0 < typeIIRecoveredE y ∧ 0 < typeIIRecoveredN y ∧
  (typeIIRecoveredE y).toNat ∈ E ∧ (typeIIRecoveredN y).toNat ∈ N
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def typeIIFreeDeterminantSlice (E N M H Z : Finset ℕ)
    (k : ℤ) : Finset TypeIIShiftIndex := by
  classical
  exact ((({k} : Finset ℤ) ×ˢ Z) ×ˢ ((M ×ˢ H) ×ˢ (M ×ˢ H))).filter
    (TypeIIFreeShiftConditions E N)
end Bounty
end
end
