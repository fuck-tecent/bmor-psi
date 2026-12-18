import Conjectures.Erdos.P1057.Part056

universe u uA uE uF uG uJ uK uP uX uY v w z

section
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_separated_finite_test_large_P (c L : ℝ) (r jStar : ℕ) (R E X : ℝ)
    (S : Finset ℕ) (G : ℕ → ℂ) (hS : ∀ u ∈ S, (u : ℝ) ≤ X)
    (take : Fin ((candidateQIndices c L).card*r) → Bool) (p : ℕ) (hp : X < (p : ℝ))
    (ξ : ActiveAllocationIndex (candidateAllocationActive c L r jStar) → ℝ) :
    candidateSeparatedAllocationIntegrand c L r jStar R take
      (fun e n => candidateBoxFiniteTest L E S G e (p*n)) ξ = 0 := by
  classical
  unfold candidateSeparatedAllocationIntegrand
  have hz : (∑ e ∈ orderedSlotProductSupport
      (fun slot : CandidateTakenSlot c L r take => candidateQSlotChoices c L r jStar slot.val),
      ∑ n ∈ orderedSlotProductSupport
        (fun slot : CandidateRemainingSlot c L r take => candidateQSlotChoices c L r jStar slot.val),
      candidateTakenComplexCoefficient c L r jStar take
        (candidateAllocationFourierTwist c L r jStar take ξ) e *
      candidateRemainingComplexCoefficient c L r jStar take
        (candidateAllocationFourierTwist c L r jStar take ξ) n *
      candidateBoxFiniteTest L E S G e (p*n)) = 0 := by
    apply sum_eq_zero
    intro e he
    apply sum_eq_zero
    intro n hn
    have hepos := candidate_taken_product_support_pos c L r jStar take he
    have hnpos : 0 < n := by
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hn
      apply Nat.pos_of_ne_zero
      exact prod_ne_zero_iff.mpr (fun slot _ =>
        candidate_Q_slot_nonzero c L r jStar slot.val (x slot).property)
    rw [candidate_box_finite_test_large_P L E X S G hS e p n hepos hnpos hp,mul_zero]
  rw [hz,mul_zero,zero_mul]
end Bounty
end
section
open Finset Filter
namespace Bounty
end Bounty
end
section
open Finset Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_candidate_unbalanced_rough_finite_bins_upper_uniform_precision
    {ι : Type*} [Fintype ι]
    (hZ : PrimitiveZeroFreeHalfPlane) {c q : ℝ} {r : ℕ}
    {γ a v M : ι → ℝ}
    (hc : 0 < c) (hr : 0 < r) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hcenter : (11 / 5 : ℝ) * (r : ℝ) * c = 1)
    (hγ : ∀ i, 0 < γ i) (ha : ∀ i, 0 < a i) (hav : ∀ i, a i ≤ v i)
    (hvhalf : ∀ i, v i < 1 / 2) (hvγ : ∀ i, v i < 1 - γ i)
    (hM : ∀ i, 0 ≤ M i)
    (hdensity : ∀ i, ∀ α ∈ Set.Icc (a i) (v i), buchstabDensity (γ i) (1 - α) ≤ M i) :
    ∃ J : ℕ, ∀ S : ℝ, 0 ≤ S → ∀ jStar : ℕ, J < jStar → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ L : ℝ in atTop,
        ∀ (F : ι → Finset (ℕ × ℕ)) (u : ι → ℕ × ℕ → ℕ),
        (∀ i, ∀ w ∈ F i, u i w ∈ arithmeticProductWindow 1 (Real.exp L) ∧
          w.1 ∈ primeBand (Real.exp (a i * L)) (Real.exp (v i * L)) ∧
          w.1 * w.2 = 2 * u i w + 1) →
        (∑ i, ∑ w ∈ F i, candidateCoefficient c L q r jStar (u i w) *
          roughTestLogarithmicProxy (γ i) L S w.2) ≤
          (shiftedSieveRatioConstant * (∑ i, M i * Real.log (v i / a i)) + ε) *
            candidateCoefficientWindowMass c L q r jStar / L := by
  classical
  have hbins := fun i => exists_candidate_unbalanced_rough_bin_upper_uniform_precision
    hZ hc hr hq0 hq1 hcenter (hγ i) (ha i) (hav i) (hvhalf i) (hvγ i)
    (hM i) (hdensity i)
  choose Js hJs using hbins
  refine ⟨Finset.univ.sup Js, ?_⟩
  intro S hS jStar hj ε hε
  let δ := ε / ((Fintype.card ι : ℝ) + 1)
  have hden : 0 < (Fintype.card ι : ℝ) + 1 := by positivity
  have hδ : 0 < δ := div_pos hε hden
  have hδeq : ((Fintype.card ι : ℝ) + 1) * δ = ε := by
    dsimp [δ]
    field_simp
  have hδerror : (Fintype.card ι : ℝ) * δ ≤ ε := by nlinarith
  have hbinEvent := fun i => hJs i S hS jStar
    (lt_of_le_of_lt (Finset.le_sup (Finset.mem_univ i)) hj) δ hδ
  have hEvent := Filter.eventually_all.mpr hbinEvent
  filter_upwards [hEvent, eventually_gt_atTop (0 : ℝ)] with L hbound hL
  intro F u hdata
  have hX : 0 ≤ candidateCoefficientWindowMass c L q r jStar := by
    apply sum_nonneg
    intro n hn
    exact candidate_coefficient_nonneg c L hq0 r jStar n
  have hsum :
      (∑ i, (shiftedSieveRatioConstant * M i * Real.log (v i / a i) + δ)) =
        shiftedSieveRatioConstant * (∑ i, M i * Real.log (v i / a i)) +
          (Fintype.card ι : ℝ) * δ := by
    simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
    rw [mul_sum]
    congr 1
    apply sum_congr rfl
    intro i hi
    ring
  calc
    (∑ i, ∑ w ∈ F i, candidateCoefficient c L q r jStar (u i w) *
        roughTestLogarithmicProxy (γ i) L S w.2) ≤
        ∑ i, (shiftedSieveRatioConstant * M i * Real.log (v i / a i) + δ) *
          candidateCoefficientWindowMass c L q r jStar / L := by
      apply sum_le_sum
      intro i hi
      exact hbound i (F i) (u i) (hdata i)
    _ = (shiftedSieveRatioConstant * (∑ i, M i * Real.log (v i / a i)) +
          (Fintype.card ι : ℝ) * δ) * candidateCoefficientWindowMass c L q r jStar / L := by
      rw [← sum_div, ← sum_mul, hsum]
    _ ≤ (shiftedSieveRatioConstant * (∑ i, M i * Real.log (v i / a i)) + ε) *
          candidateCoefficientWindowMass c L q r jStar / L := by
      apply div_le_div_of_nonneg_right _ hL.le
      exact mul_le_mul_of_nonneg_right (by linarith [hδerror]) hX
end Bounty
end
section
open Finset Filter
open scoped Classical
namespace Bounty
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalPrimePairError {G : Type*} [Fintype G] [DecidableEq G]
    {J ell : ℕ} (P : G → Finset ℕ) (V : G → ℝ) (probes : G → Finset (Fin J))
    (r t : Finset G) (hrt : Disjoint r t) (Q : ℕ) (h ξ : ℝ)
    (i : RepeatedBigPrimePatternIndex (ell := ell) probes r t)
    (aux : PhysicalAuxLabels P (repeatedBigPrimePatternCut probes r t i))
    (a b : ℝ) (w z : ℕ) : ℂ :=
  let C := repeatedBigPrimePatternCut probes r t i
  physicalFullPairCorrelation P C V (1/2) w z
      (physicalOriginalPrimePairCoefficient P V probes r t hrt Q h ξ i aux a b w z) -
    (markedDivisorWeight univ P (1/2) V (fun g => ell + (C g).card) (w : ℤ) : ℂ) *
    (markedDivisorWeight univ P (1/2) V (fun g => ell + (C g).card) (z : ℤ) : ℂ) *
    groupMarkedAverage P (fun g => ell + (C g).card) (w : ℤ) (fun u =>
      groupMarkedAverage P (fun g => ell + (C g).card) (z : ℤ)
        (physicalUnsharedPrimePairCoefficient P V probes r t hrt Q h ξ i aux a b w z u))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_prime_pair_error_bound {G : Type*} [Fintype G] [dG : DecidableEq G]
    {J ell : ℕ} (P : G → Finset ℕ) (V : G → ℝ) (probes : G → Finset (Fin J))
    (hprime : ∀ g p, p ∈ P g → p.Prime)
    (hdis : Pairwise (fun g h => Disjoint (P g) (P h)))
    (hV : ∀ g, 0 < V g) (hMass : ∀ g, ∑ p ∈ P g, 1/(p : ℝ) = V g)
    (r t : Finset G) (hrt : Disjoint r t) (Q : ℕ) (h ξ : ℝ) (hξ : 0 < ξ)
    (i : RepeatedBigPrimePatternIndex (ell := ell) probes r t)
    (aux : PhysicalAuxLabels P (repeatedBigPrimePatternCut probes r t i))
    (a b : ℝ) {w z : ℕ} (hw : 0 < w) (hz : 0 < z)
    {Pmin ε : ℝ} (hPmin : 0 < Pmin) (hp : ∀ g (p : P g), Pmin ≤ (p.val : ℝ))
    (herror :
      let C := repeatedBigPrimePatternCut probes r t i
      let H := repeatedBigPrimePatternBound probes r t Q ξ i
      (∑ g, (J - (C g).card : ℕ) *
        (Real.log w / Real.log 2 + Real.log z / Real.log 2 + J) / (V g * Pmin)) *
        (H + H / (1/2 : ℝ) ^ (2 * ∑ g : G, (J - (C g).card))) ≤ ε) :
    let C := repeatedBigPrimePatternCut probes r t i
    ‖physicalPrimePairError P V probes r t hrt Q h ξ i aux a b w z‖ ≤
      (markedDivisorWeight univ P (1/2) V (fun g => ell + (C g).card) (w : ℤ) *
        markedDivisorWeight univ P (1/2) V (fun g => ell + (C g).card) (z : ℤ)) * ε := by
  cases Subsingleton.elim dG (Classical.typeDecidableEq G)
  dsimp only at herror ⊢
  apply (physical_prime_pair_comparison P probes hprime hdis V hV hMass
    (by norm_num : (0 : ℝ) < 1/2) (by norm_num : (1/2 : ℝ) ≤ 1)
    r t hrt Q h ξ hξ i aux a b hw hz hPmin hp).trans
  apply mul_le_mul_of_nonneg_left herror
  exact mul_nonneg
    (marked_divisor_weight_nonneg univ P (by norm_num) V _ (fun g _ => (hV g).le) _)
    (marked_divisor_weight_nonneg univ P (by norm_num) V _ (fun g _ => (hV g).le) _)
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalRootPrimeKernel
    {G : Type*} [Fintype G] [DecidableEq G] {J ell : ℕ}
    (P : G → Finset ℕ) (V : G → ℝ) (probes : G → Finset (Fin J))
    (r t : Finset G) (hrt : Disjoint r t) (Q : ℕ) (h ξ : ℝ)
    (i : RepeatedBigPrimePatternIndex (ell := ell) probes r t)
    (L R : PhysicalMarkLists P J ell)
    (aux : PhysicalAuxLabels P (repeatedBigPrimePatternCut probes r t i)) : ℂ :=
  repeatedBigPrimePatternWeight probes r t i *
    repeatedBigPrimePatternKernel P V probes r t hrt Q h
      (fun U : Finset (RepeatedBigFlatIndex G J ell) =>
        primeProductRetainedCells (fun j : U => P j.val.1) (fun j => V j.val.1) h ξ)
      i (fun g s => L g s) (fun g s => R g s) aux
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalFixedAuxPositionClosure {G : Type*} [Fintype G]
    (P : G → Finset ℕ) {J : ℕ} (C : G → Finset (Fin J)) (ell : ℕ)
    (k : ℤ) (aux : PhysicalAuxLabels P C) (S : Finset ℤ) : Finset ℤ :=
  univ.biUnion (fun L : PhysicalMarkLists P J ell =>
    S.image (fun w => (physicalSharedFactor C L : ℤ) * w) ∪
    S.image (fun w => (physicalSharedFactor C L : ℤ) *
      (w + k * (physicalFreeFactor C aux : ℕ))))
section
variable
  {G : Type*}
  [sharedInstance1 : Fintype G]
  (P : G → Finset ℕ)
  {J ell : ℕ}
  (C : G → Finset (Fin J))
  (k : ℤ)
  (aux : PhysicalAuxLabels P C)
include G sharedInstance1 P J ell C k aux
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_fixed_aux_position_coverage  (S : Finset ℤ)
    (L : PhysicalMarkLists P J ell) {w : ℤ} (hw : w ∈ S) :
    (physicalSharedFactor C L : ℤ) * w ∈ physicalFixedAuxPositionClosure P C ell k aux S ∧
    (physicalSharedFactor C L : ℤ) * (w + k * (physicalFreeFactor C aux : ℕ)) ∈
      physicalFixedAuxPositionClosure P C ell k aux S := by
  constructor
  · exact mem_biUnion.mpr ⟨L, mem_univ _, mem_union_left _ (mem_image.mpr ⟨w, hw, rfl⟩)⟩
  · exact mem_biUnion.mpr ⟨L, mem_univ _, mem_union_right _ (mem_image.mpr ⟨w, hw, rfl⟩)⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_fixed_aux_closure_subset_iff  (S positions : Finset ℤ) :
    physicalFixedAuxPositionClosure P C ell k aux S ⊆ positions ↔
    ∀ (L : PhysicalMarkLists P J ell) w, w ∈ S →
      (physicalSharedFactor C L : ℤ) * w ∈ positions ∧
      (physicalSharedFactor C L : ℤ) * (w + k * (physicalFreeFactor C aux : ℕ)) ∈ positions := by
  constructor
  · intro h L w hw
    have hc := physical_fixed_aux_position_coverage P C k aux S L hw
    exact ⟨h hc.1, h hc.2⟩
  · intro h n hn
    obtain ⟨L, _, hn⟩ := mem_biUnion.mp hn
    rcases mem_union.mp hn with hn | hn
    · obtain ⟨w, hw, rfl⟩ := mem_image.mp hn
      exact (h L w hw).1
    · obtain ⟨w, hw, rfl⟩ := mem_image.mp hn
      exact (h L w hw).2
end
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_harmonic_dyadic_support {t : ℝ} (h : typeIIHarmonicDyadic t ≠ 0) :
    t ∈ Set.Ioo (1/2) 2 := by
  apply typeII_smooth_dyadic_support
  intro hz
  exact h (by simp only [typeIIHarmonicDyadic, hz, mul_zero])
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def harmonicPositiveSupport (Z : ℝ) (k : ℤ) (d : ℕ) : Finset ℤ :=
  (Icc 1 ⌊2*Z*(d : ℝ)⌋).filter
    (fun w => Z*(d : ℝ)/2 < (w : ℝ) ∧ 0 < w + k*(d : ℤ))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mem_harmonic_positive_support {Z : ℝ} {k w : ℤ} {d : ℕ}
    (hw : w ∈ harmonicPositiveSupport Z k d) :
    0 < w ∧ Z*(d : ℝ)/2 < (w : ℝ) ∧ (w : ℝ) ≤ 2*Z*(d : ℝ) ∧
      0 < w + k*(d : ℤ) := by
  have h := mem_filter.mp hw
  have hi := mem_Icc.mp h.1
  exact ⟨by omega, h.2.1, (Int.le_floor.mp hi.2), h.2.2⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem original_harmonic_test_support
    (P : Finset ℕ) (α₀ β₀ γ₀ α₁ β₁ γ₁ : ℕ → ℂ)
    {Z : ℝ} (hZ : 0 < Z) (k : ℤ) {d : ℕ} (hd : 0 < d) (w : ℤ)
    (h : (typeIIHarmonicDyadic ((w : ℝ)/(Z*(d : ℝ))) : ℂ) * (w : ℂ)⁻¹ *
      (starRingEnd ℂ) (positiveInvariantEndpoint P α₀ β₀ γ₀ w) *
      positiveInvariantEndpoint P α₁ β₁ γ₁ (w+k*(d : ℤ)) ≠ 0) :
    w ∈ harmonicPositiveSupport Z k d := by
  have hψ : typeIIHarmonicDyadic ((w : ℝ)/(Z*(d : ℝ))) ≠ 0 := by
    intro hz
    apply h
    simp only [hz, Complex.ofReal_zero, zero_mul]
  have hs := typeII_harmonic_dyadic_support hψ
  have hZd : 0 < Z*(d : ℝ) := mul_pos hZ (by exact_mod_cast hd)
  have hlo : Z*(d : ℝ)/2 < (w : ℝ) := by
    have hh := (lt_div_iff₀ hZd).mp hs.1
    linarith
  have hhi : (w : ℝ) < 2*Z*(d : ℝ) := by
    have hh := (div_lt_iff₀ hZd).mp hs.2
    linarith
  have hwpos : 0 < w := by
    have : 0 < (w : ℝ) := lt_trans (half_pos hZd) hlo
    exact_mod_cast this
  have htpos : 0 < w+k*(d : ℤ) := by
    apply positive_invariant_endpoint_nonzero P α₁ β₁ γ₁
    intro hz
    exact h (by rw [hz, mul_zero])
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, Int.le_floor.mpr hhi.le⟩, hlo, htpos⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem harmonic_positive_support_upper_shift {Z : ℝ} (k : ℤ) {d : ℕ}
    (hk : |(k : ℝ)| ≤ Z) {w : ℤ} (hw : w ∈ harmonicPositiveSupport Z k d) :
    (w + k*(d : ℤ) : ℤ) ≤ ⌊3*Z*(d : ℝ)⌋ := by
  have hs := mem_harmonic_positive_support hw
  apply Int.le_floor.mpr
  have hh := mul_le_mul_of_nonneg_right (le_trans (le_abs_self (k : ℝ)) hk)
    (Nat.cast_nonneg d : (0 : ℝ) ≤ d)
  push_cast
  linarith [hs.2.2.1]
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalFreePrimePairError {G : Type*} [Fintype G] [DecidableEq G]
    {J ell : ℕ} (P : G → Finset ℕ) (V : G → ℝ) (probes : G → Finset (Fin J))
    (r t : Finset G) (hrt : Disjoint r t) (Q : ℕ) (h ξ : ℝ)
    (i : RepeatedBigPrimePatternIndex (ell := ell) probes r t)
    (aux : PhysicalAuxLabels P (repeatedBigPrimePatternCut probes r t i))
    (a b : ℝ) (w z : ℕ) : ℂ :=
  let marks := fun g => ell + (repeatedBigPrimePatternCut probes r t i g).card
  groupMarkedAverage P marks (w : ℤ) (fun u => groupMarkedAverage P marks (z : ℤ)
      (physicalUnsharedPrimePairCoefficient P V probes r t hrt Q h ξ i aux a b w z u)) -
    groupMarkedAverage P marks (w : ℤ) (fun u => groupMarkedAverage P marks (z : ℤ)
      (physicalFreePrimePairCoefficient P V probes r t hrt Q h ξ i aux a b w z u))
section
variable
  {G : Type*}
  [sharedInstance1 : Fintype G]
  [dG : DecidableEq G]
  {J ell : ℕ}
  (P : G → Finset ℕ)
  (V : G → ℝ)
  (probes : G → Finset (Fin J))
  (r t : Finset G)
  (hrt : Disjoint r t)
  (Q : ℕ)
  (h ξ : ℝ)
include G sharedInstance1 dG J ell P V probes r t hrt Q h ξ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_free_prime_pair_error_zero
    (i : RepeatedBigPrimePatternIndex (ell := ell) probes r t)
    (aux : PhysicalAuxLabels P (repeatedBigPrimePatternCut probes r t i))
    (a b : ℝ) (n k : ℤ)
    (hn : ∀ p ∈ physicalFreePrimeSet (repeatedBigPrimePatternCut probes r t i) aux,
      ¬ (p : ℤ) ∣ n) :
    physicalFreePrimePairError P V probes r t hrt Q h ξ i aux a b
      n.natAbs (n + k * (physicalFreeFactor (repeatedBigPrimePatternCut probes r t i) aux : ℕ)).natAbs = 0 := by
  cases Subsingleton.elim dG (Classical.typeDecidableEq G)
  unfold physicalFreePrimePairError
  apply sub_eq_zero.mpr
  exact physical_marked_pair_aux_restriction_eq_signed _ aux n k hn _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_free_prime_pair_error_norm_le  (hξ : 0 < ξ)
    (i : RepeatedBigPrimePatternIndex (ell := ell) probes r t)
    (aux : PhysicalAuxLabels P (repeatedBigPrimePatternCut probes r t i))
    (a b : ℝ) (w z : ℕ) :
    ‖physicalFreePrimePairError P V probes r t hrt Q h ξ i aux a b w z‖ ≤
      2 * repeatedBigPrimePatternBound probes r t Q ξ i := by
  cases Subsingleton.elim dG (Classical.typeDecidableEq G)
  unfold physicalFreePrimePairError
  dsimp only
  apply (norm_sub_le _ _).trans
  have hH := repeated_big_prime_pattern_bound_nonneg probes r t Q ξ i
  have hr := group_marked_pair_average_norm_le P _ (w : ℤ) (z : ℤ) _ hH
    (fun u v => physical_unshared_prime_pair_coefficient_norm_le
      P V probes r t hrt Q h ξ i aux a b w z hξ u.val v.val)
  have hf := group_marked_pair_average_norm_le P _ (w : ℤ) (z : ℤ) _ hH
    (fun u v => physical_free_prime_pair_coefficient_norm_le
      P V probes r t hrt Q h ξ i aux a b w z hξ u.val v.val)
  exact (add_le_add hr hf).trans_eq (by ring)
end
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
section Product
variable {N J ell n B : ℕ} {P : Fin N → Finset ℕ}
  (C : Fin n → Fin N → Finset (Fin J)) (cut : ℕ → Fin N → Finset (Fin J))
  (S : Finset (PhysicalSelectedData P ell C))
  (r : List (PhysicalFullTraceEntry (P := P) (ell := ell) (B := B) C))
end Product
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
end Bounty
end
section
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalSelectedCumulativeOffset
    {N J ell n : ℕ} {P : Fin N → Finset ℕ}
    (C : Fin n → Fin N → Finset (Fin J)) (k : Fin n → ℤ)
    (d : PhysicalSelectedData P ell C) : Fin (n + 1) → ℤ :=
  Fin.partialSum (fun j => k j *
    (physicalD (C j) (physicalPermuteLabels (d.2.2.1 j) (d.2.1 j.castSucc)) (d.1 j) : ℤ))
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section Sum
variable {N J ell n B : ℕ} {P : Fin N → Finset ℕ}
  [∀ g, ∀ p : ↥(P g), NeZero p.val]
  (C : Fin n → Fin N → Finset (Fin J)) (k : Fin n → ℤ)
  (β : (g : Fin N) → ↥(P g) → ℝ) (V : Fin N → ℝ) (ρ : ℝ) (hV : ∀ g, V g ≠ 0)
  (ω : ∀ j, SharedActiveLabels (fun g => ↥(P g))
    (fun g => physicalFullSharedIndices (ell := ell) (C j g)) → PhysicalAuxLabels P (C j) → ℝ)
  (retention : Fin (n + 1) → ℝ) (cut : ℕ → Fin N → Finset (Fin J))
  (S : Finset (PhysicalSelectedData P ell C)) (w : PhysicalSelectedData P ell C → ℂ)
end Sum
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section Support
variable {I : Type*} {N J ell n : ℕ} {P : Fin N → Finset ℕ}
  (V : Fin N → ℝ) (patterns : Finset I) (C : I → Fin N → Finset (Fin J))
  (ζ : ℕ → I → ℝ) (k : ℕ → I → ℤ)
  (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P (C i) → ℂ)
  (L : PhysicalMarkLists P J ell)
  (p : Fin (n + 1) → PhysicalEdgeLabels P J ell patterns C × PhysicalMarkLists P J ell)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_finite_return_scalar_edge_nonzero
    (h : physicalFiniteReturnScalar V patterns C ζ k K n L p ≠ 0) (j : Fin (n + 1)) :
    physicalBareLabeledScalar V patterns C (ζ (n - j.val)) (K (n - j.val)) (p j).1
      (finitePathMarks L p j.val) (finitePathMarks L p (j.val + 1)) ≠ 0 := by
  unfold physicalFiniteReturnScalar physicalBareReturnScalar at h
  split_ifs at h with he
  · unfold physicalBareWalkScalar at h
    have hj := (prod_ne_zero_iff.mp h) j.val (mem_range.mpr j.isLt)
    have ha : finitePathLabels p j.val = (p j).1 := by
      simp only [finitePathLabels, dif_pos j.isLt]
    simpa only [Nat.add_sub_cancel, ha] using hj
  · exact (h rfl).elim
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_finite_return_scalar_selected_lists
    (h : physicalFiniteReturnScalar V patterns C ζ k K n L p ≠ 0) :
    ∀ j : Fin (n + 1),
      physicalListAdmissible (C ((physicalPathSelectedEquiv patterns C (L, p)).1 j).val)
        ((physicalPathSelectedEquiv patterns C (L, p)).2.1 j)
        (physicalPermuteLabels ((physicalPathSelectedEquiv patterns C (L, p)).2.2.2.1 j)
          ((physicalPathSelectedEquiv patterns C (L, p)).2.2.1 j.castSucc))
        (physicalPermuteLabels ((physicalPathSelectedEquiv patterns C (L, p)).2.2.2.2 j)
          ((physicalPathSelectedEquiv patterns C (L, p)).2.2.1 j.succ)) := by
  intro j
  rw [physical_path_selected_marks_eq_finite_path]
  change physicalListAdmissible (C (p j).1.2.2.1.val) (p j).1.2.2.2
    (physicalPermuteLabels (p j).1.1 (finitePathMarks L p j.val))
    (physicalPermuteLabels (p j).1.2.1 (finitePathMarks L p (j.val + 1)))
  by_contra hn
  exact physical_finite_return_scalar_edge_nonzero V patterns C ζ k K L p h j
    (physical_bare_scalar_zero_of_incompatible V patterns C (ζ (n - j.val))
      (K (n - j.val)) (p j).1 (finitePathMarks L p j.val) (finitePathMarks L p (j.val + 1)) hn)
end Support
end Bounty
end
section
open Finset
namespace Bounty
section Multipliers
variable {I : Type*} {N J ell n : ℕ} {P : Fin N → Finset ℕ}
  (patterns : Finset I) (C : I → Fin N → Finset (Fin J)) (k : ℕ → I → ℤ)
  (L : PhysicalMarkLists P J ell)
  (p : Fin (n + 1) → PhysicalEdgeLabels P J ell patterns C × PhysicalMarkLists P J ell)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_path_selected_multiplier_not_dvd_of_bounds
    (pmin : ℕ)
    (hk0 : ∀ t < n + 1, ∀ i ∈ patterns, k t i ≠ 0)
    (hshort : ∀ t < n + 1, ∀ i ∈ patterns, (k t i).natAbs < pmin)
    (hpool : ∀ g a, a ∈ P g → pmin ≤ a) :
    ∀ j : Fin (n + 1), ∀ g s,
      ¬ (((physicalPathSelectedEquiv patterns C (L, p)).2.2.1 j.castSucc g s).val : ℤ) ∣
        physicalPathSelectedMultiplier C k p j := by
  intro j g s
  apply nat_not_dvd_int_of_natAbs_lt
  · exact Int.natAbs_pos.mpr (hk0 (n - j.val) (by omega) _ (p j).1.2.2.1.property)
  · exact (hshort (n - j.val) (by omega) _ (p j).1.2.2.1.property).trans_le
      (hpool g _ ((physicalPathSelectedEquiv patterns C (L, p)).2.2.1 j.castSucc g s).property)
end Multipliers
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section Alignment
variable {I : Type*} {N J ell n : ℕ} {P : Fin N → Finset ℕ}
  [∀ a : PhysicalPrime P, NeZero a.2.val]
  {patterns : Finset I} (C : I → Fin N → Finset (Fin J)) (k : ℕ → I → ℤ)
  (L : PhysicalMarkLists P J ell)
  (p : Fin (n + 1) → PhysicalEdgeLabels P J ell patterns C × PhysicalMarkLists P J ell)
  (η : ℕ → ℝ) (β : PhysicalPrime P → ℝ) (V : Fin N → ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_finite_path_run_alignment (a : PhysicalPrime P) :
    ghostPhaseRunHistory
      (fun j => globalBirthFiniteActivity
        (physicalGroupBareFiniteActivity (physicalPathSelectedEquiv patterns C (L, p)).2.2.1 a.1) j a.2)
      (physicalResidueAbsoluteHit (physicalPathSelectedOffset C k L p) a.1 a.2)
      (fun j => η (globalBirthFiniteIndex (n + 1) j).val) (β a) (V a.1) (n + 1) =
    ghostPhaseRunHistory
      (fun j => decide (a ∈ physicalMarkedPrimes (finitePathMarks L p j)))
      (fun j => -(physicalBareOffset C k (finitePathLabels p) (finitePathMarks L p)
        (n + 1) j : ZMod a.2.val)) η (β a) (V a.1) (n + 1) := by
  apply ghost_phase_run_history_congr
  · intro j hj
    have hi : globalBirthFiniteIndex (n + 1) j = ⟨j, by omega⟩ :=
      global_birth_finite_index_at (⟨j, by omega⟩ : Fin (n + 2))
    simp only [globalBirthFiniteActivity, hi, physicalGroupBareFiniteActivity,
      physicalGroupPhaseActivity, physical_path_selected_marks_eq_finite_path,
      mem_physical_marked_primes]
  · intro j hj
    have hi : globalBirthFiniteIndex (n + 1) j = ⟨j, by omega⟩ :=
      global_birth_finite_index_at (⟨j, by omega⟩ : Fin (n + 2))
    simp only [physicalResidueAbsoluteHit, hi, physicalPathSelectedOffset]
  · intro j hj
    congr 1
    exact min_eq_left hj
end Alignment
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
section Fine
variable {N J ell n B : ℕ} {P : Fin N → Finset ℕ}
  (C : Fin n → Fin N → Finset (Fin J))
  (o : ℕ → PhysicalMarkObservation P ell C)
  (t : ℕ → PhysicalBoundedMarkState P J ell B)
  (h : PhysicalFineHistoryCoherent C o t)
  [Fintype (PhysicalSelectedData P ell C)]
include h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
omit [Fintype (PhysicalSelectedData P ell C)] in
theorem physical_coherent_selected_coefficient
    (ζ : Fin n → ℝ)
    (K : ∀ j, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P (C j) → ℂ)
    (a : ∀ j, PhysicalAuxLabels P (C j))
    (ha : ∀ j, o (4 * j.val + 2) = .inr (some ⟨j, a j⟩))
    (d : PhysicalSelectedData P ell C) (hd : physicalSelectedDataTest C d o t) :
    physicalSelectedCoefficient C ζ K d =
      ∏ j : Fin n, K j (t (4 * j.val + 1)).1 (t (4 * j.val + 2)).1 (a j) *
        physicalPhase (ζ j) (physicalD (C j) (t (4 * j.val + 1)).1 (a j)) := by
  apply prod_congr rfl
  intro j _
  have hs := physical_coherent_selected_source_marks C o t h d hd j
  have he := ((physical_selected_data_test_iff_four C d o t).mp hd).2.2.1 j
  have haux : d.1 j = a j := by
    have hh := Option.some.inj (Sum.inr.inj (he.1.symm.trans (ha j)))
    exact eq_of_heq (Sigma.mk.inj_iff.mp hh).2
  rw [hs, ← he.2, haux]
end Fine
end Bounty
end
section
open Finset Filter
open scoped Topology
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def balancedPairWindow (κ L : ℝ) (v : ℕ × ℕ) : Prop :=
  Real.exp (((1/2 : ℝ)-2*κ)*L) ≤ (v.1 : ℝ) ∧
  (v.1 : ℝ) ≤ Real.exp (((1/2 : ℝ)+2*κ)*L) ∧
  Real.exp (((1/2 : ℝ)-2*κ)*L) ≤ (v.2 : ℝ) ∧
  (v.2 : ℝ) ≤ Real.exp (((1/2 : ℝ)+2*κ)*L) ∧
  Real.exp L ≤ ((v.1*v.2 : ℕ) : ℝ) ∧ ((v.1*v.2 : ℕ) : ℝ) ≤ 33*Real.exp L
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_candidate_balanced_rough_pair_bound {c q θ : ℝ} {r : ℕ}
    (hc : 0 < c) (hr : 0 < r) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hcenter : (11/5 : ℝ)*(r : ℝ)*c = 1) (hθ : 0 < θ) (J : ℕ)
    (hcut : θ < 2*c/(2 : ℝ)^J)
    (hsize : (12/5 : ℝ)*(r : ℝ)*c/(2 : ℝ)^J ≤ 1/25) (hθsmall : 10*θ ≤ 1/20) :
    ∃ C : ℝ, 0 < C ∧ ∃ J0 : ℕ, J ≤ J0 ∧
      ∀ᶠ L : ℝ in atTop, ∀ (κ : ℝ), 0 ≤ κ → κ ≤ 1/50 →
      ∀ jStar : ℕ, J0 < jStar → ∀ (W : ℝ) (S : Finset (ℕ × ℕ)) (u : ℕ × ℕ → ℕ),
        1 ≤ W → W ≤ Real.exp (θ*L) →
        (∀ v ∈ S, balancedPairWindow κ L v) →
        (∀ v ∈ S, v.1*v.2 = 2*u v+1) →
        (∀ v ∈ S, ∀ p ∈ primeBand 0 W, ¬p ∣ v.1*v.2) →
        (∑ v ∈ S, candidateCoefficient c L q r jStar (u v)) ≤
          C*(κ*L+1)*candidateCoefficientWindowMass c L q r jStar *
            (∏ p ∈ primeBand 0 W, (1-1/(p : ℝ)))^2 := by
  classical
  obtain ⟨Cp, hCp, J0, hJJ0, hp⟩ := exists_candidate_pair_mass_bound hc hr hq0 hq1 hcenter hθ
    (by norm_num : (0 : ℝ) < 33) J hcut hsize hθsmall
  let Cd := 36/Real.log 2+18
  have hCd : 0 < Cd := by dsimp [Cd]; positivity [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  refine ⟨Cd*(Cp+1), by positivity, J0, hJJ0, ?_⟩
  filter_upwards [hp 4, eventually_power_four_le_avoidance_square hθ,
    eventually_gt_atTop (0 : ℝ)] with L hpair havoid hL
  intro κ hκ hκup jStar hj W S u hW hWup hS hv hrough
  let XA := candidateCoefficientWindowMass c L q r jStar
  let V := ∏ p ∈ primeBand 0 W, (1-1/(p : ℝ))
  have hXA : 0 ≤ XA := sum_nonneg (fun n _ => candidate_coefficient_nonneg c L hq0 r jStar n)
  have hpos : ∀ v ∈ S, 0 < v.1 ∧ 0 < v.2 := by
    intro v hvs
    exact ⟨Nat.cast_pos.mp ((Real.exp_pos _).trans_le (hS v hvs).1),
      Nat.cast_pos.mp ((Real.exp_pos _).trans_le (hS v hvs).2.2.1)⟩
  have hupper : ((1/2 : ℝ)+2*κ)*L ≤ (27/50 : ℝ)*L :=
    mul_le_mul_of_nonneg_right (by linarith) hL.le
  have hlocal (k : ℕ × ℕ) (hk : k ∈ dyadicPairIndices S) :
      (∑ v ∈ dyadicPairBucket S k, candidateCoefficient c L q r jStar (u v)) ≤ (Cp+1)*XA*V^2 := by
    obtain ⟨v, hvs, hkm, hkn, hkprod⟩ := dyadic_pair_bucket_scales S hpos hk
    have hm : (2 : ℝ)^k.1 ≤ Real.exp ((27/50 : ℝ)*L) :=
      hkm.trans ((hS v hvs).2.1.trans (Real.exp_le_exp.mpr hupper))
    have hn : (2 : ℝ)^k.2 ≤ Real.exp ((27/50 : ℝ)*L) :=
      hkn.trans ((hS v hvs).2.2.2.1.trans (Real.exp_le_exp.mpr hupper))
    have harea : (2 : ℝ)^k.1 * (2 : ℝ)^k.2 ≤ 33*Real.exp L :=
      hkprod.trans (hS v hvs).2.2.2.2.2
    have hend (i : ℕ) : 2^i-1 ≤ 2^(i+1)-1 := by
      have hpow : (2 : ℕ)^i ≤ 2^(i+1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have ht := hpair jStar hj (2^k.1-1) (2^(k.1+1)-1) (2^k.2-1) (2^(k.2+1)-1)
      W (dyadicPairBucket S k) u (hend _) (hend _) (zero_le_one.trans hW) hWup
      (by simpa only [dyadic_index_side_length] using hm)
      (by simpa only [dyadic_index_side_length] using hn)
      (by simpa only [dyadic_index_side_length] using harea)
      (fun v hvk => hv v (mem_filter.mp hvk).1)
      (fun v hvk => dyadic_pair_bucket_rectangle S hpos k hvk)
      (fun v hvk => hrough v (mem_filter.mp hvk).1)
    have he := mul_le_mul_of_nonneg_left (havoid W hW hWup) hXA
    calc
      _ ≤ Cp*XA*V^2 + XA*L^(-(4 : ℝ)) := ht
      _ ≤ Cp*XA*V^2 + XA*V^2 := add_le_add le_rfl he
      _ = _ := by ring
  have hcount := dyadic_balanced_pair_count S hκ hL.le (fun v hvs =>
    ⟨(hpos v hvs).1, (hpos v hvs).2, (hS v hvs).1, (hS v hvs).2.1, (hS v hvs).2.2.2.2⟩)
  calc
    _ = ∑ k ∈ dyadicPairIndices S, ∑ v ∈ dyadicPairBucket S k,
        candidateCoefficient c L q r jStar (u v) := (sum_dyadic_pair_buckets S _).symm
    _ ≤ ∑ _k ∈ dyadicPairIndices S, (Cp+1)*XA*V^2 := sum_le_sum hlocal
    _ = ((dyadicPairIndices S).card : ℝ)*((Cp+1)*XA*V^2) := by simp only [sum_const, nsmul_eq_mul]
    _ ≤ (Cd*(κ*L+1))*((Cp+1)*XA*V^2) := mul_le_mul_of_nonneg_right hcount (by positivity)
    _ = _ := by dsimp [Cd, XA, V]; ring
end Bounty
end
section
namespace Bounty
section Fine
variable {N J ell n B : ℕ} {P : Fin N → Finset ℕ}
  (C : Fin n → Fin N → Finset (Fin J)) (k : Fin n → ℤ)
  (cut : ℕ → Fin N → Finset (Fin J))
  (hencode : ∀ i, PhysicalMarkRowEncoding C (physicalSelectedFineTag n i) (cut i) (cut (i + 1)))
  (s : Fin (4 * n + 1) → FullMixedLedgerState (fun g (p : ↥(P g)) => p.val)
    (M := fun _ => J + ell) B)
  (e : ∀ i, PhysicalFullLedgerEvent C k (physicalSelectedFineTag n i.val) (s i))
  (hnext : ∀ (i : ℕ) (hi : i + 1 < 4 * n + 1),
    s ⟨i + 1, hi⟩ = physicalFullLedgerEventTarget C k (physicalSelectedFineTag n i)
      (s ⟨i, by omega⟩) (e ⟨i, by omega⟩))
  (o : ℕ → PhysicalMarkObservation P ell C)
  (t : ℕ → PhysicalBoundedMarkState P J ell B)
  (ho : ∀ i : Fin (4 * n + 1), o i.val = physicalFullEventObservation C k
    (cut i.val) (cut (i.val + 1)) (physicalSelectedFineTag n i.val) (s i) (e i))
  (ht : ∀ i : Fin (4 * n + 1), physicalBoundedMarkEncode (cut (i.val + 1)) (t i.val) =
    physicalFullLedgerEventTarget C k (physicalSelectedFineTag n i.val) (s i) (e i))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
include hencode hnext ho ht in
theorem physical_fine_events_coherent : PhysicalFineHistoryCoherent C o t := by
  have hs (i : ℕ) (hi : i + 1 < 4 * n + 1) :
      physicalBoundedMarkEncode (cut (i + 1)) (t i) = s ⟨i + 1, hi⟩ :=
    (ht ⟨i, by omega⟩).trans (hnext i hi).symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j
    let i : Fin (4 * n + 1) := ⟨4 * j.val, by have := j.isLt; omega⟩
    exact (ho i).trans (physical_encoded_observation_ghost C k (cut i.val) (cut (i.val + 1))
      (physicalSelectedFineTag n i.val) (s i) (e i) j (physical_fine_tag_visit j))
  · intro j
    let i : Fin (4 * n + 1) := ⟨4 * j.val + 1, by have := j.isLt; omega⟩
    obtain ⟨σ, hσ, hm⟩ := physical_encoded_observation_permutation C k
      (cut i.val) (cut (i.val + 1)) (physicalSelectedFineTag n i.val) (s i) (e i)
      (physical_fine_tag_source_permutation j) (t (4 * j.val)) (t i.val)
      (hs (4 * j.val) (by have := j.isLt; omega)) (ht i)
    exact ⟨σ, (ho i).trans hσ, hm⟩
  · intro j
    let i : Fin (4 * n + 1) := ⟨4 * j.val + 2, by have := j.isLt; omega⟩
    obtain ⟨a, ha⟩ := physical_encoded_observation_edge C k
      (cut i.val) (cut (i.val + 1)) (physicalSelectedFineTag n i.val) (s i) (e i)
      j (physical_fine_tag_edge j)
    exact ⟨a, (ho i).trans ha⟩
  · intro j
    let i : Fin (4 * n + 1) := ⟨4 * j.val + 3, by have := j.isLt; omega⟩
    obtain ⟨κ, hκ, hm⟩ := physical_encoded_observation_permutation C k
      (cut i.val) (cut (i.val + 1)) (physicalSelectedFineTag n i.val) (s i) (e i)
      (physical_fine_tag_target_permutation j) (t (4 * j.val + 2)) (t i.val)
      (hs (4 * j.val + 2) (by have := j.isLt; omega)) (ht i)
    have htag : physicalSelectedFineTag n (4 * j.val + 4) = some (.inl j.succ) := by
      simpa only [Fin.val_succ, Nat.mul_add, Nat.mul_one] using physical_fine_tag_visit j.succ
    have hc : cut (4 * j.val + 4) = cut (4 * j.val + 5) := by
      simpa only [htag, PhysicalMarkRowEncoding] using hencode (4 * j.val + 4)
    let l : Fin (4 * n + 1) := ⟨4 * j.val + 4, by have := j.isLt; omega⟩
    have hg := physical_encoded_ghost_mark_step C k (cut l.val) (cut (l.val + 1))
      (physicalSelectedFineTag n l.val) (s l) (e l) j.succ htag hc
      (t i.val) (t l.val) (hs (4 * j.val + 3) (by have := j.isLt; omega)) (ht l)
    exact ⟨κ, (ho i).trans hκ, hg.trans hm⟩
end Fine
end Bounty
end
section
open Finset Classical
namespace Bounty
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev PhysicalSplitSelectedPaths {I : Type*} {N J ell n : ℕ} (P : Fin N → Finset ℕ)
    (small : Fin N → Prop) (patterns : Finset I) (C : I → Fin N → Finset (Fin J)) :=
  Σ pattern : Fin n → patterns,
    PhysicalGroupSelectedData (fun g : {g // small g} => P g.val) ell
      (fun j g => C (pattern j).val g.val) ×
    PhysicalGroupSelectedData (fun g : {g // ¬small g} => P g.val) ell
      (fun j g => C (pattern j).val g.val)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalPathGroupSplitEquiv
    {I : Type*} {N J ell n : ℕ} {P : Fin N → Finset ℕ}
    (small : Fin N → Prop) (patterns : Finset I) (C : I → Fin N → Finset (Fin J)) :
    (PhysicalMarkLists P J ell ×
      (Fin n → PhysicalEdgeLabels P J ell patterns C × PhysicalMarkLists P J ell)) ≃
    PhysicalSplitSelectedPaths (ell := ell) (n := n) P small patterns C :=
  (physicalPathSelectedEquiv patterns C).trans
    (Equiv.sigmaCongrRight fun pattern => physicalGroupSelectedSplit small
      (fun j => C (pattern j).val))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable abbrev physicalGroupSelectedDataFintype
    {G : Type*} [Fintype G] {J ell n : ℕ} {P : G → Finset ℕ}
    (C : Fin n → G → Finset (Fin J)) : Fintype (PhysicalGroupSelectedData P ell C) := by
  letI : Fintype (PhysicalMarkLists P J ell) := inferInstance
  letI : Fintype (PhysicalPermutations G J ell) := inferInstance
  letI : ∀ j, Fintype (PhysicalAuxLabels P (C j)) := fun _ => inferInstance
  exact inferInstance
section Sums
variable {I R : Type*} [AddCommMonoid R] {N J ell n : ℕ} {P : Fin N → Finset ℕ}
  (small : Fin N → Prop) (patterns : Finset I) (C : I → Fin N → Finset (Fin J))
end Sums
end Bounty
end
section
open Finset Filter
open scoped Classical
namespace Bounty
end Bounty
end
section
open Finset Classical
namespace Bounty
section Owner
variable {J K : Type*} {N : ℕ} {P : Fin N → Type*} [∀ g, Fintype (P g)]
    [∀ g, DecidableEq (P g)] {M : Fin N → ℕ}
    (n : ∀ g, P g → ℕ) [∀ g p, NeZero (n g p)]
    (S : K → ∀ g, Finset (Fin (M g))) (B : ℕ)
    (A : ∀ k, SharedActiveLabels P (S k) → Type*) [∀ k c, Fintype (A k c)]
    (Δ D : ∀ k c, A k c → Fin N → ℤ) (ω : ∀ k c, A k c → ℝ)
    (μ : ∀ g, P g → ℝ) (q : J → ℝ) (ρ v vmin : ℝ) (V η : Fin N → ℝ) (β : ℝ)
    (steps : List (Option (J ⊕ K)))
end Owner
end Bounty
end
section
open Finset Filter
open scoped Classical
namespace Bounty
end Bounty
end
section
open Finset Filter Real
namespace Bounty
end Bounty
end
section
open Finset MeasureTheory
namespace Bounty
end Bounty
end
section
open Finset Filter Real
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem dyadic_ceil_power_le {x : ℝ} (hx : 1 ≤ x) :
    (2:ℝ)^⌈logb 2 x⌉₊ ≤ 2*x := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have ht : 0 ≤ logb 2 x := logb_nonneg (by norm_num) hx
  calc
    (2:ℝ)^⌈logb 2 x⌉₊ = (2:ℝ)^(⌈logb 2 x⌉₊:ℝ) := (rpow_natCast _ _).symm
    _ ≤ (2:ℝ)^(logb 2 x+1) := rpow_le_rpow_of_exponent_le (by norm_num)
      (Nat.ceil_lt_add_one ht).le
    _ = 2*x := by
      rw [rpow_add (by norm_num : (0:ℝ)<2), rpow_one,
        rpow_logb (by norm_num : (0:ℝ)<2) (by norm_num : (2:ℝ)≠1) hx0]
      ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_smooth_dyadic_scale_mono_zero {U V E : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hE : 0 < E) (j : ℕ) :
    typeIISmoothDyadicScale U V E 0 ≤ typeIISmoothDyadicScale U V E j := by
  unfold typeIISmoothDyadicScale
  simpa only [pow_zero, mul_one] using mul_le_mul_of_nonneg_left
    (one_le_pow₀ (show (1:ℝ)≤2 by norm_num) : (1:ℝ)≤2^j)
    (show 0 ≤ U^2*V/(16*E) by positivity)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_smooth_dyadic_scale_le {L U V E : ℝ} {j : ℕ}
    (hL : 1 ≤ L) (hU : 0 < U) (hV : 0 < V) (hE : 0 < E)
    (hj : j < typeIISmoothDyadicCount L) :
    typeIISmoothDyadicScale U V E j ≤ 24*U^2*V*L^88/E := by
  have hpow : 1 ≤ L^88 := one_le_pow₀ hL
  have hp := dyadic_ceil_power_le (show (1:ℝ)≤192*L^88 by linarith)
  have hj' : j ≤ ⌈logb 2 (192*L^88)⌉₊ := by
    unfold typeIISmoothDyadicCount at hj
    omega
  have hbase : 0 ≤ U^2*V/(16*E) := by positivity
  calc
    _ ≤ (U^2*V/(16*E))*((2:ℝ)^⌈logb 2 (192*L^88)⌉₊) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hj') hbase
    _ ≤ (U^2*V/(16*E))*(2*(192*L^88)) := mul_le_mul_of_nonneg_left hp hbase
    _ = 24*U^2*V*L^88/E := by field_simp; ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_smooth_dyadic_scale_sum_le {L U V E : ℝ}
    (hL : 1 ≤ L) (hU : 0 < U) (hV : 0 < V) (hE : 0 < E) :
    (∑ j ∈ range (typeIISmoothDyadicCount L), typeIISmoothDyadicScale U V E j) ≤
      48*U^2*V*L^88/E := by
  let n : ℕ := ⌈logb 2 (192*L^88)⌉₊
  have hbase : 0 ≤ U^2*V/(16*E) := by positivity
  have hn : n < typeIISmoothDyadicCount L := Nat.lt_succ_self n
  calc
    _ = (U^2*V/(16*E))*((2:ℝ)^(n+1)-1) := by
      simp only [typeIISmoothDyadicScale, ← mul_sum, typeIISmoothDyadicCount]
      rw [geom_sum_eq (by norm_num : (2:ℝ)≠1)]
      norm_num [n]
    _ ≤ (U^2*V/(16*E))*(2*(2:ℝ)^n) :=
      mul_le_mul_of_nonneg_left (by rw [pow_succ]; linarith) hbase
    _ = 2*typeIISmoothDyadicScale U V E n := by unfold typeIISmoothDyadicScale; ring
    _ ≤ 2*(24*U^2*V*L^88/E) := mul_le_mul_of_nonneg_left
      (typeII_smooth_dyadic_scale_le hL hU hV hE hn) (by norm_num)
    _ = 48*U^2*V*L^88/E := by ring
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_retained_box_smooth_cauchy
    (c L : ℝ) (r jStar : ℕ) (P M N : Finset ℕ)
    (take : Fin ((candidateQIndices c L).card*r) → Bool)
    (ξ : ActiveAllocationIndex (candidateAllocationActive c L r jStar) → ℝ)
    (E ν R U V AE AN : ℝ) (α β : ℕ → ℂ)
    (hL : 0 < L) (hE : 0 < E) (hU : 0 < U) (hV : 0 < V)
    (hP : ∀ p ∈ P, 0 < p) (hM : ∀ m ∈ M, (m:ℝ) ≤ 2*U)
    (hN : ∀ n ∈ N, V ≤ (n:ℝ) ∧ (n:ℝ) ≤ 2*V)
    (hR : 2*U*V ≤ R*Real.exp L)
    (hα : ∀ m, m ∉ M → α m=0) (hβ : ∀ n, n ∉ N → β n=0)
    (haE : ∀ e ∈ candidateB0TakenSupport c L r jStar take E,
      ‖candidateB0TakenCoefficient c L r jStar take
        (candidateAllocationFourierTwist c L r jStar take ξ) ν e‖ ≤ AE)
    (hβbound : ∀ n ∈ N, ‖β n‖ ≤ AN) :
    let H := candidateRetainedAllocationSupport c L r jStar P take
    let aH := candidateB0RetainedCoefficient c L (1/2) r jStar take
      (candidateAllocationFourierTwist c L r jStar take ξ) ν
    let EF := Icc ⌈E/(2*L^88)⌉₊ ⌊2*E⌋₊
    let NF := Icc ⌈V/2⌉₊ ⌊3*V⌋₊
    let η := fun e n : ℕ => typeIIEMajorant (L^88) ((e:ℝ)/E) * typeIINMajorant ((n:ℝ)/V)
    ‖candidateRetainedAllocationIntegrand c L (1/2) r jStar (Real.log E) P take
      (candidateBoxFiniteTest L E (Icc 1 ⌊R*Real.exp L⌋₊)
        (fun u => typeIIMellinPhase ν u * ∑ m ∈ (2*u+1).divisors, α m*β ((2*u+1)/m))) ξ‖^2 ≤
      ‖activeAllocationFourierWeight (candidateAllocationRadius r)
        (candidateAllocationActive c L r jStar) take ξ‖^2 *
      ((2*E*V*AE^2*AN^2) *
        (typeIIDiagonalEnergy EF NF M H η α aH + typeIIOffDiagonalEnergy EF NF M H η α aH)) := by
  dsimp only
  rw [candidate_retained_box_typeII c L (1/2) r jStar P M N take ξ E ν R U V α β
    hP hU.le hV.le hM (fun n hn => (hN n hn).2) hR hα hβ,
    norm_mul, norm_mul, candidate_allocation_fourier_scalar_norm, one_mul, mul_pow]
  have hc := typeII_actual_smooth_cauchy (candidateB0TakenSupport c L r jStar take E) N M
    (candidateRetainedAllocationSupport c L r jStar P take)
    (candidateB0TakenCoefficient c L r jStar take
      (candidateAllocationFourierTwist c L r jStar take ξ) ν) β α
    (candidateB0RetainedCoefficient c L (1/2) r jStar take
      (candidateAllocationFourierTwist c L r jStar take ξ) ν)
    hL hE hV (fun e he => (mem_filter.mp he).2) hN haE hβbound
  exact (mul_le_mul_of_nonneg_right hc (sq_nonneg _)).trans_eq (mul_comm _ _)
end Bounty
end
section
open Finset Classical
namespace Bounty
section Owner
variable {J K : Type*} {N : ℕ} {P : Fin N → Type*} [∀ g, Fintype (P g)]
    [∀ g, DecidableEq (P g)] {M : Fin N → ℕ}
    (n : ∀ g, P g → ℕ) [∀ g p, NeZero (n g p)]
    (S : K → ∀ g, Finset (Fin (M g))) (B : ℕ)
    (A : ∀ k, SharedActiveLabels P (S k) → Type*) [∀ k c, Fintype (A k c)]
    (Δ D : ∀ k c, A k c → Fin N → ℤ) (ω : ∀ k c, A k c → ℝ)
    (μ : ∀ g, P g → ℝ) (q : J → ℝ) (ρ v vmin : ℝ) (V η : Fin N → ℝ) (β : ℝ)
    (steps : List (Option (J ⊕ K)))
    (code : BirthForestCode (Fintype.card (FullMixedCommonBirthAddress M B steps)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_common_owner_stage_row_le
    (hω : ∀ k c a, 0 ≤ ω k c a) (hωmass : ∀ k c, ∑ a, ω k c a ≤ 1)
    (hμ : ∀ g p, 0 ≤ μ g p) (hmass : ∀ g, ∑ p, μ g p ≤ 2)
    (hη : ∀ g, 0 ≤ η g) (hμatom : ∀ g p, μ g p ≤ η g)
    (hghostAtom : ∀ j g, (|(1 - q j) * V g / ρ| * η g) * v ≤ β)
    (hedgeAtom : ∀ g, η g ≤ β)
    (hq0 : ∀ j, 0 ≤ q j) (hq1 : ∀ j, q j ≤ 1)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hv : 1 < v) (hvmin : 0 < vmin)
    (hV : ∀ g, vmin ≤ V g)
    (hD : ∀ j, q j / ρ ^ 2 + ((1 - q j) / ρ) / v ≤ 1)
    (T : ℕ) (ht : ∀ k g, (S k g)ᶜ.card ≤ T)
    (u : Fin steps.length) (tag : Option (J ⊕ K)) (htag : steps.get u = tag)
    (s : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (history : Fin (Fintype.card (FullMixedCommonBirthAddress M B steps)) → Option (Sigma P)) :
    let _ : ∀ (tag : Option (J ⊕ K)) s, Fintype (FullPermutationMixedEvent n S B A Δ D tag s) :=
      fullPermutationMixedEventFintype n S B A Δ D
    (∑ e : FullPermutationMixedEvent n S B A Δ D tag s,
      |fullPermutationMixedEventWeight n S B A Δ D ω μ q ρ V tag s e| *
        fullMixedCommonForestHistoryGain n S B A Δ D steps code u.val tag s e history *
        productLengthLyapunov v (fullPermutationMixedEventTarget n S B A Δ D tag s e)) ≤
      (β ^ (∑ g, fullMixedCommonSelectedCount M B steps code u g) *
        fullMixedLengthRowFactor μ q ρ v vmin V T tag) * productLengthLyapunov v s := by
  let _ : ∀ (tag : Option (J ⊕ K)) s, Fintype (FullPermutationMixedEvent n S B A Δ D tag s) :=
      fullPermutationMixedEventFintype n S B A Δ D
  have hv0 := (zero_lt_one.trans hv).le
  have hH := productLengthLyapunov_nonneg hv0 s
  cases tag with
  | none =>
    simp_rw [full_mixed_common_forest_history_gain_none n S B A Δ D steps code u htag, mul_one]
    simp only [full_mixed_common_none_selected_count B steps code u htag, sum_const_zero, pow_zero, one_mul]
    exact full_permutation_mixed_length_row_le n S B A Δ D ω μ q ρ v vmin V
      hω hωmass hμ hmass hq0 hq1 hρ0 hρ1 hv hvmin hV hD T ht none s
  | some tag =>
    cases tag with
    | inl j =>
      have hb := full_mixed_common_ghost_original_stage_le n S B A Δ D ω μ q ρ v V steps u s history code j htag
        η hη hμ hμatom (zero_lt_one.trans hv) (hq0 j) (hq1 j) hρ0 (hD j)
      have hp := finite_prod_pow_le_common_power
        (fun g => (|(1 - q j) * V g / ρ| * η g) * v)
        (fullMixedCommonSelectedCount M B steps code u) β
        (fun g => mul_nonneg (mul_nonneg (abs_nonneg _) (hη g)) hv0) (hghostAtom j)
      exact hb.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hp (prod_nonneg fun _ _ => (Real.exp_pos _).le)) hH)
    | inr k =>
      have hb := full_mixed_common_edge_original_stage_le n S B A Δ D ω μ q ρ v V steps u s history code k htag
        η hη hμ hμatom hv (hω k) (hωmass k) vmin hρ0 hρ1 hvmin hV hmass T (ht k)
      have hp := finite_prod_pow_le_common_power η (fullMixedCommonSelectedCount M B steps code u) β hη hedgeAtom
      have hh := hb.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp hH)
        (pow_nonneg (unrestricted_edge_row_bound_nonneg hρ1 hv0 T) N))
      simpa only [fullMixedLengthRowFactor, Fintype.card_fin, mul_assoc, mul_left_comm, mul_comm] using hh
end Owner
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section Coefficient
variable {I : Type*} {N J ell r : ℕ} {P : Fin N → Finset ℕ}
  (V : Fin N → ℝ) (patterns : Finset I) (C : I → Fin N → Finset (Fin J))
  (ζ : ℕ → I → ℝ)
  (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell →
    PhysicalAuxLabels P (C i) → ℂ)
  (pattern : Fin (r + 1) → patterns)
  (d : PhysicalSelectedData P ell (fun j => C (pattern j).val))
variable [∀ g, ∀ p : ↥(P g), NeZero p.val]
end Coefficient
end Bounty
end
section
open Finset Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_small_P_set_mono (c L : ℝ) {X Y : ℝ} (hXY : X ≤ Y) :
    candidateSmallPSet c L X ⊆ candidateSmallPSet c L Y := by
  intro p hp
  obtain ⟨hpX,hpool⟩ := (mem_candidateSmallPSet_iff c L X p).mp hp
  exact (mem_candidateSmallPSet_iff c L Y p).mpr ⟨hpX.trans_le hXY,hpool⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_full_P_finite_test_enlarge (c L q : ℝ) (r jStar : ℕ) (R E X Y : ℝ)
    (S : Finset ℕ) (G : ℕ → ℂ) (hXY : X ≤ Y) (hS : ∀ u ∈ S, (u : ℝ) ≤ X)
    (take : Fin ((candidateQIndices c L).card*r) → Bool)
    (ξ : ActiveAllocationIndex (candidateAllocationActive c L r jStar) → ℝ) :
    candidateFullPAllocationIntegrand c L q r jStar R (candidateSmallPSet c L (X+1))
      take (candidateBoxFiniteTest L E S G) ξ =
    candidateFullPAllocationIntegrand c L q r jStar R (candidateSmallPSet c L (Y+1))
      take (candidateBoxFiniteTest L E S G) ξ := by
  classical
  unfold candidateFullPAllocationIntegrand
  apply sum_subset (candidate_small_P_set_mono c L (by linarith : X+1 ≤ Y+1))
  intro p hpY hpX
  have hpnot : ¬ (p : ℝ) < X+1 := by
    intro hh
    exact hpX ((mem_candidateSmallPSet_iff c L (X+1) p).mpr
      ⟨hh,((mem_candidateSmallPSet_iff c L (Y+1) p).mp hpY).2⟩)
  have hp : X < (p : ℝ) := by linarith [le_of_not_gt hpnot]
  rw [candidate_separated_finite_test_large_P c L r jStar R E X S G hS take p hp ξ,mul_zero]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_candidate_retained_finite_test_enlarge {c : ℝ} (hc : 0 < c) :
    ∀ᶠ L : ℝ in atTop, ∀ (q : ℝ) (r jStar : ℕ) (R E X Y : ℝ)
      (S : Finset ℕ) (G : ℕ → ℂ), X ≤ Y → (∀ u ∈ S, (u : ℝ) ≤ X) →
      ∀ (take : Fin ((candidateQIndices c L).card*r) → Bool)
        (ξ : ActiveAllocationIndex (candidateAllocationActive c L r jStar) → ℝ),
      candidateRetainedAllocationIntegrand c L q r jStar R (candidateSmallPSet c L (X+1))
        take (candidateBoxFiniteTest L E S G) ξ =
      candidateRetainedAllocationIntegrand c L q r jStar R (candidateSmallPSet c L (Y+1))
        take (candidateBoxFiniteTest L E S G) ξ := by
  filter_upwards [eventually_candidate_retained_allocation_integrand_eq hc] with L heq
  intro q r jStar R E X Y S G hXY hS take ξ
  rw [← heq q r jStar R (candidateSmallPSet c L (X+1)) take
    (fun p hp => ((mem_candidateSmallPSet_iff c L (X+1) p).mp hp).2) _ ξ,
    ← heq q r jStar R (candidateSmallPSet c L (Y+1)) take
    (fun p hp => ((mem_candidateSmallPSet_iff c L (Y+1) p).mp hp).2) _ ξ]
  exact candidate_full_P_finite_test_enlarge c L q r jStar R E X Y S G hXY hS take ξ
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_pool_part_mem_small_P_set (c L X : ℝ) {n : ℕ}
    (hn : 0 < n) (hX : (n : ℝ) < X) :
    primePoolPart ((candidatePIndices c L).biUnion (candidatePBand (c*L))) n ∈
      candidateSmallPSet c L X := by
  apply (mem_candidateSmallPSet_iff c L X _).mpr
  refine ⟨lt_of_le_of_lt ?_ hX, primePoolPart_mem_factoredNumbers _ _⟩
  exact_mod_cast Nat.le_of_dvd hn (primePoolPart_dvd _ n)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_retained_cutoff_weight_eq_of_lt (c L q X : ℝ) {n : ℕ}
    (hn : 0 < n) (hX : (n : ℝ) < X) :
    candidateRetainedCutoffWeight c L q (candidateSmallPSet c L X) n =
      markedDivisorWeight (candidatePIndices c L) (candidatePBand (c*L)) q
        (fun j => ∑ p ∈ candidatePBand (c*L) j, 1/(p : ℝ)) (fun _ => 1) (n : ℤ) := by
  exact if_pos (candidate_pool_part_mem_small_P_set c L X hn hX)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem active_cross_endpoints_lt_cutoff {Z X : ℝ} {k : ℤ} {Zs : Finset ℕ}
    {z : ℕ} (hz : z ∈ typeIIActiveCrossZ Z k Zs)
    (hk : |(k : ℝ)| ≤ Z) (hX : 3*Z < X) :
    (z : ℝ) < X ∧ (((z : ℤ)+k).toNat : ℝ) < X := by
  obtain ⟨_, hz0, hw0, hzZ⟩ := mem_filter.mp hz
  have hZ : 0 < Z := by
    have : (0 : ℝ) < z := by exact_mod_cast hz0
    linarith
  have hw : (((z : ℤ)+k).toNat : ℝ) = (z : ℝ)+(k : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hw0.le
  rw [hw]
  constructor
  · linarith
  · have := le_abs_self (k : ℝ)
    linarith
end Bounty
end
section
open Finset Filter MeasureTheory
namespace Bounty
end Bounty
end
section
open Finset Classical
namespace Bounty
section Action
variable {I K S : Type} [Fintype S] [DecidableEq S] {N J ell B : ℕ}
  {Ps : S → Finset ℕ} {P : Fin N → Finset ℕ}
  [∀ g (p : P g), NeZero p.val]
  (steps : List (Option (I ⊕ K)))
  (code : BirthForestCode
    (Fintype.card (FullMixedCommonBirthAddress (fun _ : Fin N => J + ell) B steps)))
  (θ : (Fin (Fintype.card (FullMixedCommonBirthAddress (fun _ : Fin N => J + ell) B steps)) ×
    Fin (Fintype.card (FullMixedCommonBirthAddress (fun _ : Fin N => J + ell) B steps))) → ℝ)
  (encode : ((g : Fin N) × P g) → ℤ)
  (i : Fin steps.length) (tag : K) (hi : steps.get i = some (.inr tag))
end Action
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_prime_harmonic_pair_error {G : Type*} [Fintype G] [dG : DecidableEq G]
    {J ell : ℕ} (P : G → Finset ℕ) (V : G → ℝ) (probes : G → Finset (Fin J))
    (hprime : ∀ g p, p ∈ P g → p.Prime)
    (hdis : Pairwise (fun g h => Disjoint (P g) (P h)))
    {v : ℝ} (hv : 0 < v) (hV : ∀ g, v ≤ V g)
    (hMass : ∀ g, ∑ p ∈ P g, 1/(p : ℝ) = V g)
    (r t : Finset G) (hrt : Disjoint r t) (Q : ℕ) (h ξ : ℝ) (hξ : 0 < ξ)
    (i : RepeatedBigPrimePatternIndex (ell := ell) probes r t)
    (aux : PhysicalAuxLabels P (repeatedBigPrimePatternCut probes r t i))
    (a b : ℝ) {Pmin ε : ℝ} (hPmin : 0 < Pmin) (hε : 0 ≤ ε)
    (hp : ∀ g (p : P g), Pmin ≤ (p.val : ℝ))
    (pool : Finset ℕ) (α β γ α' β' γ' : ℕ → ℂ)
    {A B C : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hα : ∀ m, ‖α m‖ ≤ A) (hβ : ∀ p, ‖β p‖ ≤ B) (hγ : ∀ n, ‖γ n‖ ≤ C)
    (hα' : ∀ m, ‖α' m‖ ≤ A) (hβ' : ∀ p, ‖β' p‖ ≤ B) (hγ' : ∀ n, ‖γ' n‖ ≤ C)
    (S : Finset ℤ) (δ : ℤ) (N : ℕ)
    (hS : ∀ n ∈ S, 0 ≤ n ∧ n ≤ (N : ℤ))
    (hS' : ∀ n ∈ S, 0 < n+δ ∧ n+δ ≤ (N : ℤ))
    {Y K : ℝ} (hY : 0 < Y) (hK : 0 ≤ K) (hYlow : ∀ n ∈ S, Y ≤ (n : ℝ))
    (θ : ℤ → ℂ) (hθ : ∀ n ∈ S, ‖θ n‖ ≤ K)
    (herror : ∀ n ∈ S,
      let cut := repeatedBigPrimePatternCut probes r t i
      let H := repeatedBigPrimePatternBound probes r t Q ξ i
      (∑ g, (J - (cut g).card : ℕ) *
        (Real.log n.natAbs / Real.log 2 + Real.log (n+δ).natAbs / Real.log 2 + J) /
          (V g * Pmin)) *
        (H + H / (1/2 : ℝ) ^ (2 * ∑ g : G, (J - (cut g).card))) ≤ ε) :
    let M := (markedDivisorBound (1/2) v (ell+J)) ^ Fintype.card G
    ‖∑ n ∈ S, (θ n / (n : ℂ)) *
      star (invariantTripleEndpoint pool α β γ n.natAbs) *
      invariantTripleEndpoint pool α' β' γ' (n+δ).natAbs *
        physicalPrimePairError P V probes r t hrt Q h ξ i aux a b n.natAbs (n+δ).natAbs‖ ≤
      (K * M * M * ε / Y) * ((A*B*C)^2 * (N : ℝ) * (1+Real.log N)^15) := by
  cases Subsingleton.elim dG (Classical.typeDecidableEq G)
  let cut := repeatedBigPrimePatternCut probes r t i
  let marks := fun g => ell + (cut g).card
  let W := fun n : ℤ => markedDivisorWeight univ P (1/2) V marks n
  let M := (markedDivisorBound (1/2) v (ell+J)) ^ Fintype.card G
  have hV0 : ∀ g, 0 < V g := fun g => hv.trans_le (hV g)
  have hmarks : ∀ g, marks g ≤ ell+J := by
    intro g
    apply Nat.add_le_add_left
    exact (card_le_card (subset_univ (cut g))).trans_eq (by simp)
  have hW (n : ℤ) : 0 ≤ W n ∧ W n ≤ M := by
    refine ⟨marked_divisor_weight_nonneg univ P (by norm_num) V marks
      (fun g _ => (hV0 g).le) n, ?_⟩
    simpa only [card_univ] using marked_divisor_weight_le_pow univ P
      (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num : (1/2 : ℝ) < 1) hv
      V marks (ell+J) (fun g _ => hV g) (fun g _ => hmarks g) n
  have hM : 0 ≤ M := pow_nonneg (zero_le_one.trans (one_le_markedDivisorBound (1/2) v (ell+J))) _
  apply invariant_harmonic_pair_error pool α β γ α' β' γ' hA hB hC hα hβ hγ hα' hβ' hγ'
    S δ N hS (fun n hn => ⟨(hS' n hn).1.le, (hS' n hn).2⟩) hY hK hM hM hε hYlow θ
    (fun n => physicalPrimePairError P V probes r t hrt Q h ξ i aux a b n.natAbs (n+δ).natAbs)
    (fun n => W n.natAbs) (fun n => W (n+δ).natAbs) hθ
    (fun n _ => hW n.natAbs) (fun n _ => hW (n+δ).natAbs)
  intro n hn
  have hn0 : (0 : ℤ) < n := by exact_mod_cast hY.trans_le (hYlow n hn)
  exact physical_prime_pair_error_bound P V probes hprime hdis hV0 hMass r t hrt Q h ξ hξ
    i aux a b (Int.natAbs_pos.mpr (ne_of_gt hn0))
    (Int.natAbs_pos.mpr (ne_of_gt (hS' n hn).1)) hPmin hp (herror n hn)
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_fixed_root_full_pair_on_fixed_support
    {G : Type*} [Fintype G] [DecidableEq G] {P : G → Finset ℕ} {J ell : ℕ}
    (hdis : Pairwise (fun g h => Disjoint (P g) (P h)))
    (hprime : ∀ g p, p ∈ P g → p.Prime)
    (V : G → ℝ) (C : G → Finset (Fin J)) (q a b : ℝ) (k : ℤ)
    (K : PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P C → ℂ)
    (aux : PhysicalAuxLabels P C) (positions S : Finset ℤ)
    (hclosure : physicalFixedAuxPositionClosure P C ell k aux S ⊆ positions)
    (f g : ℤ → ℂ) (Ψ : ℝ → ℂ) (Z : ℝ)
    (hf : ∀ (L : PhysicalMarkLists P J ell) w,
      f ((physicalSharedFactor C L : ℤ) * w) = f w)
    (hg : ∀ (L : PhysicalMarkLists P J ell) w,
      g ((physicalSharedFactor C L : ℤ) * w) = g w)
    (hsupport : ∀ w : ℤ,
      Ψ ((w : ℝ) / (Z * physicalFreeFactor C aux)) * (w : ℂ)⁻¹ *
        (starRingEnd ℂ) (f w) * g (w + k * (physicalFreeFactor C aux : ℕ)) ≠ 0 → w ∈ S) :
    physicalFixedRootCorrelation V C q (-(a+b)) k K aux positions
      (fun n => physicalPhase (-a) n.natAbs * f n)
      (fun n => physicalPhase b n.natAbs * g n) Ψ Z =
    (physicalAuxMass V C aux : ℂ) * ∑ w ∈ S,
      (Ψ ((w : ℝ) / (Z * physicalFreeFactor C aux)) * (w : ℂ)⁻¹ *
        (starRingEnd ℂ) (f w) * g (w + k * (physicalFreeFactor C aux : ℕ))) *
      physicalFullPairCorrelation P C V q w.natAbs
        (w + k * (physicalFreeFactor C aux : ℕ)).natAbs
        (physicalPhasedPairCoefficient C K aux a b w.natAbs
          (w + k * (physicalFreeFactor C aux : ℕ)).natAbs) := by
  let W := S ∪ physicalQuotientPositions P C ell positions
  have hW : ∀ L : PhysicalMarkLists P J ell, ∀ n ∈ positions,
      n / physicalSharedFactor C L ∈ W :=
    fun L n hn => mem_union_right _ (physical_mem_quotient_positions P C positions L hn)
  have hc : ∀ w ∈ W,
      Ψ ((w : ℝ) / (Z * physicalFreeFactor C aux)) * (w : ℂ)⁻¹ *
        (starRingEnd ℂ) (f w) * g (w + k * (physicalFreeFactor C aux : ℕ)) ≠ 0 →
      ∀ L : PhysicalMarkLists P J ell,
        (physicalSharedFactor C L : ℤ) * w ∈ positions ∧
        (physicalSharedFactor C L : ℤ) *
          (w + k * (physicalFreeFactor C aux : ℕ)) ∈ positions := by
    intro w _ hw L
    exact (physical_fixed_aux_closure_subset_iff P C k aux S positions).mp hclosure L w
      (hsupport w hw)
  rw [physical_fixed_root_full_pair_of_coverage hdis hprime V C q a b k K aux positions W hW
    f g Ψ Z hf hg hc]
  congr 1
  symm
  apply sum_subset (subset_union_left (s₁ := S) (s₂ := physicalQuotientPositions P C ell positions))
  intro w _ hw
  have hz : Ψ ((w : ℝ) / (Z * physicalFreeFactor C aux)) * (w : ℂ)⁻¹ *
      (starRingEnd ℂ) (f w) * g (w + k * (physicalFreeFactor C aux : ℕ)) = 0 := by
    by_contra hn
    exact hw (hsupport w hn)
  rw [hz, zero_mul]
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem harmonic_positive_error_parameters {Z : ℝ} (hZ : 0 < Z)
    (k : ℤ) {d : ℕ} (hd : 0 < d) (hk : |(k : ℝ)| ≤ Z) :
    0 < Z*(d : ℝ)/2 ∧
    ∀ w ∈ harmonicPositiveSupport Z k d,
      (0 ≤ w ∧ w ≤ (⌈3*Z*(d : ℝ)⌉₊ : ℤ)) ∧
      (0 < w+k*(d : ℤ) ∧ w+k*(d : ℤ) ≤ (⌈3*Z*(d : ℝ)⌉₊ : ℤ)) ∧
      Z*(d : ℝ)/2 ≤ (w : ℝ) ∧
      ‖(typeIIHarmonicDyadic ((w : ℝ)/(Z*(d : ℝ))) : ℂ)‖ ≤ 2 := by
  have hZd : 0 < Z*(d : ℝ) := mul_pos hZ (by exact_mod_cast hd)
  refine ⟨half_pos hZd, ?_⟩
  intro w hw
  have hs := mem_harmonic_positive_support hw
  have hwN : (w : ℝ) ≤ (⌈3*Z*(d : ℝ)⌉₊ : ℝ) := by
    calc
      _ ≤ 2*Z*(d : ℝ) := hs.2.2.1
      _ ≤ 3*Z*(d : ℝ) := by nlinarith
      _ ≤ _ := Nat.le_ceil _
  have htN : ((w+k*(d : ℤ) : ℤ) : ℝ) ≤ (⌈3*Z*(d : ℝ)⌉₊ : ℝ) :=
    (Int.le_floor.mp (harmonic_positive_support_upper_shift k hk hw)).trans (Nat.le_ceil _)
  refine ⟨⟨hs.1.le, by exact_mod_cast hwN⟩,
    ⟨hs.2.2.2, by exact_mod_cast htN⟩, hs.2.1.le, ?_⟩
  rw [Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (typeII_harmonic_dyadic_bounds _).1]
  exact (typeII_harmonic_dyadic_bounds _).2
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_marked_weight_bound {G : Type*} [Fintype G]
    {J ell : ℕ} (P : G → Finset ℕ) (V : G → ℝ) (cut : G → Finset (Fin J))
    {v : ℝ} (hv : 0 < v) (hV : ∀ g, v ≤ V g) (n : ℤ) :
    let W := markedDivisorWeight univ P (1/2) V (fun g => ell + (cut g).card) n
    0 ≤ W ∧ W ≤ (markedDivisorBound (1/2) v (ell+J)) ^ Fintype.card G := by
  refine ⟨marked_divisor_weight_nonneg univ P (by norm_num) V _
    (fun g _ => (hv.trans_le (hV g)).le) n, ?_⟩
  have hmarks : ∀ g, ell + (cut g).card ≤ ell+J := by
    intro g
    apply Nat.add_le_add_left
    exact (card_le_card (subset_univ (cut g))).trans_eq (by simp)
  simpa only [card_univ] using marked_divisor_weight_le_pow univ P
    (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num : (1/2 : ℝ) < 1) hv
    V (fun g => ell + (cut g).card) (ell+J) (fun g _ => hV g) (fun g _ => hmarks g) n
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
  [sharedInstance2 : DecidableEq G]
  {J ell : ℕ}
  (P : G → Finset ℕ)
  (V : G → ℝ)
  (probes : G → Finset (Fin J))
  (r t : Finset G)
  (hrt : Disjoint r t)
  (Q : ℕ)
  (h ξ : ℝ)
  (i : RepeatedBigPrimePatternIndex (ell := ell) probes r t)
  (aux : PhysicalAuxLabels P (repeatedBigPrimePatternCut probes r t i))
  (a b : ℝ)
include G sharedInstance1 sharedInstance2 J ell P V probes r t hrt Q h ξ i aux a b
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_prime_pair_decomposition  (w z : ℕ) :
    let cut := repeatedBigPrimePatternCut probes r t i
    let marks := fun g => ell + (cut g).card
    let W := fun n : ℤ => markedDivisorWeight univ P (1/2) V marks n
    physicalFullPairCorrelation P cut V (1/2) w z
      (physicalOriginalPrimePairCoefficient P V probes r t hrt Q h ξ i aux a b w z) =
      physicalPrimePairError P V probes r t hrt Q h ξ i aux a b w z +
      ((W w * W z : ℝ) : ℂ) * physicalFreePrimePairError P V probes r t hrt Q h ξ i aux a b w z +
      ((W w * W z : ℝ) : ℂ) * groupMarkedAverage P marks (w : ℤ) (fun u =>
        groupMarkedAverage P marks (z : ℤ)
          (physicalFreePrimePairCoefficient P V probes r t hrt Q h ξ i aux a b w z u)) := by
  unfold physicalPrimePairError physicalFreePrimePairError
  dsimp only
  push_cast
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_prime_harmonic_decomposition  (S : Finset ℤ) (δ : ℤ) (F : ℤ → ℂ) :
    let cut := repeatedBigPrimePatternCut probes r t i
    let marks := fun g => ell + (cut g).card
    let W := fun n : ℤ => markedDivisorWeight univ P (1/2) V marks n
    (∑ n ∈ S, F n * physicalFullPairCorrelation P cut V (1/2) n.natAbs (n+δ).natAbs
      (physicalOriginalPrimePairCoefficient P V probes r t hrt Q h ξ i aux a b n.natAbs (n+δ).natAbs)) -
      (∑ n ∈ S, F n * ((W n.natAbs * W (n+δ).natAbs : ℝ) : ℂ) *
        groupMarkedAverage P marks (n.natAbs : ℤ) (fun u =>
          groupMarkedAverage P marks ((n+δ).natAbs : ℤ)
            (physicalFreePrimePairCoefficient P V probes r t hrt Q h ξ i aux a b n.natAbs (n+δ).natAbs u))) =
      (∑ n ∈ S, F n * physicalPrimePairError P V probes r t hrt Q h ξ i aux a b n.natAbs (n+δ).natAbs) +
      (∑ n ∈ S, F n * ((W n.natAbs * W (n+δ).natAbs : ℝ) : ℂ) *
        physicalFreePrimePairError P V probes r t hrt Q h ξ i aux a b n.natAbs (n+δ).natAbs) := by
  dsimp only
  rw [← sum_sub_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro n _
  rw [physical_prime_pair_decomposition]
  ring
end
end Bounty
end
section
open MeasureTheory
open scoped FourierTransform ContDiff
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def harmonicLogCutoff (u : ℝ) : ℝ := typeIIHarmonicDyadic (Real.exp u)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem harmonic_log_cutoff_contDiff : ContDiff ℝ ∞ harmonicLogCutoff :=
  typeII_harmonic_dyadic_contDiff.comp Real.contDiff_exp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem harmonic_log_cutoff_support {u : ℝ} (h : harmonicLogCutoff u ≠ 0) :
    u ∈ Set.Icc (-1) 1 := by
  have hs : typeIISmoothDyadic (Real.exp u) ≠ 0 := by
    intro hz
    exact h (by simp only [harmonicLogCutoff, typeIIHarmonicDyadic, hz, mul_zero])
  simpa only [Real.log_exp] using typeII_smooth_dyadic_log_box hs
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem harmonic_log_cutoff_hasCompactSupport : HasCompactSupport harmonicLogCutoff := by
  apply HasCompactSupport.intro isCompact_Icc
  intro u hu
  by_contra hn
  exact hu (harmonic_log_cutoff_support hn)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def harmonicLogSchwartz : SchwartzMap ℝ ℂ :=
  (harmonic_log_cutoff_hasCompactSupport.comp_left
    (g := fun x : ℝ => (x : ℂ)) (by simp)).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp harmonic_log_cutoff_contDiff)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def harmonicLogFourier : SchwartzMap ℝ ℂ := 𝓕 harmonicLogSchwartz
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem harmonic_log_fourier_integrable : Integrable harmonicLogFourier := harmonicLogFourier.integrable
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem harmonic_log_fourier_inversion (u : ℝ) :
    (harmonicLogCutoff u : ℂ) = ∫ v : ℝ,
      Complex.exp ((2*Real.pi*v*u : ℝ)*Complex.I)*harmonicLogFourier v := by
  have hi := congrArg (fun f : SchwartzMap ℝ ℂ => f u)
    (FourierPair.fourierInv_fourier_eq (E := SchwartzMap ℝ ℂ)
      (F := SchwartzMap ℝ ℂ) harmonicLogSchwartz)
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq'] at hi
  change (∫ v : ℝ, Complex.exp ((2*Real.pi*inner ℝ v u : ℝ)*Complex.I) •
    harmonicLogFourier v) = (harmonicLogCutoff u : ℂ) at hi
  rw [← hi]
  apply integral_congr_ae
  filter_upwards [] with v
  simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial, smul_eq_mul]
  congr 2
  push_cast
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem harmonic_log_fourier_rapid_tail (M : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 1 ≤ R →
      (∫ v in {v : ℝ | R < ‖v‖}, ‖harmonicLogFourier v‖) ≤ C*R^(-(M : ℝ)) :=
  schwartz_norm_rapid_tail harmonicLogFourier M
end Bounty
end
section
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def harmonicCellProductScale (h : ℝ) (i j : ℤ) : ℝ :=
  Real.exp (((i : ℝ) - 1) * h) * Real.exp (((j : ℝ) - 1) * h)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem harmonic_cell_product_scale_pos (h : ℝ) (i j : ℤ) :
    0 < harmonicCellProductScale h i j := by
  unfold harmonicCellProductScale
  positivity
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem harmonic_cell_product_bounds {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1)
    {D_A D_B : ℕ} (hA : 0 < D_A) (hB : 0 < D_B) {i j : ℤ}
    (hcA : upperLogCell h (Real.log D_A) = i)
    (hcB : upperLogCell h (Real.log D_B) = j) :
    harmonicCellProductScale h i j < (D_A * D_B : ℕ) ∧
      ((D_A * D_B : ℕ) : ℝ) ≤ Real.exp 2 * harmonicCellProductScale h i j := by
  obtain ⟨hAl, hAu⟩ := (upper_log_cell_nat_eq_iff hh hA i).mp hcA
  obtain ⟨hBl, hBu⟩ := (upper_log_cell_nat_eq_iff hh hB j).mp hcB
  have hAe : 0 < Real.exp (((i : ℝ) - 1) * h) := Real.exp_pos _
  have hBr : (0 : ℝ) < D_B := by exact_mod_cast hB
  constructor
  · rw [Nat.cast_mul]
    unfold harmonicCellProductScale
    exact (mul_lt_mul_of_pos_left hBl hAe).trans (mul_lt_mul_of_pos_right hAl hBr)
  · have hu : (D_A : ℝ) * (D_B : ℝ) ≤ Real.exp ((i : ℝ) * h) * Real.exp ((j : ℝ) * h) :=
      mul_le_mul hAu hBu (Nat.cast_nonneg _) (Real.exp_pos _).le
    have he : Real.exp ((i : ℝ) * h) * Real.exp ((j : ℝ) * h) =
        Real.exp (2 * h) * harmonicCellProductScale h i j := by
      unfold harmonicCellProductScale
      simp only [← Real.exp_add]
      congr 1
      ring
    rw [Nat.cast_mul]
    apply hu.trans
    rw [he]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith))
      (harmonic_cell_product_scale_pos h i j).le
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem harmonic_common_window_of_scale {Z H : ℝ} (hZ : 0 < Z) (hH : 0 < H)
    {d : ℕ} (hHd : H ≤ (d : ℝ)) (hdH : (d : ℝ) ≤ Real.exp 2 * H)
    {k w : ℤ} (hk : |(k : ℝ)| ≤ Z / 4)
    (hψ : typeIIHarmonicDyadic ((w : ℝ) / (Z * (d : ℝ))) ≠ 0) :
    (w : ℝ) ∈ Set.Ioo (Z * H / 4) (3 * Real.exp 2 * (Z * H)) ∧
      ((w + k * (d : ℤ) : ℤ) : ℝ) ∈
        Set.Ioo (Z * H / 4) (3 * Real.exp 2 * (Z * H)) := by
  have hd : (0 : ℝ) < d := hH.trans_le hHd
  have hZd : 0 < Z * (d : ℝ) := mul_pos hZ hd
  have hs := typeII_harmonic_dyadic_support hψ
  have hwlo := (lt_div_iff₀ hZd).mp hs.1
  have hwhi := (div_lt_iff₀ hZd).mp hs.2
  have hYd : Z * H ≤ Z * (d : ℝ) := mul_le_mul_of_nonneg_left hHd hZ.le
  have hdY : Z * (d : ℝ) ≤ Real.exp 2 * (Z * H) := by
    nlinarith [mul_le_mul_of_nonneg_left hdH hZ.le]
  have hY : 0 < Z * H := mul_pos hZ hH
  have hEY : 0 < Real.exp 2 * (Z * H) := mul_pos (Real.exp_pos _) hY
  have hkl := mul_le_mul_of_nonneg_right (abs_le.mp hk).1 hd.le
  have hku := mul_le_mul_of_nonneg_right (abs_le.mp hk).2 hd.le
  constructor
  · constructor <;> nlinarith
  · push_cast
    constructor <;> nlinarith
end Bounty
end
section
open Finset
namespace Bounty
section Energy
variable {N J ell n B : ℕ} {P : Fin N → Finset ℕ}
  [∀ g, ∀ p : ↥(P g), NeZero p.val]
  (C : Fin n → Fin N → Finset (Fin J)) (k : Fin n → ℤ)
  (β : (g : Fin N) → ↥(P g) → ℝ) (V : Fin N → ℝ) (ρ : ℝ) (hV : ∀ g, V g ≠ 0)
  (ω : ∀ j, SharedActiveLabels (fun g => ↥(P g))
    (fun g => physicalFullSharedIndices (ell := ell) (C j g)) → PhysicalAuxLabels P (C j) → ℝ)
  (retention : Fin (n + 1) → ℝ) (cut : ℕ → Fin N → Finset (Fin J))
  (S : Finset (PhysicalSelectedData P ell C)) (w : PhysicalSelectedData P ell C → ℂ)
end Energy
end Bounty
end
section
open Finset
namespace Bounty
section Counts
variable {I : Type*} {N J ell n : ℕ} {P : Fin N → Finset ℕ}
  (V : Fin N → ℝ) (patterns : Finset I) (C : I → Fin N → Finset (Fin J))
  (ζ : ℕ → I → ℝ) (k : ℕ → I → ℤ)
  (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P (C i) → ℂ)
  (L : PhysicalMarkLists P J ell)
  (p : Fin (n + 1) → PhysicalEdgeLabels P J ell patterns C × PhysicalMarkLists P J ell)
  (hscalar : physicalFiniteReturnScalar V patterns C ζ k K n L p ≠ 0)
  (r : PhysicalResidues P) (hr : physicalFinitePathResidueCompatible C k n r L p)
  (hP : ∀ g a, a ∈ P g → Nat.Prime a)
  (hdis : Pairwise (fun g h => Disjoint (P g) (P h)))
  (hk : ∀ j : Fin (n + 1), ∀ g s,
    ¬ (((physicalPathSelectedEquiv patterns C (L, p)).2.2.1 j.castSucc g s).val : ℤ) ∣
      physicalPathSelectedMultiplier C k p j)
include hscalar hr hP hdis hk
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_finite_path_selected_new_marks (j : Fin (n + 1)) (g : Fin N) :
    (physicalGroupMarks ((physicalPathSelectedEquiv patterns C (L, p)).2.2.1 j.succ) g \
      physicalGroupMarks ((physicalPathSelectedEquiv patterns C (L, p)).2.2.1 j.castSucc) g).card =
      ell + (C ((physicalPathSelectedEquiv patterns C (L, p)).1 j).val g).card := by
  have hcompat := physical_group_residue_path_compatibility
    (fun j => C ((physicalPathSelectedEquiv patterns C (L, p)).1 j).val)
    (physicalPathSelectedEquiv patterns C (L, p)).2.1 (physicalPathSelectedMultiplier C k p)
    (physicalPathSelectedEquiv patterns C (L, p)).2.2.1 (physicalPathSelectedOffset C k L p)
    (physicalPathSelectedEquiv patterns C (L, p)).2.2.2.1
    (physicalPathSelectedEquiv patterns C (L, p)).2.2.2.2
    (physical_path_selected_offset_step C k L p) r
    (physical_path_selected_marks_of_compatible C k L p r hr) j
  have hc := physical_bare_group_new_marks_card
    (C ((physicalPathSelectedEquiv patterns C (L, p)).1 j).val)
    ((physicalPathSelectedEquiv patterns C (L, p)).2.1 j) (physicalPathSelectedMultiplier C k p j)
    (physicalPermuteLabels ((physicalPathSelectedEquiv patterns C (L, p)).2.2.2.1 j)
      ((physicalPathSelectedEquiv patterns C (L, p)).2.2.1 j.castSucc))
    (physicalPermuteLabels ((physicalPathSelectedEquiv patterns C (L, p)).2.2.2.2 j)
      ((physicalPathSelectedEquiv patterns C (L, p)).2.2.1 j.succ))
    (physical_finite_return_scalar_selected_lists V patterns C ζ k K L p hscalar j)
    hP hdis hcompat g
    (fun s => hk j g (((physicalPathSelectedEquiv patterns C (L, p)).2.2.2.1 j) g s))
  simpa only [physical_group_marks_permute] using hc
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_finite_path_new_marks :
    ∀ j < n + 1, ∀ g,
      (physicalGroupMarks (finitePathMarks L p (j + 1)) g \
        physicalGroupMarks (finitePathMarks L p j) g).card =
        ell + (C (finitePathLabels p j).2.2.1.val g).card := by
  intro j hj g
  have hc := physical_finite_path_selected_new_marks V patterns C ζ k K L p hscalar r hr hP hdis hk
    ⟨j, hj⟩ g
  rw [physical_path_selected_marks_eq_finite_path] at hc
  have ha : finitePathLabels p j = (p ⟨j, hj⟩).1 := by
    simp only [finitePathLabels, dif_pos hj]
  simpa only [Fin.val_succ, Fin.val_castSucc, ha, physical_path_selected_patterns] using hc
end Counts
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section Fine
variable {N J ell n B : ℕ} {P : Fin N → Finset ℕ}
  (C : Fin n → Fin N → Finset (Fin J))
  [Fintype (PhysicalSelectedData P ell C)]
  (cut : ℕ → Fin N → Finset (Fin J))
  (o : ℕ → PhysicalMarkObservation P ell C)
  (t : ℕ → PhysicalBoundedMarkState P J ell B)
  (r : List (PhysicalFullTraceEntry (P := P) (ell := ell) (B := B) C))
  (hlen : r.length = 4 * n + 1)
  (ho : ∀ (i : ℕ) (hi : i < r.length), (r.get ⟨i, hi⟩).2.1 = o i)
  (ht : ∀ (i : ℕ) (hi : i < r.length), (r.get ⟨i, hi⟩).2.2 =
    physicalBoundedMarkEncode (cut (i + 1)) (t i))
include hlen ho ht
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
omit [Fintype (PhysicalSelectedData P ell C)] in
theorem physical_selected_record_iff_decoded (d : PhysicalSelectedData P ell C) :
    physicalSelectedDataRecordTest C cut d r ↔ physicalSelectedDataTest C d o t := by
  constructor
  · intro h i hi
    have hir : i < r.length := by omega
    have hil : i < (List.range (4 * n + 1)).length := by simpa using hi
    have hh := h.get hil hir
    simp only [List.get_eq_getElem, List.getElem_range] at hh
    change physicalSelectedFineEncodedTest C d.1 d.2.1 d.2.2.1 d.2.2.2 cut i
      (r.get ⟨i, hir⟩).2.1 (r.get ⟨i, hir⟩).2.2 at hh
    rw [ho i hir, ht i hir] at hh
    exact (physical_selected_fine_encoded_test_iff C _ _ _ _ cut i _ _).mp hh
  · intro h
    apply List.forall₂_of_length_eq_of_get
    · simpa only [List.length_range] using hlen.symm
    · intro i hi hir
      have hin : i < 4 * n + 1 := by simpa using hi
      simp only [List.get_eq_getElem, List.getElem_range]
      change physicalSelectedFineEncodedTest C d.1 d.2.1 d.2.2.1 d.2.2.2 cut i
        (r.get ⟨i, hir⟩).2.1 (r.get ⟨i, hir⟩).2.2
      rw [ho i hir, ht i hir]
      exact (physical_selected_fine_encoded_test_iff C _ _ _ _ cut i _ _).mpr (h i hin)
end Fine
end Bounty
end
section
open Finset Filter
open scoped Topology
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_candidate_balanced_normalized_pair_bound {c q : ℝ} {r : ℕ}
    (hc : 0 < c) (hr : 0 < r) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hcenter : (11/5 : ℝ)*(r : ℝ)*c = 1) :
    ∃ C : ℝ, 0 < C ∧ ∃ J0 : ℕ,
      ∀ᶠ L : ℝ in atTop, ∀ κ : ℝ, 0 ≤ κ → κ ≤ 1/50 →
      ∀ jStar : ℕ, J0 < jStar → ∀ (S : Finset (ℕ × ℕ)) (u : ℕ × ℕ → ℕ),
        (∀ v ∈ S, balancedPairWindow κ L v) →
        (∀ v ∈ S, v.1*v.2 = 2*u v+1) →
        (∀ v ∈ S, ∀ p ∈ primeBand 0 (Real.exp (Real.sqrt L)), ¬p ∣ v.1*v.2) →
        (∑ v ∈ S, candidateCoefficient c L q r jStar (u v)) /
          (L^2*(∏ p ∈ primeBand 0 (Real.exp (Real.sqrt L)), (1-1/(p : ℝ)))^2) ≤
          C*(κ+1/L)*candidateCoefficientWindowMass c L q r jStar/L := by
  obtain ⟨J, θ, hθ, _, hcut, hθsmall, hsize⟩ := exists_candidate_micro_cutoff hc r
  obtain ⟨C, hC, J0, _, hbound⟩ := exists_candidate_balanced_rough_pair_bound hc hr hq0 hq1 hcenter
    hθ J hcut hsize hθsmall
  refine ⟨C, hC, J0, ?_⟩
  filter_upwards [hbound, eventually_sqrt_le_dyadic_scale hθ 0,
    eventually_gt_atTop (0 : ℝ)] with L hb hsqrt hL
  intro κ hκ hκup jStar hj S u hS hv hrough
  have hW : Real.exp (Real.sqrt L) ≤ Real.exp (θ*L) := by
    apply Real.exp_le_exp.mpr
    simpa only [pow_zero, div_one] using hsqrt
  have hraw := hb κ hκ hκup jStar hj (Real.exp (Real.sqrt L)) S u
    (Real.one_le_exp (Real.sqrt_nonneg _)) hW hS hv hrough
  have hV : 0 < ∏ p ∈ primeBand 0 (Real.exp (Real.sqrt L)), (1-1/(p : ℝ)) :=
    finite_prime_avoidance_product_pos _ (fun p hp => (mem_filter.mp hp).2)
  have hden : 0 < L^2*(∏ p ∈ primeBand 0 (Real.exp (Real.sqrt L)), (1-1/(p : ℝ)))^2 := by
    positivity
  refine (div_le_div_of_nonneg_right hraw hden.le).trans_eq ?_
  field_simp
end Bounty
end
section
open scoped Classical
namespace Bounty
section Fine
variable {N J ell n B : ℕ} {P : Fin N → Finset ℕ}
  (C : Fin n → Fin N → Finset (Fin J)) (k : Fin n → ℤ)
  (ω : ∀ j, SharedActiveLabels (fun g => ↥(P g))
    (fun g => physicalFullSharedIndices (ell := ell) (C j g)) → PhysicalAuxLabels P (C j) → ℝ)
  (β : (g : Fin N) → ↥(P g) → ℝ) (ρ : ℝ) (V : Fin N → ℝ)
  (cut : ℕ → Fin N → Finset (Fin J))
  (hencode : ∀ i, PhysicalMarkRowEncoding C (physicalSelectedFineTag n i) (cut i) (cut (i + 1)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
include hencode in
theorem physical_fine_trace_coherent
    (s : FullMixedLedgerState (fun g (p : ↥(P g)) => p.val) (M := fun _ => J + ell) B)
    (hs : FullActiveInjective s.2)
    (p : FiniteEventPath (fun i => PhysicalFullLedgerEvent C k (physicalSelectedFineTag n i))
      (fun i => physicalFullLedgerEventTarget C k (physicalSelectedFineTag n i))
      (List.range (4 * n + 1)) s)
    (hp : finiteEventLocalPhase (fun i => PhysicalFullLedgerEvent C k (physicalSelectedFineTag n i))
      (fun i => physicalFullLedgerEventTarget C k (physicalSelectedFineTag n i))
      (fun i => physicalFullLedgerEventPhase C k ω β ρ V (physicalSelectedFineTag n i))
      (List.range (4 * n + 1)) s p ≠ 0) :
    let r := finiteEventPathObservations (fun i => PhysicalFullLedgerEvent C k (physicalSelectedFineTag n i))
      (fun i => physicalFullLedgerEventTarget C k (physicalSelectedFineTag n i))
      (physicalFullTraceObservation C k (physicalSelectedFineTag n) cut)
      (List.range (4 * n + 1)) s p
    ∃ (o : ℕ → PhysicalMarkObservation P ell C) (t : ℕ → PhysicalBoundedMarkState P J ell B),
      PhysicalFineHistoryCoherent C o t ∧ r.length = 4 * n + 1 ∧
      (∀ (i : ℕ) (hi : i < r.length), (r.get ⟨i, hi⟩).2.1 = o i) ∧
      (∀ (i : ℕ) (hi : i < r.length), (r.get ⟨i, hi⟩).2.2 =
        physicalBoundedMarkEncode (cut (i + 1)) (t i)) := by
  let E := fun i => PhysicalFullLedgerEvent (P := P) (ell := ell) (B := B) C k (physicalSelectedFineTag n i)
  let target := fun i => physicalFullLedgerEventTarget (P := P) (ell := ell) (B := B) C k (physicalSelectedFineTag n i)
  let occ := finiteScheduleOccurrence E target (4 * n + 1) s p
  let source := fun i => (occ i).1
  let event := fun i => (occ i).2
  have hinj (i : Fin (4 * n + 1)) :
      FullActiveInjective (target i.val (source i) (event i)).2 :=
    (finite_schedule_supported_invariant E target
      (fun i => physicalFullLedgerEventPhase C k ω β ρ V (physicalSelectedFineTag n i))
      (fun u => FullActiveInjective u.2)
      (fun i u e hu he => physical_local_phase_target_injective C k ω β ρ V _ u e hu he)
      (4 * n + 1) s p hs hp i).2
  let o : ℕ → PhysicalMarkObservation P ell C := fun i =>
    if hi : i < 4 * n + 1 then physicalFullEventObservation C k (cut i) (cut (i + 1))
      (physicalSelectedFineTag n i) (source ⟨i, hi⟩) (event ⟨i, hi⟩) else .inr none
  let t : ℕ → PhysicalBoundedMarkState P J ell B := fun i =>
    if hi : i < 4 * n + 1 then physicalSupportedMarkDecode (cut (i + 1))
      (target i (source ⟨i, hi⟩) (event ⟨i, hi⟩)) (hinj ⟨i, hi⟩)
    else physicalSupportedMarkDecode (cut 0) s hs
  have ho (i : Fin (4 * n + 1)) : o i.val = physicalFullEventObservation C k
      (cut i.val) (cut (i.val + 1)) (physicalSelectedFineTag n i.val) (source i) (event i) := by
    simp only [o, dif_pos i.isLt]
  have ht (i : Fin (4 * n + 1)) : physicalBoundedMarkEncode (cut (i.val + 1)) (t i.val) =
      physicalFullLedgerEventTarget C k (physicalSelectedFineTag n i.val) (source i) (event i) := by
    simp only [t, dif_pos i.isLt]
    exact physical_supported_mark_encode (cut (i.val + 1)) _ _
  have hnext (i : ℕ) (hi : i + 1 < 4 * n + 1) :
      source ⟨i + 1, hi⟩ = physicalFullLedgerEventTarget C k (physicalSelectedFineTag n i)
        (source ⟨i, by omega⟩) (event ⟨i, by omega⟩) :=
    finite_schedule_source_after E target (4 * n + 1) s p i hi
  refine ⟨o, t, physical_fine_events_coherent C k cut hencode source event hnext o t ho ht, ?_, ?_, ?_⟩
  · simp only [finite_event_path_observations_length, List.length_range]
  · intro i hi
    have hii : i < 4 * n + 1 := by
      simpa only [finite_event_path_observations_length, List.length_range] using hi
    have hget := finite_schedule_observations_get E target
      (physicalFullTraceObservation C k (physicalSelectedFineTag n) cut) (4 * n + 1) s p ⟨i, hii⟩
    exact (congrArg (fun r => r.2.1) hget).trans (ho ⟨i, hii⟩).symm
  · intro i hi
    have hii : i < 4 * n + 1 := by
      simpa only [finite_event_path_observations_length, List.length_range] using hi
    have hget := finite_schedule_observations_get E target
      (physicalFullTraceObservation C k (physicalSelectedFineTag n) cut) (4 * n + 1) s p ⟨i, hii⟩
    exact (congrArg (fun r => r.2.2) hget).trans (ht ⟨i, hii⟩).symm
end Fine
end Bounty
end
section
open Finset Classical MeasureTheory
namespace Bounty
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_group_finite_path_capped_eq_run_product
    {I : Type*} {N J ell n : ℕ} {P : Fin N → Finset ℕ}
    [∀ a : PhysicalPrime P, NeZero a.2.val]
    {patterns : Finset I} (groups : Finset (Fin N))
    (C : I → Fin N → Finset (Fin J)) (k : ℕ → I → ℤ)
    (L : PhysicalMarkLists P J ell)
    (p : Fin (n + 1) → PhysicalEdgeLabels P J ell patterns C × PhysicalMarkLists P J ell)
    (η : ℕ → ℝ) (β : PhysicalPrime P → ℝ) (V : Fin N → ℝ)
    (B : ℕ) (hB : (physicalPrimeGroups P groups).card ≤ B) :
    ghostPhaseCappedHistory
      (fun a : ↥(physicalPrimeGroups P groups) => fun j => globalBirthFiniteActivity
        (physicalGroupBareFiniteActivity (physicalPathSelectedEquiv patterns C (L, p)).2.2.1 a.val.1) j a.val.2)
      (fun a => physicalResidueAbsoluteHit (physicalPathSelectedOffset C k L p) a.val.1 a.val.2)
      (fun _ j => η (globalBirthFiniteIndex (n + 1) j).val)
      (fun a => β a.val) (fun a => V a.val.1) (fun _ => B) (fun _ => B) (n + 1) =
    ∏ a ∈ physicalPrimeGroups P groups, ghostPhaseRunHistory
      (fun j => decide (a ∈ physicalMarkedPrimes (finitePathMarks L p j)))
      (fun j => -(physicalBareOffset C k (finitePathLabels p) (finitePathMarks L p)
        (n + 1) j : ZMod a.2.val)) η (β a) (V a.1) (n + 1) := by
  rw [ghost_phase_capped_history_eq_run_product _ _ _ _ _ _ _
    (fun _ => by simpa only [Fintype.card_coe] using hB)
    (fun _ => by simpa only [Fintype.card_coe] using hB)]
  calc
    _ = ∏ a : ↥(physicalPrimeGroups P groups), ghostPhaseRunHistory
      (fun j => decide (a.val ∈ physicalMarkedPrimes (finitePathMarks L p j)))
      (fun j => -(physicalBareOffset C k (finitePathLabels p) (finitePathMarks L p)
        (n + 1) j : ZMod a.val.2.val)) η (β a.val) (V a.val.1) (n + 1) := by
      apply prod_congr rfl
      intro a ha
      exact physical_finite_path_run_alignment C k L p η β V a.val
    _ = _ := prod_coe_sort (physicalPrimeGroups P groups) (fun a : PhysicalPrime P =>
      ghostPhaseRunHistory (fun j => decide (a ∈ physicalMarkedPrimes (finitePathMarks L p j)))
        (fun j => -(physicalBareOffset C k (finitePathLabels p) (finitePathMarks L p)
          (n + 1) j : ZMod a.2.val)) η (β a) (V a.1) (n + 1))
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalGroupFiniteVertexWeight
    {I : Type*} {N J ell n : ℕ} {P : Fin N → Finset ℕ}
    {patterns : Finset I} (groups : Finset (Fin N))
    (C : I → Fin N → Finset (Fin J)) (q : ℝ) (k : ℕ → I → ℤ)
    (L : PhysicalMarkLists P J ell)
    (p : Fin (n + 1) → PhysicalEdgeLabels P J ell patterns C × PhysicalMarkLists P J ell)
    (r : PhysicalGroupResidues P groups) : ℝ :=
  ∏ j ∈ range (n + 2), physicalResidueVertexWeight
    (fun g : ↥groups => finitePathMarks L p j g.val)
    (physicalEndpointSchedule q (n + 1) j)
    (physicalTranslateResidues (physicalGroupResidueVector r)
      (physicalBareOffset C k (finitePathLabels p) (finitePathMarks L p) (n + 1) j))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalGroupFiniteCappedHistory
    {I : Type*} {N J ell n : ℕ} {P : Fin N → Finset ℕ}
    [∀ a : PhysicalPrime P, NeZero a.2.val]
    {patterns : Finset I} (groups : Finset (Fin N))
    (C : I → Fin N → Finset (Fin J)) (q : ℝ) (k : ℕ → I → ℤ)
    (β : PhysicalPrime P → ℝ) (V : Fin N → ℝ) (B : ℕ)
    (L : PhysicalMarkLists P J ell)
    (p : Fin (n + 1) → PhysicalEdgeLabels P J ell patterns C × PhysicalMarkLists P J ell) : ℝ :=
  ghostPhaseCappedHistory
    (fun a : ↥(physicalPrimeGroups P groups) => fun j => globalBirthFiniteActivity
      (physicalGroupBareFiniteActivity (physicalPathSelectedEquiv patterns C (L, p)).2.2.1 a.val.1) j a.val.2)
    (fun a => physicalResidueAbsoluteHit (physicalPathSelectedOffset C k L p) a.val.1 a.val.2)
    (fun _ j => 1 - physicalEndpointSchedule q (n + 1) (globalBirthFiniteIndex (n + 1) j).val)
    (fun a => β a.val) (fun a => V a.val.1) (fun _ => B) (fun _ => B) (n + 1)
end Bounty
end
section
namespace Bounty
open Finset Filter Real
open scoped Topology
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cofactor_prime_of_product_lt_cube {p m : ℕ}
    (hp : p.Prime) (hpm : p ≤ m)
    (hrough : ∀ q ∈ m.primeFactors, p ≤ q) (hprod : p*m < p^3) : m.Prime := by
  have hm0 : 0 < m := hp.pos.trans_le hpm
  have hm1 : m ≠ 1 := by have hh := hp.two_le.trans hpm; omega
  have hmin : p ≤ m.minFac := hrough m.minFac
    (Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime hm1,Nat.minFac_dvd m,hm0.ne'⟩)
  by_contra hmprime
  have hsq : p^2 ≤ m := (Nat.pow_le_pow_left hmin 2).trans (Nat.minFac_sq_le_self hm0 hmprime)
  have hcube : p^3 ≤ p*m := calc
    p^3 = p*(p^2) := by ring
    _ ≤ p*m := Nat.mul_le_mul_left p hsq
  exact (not_lt_of_ge hcube) hprod
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_large_least_factor_balanced_prime {κ : ℝ}
    (hκ : 0 < κ) (hκmax : κ ≤ 1/50) :
    ∀ᶠ L : ℝ in atTop, ∀ p m : ℕ, p.Prime → p ≤ m →
      (∀ q ∈ m.primeFactors, p ≤ q) →
      exp (((1/2 : ℝ)-κ)*L) ≤ (p : ℝ) →
      exp L ≤ ((p*m : ℕ) : ℝ) → ((p*m : ℕ) : ℝ) ≤ 33*exp L →
      m.Prime ∧ balancedPairWindow κ L (p,m) := by
  have hgap : 0 < (1/2 : ℝ)-3*κ := by linarith
  have htκ : Tendsto (fun L : ℝ => exp (κ*L)) atTop atTop :=
    tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hκ)
  have htc : Tendsto (fun L : ℝ => exp (((1/2 : ℝ)-3*κ)*L)) atTop atTop :=
    tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hgap)
  filter_upwards [eventually_gt_atTop (0 : ℝ), htκ.eventually_ge_atTop 33,
    htc.eventually_gt_atTop 33] with L hL hκL hcL
  intro p m hp hpm hrough hpLo hprodLo hprodHi
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hpmR : (p : ℝ) ≤ m := Nat.cast_le.mpr hpm
  have hprodR : (p : ℝ)*(m : ℝ) ≤ 33*exp L := by exact_mod_cast hprodHi
  have hcubeR : ((p*m : ℕ) : ℝ) < (p : ℝ)^3 := calc
    _ ≤ 33*exp L := hprodHi
    _ < exp (((1/2 : ℝ)-3*κ)*L)*exp L := mul_lt_mul_of_pos_right hcL (exp_pos _)
    _ = (exp (((1/2 : ℝ)-κ)*L))^3 := by
      rw [← exp_add, ← exp_nat_mul]
      congr 1
      ring
    _ ≤ (p : ℝ)^3 := by gcongr
  have hcube : p*m < p^3 := by exact_mod_cast hcubeR
  have hmprime := cofactor_prime_of_product_lt_cube hp hpm hrough hcube
  have hmUp : (m : ℝ) ≤ exp (((1/2 : ℝ)+2*κ)*L) := by
    apply (mul_le_mul_iff_right₀ (exp_pos (((1/2 : ℝ)-κ)*L))).mp
    calc
      exp (((1/2 : ℝ)-κ)*L)*(m : ℝ) ≤ (p : ℝ)*(m : ℝ) :=
        mul_le_mul_of_nonneg_right hpLo hm0
      _ ≤ 33*exp L := hprodR
      _ ≤ exp (κ*L)*exp L := mul_le_mul_of_nonneg_right hκL (exp_pos _).le
      _ = exp (((1/2 : ℝ)-κ)*L)*exp (((1/2 : ℝ)+2*κ)*L) := by
        rw [← exp_add, ← exp_add]
        congr 1
        ring
  have hpLower : exp (((1/2 : ℝ)-2*κ)*L) ≤ (p : ℝ) :=
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hL.le)).trans hpLo
  exact ⟨hmprime,hpLower,hpmR.trans hmUp,hpLower.trans hpmR,hmUp,hprodLo,hprodHi⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem arithmetic_product_window_one_pos (L : ℝ) {u : ℕ}
    (hu : u ∈ arithmeticProductWindow 1 (exp L)) : 0 < u := by
  have hh := ((mem_arithmeticProductWindow_iff (by norm_num : (1 : ℕ) ≠ 0) (exp L)).mp hu).1
  simp only [one_mul] at hh
  exact Nat.cast_pos.mp ((exp_pos L).trans hh)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem shifted_buchstab_pair_arithmetic_window_bounds {L z : ℝ} (hL : 0 ≤ L)
    {v : ℕ × ℕ} (hv : v ∈ shiftedBuchstabPairs (arithmeticProductWindow 1 (exp L)) z) :
    2*exp L < ((v.1*v.2 : ℕ) : ℝ) ∧ ((v.1*v.2 : ℕ) : ℝ) ≤ 33*exp L := by
  obtain ⟨hp,hpm,hidx,hprod,hz,hrough⟩ := shifted_buchstab_pair_properties
    (arithmeticProductWindow 1 (exp L)) z (fun u hu => arithmetic_product_window_one_pos L hu) hv
  have hrange := (mem_arithmeticProductWindow_iff (by norm_num : (1 : ℕ) ≠ 0) (exp L)).mp hidx
  simp only [one_mul] at hrange
  have hprodR : ((v.1*v.2 : ℕ) : ℝ) = 2*(shiftedPairIndex v : ℝ)+1 := by exact_mod_cast hprod
  have he : 1 ≤ exp L := one_le_exp hL
  constructor <;> linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_shifted_buchstab_balanced_prime {κ : ℝ}
    (hκ : 0 < κ) (hκmax : κ ≤ 1/50) :
    ∀ᶠ L : ℝ in atTop, ∀ z : ℝ, ∀ v ∈ shiftedBuchstabPairs (arithmeticProductWindow 1 (exp L)) z,
      exp (((1/2 : ℝ)-κ)*L) ≤ (v.1 : ℝ) →
      v.2.Prime ∧ balancedPairWindow κ L v := by
  filter_upwards [eventually_large_least_factor_balanced_prime hκ hκmax,
    eventually_ge_atTop (0 : ℝ)] with L hbal hL
  intro z v hv hlo
  obtain ⟨hp,hpm,hidx,hprod,hz,hrough⟩ := shifted_buchstab_pair_properties
    (arithmeticProductWindow 1 (exp L)) z (fun u hu => arithmetic_product_window_one_pos L hu) hv
  obtain ⟨hloProd,hhiProd⟩ := shifted_buchstab_pair_arithmetic_window_bounds hL hv
  exact hbal v.1 v.2 hp hpm hrough hlo (by linarith [exp_pos L]) hhiProd
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section Sums
variable {I R : Type*} [AddCommMonoid R] {N J ell n : ℕ} {P : Fin N → Finset ℕ}
  (small : Fin N → Prop) (patterns : Finset I) (C : I → Fin N → Finset (Fin J))
end Sums
section Marks
variable {I : Type*} {N J ell n : ℕ} {P : Fin N → Finset ℕ}
  (small : Fin N → Prop) (patterns : Finset I) (C : I → Fin N → Finset (Fin J))
  (L : PhysicalMarkLists P J ell)
  (p : Fin n → PhysicalEdgeLabels P J ell patterns C × PhysicalMarkLists P J ell)
end Marks
end Bounty
end
section
open Finset Filter
open scoped Classical
namespace Bounty
end Bounty
end
section
open Finset MeasureTheory Filter
open scoped ComplexConjugate
namespace Bounty
end Bounty
end
section
open Finset MeasureTheory
namespace Bounty
end Bounty
end
section
open Finset Filter Real
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def typeIIAdmissibleDeterminantBound (L K : ℝ) : ℕ :=
  ⌈2*L^(K+88)⌉₊
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_admissible_determinant_bound {L K U E : ℝ}
    (hL : 0 < L) (hU : 0 < U) (hE : E = U*L^(-K)) :
    (2*U)/(2*(E/(2*L^88))) ≤ (typeIIAdmissibleDeterminantBound L K : ℝ) := by
  have hp : L^K ≠ 0 := (rpow_pos_of_pos hL K).ne'
  calc
    _ = 2*L^(K+88) := by
      rw [hE, rpow_add hL, rpow_neg hL.le]
      norm_num
      field_simp
    _ ≤ _ := Nat.le_ceil _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem determinant_bound_le_three_rpow {L K : ℝ}
    (hL : 1 ≤ L) (hK : 0 ≤ K) :
    (typeIIAdmissibleDeterminantBound L K : ℝ) ≤ 3*L^(K+88) := by
  have hp : 1 ≤ L^(K+88) := one_le_rpow hL (by linarith)
  have hceil := Nat.ceil_lt_add_one (show 0 ≤ 2*L^(K+88) by positivity)
  change (⌈2*L^(K+88)⌉₊ : ℝ) ≤ _
  linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_typeII_actual_dyadic_geometry {b K : ℝ}
    (hb : 0 < b) (hK : 0 ≤ K) :
    ∀ᶠ L : ℝ in atTop, ∀ U V E : ℝ,
      exp (b*L) ≤ U → U ≤ exp L → exp (b*L) ≤ V → V ≤ exp L →
      E = U*L^(-K) →
      0 < U ∧ 0 < V ∧ 0 < E ∧ 4 ≤ U*V ∧ log (U*V) ≤ 2*L ∧
      (2*U)/(2*(E/(2*L^88))) ≤ (typeIIAdmissibleDeterminantBound L K : ℝ) ∧
      max 1 (typeIIAdmissibleDeterminantBound L K : ℝ) ≤ typeIISmoothDyadicScale U V E 0 ∧
      log (24*U^2*V*L^88/E) ≤ 3*L ∧
      (typeIIAdmissibleDeterminantBound L K : ℝ) ≤ exp (sqrt L) ∧ 2 ≤ exp (sqrt L) := by
  have hgrowth := eventually_mul_rpow_log_add_le_rpow
    (a := (0:ℝ)) (b := (1:ℝ)) (c := 2*b)
    (by norm_num) (by norm_num) (by positivity) 88 (log 48)
  have hlogcost := eventually_mul_rpow_log_add_le_rpow
    (a := (0:ℝ)) (b := (1:ℝ)) (c := (1:ℝ))
    (by norm_num) (by norm_num) (by norm_num) (K+88) (log 24)
  have hsqrtcost := eventually_mul_rpow_log_add_le_rpow
    (a := (0:ℝ)) (b := (1/2:ℝ)) (c := (1:ℝ))
    (by norm_num) (by norm_num) (by norm_num) (K+88) (log 3)
  filter_upwards [hgrowth, hlogcost, hsqrtcost, eventually_ge_atTop (1:ℝ)]
    with L hgrowth hlogcost hsqrtcost hL
  simp only [rpow_zero, rpow_one, mul_one, one_mul, ← sqrt_eq_rpow] at hgrowth hlogcost hsqrtcost
  intro U V E hUlo hUhi hVlo hVhi hE
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hU : 0 < U := (exp_pos _).trans_le hUlo
  have hV : 0 < V := (exp_pos _).trans_le hVlo
  have hE0 : 0 < E := by rw [hE]; positivity
  have hpK : 0 < L^K := rpow_pos_of_pos hL0 K
  have hp88 : 1 ≤ L^88 := one_le_pow₀ hL
  have hp : 1 ≤ L^(K+88) := one_le_rpow hL (by linarith)
  have hUVlower : 48*L^88 ≤ U*V := by
    have hl : log (48*L^88) ≤ (2*b)*L := by
      rw [log_mul (by norm_num) (by positivity), log_pow]
      norm_num
      linarith
    calc
      _ = exp (log (48*L^88)) := (exp_log (by positivity)).symm
      _ ≤ exp ((2*b)*L) := exp_le_exp.mpr hl
      _ = exp (b*L)*exp (b*L) := by rw [← exp_add]; congr 1; ring
      _ ≤ U*V := mul_le_mul hUlo hVlo (exp_pos _).le hU.le
  have hUV : 4 ≤ U*V := by nlinarith
  have hlogU : log U ≤ L := by simpa only [log_exp] using log_le_log hU hUhi
  have hlogV : log V ≤ L := by simpa only [log_exp] using log_le_log hV hVhi
  have hlogUV : log (U*V) ≤ 2*L := by rw [log_mul hU.ne' hV.ne']; linarith
  have hB := determinant_bound_le_three_rpow hL hK
  have hscale : max 1 (typeIIAdmissibleDeterminantBound L K : ℝ) ≤
      typeIISmoothDyadicScale U V E 0 := by
    have heq : typeIISmoothDyadicScale U V E 0 = U*V*L^K/16 := by
      simp only [typeIISmoothDyadicScale, pow_zero, mul_one]
      rw [hE, rpow_neg hL0.le]
      field_simp
    rw [heq]
    calc
      _ ≤ 3*L^(K+88) := max_le (by linarith) hB
      _ = (48*L^88)*L^K/16 := by rw [rpow_add hL0]; norm_num; ring
      _ ≤ U*V*L^K/16 := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hUVlower hpK.le) (by norm_num)
  have hupper : 24*U^2*V*L^88/E = 24*U*V*L^(K+88) := by
    rw [hE, rpow_add hL0, rpow_neg hL0.le]
    norm_num
    field_simp
  have hlogupper : log (24*U^2*V*L^88/E) ≤ 3*L := by
    rw [hupper, log_mul (by positivity) (by positivity),
      log_mul (by positivity) hV.ne', log_mul (by norm_num) hU.ne', log_rpow hL0]
    linarith
  have hBrough : (typeIIAdmissibleDeterminantBound L K : ℝ) ≤ exp (sqrt L) := by
    apply hB.trans
    have hl : log (3*L^(K+88)) ≤ sqrt L := by
      rw [log_mul (by norm_num) (by positivity), log_rpow hL0]
      linarith
    calc
      _ = exp (log (3*L^(K+88))) := (exp_log (by positivity)).symm
      _ ≤ _ := exp_le_exp.mpr hl
  have hrough : 2 ≤ exp (sqrt L) := by
    have hsqrt : 1 ≤ sqrt L := one_le_sqrt.mpr hL
    linarith [add_one_le_exp (sqrt L)]
  exact ⟨hU, hV, hE0, hUV, hlogUV, typeII_admissible_determinant_bound hL0 hU hE,
    hscale, hlogupper, hBrough, hrough⟩
end Bounty
end
section
open Finset Classical
namespace Bounty
section Owner
variable {J K : Type*} {N : ℕ} {P : Fin N → Type*} [∀ g, Fintype (P g)]
    [∀ g, DecidableEq (P g)] {M : Fin N → ℕ}
    (n : ∀ g, P g → ℕ) [∀ g p, NeZero (n g p)]
    (S : K → ∀ g, Finset (Fin (M g))) (B : ℕ)
    (A : ∀ k, SharedActiveLabels P (S k) → Type*) [∀ k c, Fintype (A k c)]
    (Δ D : ∀ k c, A k c → Fin N → ℤ) (ω : ∀ k c, A k c → ℝ)
    (μ : ∀ g, P g → ℝ) (q : J → ℝ) (ρ v vmin : ℝ) (V η : Fin N → ℝ) (β : ℝ)
    (steps : List (Option (J ⊕ K)))
    (code : BirthForestCode (Fintype.card (FullMixedCommonBirthAddress M B steps)))
end Owner
end Bounty
end
section
open Finset Filter MeasureTheory
namespace Bounty
end Bounty
end
section
open Finset Classical
namespace Bounty
end Bounty
end
section
open Finset Filter MeasureTheory
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_fixed_exp_add_one_le_exp {C : ℝ} (R : ℝ) (hC : 1 < C) :
    ∀ᶠ L : ℝ in atTop, R*Real.exp L+1 ≤ Real.exp (C*L) := by
  filter_upwards [eventually_const_mul_exp_le_exp hC (R+1),eventually_ge_atTop (0 : ℝ)] with L hL hL0
  simp only [one_mul] at hL
  have he : 1 ≤ Real.exp L := Real.one_le_exp hL0
  linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_coarse_retained_Psupport_enlarge {c C : ℝ} (Rcoarse : ℝ) (hc : 0 < c) (hC : 1 < C) :
    ∀ᶠ L : ℝ in atTop, ∀ (q : ℝ) (r jStar : ℕ) (R E : ℝ)
      (S : Finset ℕ) (G : ℕ → ℂ), (∀ u ∈ S, (u : ℝ) ≤ Rcoarse*Real.exp L) →
      ∀ (take : Fin ((candidateQIndices c L).card*r) → Bool)
        (ξ : ActiveAllocationIndex (candidateAllocationActive c L r jStar) → ℝ),
      candidateRetainedAllocationIntegrand c L q r jStar R
        (candidateSmallPSet c L (Rcoarse*Real.exp L+1)) take (candidateBoxFiniteTest L E S G) ξ =
      candidateRetainedAllocationIntegrand c L q r jStar R
        (candidateSmallPSet c L (Real.exp (C*L))) take (candidateBoxFiniteTest L E S G) ξ := by
  filter_upwards [eventually_candidate_retained_finite_test_enlarge hc,
    eventually_fixed_exp_add_one_le_exp Rcoarse hC] with L henlarge hcut
  intro q r jStar R E S G hS take ξ
  have hh := henlarge q r jStar R E (Rcoarse*Real.exp L) (Real.exp (C*L)-1) S G
    (by linarith) hS take ξ
  simpa only [sub_add_cancel] using hh
end Bounty
end
section
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem harmonic_ceiling_scale_bounds {x : ℝ} (hx : 1 ≤ x) :
    (⌈3*x⌉₊ : ℝ) ≤ 4*x ∧ (⌈3*x⌉₊ : ℝ)/(x/2) ≤ 8 ∧
      Real.log (⌈3*x⌉₊ : ℝ) ≤ Real.log 4 + Real.log x := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hc := Nat.ceil_lt_add_one (by positivity : 0 ≤ 3*x)
  have hu : (⌈3*x⌉₊ : ℝ) ≤ 4*x := by linarith
  have hN0 : 0 < (⌈3*x⌉₊ : ℝ) := lt_of_lt_of_le (by positivity) (Nat.le_ceil (3*x))
  refine ⟨hu, (div_le_iff₀ (half_pos hx0)).mpr (by linarith), ?_⟩
  calc
    _ ≤ Real.log (4*x) := Real.log_le_log hN0 hu
    _ = _ := Real.log_mul (by norm_num) hx0.ne'
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem harmonic_ceiling_log_from_scales {Z D U V : ℝ}
    (hZ : 0 < Z) (hD : 0 < D) (hprod : 1 ≤ Z*D)
    (hZU : Z ≤ Real.exp U) (hDV : D ≤ Real.exp V) :
    Real.log (⌈3*(Z*D)⌉₊ : ℝ) ≤ Real.log 4 + U + V := by
  have hz : Real.log Z ≤ U := (Real.log_le_iff_le_exp hZ).mpr hZU
  have hd : Real.log D ≤ V := (Real.log_le_iff_le_exp hD).mpr hDV
  have hh := (harmonic_ceiling_scale_bounds hprod).2.2
  rw [Real.log_mul hZ.ne' hD.ne'] at hh
  linarith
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
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_prime_aux_harmonic_error {G : Type*} [Fintype G] [dG : DecidableEq G]
    {J ell : ℕ} (P : G → Finset ℕ) (V : G → ℝ) (probes : G → Finset (Fin J))
    (hprime : ∀ g p, p ∈ P g → p.Prime)
    {v : ℝ} (hv : 0 < v) (hV : ∀ g, v ≤ V g)
    (r t : Finset G) (hrt : Disjoint r t) (Q : ℕ) (h ξ : ℝ) (hξ : 0 < ξ)
    (i : RepeatedBigPrimePatternIndex (ell := ell) probes r t)
    (aux : PhysicalAuxLabels P (repeatedBigPrimePatternCut probes r t i))
    (a b : ℝ) (k : ℤ)
    (pool : Finset ℕ) (hpool : ∀ g, P g ⊆ pool) (α β γ α' β' γ' : ℕ → ℂ)
    {A B C : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hα : ∀ m, ‖α m‖ ≤ A) (hβ : ∀ p, ‖β p‖ ≤ B) (hγ : ∀ n, ‖γ n‖ ≤ C)
    (hα' : ∀ m, ‖α' m‖ ≤ A) (hβ' : ∀ p, ‖β' p‖ ≤ B) (hγ' : ∀ n, ‖γ' n‖ ≤ C)
    (S : Finset ℤ) (N : ℕ)
    (hS : ∀ n ∈ S, 0 ≤ n ∧ n ≤ (N : ℤ))
    (hS' : ∀ n ∈ S,
      let δ : ℤ := k * (physicalFreeFactor (repeatedBigPrimePatternCut probes r t i) aux : ℕ)
      0 ≤ n+δ ∧ n+δ ≤ (N : ℤ))
    {Y K : ℝ} (hY : 0 < Y) (hK : 0 ≤ K) (hYlow : ∀ n ∈ S, Y ≤ (n : ℝ))
    (θ : ℤ → ℂ) (hθ : ∀ n ∈ S, ‖θ n‖ ≤ K) :
    let cut := repeatedBigPrimePatternCut probes r t i
    let δ : ℤ := k * (physicalFreeFactor cut aux : ℕ)
    let M := (markedDivisorBound (1/2) v (ell+J)) ^ Fintype.card G
    let W := fun n : ℤ => markedDivisorWeight univ P (1/2) V (fun g => ell + (cut g).card) n
    ‖∑ n ∈ S, (θ n / (n : ℂ)) *
      star (invariantTripleEndpoint pool α β γ n.natAbs) *
      invariantTripleEndpoint pool α' β' γ' (n+δ).natAbs *
      ((W n.natAbs * W (n+δ).natAbs : ℝ) : ℂ) *
      physicalFreePrimePairError P V probes r t hrt Q h ξ i aux a b n.natAbs (n+δ).natAbs‖ ≤
      (K * (M * M * (2 * repeatedBigPrimePatternBound probes r t Q ξ i)) / Y) *
        ((A*B*C)^2 * (N : ℝ) * (1+Real.log N)^15) *
        ∑ p ∈ physicalFreePrimeSet cut aux, 1/(p : ℝ) := by
  cases Subsingleton.elim dG (Classical.typeDecidableEq G)
  let cut := repeatedBigPrimePatternCut probes r t i
  let δ : ℤ := k * (physicalFreeFactor cut aux : ℕ)
  let M := (markedDivisorBound (1/2) v (ell+J)) ^ Fintype.card G
  let H := repeatedBigPrimePatternBound probes r t Q ξ i
  let W := fun n : ℤ => markedDivisorWeight univ P (1/2) V (fun g => ell + (cut g).card) n
  let e := fun n : ℤ => ((W n.natAbs * W (n+δ).natAbs : ℝ) : ℂ) *
    physicalFreePrimePairError P V probes r t hrt Q h ξ i aux a b n.natAbs (n+δ).natAbs
  have hW (n : ℤ) : 0 ≤ W n ∧ W n ≤ M := physical_marked_weight_bound P V cut hv hV n
  have hM : 0 ≤ M := (hW 0).1.trans (hW 0).2
  have hH : 0 ≤ H := repeated_big_prime_pattern_bound_nonneg probes r t Q ξ i
  have he (n : ℤ) : ‖e n‖ ≤ M*M*(2*H) := by
    dsimp only [e]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (hW _).1 (hW _).1)]
    exact mul_le_mul
      (mul_le_mul (hW _).2 (hW _).2 (hW _).1 hM)
      (physical_free_prime_pair_error_norm_le P V probes r t hrt Q h ξ hξ i aux a b _ _)
      (norm_nonneg _) (mul_nonneg hM hM)
  have hzero (n : ℤ) (hn : ∀ p ∈ physicalFreePrimeSet cut aux, ¬ (p : ℤ) ∣ n) : e n = 0 := by
    dsimp only [e]
    rw [physical_free_prime_pair_error_zero P V probes r t hrt Q h ξ i aux a b n k hn,
      mul_zero]
  have hb := invariant_harmonic_supported_error pool (physicalFreePrimeSet cut aux)
    α β γ α' β' γ' hA hB hC hα hβ hγ hα' hβ' hγ' S δ N
    (fun p hp => physical_free_prime_set_supported cut aux hprime pool hpool hp)
    (fun p hp => physical_free_prime_set_dvd_step cut aux k hp) hS hS'
    hY hK (mul_nonneg (mul_nonneg hM hM) (mul_nonneg (by norm_num) hH))
    hYlow θ e hθ (fun n _ => he n) (fun n _ hn => hzero n hn)
  simpa only [e, mul_assoc] using hb
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalSelectedMemoryProduct
    {G : Type*} [Fintype G] {P : G → Finset ℕ} {J ell n : ℕ}
    (C : Fin n → G → Finset (Fin J)) (V : G → ℝ) (ζ : Fin n → ℝ)
    (K : ∀ j, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P (C j) → ℂ)
    (d : PhysicalGroupSelectedData P ell C) : ℂ :=
  ∏ j : Fin n, (Fintype.card (PhysicalPermutations G J ell) : ℂ)⁻¹ *
    (Fintype.card (PhysicalPermutations G J ell) : ℂ)⁻¹ *
    (if physicalListAdmissible (C j) (d.1 j)
      (physicalPermuteLabels (d.2.2.1 j) (d.2.1 j.castSucc))
      (physicalPermuteLabels (d.2.2.2 j) (d.2.1 j.succ)) then
      (physicalAuxMass V (C j) (d.1 j) : ℂ) *
        K j (physicalPermuteLabels (d.2.2.1 j) (d.2.1 j.castSucc))
          (physicalPermuteLabels (d.2.2.2 j) (d.2.1 j.succ)) (d.1 j) *
        physicalPhase (ζ j) (physicalD (C j)
          (physicalPermuteLabels (d.2.2.1 j) (d.2.1 j.castSucc)) (d.1 j))
      else 0)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_selected_memory_product_unrestricted
    {N J ell r : ℕ} {P : Fin N → Finset ℕ}
    (C : Fin (r + 1) → Fin N → Finset (Fin J)) (V : Fin N → ℝ)
    (ζ : Fin (r + 1) → ℝ)
    (K : ∀ j, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P (C j) → ℂ)
    (d : PhysicalSelectedData P ell C) :
    physicalSelectedMemoryProduct C V ζ K d =
      (if ∀ j : Fin (r + 1), physicalListAdmissible (C j) (d.1 j)
        (physicalPermuteLabels (d.2.2.1 j) (d.2.1 j.castSucc))
        (physicalPermuteLabels (d.2.2.2 j) (d.2.1 j.succ)) then (1 : ℂ) else 0) *
      (∏ i ∈ range (2 * (r + 1) + 1), physicalSelectedCoarseScalar C
        d.1 d.2.1 d.2.2.1 (fun j _ aux => physicalAuxMass V (C j) aux) i) *
      physicalSelectedCoefficient C ζ K d := by
  by_cases hlist : ∀ j : Fin (r + 1), physicalListAdmissible (C j) (d.1 j)
      (physicalPermuteLabels (d.2.2.1 j) (d.2.1 j.castSucc))
      (physicalPermuteLabels (d.2.2.2 j) (d.2.1 j.succ))
  · rw [if_pos hlist, one_mul, physical_selected_coarse_scalar_product,
      physicalSelectedCoefficient, ← prod_mul_distrib]
    unfold physicalSelectedMemoryProduct
    apply prod_congr rfl
    intro j _
    rw [if_pos (hlist j)]
    simp only [Complex.ofReal_natCast, ← Nat.card_eq_fintype_card]
    ring
  · rw [if_neg hlist, zero_mul, zero_mul]
    push Not at hlist
    obtain ⟨j, hj⟩ := hlist
    unfold physicalSelectedMemoryProduct
    apply Finset.prod_eq_zero (mem_univ j)
    rw [if_neg hj, mul_zero]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_selected_memory_product_reindex
    {G : Type*} [Fintype G] [DecidableEq G] {N J ell n : ℕ} {P : G → Finset ℕ}
    (e : G ≃ Fin N) (C : Fin n → G → Finset (Fin J)) (V : G → ℝ) (ζ : Fin n → ℝ)
    (K : ∀ j, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P (C j) → ℂ)
    (d : PhysicalGroupSelectedData P ell C) :
    physicalSelectedMemoryProduct (fun j g => C j (e.symm g)) (fun g => V (e.symm g)) ζ
      (fun j => physicalGroupReindexedCoefficient e (C j) (K j))
      (physicalSelectedGroupReindex e P C d) = physicalSelectedMemoryProduct C V ζ K d := by
  unfold physicalSelectedMemoryProduct
  apply prod_congr rfl
  intro j _
  have h := physical_memory_labeled_group_reindex e P J ell (univ : Finset (Fin n)) C V ζ K
    (d.2.2.1 j, d.2.2.2 j, ⟨⟨j, mem_univ j⟩, d.1 j⟩) (d.2.1 j.castSucc) (d.2.1 j.succ)
  simp only [physicalMemoryLabeledScalar, ← Nat.card_eq_fintype_card] at h ⊢
  dsimp only [physicalSelectedGroupReindex, physicalEdgeGroupReindex, Equiv.prodCongr,
    Equiv.piCongrRight, Equiv.sigmaCongrRight, Equiv.coe_fn_mk, Prod.map] at h ⊢
  exact h
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalPositiveHarmonicDifference {G : Type*} [Fintype G] [DecidableEq G]
    {J ell : ℕ} (P : G → Finset ℕ) (V : G → ℝ) (probes : G → Finset (Fin J))
    (r t : Finset G) (hrt : Disjoint r t) (Q : ℕ) (h ξ : ℝ)
    (i : RepeatedBigPrimePatternIndex (ell := ell) probes r t)
    (aux : PhysicalAuxLabels P (repeatedBigPrimePatternCut probes r t i))
    (a b Z : ℝ) (k : ℤ) (pool : Finset ℕ) (α β γ α' β' γ' : ℕ → ℂ) : ℂ :=
  let cut := repeatedBigPrimePatternCut probes r t i
  let d := physicalFreeFactor cut aux
  let δ : ℤ := k*(d : ℤ)
  let marks := fun g => ell+(cut g).card
  let W := fun n : ℤ => markedDivisorWeight univ P (1/2) V marks n
  let S := harmonicPositiveSupport Z k d
  let F := fun n : ℤ => ((typeIIHarmonicDyadic ((n : ℝ)/(Z*(d : ℝ))) : ℂ)/(n : ℂ)) *
    star (invariantTripleEndpoint pool α β γ n.natAbs) *
    invariantTripleEndpoint pool α' β' γ' (n+δ).natAbs
  (∑ n ∈ S, F n * physicalFullPairCorrelation P cut V (1/2) n.natAbs (n+δ).natAbs
    (physicalOriginalPrimePairCoefficient P V probes r t hrt Q h ξ i aux a b n.natAbs (n+δ).natAbs)) -
  (∑ n ∈ S, F n * ((W n.natAbs * W (n+δ).natAbs : ℝ) : ℂ) *
    groupMarkedAverage P marks (n.natAbs : ℤ) (fun u =>
      groupMarkedAverage P marks ((n+δ).natAbs : ℤ)
        (physicalFreePrimePairCoefficient P V probes r t hrt Q h ξ i aux a b n.natAbs (n+δ).natAbs u)))
end Bounty
end
section
open MeasureTheory
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem harmonic_dyadic_mellin_representation {t : ℝ} (ht : 0 < t) :
    (typeIIHarmonicDyadic t : ℂ) = ∫ v : ℝ,
      harmonicLogFourier v*physicalMellinPhase (2*Real.pi*v) t := by
  have he := harmonic_log_fourier_inversion (Real.log t)
  simp only [harmonicLogCutoff, Real.exp_log ht] at he
  rw [he]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun v => mul_comm _ _)
end Bounty
end
section
open scoped ContDiff
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def harmonicCommonCutoff (t : ℝ) : ℝ :=
  Real.smoothTransition (8 * t - 1) * Real.smoothTransition (4 - t / Real.exp 2)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem harmonic_common_cutoff_bounds (t : ℝ) :
    0 ≤ harmonicCommonCutoff t ∧ harmonicCommonCutoff t ≤ 1 := by
  unfold harmonicCommonCutoff
  constructor
  · exact mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
  · exact mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem harmonic_common_cutoff_eq_one {t : ℝ}
    (ht : t ∈ Set.Icc (1 / 4) (3 * Real.exp 2)) : harmonicCommonCutoff t = 1 := by
  have hdiv : t / Real.exp 2 ≤ 3 := (div_le_iff₀ (Real.exp_pos _)).mpr (by linarith [ht.2])
  unfold harmonicCommonCutoff
  rw [Real.smoothTransition.one_of_one_le (by linarith [ht.1]),
    Real.smoothTransition.one_of_one_le (by linarith), mul_one]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem harmonic_common_cutoff_support {t : ℝ} (ht : harmonicCommonCutoff t ≠ 0) :
    t ∈ Set.Ioo (1 / 8) (4 * Real.exp 2) := by
  constructor
  · by_contra hlo
    have hzero : 8 * t - 1 ≤ 0 := by linarith
    exact ht (by unfold harmonicCommonCutoff; rw [Real.smoothTransition.zero_of_nonpos hzero, zero_mul])
  · by_contra hhi
    have hdiv : 4 ≤ t / Real.exp 2 := (le_div_iff₀ (Real.exp_pos _)).mpr (by linarith)
    exact ht (by unfold harmonicCommonCutoff; rw [Real.smoothTransition.zero_of_nonpos (by linarith : 4 - t / Real.exp 2 ≤ 0), mul_zero])
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem harmonic_common_cutoff_contDiff : ContDiff ℝ ∞ harmonicCommonCutoff := by
  unfold harmonicCommonCutoff
  fun_prop
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem harmonic_common_cutoff_scaled_eq_one {Y x : ℝ} (hY : 0 < Y)
    (hx : x ∈ Set.Icc (Y / 4) (3 * Real.exp 2 * Y)) : harmonicCommonCutoff (x / Y) = 1 := by
  apply harmonic_common_cutoff_eq_one
  constructor
  · apply (le_div_iff₀ hY).mpr
    linarith [hx.1]
  · exact (div_le_iff₀ hY).mpr hx.2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem harmonic_common_cutoff_scaled_support {Y x : ℝ} (hY : 0 < Y)
    (hx : harmonicCommonCutoff (x / Y) ≠ 0) :
    x ∈ Set.Ioo (Y / 8) (4 * Real.exp 2 * Y) := by
  have hs := harmonic_common_cutoff_support hx
  constructor
  · have := (lt_div_iff₀ hY).mp hs.1
    linarith
  · exact (div_lt_iff₀ hY).mp hs.2
end Bounty
end
section
open MeasureTheory Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem normalized_harmonic_central_bound {Y E : ℝ} (hY : 0 < Y) (hE : 0 ≤ E)
    (S : Set ℝ) (G : ℝ → ℂ)
    (hG : ∀ᵐ v ∂volume.restrict S, ‖G v‖ ≤ Y*E) :
    ‖(Y : ℂ)⁻¹ * ∫ v in S, harmonicLogFourier v * G v‖ ≤
      (∫ v : ℝ, ‖harmonicLogFourier v‖) * E := by
  have hb : ‖∫ v in S, harmonicLogFourier v * G v‖ ≤
      (∫ v in S, ‖harmonicLogFourier v‖) * (Y*E) := by
    calc
      _ ≤ ∫ v in S, ‖harmonicLogFourier v‖ * (Y*E) :=
        norm_integral_le_of_norm_le
          ((harmonic_log_fourier_integrable.norm.mul_const (Y*E)).integrableOn)
          (hG.mono (fun v hv => by
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_left hv (norm_nonneg _)))
      _ = _ := integral_mul_const _ _
  have hm : (∫ v in S, ‖harmonicLogFourier v‖) ≤
      ∫ v : ℝ, ‖harmonicLogFourier v‖ :=
    setIntegral_le_integral harmonic_log_fourier_integrable.norm
      (Eventually.of_forall (fun v => norm_nonneg (harmonicLogFourier v)))
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hY]
  calc
    _ ≤ Y⁻¹ * ((∫ v in S, ‖harmonicLogFourier v‖) * (Y*E)) :=
      mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hY.le)
    _ ≤ Y⁻¹ * ((∫ v : ℝ, ‖harmonicLogFourier v‖) * (Y*E)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hm (mul_nonneg hY.le hE)) (inv_nonneg.mpr hY.le)
    _ = _ := by field_simp
end Bounty
end
section
open Finset
namespace Bounty
section Energy
variable {N J ell n B : ℕ} {P : Fin N → Finset ℕ}
  [∀ g, ∀ p : ↥(P g), NeZero p.val]
  (C : Fin n → Fin N → Finset (Fin J)) (k : Fin n → ℤ)
  (β : (g : Fin N) → ↥(P g) → ℝ) (V : Fin N → ℝ) (ρ : ℝ) (hV : ∀ g, V g ≠ 0)
  (ω : ∀ j, SharedActiveLabels (fun g => ↥(P g))
    (fun g => physicalFullSharedIndices (ell := ell) (C j g)) → PhysicalAuxLabels P (C j) → ℝ)
  (retention : Fin (n + 1) → ℝ) (cut : ℕ → Fin N → Finset (Fin J))
  (S : Finset (PhysicalSelectedData P ell C)) (w : PhysicalSelectedData P ell C → ℂ)
end Energy
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section Normalization
variable {I : Type*} {N J ell n : ℕ} {P : Fin N → Finset ℕ}
  [∀ a : PhysicalPrime P, NeZero a.2.val]
  (V : Fin N → ℝ) (patterns : Finset I) (C : I → Fin N → Finset (Fin J))
  (q : ℝ) (ζ : ℕ → I → ℝ) (k : ℕ → I → ℤ)
  (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P (C i) → ℂ)
  (L : PhysicalMarkLists P J ell)
  (p : Fin (n + 1) → PhysicalEdgeLabels P J ell patterns C × PhysicalMarkLists P J ell)
  (hp : physicalRootNormalizablePath V patterns C ζ k K L p)
  (hP : ∀ g a, a ∈ P g → Nat.Prime a)
  (hdis : Pairwise (fun g h => Disjoint (P g) (P h)))
  (hk : ∀ j : Fin (n + 1), ∀ g s,
    ¬ (((physicalPathSelectedEquiv patterns C (L, p)).2.2.1 j.castSucc g s).val : ℤ) ∣
      physicalPathSelectedMultiplier C k p j)
  (b : PhysicalPrime P → ℝ)
  (hb : ∀ a, b a = 1 - (∑ j ∈ range (n + 2), (1 - physicalEndpointSchedule q (n + 1) j)) / a.2.val)
  (hb0 : ∀ a, b a ≠ 0)
include hp hP hdis hk hb hb0
end Normalization
end Bounty
end
section
open scoped Classical
namespace Bounty
section Fine
variable {N J ell n B : ℕ} {P : Fin N → Finset ℕ}
  (C : Fin n → Fin N → Finset (Fin J)) (k : Fin n → ℤ)
  (ω : ∀ j, SharedActiveLabels (fun g => ↥(P g))
    (fun g => physicalFullSharedIndices (ell := ell) (C j g)) → PhysicalAuxLabels P (C j) → ℝ)
  (β : (g : Fin N) → ↥(P g) → ℝ) (retention : Fin (n + 1) → ℝ) (ρ : ℝ) (V : Fin N → ℝ)
  (cut : ℕ → Fin N → Finset (Fin J))
  (hencode : ∀ i, PhysicalMarkRowEncoding C (physicalSelectedFineTag n i) (cut i) (cut (i + 1)))
end Fine
end Bounty
end
end
